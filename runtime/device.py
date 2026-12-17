"""Windows-only research backend, no toolkit installation or persistent compilation cache."""
import os,ctypes as C, sys, subprocess
from pathlib import Path
root=Path(__file__).resolve().parent
for name in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ[name]='1'
os.environ['CUDA_CACHE_DISABLE']='1'
os.environ['CUDA_MODULE_LOADING']='LAZY'
if sys.platform!='win32':raise RuntimeError('Requires Windows and NVIDIA driver')
C.windll.kernel32.SetPriorityClass(C.c_void_p(-1),0x40)
import torch
torch.set_num_threads(1);torch.set_num_interop_threads(1)
torch.set_grad_enabled(False)
torch.backends.cuda.matmul.allow_tf32=False
if not torch.version.cuda:raise RuntimeError('Use a CUDA build of torch, separately from the CPU tests')
def check_idle(initial=False):
    def lines(option):
        return subprocess.check_output(['nvidia-smi',option,'--format=csv,noheader,nounits'],text=True).strip().splitlines()
    if any(z.strip().isdigit() and int(z.strip())!=os.getpid() for z in lines('--query-compute-apps=pid')):
        raise RuntimeError('Another process is active. Stopping this experiment.')
    m,temp,busy=map(int,lines('--query-gpu=memory.free,temperature.gpu,utilization.gpu')[0].split(','))
    if temp>=83 or m<3200 or (initial and busy>25):raise RuntimeError('Hardware headroom check failed')
def setup():
    check_idle(True)
    torch.cuda.set_per_process_memory_fraction(.31,0)
    torch.cuda.init()
    print('CUDA',torch.__version__,torch.cuda.get_device_name(0),torch.cuda.get_device_capability(0),flush=True)
def require(status):
    if status:raise RuntimeError('CUDA status '+str(status))
class Selector:
    def __init__(self):
        self.lib=lib=C.WinDLL(str(next((Path(torch.__file__).parent/'lib').glob('nvrtc64*.dll'))))
        self.drv=driver=C.WinDLL('nvcuda.dll')
        P=C.c_void_p
        c=lib.nvrtcCreateProgram
        prog=P()
        require(c(C.byref(prog),(root/'device.cu').read_bytes(),b'device.cu',0,None,None))
        opt=(C.c_char_p*3)(b'--gpu-architecture=compute_80',b'--std=c++14',b'--fmad=false')
        if lib.nvrtcCompileProgram(prog,len(opt),opt):
            n=C.c_size_t()
            lib.nvrtcGetProgramLogSize(prog,C.byref(n))
            log=C.create_string_buffer(n.value)
            lib.nvrtcGetProgramLog(prog,log)
            raise RuntimeError(log.value.decode())
        n=C.c_size_t();require(lib.nvrtcGetPTXSize(prog,C.byref(n)))
        self.ptx=C.create_string_buffer(n.value)
        require(lib.nvrtcGetPTX(prog,self.ptx))
        require(lib.nvrtcDestroyProgram(C.byref(prog)))
        self.mod=P()
        require(driver.cuModuleLoadData(C.byref(self.mod),self.ptx))
        self.fun={}
        for name in ['bins','choice','residual']:
            x=P()
            require(driver.cuModuleGetFunction(C.byref(x),self.mod,name.encode()))
            self.fun[name]=x
    def launch(self,k,grid,block,*args):
        P=C.c_void_p
        vals=[C.c_int(a) if isinstance(a,int) else P(a.data_ptr() if a is not None else 0) for a in args]
        params=(P*len(vals))(*(C.addressof(v) for v in vals))
        require(self.drv.cuLaunchKernel(self.fun[k],grid,1,1,block,1,1,0,
                      P(torch.cuda.current_stream().cuda_stream),params,None))
    def plan(self,p,q,ids,m,coins,trace=None):
        assert 2<=m<=128 and p.shape==q.shape and p.ndim==1
        assert all(t.dtype==torch.float64 and t.is_cuda and t.is_contiguous() for t in (p,q,coins))
        assert coins.numel()>=516 and ids.dtype==torch.int64 and ids.numel()==2 and ids.is_contiguous() and ids.is_cuda
        n=p.numel();blocks=min(128,(n+255)//256)
        partial=p.new_empty((blocks,m));info=p.new_empty(4+3*m);decision=ids.new_empty(1)
        self.launch('bins',blocks,256,p,q,n,m,partial)
        self.launch('choice',1,128,p,q,m,partial,blocks,ids,coins,info,decision,trace)
        return decision,info
    def pick(self,p,q,ids,m,coins,trace=None):
        decision,info=self.plan(p,q,ids,m,coins,trace)
        weights=torch.empty_like(p)
        self.launch('residual',(len(p)+255)//256,256,p,q,len(p),m,info,decision,weights)
        guess=sample(weights,coins[515:516])
        z=torch.where(decision==-1,guess,decision)
        return z,decision>=0,info
def sample(p,u):
    c=p.cumsum(0)
    r=torch.searchsorted(c,u*c[-1:],right=True)
    # Unresolved or zero total mass is an error. An inactive fallback result is ignored.
    return torch.where(r<len(p),r,-2)
def rejection(p,q,ids,coins):
    # Compute both correction distributions without a host branch.
    x=ids[:1]
    qx=q.gather(0,x);px=p.gather(0,x)
    keep=(px>=qx)|(coins[0:1]*qx<px)
    z=x
    rem=(p-q).clamp_min_(0.)
    if ids.numel()>1:
        y=ids[1:2];scaled=q*rem.sum()
        qy=scaled.gather(0,y);py=rem.gather(0,y)
        take=(py>0)&((py>=qy)|(coins[1:2]*qy<py))
        z=torch.where(keep,x,y);keep=keep|take
        rem=(rem-scaled).clamp_min_(0.)
    return torch.where(keep,z,sample(rem,coins[515:516])),keep

if __name__=='__main__':
    setup()
    dev='cuda';sel=Selector()
    p=torch.tensor([.06,.12,.20,.28,.34],device=dev,dtype=torch.double)
    q=torch.full_like(p,.2);ids=torch.tensor([2,3],device=dev)
    u=torch.rand(516,device=dev,dtype=torch.double)
    print(sel.pick(p,q,ids,3,u))
