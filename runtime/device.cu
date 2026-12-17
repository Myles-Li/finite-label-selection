// CUDA 11.8 NVRTC source, double precision for probabilities. One independent table per launch.
extern "C" __device__ __forceinline__ int code(double p,double q,int m,double& w){
    double z=(q>0.0)?fmin(double(m-1),(p*((2.0*m-1.0)*.25))/q):0.0;
    int a=min(m-2,int(z)); w=z-a;
    return a;
}
// Each of 32 lanes owns a column. Fixed summation order keeps the exchange
// count (and hence the assignment of random coins) stable on repeated launches.
extern "C" __global__ void bins(const double* p,const double* q,int n,int m,double* partial){
    __shared__ double M[128][32],lo[256],hi[256];
    __shared__ int index[256];
    int t=threadIdx.x;
    for(int a=t/32;a<m;a+=8)M[a][t%32]=0.;
    for(int b=blockIdx.x*256;b<n;b+=256*gridDim.x){
        int j=b+t;
        double v=j<n?q[j]:0.,w=0.;
        index[t]=v>0.?code(p[j],v,m,w):0;
        hi[t]=v*w;lo[t]=v-hi[t];
        __syncthreads();
        if(t<32){
            for(int j=t;j<256;j+=32){
                int a=index[j];
                M[a][t]+=lo[j];M[a+1][t]+=hi[j];
            }
        }
        __syncthreads();
    }
    for(int a=t/32;a<m;a+=8){
        double x=M[a][t%32];
        for(int k=16;k>0;k>>=1)x+=__shfl_down_sync(0xffffffff,x,k);
        if(t%32==0)partial[blockIdx.x*m+a]=x;
    }
}
// Accumulate the prefix cut and exchange log. This short ordered section runs on one lane.
extern "C" __global__ void choice(const double* p,const double* q,int m,
  const double* partial,int blocks,const long long* ids,const double* coins,
  double* info,long long* decision,double* trace){
    int g=threadIdx.x;
    __shared__ double M[128],rate[128],cap[128],keep[128];
    __shared__ int I[256],J[256]; __shared__ double A[256],B[256];
    if(g<m){
        double z=0.;
        for(int u=0;u<blocks;u++)z+=partial[u*m+g];
        M[g]=z;
        cap[g]=(4.*g)/(2.*m-1.);
        keep[g]=0.;rate[g]=0.;
    }
    __syncthreads();
    if(g==0){
        int cnt=0,first=0;
        bool fail=M[0]>0. && M[0]*M[0]==0.;
        double s=0.,t=0.,d=0.;
        for(int j=0;j<m;j++){
            s+=M[j];t+=cap[j]*M[j];d=fmax(d,s*s-t);
        }
        s=0.;
        for(int j=0;j<m;j++){
            if(M[j]==0.)continue;
            double b=s+M[j];
            double v=s*s>=d?s+b:fmax(0.,(b*b-d)/M[j]);
            rate[j]=j?fmin(v,s+b):0.;
            keep[j]=rate[j]/(s+b);s=b;
            while(rate[j]>cap[j]){
                while(first<j && (!M[first]||rate[first]>=cap[first]))first++;
                if(first>=j){
                    if(M[j]*(rate[j]-cap[j])>1.e-10)fail=true;
                    break;
                }
                int i=first;
                double slack=M[i]*(cap[i]-rate[i]),excess=M[j]*(rate[j]-cap[j]);
                double f=fmin(slack,excess),delta=f/(rate[j]-rate[i]);
                I[cnt]=i;J[cnt]=j;A[cnt]=fmin(1.,delta/M[i]);B[cnt]=fmin(1.,delta/M[j]);cnt++;
                if(slack<=excess){rate[i]=cap[i];first++;}else rate[i]+=f/M[i];
                if(slack>=excess){rate[j]=cap[j];break;}else rate[j]-=f/M[j];
            }
        }
        // The public and private roles are separated. Each occurrence walks independently.
        int label[2];
        for(int j=0;j<2;j++){
            long long x=ids[j];
            if(!(q[x]>0.))fail=true;
            double w; int l=code(p[x],q[x],m,w);
            int r=l+(coins[j]<w);
            for(int u=cnt-1;u>=0;u--){
                double v=coins[2+2*u+j];
                if(r==I[u] && v<A[u])r=J[u];
                else if(r==J[u] && v<B[u])r=I[u];
            }
            label[j]=r;
        }
        int j=label[1]>label[0];
        int direct=coins[514]<keep[label[j]];
        if(!direct && !(d>0.))fail=true;
        decision[0]=fail?-2:(direct?ids[j]:-1);
        info[0]=1.-d;info[1]=cnt;info[2]=label[0];info[3]=label[1];
        if(trace){
            for(int i=0;i<cnt;i++){
                trace[4*i]=I[i];trace[4*i+1]=J[i];
                trace[4*i+2]=A[i];trace[4*i+3]=B[i];
            }
        }
    }
    __syncthreads();
    if(g<m){info[4+g]=rate[g];info[4+m+g]=keep[g];info[4+2*m+g]=M[g];}
}
extern "C" __global__ void residual(const double* p,const double* q,int n,int m,
  const double* info,const long long* decision,double* weights){
    int j=blockIdx.x*blockDim.x+threadIdx.x;
    if(j>=n)return;
    if(decision[0]!=-1){weights[j]=0.;return;}
    double w;int a=code(p[j],q[j],m,w);
    double v=(1.-w)*info[4+a]+w*info[5+a];
    weights[j]=fmax(0.,p[j]-q[j]*v);
}
