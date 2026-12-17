"""Ablation of verification cost on the SAME generated paths. The oracle reads the answer."""
from accelerator import Decoder,torch,inputs,setup,check_idle,TARGET,PREFIX,save,root
import csv,random,time
def main():
    g=Decoder()
    g.capture(['AR','labels8','labels32','replay'])
    with (root/(PREFIX+'_runs.csv')).open(encoding='utf8') as f:
        prior={(int(r['rep']),int(r['prompt']),r['mode']):r for r in csv.DictReader(f)}
    rng=random.Random(311209)
    rows=[]
    for rep in range(3):
        for i,start in enumerate(inputs()):
            check_idle()
            seed=37261+i+100*rep
            tapes={}
            for name in ['labels8','labels32']:
                row=g.generate(start,name,seed)
                assert row['digest']==prior[rep,i,name]['digest']
                tapes[name]=g.ids.clone()
            order=['AR','labels8','labels32','replay8','replay32'];rng.shuffle(order)
            for j,key in enumerate(order):
                mode='replay' if key.startswith('replay') else key
                base='labels'+key[6:] if mode=='replay' else key
                if mode=='replay':g.tape.copy_(tapes[base])
                r=g.generate(start,mode,seed)
                assert all(str(r[k])==prior[rep,i,base][k] for k in ('calls','hits','digest','attempts','eos')), (i,key,r)
                if mode=='replay':r['direct']=''
                r['mode']=key
                rows.append(dict(rep=rep,prompt=i,rank=j,**r))
            time.sleep(.05)
    save(PREFIX+'_replay.csv',rows)
    print('target',TARGET,'matched paths',len(rows))
    for m in sorted(order):
        print(m,960000/sum(r['ms'] for r in rows if r['mode']==m))
if __name__=='__main__':
    setup()
    with torch.cuda.stream(torch.cuda.Stream()):main()
