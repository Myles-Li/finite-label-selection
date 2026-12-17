"""Optional, public, pinned TinyStories checkpoints, cached locally without remote code."""
from pathlib import Path
import hashlib, time
weights={28:('52dabea9997faf578489d619249616926e54ed18','8ddd260f51b439744c8cc785b5516327d4bf32e31ccbfa9009bfadf12557fcf5'),
         1:('77f1b168e219585646439073245fe87e56b3023e','07f9609ea882b8163ff3b23d40e2b82cb715d409631beb15c84b164f3877dae7'),
         8:('8612e3b15c66ffa94eaa6ee0de5c96edd2d630af','22c355bfabebc1f6c861b3f5d7a801e96c7f6da4af4bb0f7780096ab82ea6716')}
root=Path(__file__).resolve().parent/'cache'
def fetch(n,file,sha):
    import requests
    target=root/f'{n}-{file}'
    if target.exists() and valid(target,sha):return
    for rev in [weights[n][0],'main']:
        url=f'https://huggingface.co/roneneldan/TinyStories-{n}M/resolve/{rev}/{file}'
        try:
            temp=target.with_suffix('.part')
            with requests.get(url,stream=True,timeout=(10,30)) as r:
                if r.status_code!=200:
                    print(n,file,r.status_code,flush=True)
                    continue
                with temp.open('wb') as f:
                    for block in r.iter_content(262144):
                        f.write(block)
                        if f.tell()>(245000000 if n==28 else 115000000):raise ValueError('size')
                        time.sleep(.055)
            if valid(temp,sha):
                temp.replace(target)
                print(target.name,target.stat().st_size,flush=True)
                return
        except requests.RequestException as e:print(type(e).__name__,flush=True)
    raise ValueError(file)
def valid(path,sha):
    if len(sha)==64:
        with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()==sha
    b=path.read_bytes()
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==sha
if __name__=='__main__':
    import sys
    root.mkdir(exist_ok=True)
    if '--larger' in sys.argv:
        fetch(28,'config.json','836480abae4622b00bc84782470fce491f89fc77')
        fetch(28,'pytorch_model.bin',weights[28][1])
    fetch(1,'tokenizer.json','f53f61f36fdd6a4a52266aacfe6dde49575eaf65')
    for n,c in [(1,'566d86b79c5f071af2ebcb707d0ed3979730b55a'),(8,'c632f3e7d470b8e072ee131f545a8d938e756e01')]:
        fetch(n,'config.json',c)
        fetch(n,'pytorch_model.bin',weights[n][1])
