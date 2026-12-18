"""Adaptive single-support certificates. Run with Python 3.10+ without -O."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from urllib.request import urlopen
import hashlib,json,sys,lzma

root=Path(__file__).resolve().parent
base='https://github.com/Phat-137/spherical-configuration-ecology-I/releases/download/compact-mirror-v1/'
def sha(data):return hashlib.sha256(data).hexdigest()
def tree(task):
    name={723:'four/global.tree',729:'angles/narrow.tree'}[task]
    return sha((root.parents[1]/'论文全文/cert/mirror'/name).read_bytes())

def parse(data,task,exact=True):
    weights=[1]*4+([2]*10+[1]*4 if task==723 else [2]*12)
    pos=0
    while pos<len(data):
        start=pos
        v=[int.from_bytes(data[k:k+6],'little')-2**46 for k in range(pos,pos+30,6)]
        assert sum(x*x for x in v)<=2**92
        lo,hi,n=data[pos+30:pos+33]
        assert (17 if task==723 else 0)<=lo<=hi<=69 and 1<=n<=60
        pos+=33
        a=5
        rows=[]
        for i in range(n):
            b,p,count=data[pos:pos+3]
            assert count==1 and 4<=p<=44 and a<=64
            if not b:assert i==n-1
            else:assert a<=b<=63
            if i==n-1:assert b==0 or (task==723 and b==63 and (lo,hi)==(17,69))
            pos+=3
            bits=int.from_bytes(data[pos:pos+116],'little')
            sigma=bits%(1<<45)
            slope=(bits>>45)%(1<<49)-(1<<48)
            assert 0<sigma<=2**44 and abs(slope)<240*2**40
            bits>>=94
            used=94
            q=[]
            for w in weights:
                tag=bits&3
                assert tag!=3
                bits>>=2
                used+=2
                if tag==2:
                    q.append(bits% (1<<p))
                    bits>>=p
                    used+=p
                else:q.append(tag<<p)
            pos+=(used+7)//8
            assert not bits% (1<<(-used%8)) and pos<=len(data)
            if exact:
                assert sigma**a*sum(w*z**a for w,z in zip(weights,q))<=1<<((44+p)*a)
            rows.append((a,b,p,sigma,slope,q))
            a=b+1
        yield start,pos,(v,lo,hi,rows)

def pack(task,path):
    data=path.read_bytes()
    offsets=[]
    hist={}
    cubes=0
    for start,_,(_,_,_,rows) in parse(data,task):
        offsets.append(start)
        hist[len(rows)]=hist.get(len(rows),0)+1
        cubes+=int(rows[-1][1]!=0)
    assert (len(offsets),cubes)=={723:(182876,331),729:(531992,0)}[task]
    print(task,len(offsets),cubes,sum(k*v for k,v in hist.items()),hist,flush=True)
    offsets.append(len(data))
    def compress(i):
        chunk=data[offsets[i]:offsets[min(i+4096,len(offsets)-1)]]
        payload=lzma.compress(chunk,preset=3)
        return payload,dict(first=i,raw=len(chunk),sha256=sha(chunk),xz=sha(payload),size=len(payload))
    info=dict(tree=tree(task),raw=sha(data),counts=hist,blocks=[])
    with ThreadPoolExecutor(3) as pool:
        for i,(payload,block) in enumerate(pool.map(compress,range(0,len(offsets)-1,4096))):
            block['name']=f'C{task}-{i:03}.xz'
            (path.parent/block['name']).write_bytes(payload)
            info['blocks'].append(block)
    (root/f'C{task}.json').write_bytes((json.dumps(info,indent=2)+'\n').encode())
    print(task,sum(r['size'] for r in info['blocks']))

def fetch(task,dest,blocks):
    def get(row):
        with urlopen(base+row['name'],timeout=90) as f:data=f.read()
        assert len(data)==row['size'] and sha(data)==row['xz']
        raw=lzma.decompress(data)
        assert sha(raw)==row['sha256']
        return raw
    info=json.loads((root/f'C{task}.json').read_text())
    assert tree(task)==info['tree']
    rows=info['blocks']
    if blocks:rows=[rows[int(i)] for i in blocks]
    with ThreadPoolExecutor(4) as pool,dest.open('xb') as out:
        for raw in pool.map(get,rows):out.write(raw)
    if not blocks:assert sha(dest.read_bytes())==info['raw']

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions must be enabled')
    task=int(sys.argv[1])
    op=sys.argv[2]
    path=Path(sys.argv[3])
    if op=='pack':pack(task,path)
    elif op=='get':fetch(task,path,sys.argv[4:])
    elif op=='check':
        print(sum(len(rows) for _,_,(_,_,_,rows) in parse(path.read_bytes(),task)),'supports')
    else:raise SystemExit('expected pack, get or check')
