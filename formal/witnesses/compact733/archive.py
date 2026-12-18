"""Pack or fetch the M733 direction witness. One independent block per 512 V leaves."""
from pathlib import Path
import hashlib,json,lzma,sys,urllib.request
from concurrent.futures import ThreadPoolExecutor

root=Path(__file__).resolve().parent
manifest=root/'cone.json'
tree=root.parents[2]/'论文全文/cert/mirror/regions/force.tree'
url='https://github.com/Phat-137/spherical-configuration-ecology-I/releases/download/m733-cone-v1/M733-cone.xz'
def sha(b):return hashlib.sha256(b).hexdigest()

def pack(path):
    data=path.read_bytes()
    offsets=list(map(int,Path(str(path)+'.idx').read_text().splitlines()))
    assert len(offsets)==37419 and offsets[0]==0 and offsets[-1]==len(data)
    assert all(x<y for x,y in zip(offsets,offsets[1:]))
    def one(i):
        end=min(i+512,len(offsets)-1)
        raw=data[offsets[i]:offsets[end]]
        block=lzma.compress(raw,preset=5)
        return block,dict(first=i+1,last=end,size=len(block),sha256=sha(raw))
    info=dict(tree=sha(tree.read_bytes()),raw=sha(data),blocks=[])
    with ThreadPoolExecutor(3) as pool, (path.parent/'M733-cone.xz').open('xb') as out:
        for block,b in pool.map(one,range(0,len(offsets)-1,512)):
            b['offset']=out.tell()
            out.write(block)
            info['blocks'].append(b)
    payload=(path.parent/'M733-cone.xz').read_bytes()
    assert lzma.decompress(payload)==data
    info['xz']=sha(payload)
    manifest.write_bytes((json.dumps(info,indent=2)+'\n').encode())
    print(len(payload),info['xz'])

def get(path):
    info=json.loads(manifest.read_text())
    if sha(tree.read_bytes())!=info['tree']:raise ValueError('tree SHA-256')
    with urllib.request.urlopen(url,timeout=120) as f:payload=f.read()
    if sha(payload)!=info['xz']:raise ValueError('compressed SHA-256')
    data=bytearray()
    for b in info['blocks']:
        pos=b['offset']
        raw=lzma.decompress(payload[pos:pos+b['size']])
        if sha(raw)!=b['sha256']:raise ValueError(b['first'])
        data.extend(raw)
    if sha(data)!=info['raw']:raise ValueError('uncompressed SHA-256')
    with path.open('xb') as f:f.write(data)
    print(len(data),'bytes verified')
if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    {'get':get,'pack':pack}[sys.argv[1]](Path(sys.argv[2]))
