"""Run from formal/m723. One xz block per 4096 comparison leaves."""
from pathlib import Path
import hashlib,sys,lzma,json
from concurrent.futures import ThreadPoolExecutor
def sha(b):return hashlib.sha256(b).hexdigest()
index=Path('index.json')
tree=Path('../../论文全文/cert/mirror/four/global.tree').read_bytes()
if sys.argv[1]=='pack':
    blob=Path(sys.argv[2]).read_bytes()
    # Sequentially parse the code, independently of the C++ generator.
    pos=0
    offsets=[]
    hist={}
    while pos<len(blob):
        offsets.append(pos)
        pos+=30
        lo,hi=blob[pos:pos+2];pos+=2
        assert 17<=lo<=hi<=69
        first=True
        while True:
            b,p,n=blob[pos:pos+3];pos+=3
            assert (b>0 or first) and n in range(1,10) and 4<=p<=44
            first=False
            hist[n]=hist.get(n,0)+1
            cursor=0
            for _ in range(n):
                x=int.from_bytes(blob[pos+cursor//8:pos+cursor//8+128],'little') << (cursor//8*8)
                cursor+=94+(p+1 if n>1 else 0)
                for _ in range(18):
                    tag=(x>>cursor)&3
                    assert tag<3
                    cursor+=2+(p if tag==2 else 0)
            pos+=(cursor+7)//8
            if b==63:break
    assert pos==len(blob) and len(offsets)==182876 and sum(hist.values())==1130507
    print(hist)
    offsets.append(pos)
    def compress(i):
        chunk=blob[offsets[i]:offsets[min(i+4096,len(offsets)-1)]]
        data=lzma.compress(chunk,preset=3)
        return data,dict(first=i,raw=len(chunk),length=len(data),sha256=sha(chunk))
    info=dict(tree=sha(tree),raw=sha(blob),counts=hist,blocks=[])
    with ThreadPoolExecutor(4) as pool,open('supports.xz','wb') as out:
        for data,row in pool.map(compress,range(0,len(offsets)-1,4096)):
            row['offset']=out.tell()
            out.write(data)
            info['blocks'].append(row)
    index.write_bytes((json.dumps(info,indent=2)+'\n').encode())
else:
    assert sys.argv[1]=='unpack'
    info=json.loads(index.read_text())
    assert sha(tree)==info['tree']
    with open('supports.xz','rb') as f,open(sys.argv[2],'wb') as out:
        for i,row in enumerate(info['blocks']):
            if len(sys.argv)>3 and i!=int(sys.argv[3]):continue
            f.seek(row['offset'])
            chunk=lzma.decompress(f.read(row['length']))
            assert sha(chunk)==row['sha256']
            out.write(chunk)
        assert out.tell()
    if len(sys.argv)==3:assert sha(Path(sys.argv[2]).read_bytes())==info['raw']
