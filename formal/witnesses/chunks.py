from pathlib import Path
import lzma,hashlib,sys,json,concurrent.futures as cf,urllib.request
def sha(b):return hashlib.sha256(b).hexdigest()
k=sys.argv[1]
dest=Path(sys.argv[3])
index=Path('M'+k+'.json')
if sys.argv[2]=='pack':
    def pack(i):
        with dest.open('rb') as f:
            f.seek(i<<25)
            raw=f.read(1<<25)
        data=lzma.compress(raw,preset=1)
        name=f'M{k}-{i:02}.xz'
        assert lzma.decompress(data)==raw
        (dest.parent/name).write_bytes(data)
        return dict(name=name,size=len(data),sha256=sha(data),raw=sha(raw))
    with cf.ThreadPoolExecutor(3) as pool:
        rows=list(pool.map(pack,range((dest.stat().st_size+2**25-1)>>25)))
    index.write_bytes((json.dumps(rows,indent=2)+'\n').encode())
    print(k,sum(r['size'] for r in rows))
else:
    assert sys.argv[2]=='get'
    with dest.open('xb') as out:
        for r in json.loads(index.read_text()):
            url='https://github.com/Phat-137/spherical-configuration-ecology-I/releases/download/mirror-witnesses/'+r['name']
            with urllib.request.urlopen(url) as req:data=req.read()
            assert sha(data)==r['sha256']
            raw=lzma.decompress(data)
            assert sha(raw)==r['raw']
            out.write(raw)
