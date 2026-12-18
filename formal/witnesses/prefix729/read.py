"""Read M729 prefixes in the order of comparison leaves, zero based."""
from pathlib import Path
import hashlib,lzma,json
from exact import rd
here=Path(__file__).resolve().parent

def check_legacy(data,grid):
    cert=json.loads((here.parent/'C729.json').read_text())
    tree=here.parents[2]/'论文全文/cert/mirror/angles/narrow.tree'
    assert hashlib.sha256(tree.read_bytes()).hexdigest()==cert['tree']
    assert hashlib.sha256(data.read_bytes()).hexdigest()==cert['raw']
    assert hashlib.sha256(grid.read_bytes()).hexdigest()=='615aab38697f5212392e6175fba2b433521c3014ecb6770cfd4ccf6a43c8e2e4'

def load():
    entries=[]
    for name,want in [('prefix-suffix.mask','a14354925909ed3b015944d292b3321080dbd2414b8b4b3f8f857c196b952b87'),
                      ('prefix-suffix.bin','9f815647a87e5f57f9bf11a7fd1748c402bd1ce649f06a479ef5929777227075')]:
        raw=lzma.decompress((here/(name+'.xz')).read_bytes())
        assert hashlib.sha256(raw).hexdigest()==want
        entries.append(raw)
    return entries

def unpack():
    for name,b in zip(('prefix-suffix.mask','prefix-suffix.bin'),load()):
        Path(name).write_bytes(b)

def leaves():
    mask,stream=load()
    pos=0
    for leaf,m in enumerate(mask):
        if not m:
            yield leaf,0,None,[]
            continue
        a=stream[pos];pos+=1
        assert 5<=a<=64
        z=0;cuts=[]
        while z<4:
            r,p,items,pos=rd(stream,pos)
            assert z<=r<=3 and sum(mu for i,y,mu in items)<=((8,16,20,28)[z]<<p)
            cuts.append((z,r,p,items))
            z=r+1
        assert len(cuts)<m
        yield leaf,m,a,cuts
    assert pos==len(stream)

if __name__=='__main__':
    assert __debug__
    count=old=new=0
    for _,m,a,rows in leaves():
        count+=int(m>0);old+=m;new+=len(rows)
    print(count,old,new)
