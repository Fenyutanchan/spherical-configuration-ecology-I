"""Decode the two streams and check angle coverage, moment norms and all single supports."""
import hashlib, json, lzma, struct, sys
from pathlib import Path
from exact import raw, coeff
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from compact import parse
if not __debug__:raise SystemExit("enable assertions")

def unpack(name,sha):
    data=lzma.decompress(Path(name+'.xz').read_bytes())
    assert hashlib.sha256(data).hexdigest()==sha
    return data

angles=unpack('angles','41046b539ad50e6798d070efda573ac5edf4e12d8b9a89bef87e6bfe22d1e0e8')
stream=unpack('radial','eb2f619dad8491363c4e3f7afbdd88ce61dfc08e55e9abc668ce554ec3e74315')
root=Path('root.bin').read_bytes()
assert hashlib.sha256(root).hexdigest()=='0914eb3d7858bfb56d4eec45ffd778b5c81fa38dae9a098ab3ba01a9d0320307'
groups=list(map(json.loads,angles.splitlines()))
assert len(groups)==6900
seen=set()
p=rows=bands=0
with open('groupids','w') as ids,open('rows.txt','w') as k,open('offsets.txt','w') as out:
    for i,g in enumerate(groups):
        r=g['route']
        leaves=g['leaves']
        box=list(map(raw,g['box']))
        assert g['id']==i and len(leaves)>=3 and r in (0,1) and stream[p] in (0,1)
        assert not any(box[4:7]) and 5<=g['N']<=17
        print(i,r,len(leaves),*leaves,file=ids)
        h=p+1
        for j in leaves:
            assert 0<=j<182876 and j not in seen
            seen.add(j)
            a=list(map(raw,struct.unpack_from('<14d',root,112*j)))
            assert a[:4]==box[:4] and a[7:11]==box[7:11]
            assert all(abs(a[x])+a[x+7]<=box[x+7] for x in range(4,7))
        for row in coeff(g):
            print(*row,file=k)
            rows+=1
        for _ in range(len(leaves) if r else 1):
            v=[int.from_bytes(stream[j:j+6],'little')-2**46 for j in range(h,h+30,6)]
            assert sum(x*x for x in v)<=2**92
            if not r:assert v[0]==v[1]==v[3]==v[4]==0
            h+=30
        _,n,(_,_,_,cuts)=next(parse(memoryview(stream)[h-30:],723))
        assert cuts[-1][1]==0
        bands+=len(cuts)
        print(i,p,h,h-30+n,file=out)
        p=h-30+n
assert (len(seen),p,rows,bands)==(33421,len(stream),14938,15652)
Path('groups.bin').write_bytes(stream)
print(len(seen),'leaves,',rows,'integer rows,',bands,'radial supports')
