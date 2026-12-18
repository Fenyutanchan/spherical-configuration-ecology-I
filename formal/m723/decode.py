"""Yield one comparison leaf at a time. No C++ or floating-point operations."""
import json,lzma,hashlib,sys
from pathlib import Path
root=Path(__file__).resolve().parent
index=json.loads((root/'index.json').read_text())
def leaves(i):
    row=index['blocks'][i]
    with open(root/'supports.xz','rb') as f:
        f.seek(row['offset'])
        data=lzma.decompress(f.read(row['length']))
    assert hashlib.sha256(data).hexdigest()==row['sha256']
    pos=0
    while pos<len(data):
        v=[int.from_bytes(data[k:k+6],'little')-2**46 for k in range(pos,pos+30,6)]
        assert sum(x*x for x in v)<=2**92
        l,h=data[pos+30:pos+32];pos+=32
        assert 17<=l<=h<=69
        bands=[]
        a=5
        while True:
            b,p,n=data[pos:pos+3];pos+=3
            assert 1<=n<=9 and 4<=p<=44
            if b==0:
                assert not bands
                a=64
            else:assert a<=b<=63
            bit=0
            def take(width):
                nonlocal bit
                j=pos+bit//8
                x=int.from_bytes(data[j:j+8],'little')>>(bit%8)
                bit+=width
                return x&((1<<width)-1)
            cuts=[]
            for _ in range(n):
                m=1 if n==1 else take(p+1)
                beta=take(45)
                slope=take(49)-2**48
                q=[]
                for _ in range(18):
                    flag=take(2)
                    assert flag!=3
                    q.append(take(p) if flag==2 else flag<<p)
                assert 0<m<=2**p
                cuts.append((m,beta,slope,q))
            assert take((-bit)%8)==0
            pos+=bit//8
            bands.append((a,b,p,cuts))
            if b==63:break
            a=b+1 if b else 5
        yield v,l,h,bands
    assert pos==len(data)
if __name__=='__main__':
    n=r=0
    for i in ([int(sys.argv[1])] if len(sys.argv)>1 else range(len(index['blocks']))):
        for v,l,h,bands in leaves(i):
            n+=1
            for a,b,p,cuts in bands:
                for m,beta,slope,q in cuts:
                    ld=sum(w*x**a for w,x in zip([1]*4+[2]*10+[1]*4,q))
                    assert ld**(a-1)<< (40*a) < beta**a << (p*a*(a-1))
                    r+=1
    print(n,'leaves',r,'supports')
