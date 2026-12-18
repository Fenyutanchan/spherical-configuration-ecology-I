"""Streaming decoders. Feed the binary returned by chunks.py get to bands() or directions()."""
import struct
from fractions import Fraction
def bands(f):
    def take(n):
        b=f.read(n)
        if len(b)!=n:raise EOFError
        return int.from_bytes(b,'little')
    while (head:=f.read(32)):
        assert len(head)==32
        v=[int.from_bytes(head[j:j+6],'little')-2**46 for j in range(0,30,6)]
        assert sum(x*x for x in v)<=2**92
        lo,hi=head[30:]
        assert 0<=lo<=hi<=69
        a=64
        rows=[]
        while True:
            b,p,n=take(1),take(1),take(1)
            assert (b==0 if a==64 else a<=b<=63) and 4<=p<=44 and 1<=n<=9
            buf=left=0
            def bits(width):
                nonlocal buf,left
                while left<width:
                    buf|=take(1)<<left
                    left+=8
                val=buf&((1<<width)-1)
                left-=width
                buf>>=width
                return val
            cuts=[]
            for _ in range(n):
                m=1 if n==1 else bits(p+1)
                beta=bits(45)
                slope=bits(49)-2**48
                q=[]
                for _ in range(16):
                    tag=bits(2)
                    assert tag<3
                    q.append(bits(p) if tag==2 else tag<<p)
                assert 0<m<=2**p
                cuts.append((m,beta,slope,q))
            assert not buf
            rows.append((a,b,p,cuts))
            if b==63:break
            a=5 if not b else b+1
        yield v,lo,hi,rows

def directions(f):
    while (tag:=f.read(1)):
        n=tag[0]
        if not n:
            yield None
            continue
        assert 1<=n<=6 or n==8
        raw=f.read(3*n)
        assert len(raw)==3*n
        if n==8:
            yield tuple(Fraction(x) for x in struct.unpack('<ddd',raw))
        else:
            yield tuple(Fraction(int.from_bytes(raw[j:j+n],'little')-2**(8*n-1),2**(8*n-6))
                        for j in range(0,3*n,n))
