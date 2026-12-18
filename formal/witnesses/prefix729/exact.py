"""Exact integer checks conditional on the affine lower/upper inputs from bounds.py."""
from math import isqrt
from pathlib import Path
from struct import Struct
def low(row):return row[0]+sum(min(x,0) for x in row[1:])
def high(row):return row[0]+sum(max(x,0) for x in row[1:])
H=1<<44
V=3000*H
D=1<<42
Q=isqrt((D*D)//2)
assert 2*Q**2<=D*D<2*(Q+1)**2
bnds=(8,16,20,28)
ws=(1,)*4+(2,)*12
def target(v,a):
    # Upper endpoints for both signs of sqrt(1/2).
    nums=(D*(V+v),(D+Q+1)*(V-v),D*2*v,(D-Q)*(V-v))
    den=(4*D*V)**a
    q=0;out=[]
    for x,m in zip(nums,(8,8,4,8)):
        q+=m*(3*x)**a
        out.append((q*H+den-1)//den)
    return out
def rd(buf,offset):
    header=buf[offset]
    p=header&63
    assert p in (4,6,8,10,12,16,20,24,28,32)
    code=int.from_bytes(buf[offset+1:offset+5],'little')
    bits=int.from_bytes(buf[offset+5:offset+137],'little')
    take=0;mask=(2<<p)-1;ts=[]
    for i,w in enumerate(ws):
        f=code&3;code>>=2
        if not f:continue
        assert f in [1,2]
        y=(bits>>take)&mask;take+=p+1
        m=w<<p
        if f==2:
            m=(bits>>take)&mask;take+=p+1
        assert y>0 and 0<m<=w<<p
        ts.append((i,y,m))
    assert not ((bits>>take)&((1<<(-take%8))-1))
    return header>>6,p,ts,offset+5+(take+7)//8
def verify(inputs,records,mask,log):
    n=cuts=pos=0
    slack=10**30
    box=Struct('<136qB')
    for leaf,m in enumerate(mask):
        if not m:continue
        data=box.unpack(inputs.read(box.size));n+=1
        L=data[:8];a=data[-1];assert 5<=a<=64 and records[pos]==a;pos+=1
        vl=3000*low(L);vh=3000*high(L)
        lo=max(795*H,min(1000*H,vl));hi=max(795*H,min(1000*H,vh))
        l,h=target(lo,a),target(hi,a)
        z=cnt=0
        while z<4:
            r,p,terms,pos=rd(records,pos)
            assert z<=r<=3 and sum(mu for i,y,mu in terms)<=bnds[z]<<p
            den=4*H<<(p*(a+1))
            F=[0]*8;C=0
            for i,y,mu in terms:
                mt=mu*y**(a-1)
                C+=mt*y
                q=(3*a*mt)<<p
                j=8*i+8
                F[0]+=q*(H+data[j])
                for b in range(1,8):F[b]+=q*data[j+b]
            F[0]-=4*H*(a-1)*C
            # Both bounds have the form sum F_j x_j / den >= LHS/H.
            g0=[f*H for f in F];g0[0]-=den*max(l[r],h[r])
            gap=low(g0);d=den
            if hi>lo:
                diff=h[r]-l[r]
                corr=max(0,diff)*max(0,795*H-vl)+max(0,-diff)*max(0,vh-1000*H)
                g1=[f*H*(hi-lo)-den*diff*3000*x for f,x in zip(F,L)]
                g1[0]-=den*(l[r]*(hi-lo)-diff*lo+corr)
                gap1=low(g1)
                if gap1>gap*(hi-lo):g0=g1;gap=gap1;d*=hi-lo
            assert gap*10**7>9*a*d*H,(leaf,a,z,gap/(d*H*a))
            slack=min(slack,(gap*10**12)//(a*d*H))
            if n%1000==1:
                coeff=[(g*(1<<40))//(d*a*H) for g in g0]+[0]
                assert low(coeff)>1024
                print(n,a,p,bnds[z],C,*coeff,*(f'{y},{mu}' for i,y,mu in terms),file=log)
            z=r+1;cnt+=1;cuts+=1
        assert cnt<m
        if n%50000==0:print('selected',n,cuts,slack,flush=True)
    assert pos==len(records) and not inputs.read(1)
    print('checked',n,cuts,'minimum gap floor times 10^12',slack,flush=True)
if __name__=='__main__':
    assert __debug__
    with open('box.bin','rb') as f,open('new.log','w') as g:
        verify(f,Path('prefix-suffix.bin').read_bytes(),Path('prefix-suffix.mask').read_bytes(),g)
