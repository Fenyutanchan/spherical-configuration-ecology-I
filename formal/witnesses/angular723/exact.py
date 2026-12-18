"""Exact rational lower bounds. All scaled integers here have denominator D unless noted."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path
import json
B=64;D=1<<B;R=36
def mul(a,b):return a*b//D
def up(a,b):return -mul(-a,b)
def raw(x):
 z=F(x)*D;assert z.denominator==1
 return z.numerator
@lru_cache(None)
def trig(x,sin=False):
 assert 0<=x<=3*D
 z=F(x,D)
 approx=sum((-1)**(k//2)*z**k/factorial(k) for k in range(int(sin),41,2))
 err=F(3**41,factorial(41))
 return (int((approx-err)*D//1),-int((-approx-err)*D//1))
def co(x):return trig(x)
def sl(x):return trig(x,True)[0]
def coeff(g):
 l,m,p,q,x,d,f,L,M,P,Q,X,E,H=map(raw,g['box'])
 assert x==d==f==0
 assert all(0<i-j<=i+j<3*D//2 for i,j in [(l,L),(m,M),(p,P),(q,Q)])
 assert p+q+P+Q<=3*D and X+E+H<=3*D//2
 al,bl,ul,vl=[co(z)[0] for z in (l+L,m+M,p+P,q+Q)]
 ah,bh,uh,vh=[co(z)[1] for z in (l-L,m-M,p-P,q-Q)]
 Al,Bl,Ul,Vl=[sl(z) for z in (l-L,m-M,p-P,q-Q)]
 rows=[
 (mul(al,ul),up(ah,uh),mul(al,Ul),X,4),
 (mul(bl,vl),up(bh,vh),mul(bl,Vl),H,4),
 (-up(ah,vh),-mul(al,vl),mul(al,Vl),X+E,4),
 (-up(bh,uh),-mul(bl,ul),mul(bl,Ul),E+H,4),
 (-co(p+q-P-Q)[1],-co(p+q+P+Q)[0],min(sl(p+q-P-Q),sl(p+q+P+Q)),E,2),
 (-co(max(0,abs(p-q)-P-Q))[1],-co(abs(p-q)+P+Q)[0],0,E,2)]
 rows=[(max(-D,t),h,w,co(j)[0],k) for t,h,w,j,k in rows]
 for n in range(5,g['N']+1):
  K=[]
  for t,h,w,c,k in rows:
   assert -D<=t<=h<=D and c>=0 and w>=0
   r=D+(t if h<=0 else h)
   s=D+min(t,mul(t,c))
   # floor(K*2^36) using exact common denominator 2*D^(n+1)
   z=k*(-2*D*r**(n-1)*h+(n-1)*(D+c)*s**(n-2)*w*w)
   K.append(z>>((n+1)*B+1-R))
  K.append((2*(D-up(ah,bh)+mul(Al,Bl))**(n-1)*mul(al,bl))>>(n*B-R))
  t1,t2,t3,t4,t5,t6,t7=K
  e=t1+t4+t5+t6;g0=t2+t3+t5+t6;h=t7+t2+t4
  ij=-t5-t6;ik=-t4;jk=-t2
  pos=(e>0) and (e*g0>ij*ij) and ((e*g0-ij*ij)*h+2*ij*ik*jk>e*jk*jk+g0*ik*ik)
  assert pos and (n!=g['N'] or min(K)>=0),(g['id'],n,K)
  yield [g['id'],n,*K]
if __name__=='__main__':
 rows=[r for g in map(json.loads,Path('groups.jsonl').read_text().splitlines()) for r in coeff(g)]
 Path('rows.txt').write_bytes(''.join(' '.join(map(str,r))+'\n' for r in rows).encode())
 print(len(rows),'rows',max(max(map(abs,r)) for r in rows))
