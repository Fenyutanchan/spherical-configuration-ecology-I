"""Export the signed affine rows of the C++ fixtures to a Lean kernel test."""
from fractions import Fraction as F
from pathlib import Path
import sys
lines=Path(sys.argv[1]).read_text().splitlines()
n=int(lines[0].split()[1])
assert lines[0].startswith('Q ')
qrows=[[F(float(x)) for x in line.split()] for line in lines[1:9*n+1]]
assert all(len(row)==9 for row in qrows)
scale=max(x.denominator for row in qrows for x in row)
origin=2**128
width=256
def pack(row,s):
 a,b,*g=[int(scale*x) for x in row]
 v=[s*a-b]+[s*x for x in g]
 assert all(-origin<x<origin for x in v)
 return sum((x+origin)<<(width*j) for j,x in enumerate(v))
def line(z):
 return ' '.join(map(str,z))
cols='abcdefghi'
params=' '.join(cols)
old=' '.join('q'+i for i in cols)
sumdot=' + '.join(f'q{i} * {i}' for i in cols)
sumabs=' + '.join(f'dist r m {i}' for i in range(1,8))
f=Path(sys.argv[2]).open('w',encoding='utf8')
print(f"""set_option maxHeartbeats 0
set_option maxRecDepth 16384
def lane (r i : Nat) := (r >>> (256*i)) &&& (2^256-1)
def dist (r m i : Nat) := (lane r i - m)+(m - lane r i)
def check (r m plus minus : Nat) : Bool :=
  decide (m + {sumabs} + plus < lane r 0 + minus)
def dot9 ({old} {params} : Nat) : Nat := {sumdot}
""",file=f)
for s in [1,-1]:
 for j in range(n):
  print(f'def {"pos" if s==1 else "neg"}{j} ({params} : Nat) : Nat := dot9 '+line(pack(row,s) for row in qrows[9*j:9*j+9])+' '+params,file=f)
for i,t in enumerate(lines[9*n+1:]):
 a,b,c,d,e,g,*p,L=map(lambda x:F(float(x)),t.split())
 v=[a*d,a*e+b*d,b*e,a*g+c*d,b*g+c*e,c*g]+p
 base=max(x.denominator for x in v+[L])
 u=[int(x*base) for x in v]
 mass=sum(map(abs,u))*origin
 assert 2*mass<2**width
 plus=line(max(0,x) for x in u)
 minus=line(max(0,-x) for x in u)
 cutoff=int(L*base)*scale
 print(f'theorem sample{i} : ('+' &&\n'.join(f'check (pos{j} {plus} + neg{j} {minus}) {mass} {max(cutoff,0)} {max(-cutoff,0)}' for j in range(n))+') = true := by decide +kernel',file=f)
print('#print axioms sample0',file=f)
print('directions',i+1,'rows',(i+1)*n)
