"""Generate batches of integer tests for the angle-elimination matrices."""
from pathlib import Path
import sys
def tree(v):
 if len(v)==1:return v[0]
 i=len(v)//2
 return '('+tree(v[:i])+' && '+tree(v[i:])+')'
def pack(k):
 assert all(abs(x)<(1<<50) for x in k)
 return sum((x+(1<<50))<<(51*j) for j,x in enumerate(k))
def head():
 return '''set_option maxHeartbeats 0
set_option maxRecDepth 8192
def lane (v i : Nat) : Int := Int.ofNat ((v >>> (51*i)) &&& ((1<<<51)-1)) - (1<<<50 : Nat)
def test (last : Bool) (v : Nat) : Bool :=
  let a := lane v 0
  let b := lane v 1
  let c := lane v 2
  let d := lane v 3
  let j := lane v 4
  let k := lane v 5
  let z := lane v 6
  if last then
    decide (0 ≤ a) && decide (0 ≤ b) && decide (0 ≤ c) && decide (0 ≤ d) &&
    decide (0 ≤ j) && decide (0 ≤ k) && decide (0 ≤ z)
  else
    let w := j + k
    let e := a + d + w
    let g := b + c + w
    let h := z + b + d
    let m := e*g - w*w
    decide (0 < e) && decide (0 < m) && decide (e*b*b + g*d*d + 2*w*d*b < m*h)
'''
rows=[list(map(int,r.split())) for r in Path('rows.txt').read_text().splitlines()]
step=int(sys.argv[1]) if len(sys.argv)>1 else 1
t=[]
for idx,(i,n,*k) in enumerate(rows):
 if i%step:continue
 last=idx+1==len(rows) or rows[idx+1][0]!=i
 t.append(f'test {str(last).lower()} {pack(k)}')
with open('AngleCheck.lean','w') as out:
 out.write(head())
 for j in range(0,len(t),32):
  out.write(f'theorem batch{j} : '+tree(t[j:j+32])+' = true := by decide +kernel\n')
 out.write('#print axioms batch0\n')
print(len(t))
