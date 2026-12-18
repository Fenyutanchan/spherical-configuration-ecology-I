"""Emit Lean sample for integer mass, weighted power sum and signed affine gap checks."""
from pathlib import Path
import sys,subprocess,lzma
assert __debug__
root=Path(__file__).resolve().parent
old,new=root/'old.log.xz',lzma.decompress((root/'new.log.xz').read_bytes()).decode()
if "--fresh" in sys.argv:
    old=Path("old.log");new=Path("new.log").read_text()
subprocess.run([sys.executable,str(root.parent/"compact729/bench.py"),str(old),"Old.lean"],check=True)
def tree(ts,op):
    if len(ts)==1:return ts[0]
    m=len(ts)//2
    return '('+tree(ts[:m],op)+op+tree(ts[m:],op)+')'
def pack(xs,n):
    assert all(0<=x<2**n for x in xs)
    return sum(x<<(n*i) for i,x in enumerate(xs))
rows=[l.split() for l in new.splitlines()]
assert len(rows)==864
with open('New.lean','w',encoding='utf8') as out:
    def emit(s):print(s,file=out)
    emit('set_option maxRecDepth 8192\nset_option maxHeartbeats 0')
    emit('def checkGap (c : Nat) : Bool :=')
    emit('  let off : Nat := 2^54')
    emit('  let cost := '+tree([f'(off - ((c >>> {56*i}) &&& {2**56-1}))' for i in range(1,9)],' + '))
    emit(f'  decide (off + cost + 1024 < (c &&& {2**56-1}))')
    for n in sorted(set(len(r)-14 for r in rows)):
        emit(f'def prefix{n} (a p k C q m c : Nat) : Bool :=')
        mu=[f'((m >>> {34*i}) &&& {2**34-1})' for i in range(n)]
        emit('  let mass := '+tree(mu,' + '))
        emit('  let power := '+tree([f'{mu[i]} * ((q >>> {34*i}) &&& {2**34-1}) ^ a' for i in range(n)],' + '))
        emit('  decide (mass ≤ k <<< p) && decide (power = C) && checkGap c')
    def check(row):
        _,a,p,k,C,*c=map(int,row[:14])
        q,m=zip(*(map(int,t.split(',')) for t in row[14:]))
        assert sum(m)<=k<<p and sum(u*v**a for u,v in zip(m,q))==C
        assert max(map(abs,c))<2**54 and c[0]+sum(min(0,v) for v in c[1:])>1024
        return f'prefix{len(q)} {a} {p} {k} {C} {pack(q,34)} {pack(m,34)} {pack([v+2**54 for v in c],56)}'
    for j in range(0,len(rows),8):
        body=tree([check(row) for row in rows[j:j+8]],' && ')
        emit(f'theorem sample{j} : {body} = true := by decide +kernel')
    emit('#print axioms sample0')
print(len(rows),'prefix rows')
