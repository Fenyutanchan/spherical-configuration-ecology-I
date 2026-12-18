"""Emit just the homogeneous norm and box minimum checks for a real log sample."""
from pathlib import Path
import sys, lzma

def tree(ts,op):
    if len(ts)==1:return ts[0]
    m=len(ts)//2
    return '('+tree(ts[:m],op)+op+tree(ts[m:],op)+')'

def pack(xs,n):
    assert all(0<=x<2**n for x in xs)
    return sum(x<<(n*i) for i,x in enumerate(xs))

source=Path(sys.argv[1])
data=lzma.decompress(source.read_bytes()).decode() if source.suffix=='.xz' else source.read_text()
rows=[list(map(int,line.split()[1:])) for line in data.splitlines() if line.startswith('sample ')]
rows=rows[:int(sys.argv[3])] if len(sys.argv)>3 else rows
size=len(rows[0])-15
weights={16:[1]*4+[2]*12,18:[1]*4+[2]*10+[1]*4}[size]
with open(sys.argv[2],'w',encoding='utf8') as out:
    def emit(s):print(s,file=out)
    emit('set_option maxRecDepth 8192\nset_option maxHeartbeats 0')
    emit('def verify (a p sigma q c : Nat) : Bool :=')
    emit('  let mass := '+tree([f'{w} * ((q >>> {48*i}) &&& {2**48-1}) ^ a' for i,w in enumerate(weights)],' + '))
    emit('  let off : Nat := 2^54')
    emit('  let cost := '+tree([f'(off - ((c >>> {56*i}) &&& {2**56-1}))' for i in range(1,9)],' + '))
    emit(f'  decide (sigma^a * mass ≤ (1 <<< ((p+44)*a))) && decide (off + cost + 1024 < (c &&& {2**56-1}))')
    def check(row):
        _,a,p,n,m,h,*x=row
        assert n==m==1 and len(x)==size+9
        q,c=x[:size],x[size:]
        assert max(q)<=2**p and max(map(abs,c))<2**54
        assert h**a * sum(w*z**a for w,z in zip(weights,q)) <= 1<<((p+44)*a)
        assert c[0]+sum(min(0,v) for v in c[1:])>1024
        return f'verify {a} {p} {h} {pack(q,48)} {pack([v+2**54 for v in c],56)}'
    for j in range(0,len(rows),8):
        body=tree([check(row) for row in rows[j:j+8]],' && ')
        emit(f'theorem sample{j} : {body} = true := by decide +kernel')
    emit('#print axioms sample0')
print(len(rows),'bands')
