"""Produce a standalone Lean kernel benchmark from the verifier's real samples."""
from pathlib import Path
import sys,lzma
def balanced(xs,op):
    if len(xs)==1:return xs[0]
    i=len(xs)//2
    return '('+balanced(xs[:i],op)+op+balanced(xs[i:],op)+')'
def pack(xs,n):
    assert all(0<=x<2**n for x in xs)
    return sum(x<<(n*i) for i,x in enumerate(xs))
def check(line):
    size=len(weights)
    stride=size+11
    _,a,p,n,*xs=map(int,line.split()[1:])
    assert len(xs)==n*stride and n<=9 and p<=44
    tests=[]; terms=[];mass=[]
    for i in range(n):
        m,b,*v=xs[i*stride:(i+1)*stride]
        assert 0<m<=2**p and max(v[:size])<=2**p
        tests.append(f'rootOK {a} {p} {b} {pack(v[:size],48)}')
        # Adding 2^54 to each coefficient keeps signed sums in independent lanes.
        coeff=pack([x+2**54 for x in v[size:]],112)
        assert max(map(abs,v[size:]))<2**54
        terms.append(f'{m} * {coeff}');mass.append(str(m))
    tests.append('gapOK ('+balanced(terms,' + ')+') ('+balanced(mass,' + ')+')')
    return balanced(tests,' && ')
path=Path(sys.argv[1])
text=lzma.decompress(path.read_bytes()).decode() if path.suffix=='.xz' else path.read_text()
lines=[l for l in text.splitlines() if l.startswith('sample ')]
first=lines[0].split()
weights={16:[1]*4+[2]*12,18:[1]*4+[2]*10+[1]*4}[(len(first)-5)//int(first[4])-11]
limit=min(len(lines),int(sys.argv[3])) if len(sys.argv)>3 else len(lines)
with open(sys.argv[2],'w') as f:
    f.write('set_option maxRecDepth 8192\nset_option maxHeartbeats 0\n')
    f.write('def rootOK (a p beta q : Nat) : Bool :=\n  let ld := '+balanced([f'{w} * ((q >>> {48*i}) &&& {2**48-1}) ^ a' for i,w in enumerate(weights)],' + ')+'\n  decide ((ld ^ (a-1) <<< (40*a)) < (beta ^ a <<< (p*a*(a-1))))\n')
    f.write('def gapOK (q mass : Nat) : Bool :=\n  let off := mass <<< 54\n  decide (off + '+balanced([f'(off - ((q >>> {112*i}) &&& {2**112-1}))' for i in range(1,9)],' + ')+f' < (q &&& {2**112-1}))\n')
    for i in range(0,limit,8):
        f.write(f'theorem sample{i} : '+balanced([check(l) for l in lines[i:min(i+8,limit)]],' && ')+' = true := by decide +kernel\n')
    f.write('#print axioms sample0\n')
print(limit,'bands')
