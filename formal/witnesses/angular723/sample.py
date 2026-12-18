"""Generate the three Lean inputs for the paired measurements after unpack.py."""
from pathlib import Path
import sys,subprocess
ids=[]
for line in Path('groupids').read_text().splitlines():
    group,route,n,*v=map(int,line.split())
    if group%20==0:ids.extend(v)
Path('ids.txt').write_text(' '.join(map(str,ids)))
s=Path('norm.cpp').read_text()
s=s.replace('if(bands%1000==1)','if(selected)').replace('bool readBand(', 'bool selected=false;int seq=0;int keep[182876];bool readBand(')
s=s.replace(' int k=compare(dc,r,1.4);',' selected=keep[seq++];int k=compare(dc,r,1.4);')
s=s.replace(' prove();',' ifstream mask("ids.txt");int i;while(mask>>i)keep[i]=1;prove();assert(seq==182876);')
Path('previous.cpp').write_bytes(s.encode())
with open('radial.log','w') as out:
    for line in Path('result.log').read_text().splitlines():
        if line.startswith('group '):selected=int(line.split()[1])%20==0
        if selected and line.startswith('sample '):print(line,file=out)
subprocess.run([sys.executable,'lean.py','20'],check=True)
subprocess.run([sys.executable,'../compact729/bench.py','radial.log','Radial.lean'],check=True)
print(len(ids),'original leaves')
