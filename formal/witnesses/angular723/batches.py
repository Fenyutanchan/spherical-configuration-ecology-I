"""Check one or all independent radial chunks after the C++ readback."""
from pathlib import Path
import subprocess,sys,time,tempfile

def chunks(log):
    with log.open(encoding='utf-8-sig') as data:
        group=-1
        count=0
        groups=[]
        for line in data:
            if line.startswith('group '):
                i=int(line.split()[1])
                if i!=group+1:raise ValueError('wrong group order')
                if i and i%345==0:
                    yield groups
                    groups=[]
                group=i
            elif line.startswith('sample '):
                count+=1
                if int(line.split()[1])!=count:raise ValueError('wrong band order')
                groups.append(line)
            elif line.strip()=='PASS 6900 15652':
                if (group,count)!=(6899,15652):raise ValueError('wrong count')
                yield groups
                return
    raise ValueError('missing end marker')

if __name__=='__main__':
    parts=list(chunks(Path('result.log')))
    ids=list(map(int,sys.argv[1:])) or list(range(len(parts)))
    if not set(ids)<=set(range(20)):raise ValueError('indices 0 to 19')
    with tempfile.TemporaryDirectory(dir='.') as work:
        for i in ids:
            prefix=Path(work)/f'Part{i:02}'
            log=prefix.with_suffix('.log')
            lean=prefix.with_suffix('.lean')
            log.write_text(''.join(parts[i]),encoding='utf8')
            subprocess.run([sys.executable,'../compact729/bench.py',log,lean],check=True)
            t=time.perf_counter()
            subprocess.run(['lean','-j1',lean],check=True)
            print('chunk',i,'seconds',round(time.perf_counter()-t,3),flush=True)
