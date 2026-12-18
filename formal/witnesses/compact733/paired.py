"""Paired integer kernel benchmark. Pass the log prefix directory as the argument."""
from pathlib import Path
import sys,subprocess,time
import psutil
here=Path(__file__).resolve().parent
root=Path(sys.argv[1]).resolve()
lean=subprocess.check_output(['elan','which','lean'],text=True).strip()
leaves=[1,37,73,12522,24971,37418,3807,11277,18746,26216,33685]
for j,leaf in enumerate(leaves):
    if len(sys.argv)>2 and leaf not in map(int,sys.argv[2:]):continue
    def coeff(kind):
        lines=(root/f'{kind}{leaf}.log').read_bytes().splitlines()
        return lines[:1+9*int(lines[0].split()[1])]
    assert coeff("prev")==coeff("new")
    for kind in (['prev','new'] if j%2==0 else ['new','prev']):
        p=root/(kind+str(leaf))
        src=p.with_suffix('.lean')
        info=subprocess.check_output([sys.executable,str(here/'bench.py'),str(p)+'.log',str(src)],text=True).strip()
        cuts=Path(str(p)+'.cuts').read_text().splitlines()
        with src.open('a',encoding='utf8') as out:
            if cuts:
                print('''def excludes (a b x y z w u v : Int) : Bool :=
  if b = 0 then decide (0 ≤ a ∧ x < 0 ∧ z < 0 ∧ u < 0)
  else decide (0 < a ∧ b < 0 ∧ a*y < b*x ∧ a*w < b*z ∧ a*v < b*u)''',file=out)
                for i,s in enumerate(cuts):
                    vals=' '.join(f'({int(x)})' for x in s.split())
                    print(f'theorem cut{i} : excludes {vals} = true := by decide +kernel',file=out)
                print('#print axioms cut0',file=out)
        peak=0
        start=time.perf_counter()
        with p.with_suffix('.out').open('w') as log:
            proc=psutil.Popen([lean,'-j1',str(src)],stdout=log,stderr=subprocess.STDOUT)
            while proc.poll() is None:
                try:
                    mem=proc.memory_info()
                    peak=max(peak,getattr(mem,'peak_wset',mem.rss))
                except psutil.NoSuchProcess:break
                time.sleep(.05)
            if proc.wait():raise RuntimeError(p)
        print(kind,leaf,info,'cuts',len(cuts),round(time.perf_counter()-start,3),round(peak/2**20,2),flush=True)
