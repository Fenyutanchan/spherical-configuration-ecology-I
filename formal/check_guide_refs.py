"""Check each named declaration in the guide under the pinned imports."""
from pathlib import Path
from make_tasks import check,read,put,ROOT
from build_local import environment,compile_modules
import argparse,json,re,subprocess

def candidates():
    data=json.loads(read(ROOT/'guide_modules.json'))
    used=set(s for p in ROOT.glob('guides*.txt') for l in read(p).splitlines() if l.strip() for s in l.split('|')[-1].split())
    check(used==set(data),'Stale guide references '+str(used.symmetric_difference(data)))
    return data

def probe(data):
    mods=sorted(set(data.values())-{'Init'})
    return '\n'.join(['import '+m for m in mods]+['','']+
        [f'run_cmd Lean.logInfo "DECL {k}"\n#check {k}' for k in sorted(data)])+'\n'

def main():
    c=argparse.ArgumentParser(description=__doc__)
    c.add_argument('--write',action='store_true',help='Refresh signature records')
    args=c.parse_args()
    data=candidates()
    text=probe(data)
    put('SphereChecks/GuideNames.lean',text,not args.write)
    env=environment()
    compile_modules(sorted(set(m for m in data.values() if m.startswith("Sphere"))),env)
    r=subprocess.run(['lean','-j4','SphereChecks/GuideNames.lean'],
        cwd=ROOT,capture_output=True,encoding='utf8',errors='replace',env=env)
    if r.returncode:
        print(r.returncode,r.stderr)
        print('\n'.join(l for l in r.stdout.splitlines() if 'error' in l or 'warning' in l or '.lean:' in l)[:3500])
        raise SystemExit(r.returncode)
    sig={m[1]:m[2].strip() for m in re.finditer(r'^DECL (\S+)\n([\s\S]*?)(?=^DECL |\Z)',r.stdout,re.M)}
    check(set(sig)==set(data) and all(sig.values()),'Missing declarations '+r.stdout[:300])
    put('guide_signatures.json',json.dumps(sig,ensure_ascii=False,indent=2),not args.write)
    print('Lean accepted',len(sig),'distinct references from',len(set(data.values())),'modules.')
if __name__=='__main__': main()
