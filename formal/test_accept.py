"""Regression tests. Malformed submissions below are sent only on stdin."""
import subprocess,sys
from accept import audit,inspect_proof
from build_local import environment,compile_modules
from make_tasks import ROOT,check,parse,read,generate
db=generate(verify=True)
env=environment()
compile_modules(['SphereProofs.M885','SphereProofs.M586'],env)
def lean(text):
    return subprocess.run(['lean','-j4','--stdin'],input=text,cwd=ROOT,
        encoding='utf8',capture_output=True,env=env,errors='replace')
def fail_on_success(args):
    r=subprocess.run([sys.executable,'-B','-X','utf8','accept.py',*args],cwd=ROOT,
        capture_output=True,encoding='utf8',errors='replace')
    check(r.returncode!=0 and ('缺 ' in r.stderr or '待交付' in r.stderr),r.stdout+r.stderr)
    print('Rejected as expected:',r.stderr.strip())

warning = lean("@[deprecated \"use True.intro\" (since := \"2026-01-01\")] theorem priorExample : True := True.intro\ntheorem warningExample : True := priorExample\n#print axioms warningExample\n")
check(warning.returncode == 0 and 'warning:' in warning.stdout + warning.stderr, warning.stdout + warning.stderr)
audit(warning.stdout, ['warningExample'])
print('Ordinary warnings do not block acceptance.')
wrong=read(ROOT/'SphereChecks/M885.lean').replace('example : M884 → M885','example : M885')
r=lean(wrong)
check(r.returncode!=0 and 'mismatch' in (r.stdout+r.stderr).lower(),r.stdout+r.stderr)
print('Rejected missing input M884.')
original=read(ROOT/'SphereChecks/M586.lean')
for altered in ['M159 → M586','M189 → M159 → M586']:
    r=lean(original.replace('example : M159 → M189 → M586','example : '+altered))
    check(r.returncode!=0 and 'mismatch' in (r.stdout+r.stderr).lower(),r.stdout+r.stderr)
    print('Rejected altered M586 type:',altered)
fake="""import SphereTasks.Part8D
open Sphere.Tasks
axiom unapprovedAssumption : M884
theorem testExport : M884 := unapprovedAssumption
#print axioms testExport
"""
r=lean(fake)
check(r.returncode==0,r.stdout+r.stderr)
try: audit(r.stdout,['testExport'])
except SystemExit as e:
    check('unapprovedAssumption' in str(e),str(e))
    print('Detected a transitive nonstandard axiom.')
else: raise SystemExit('Axiom policy failed')
for core,flag in [(True,'--finish-main'),(False,'--finish-all')]:
    missing=[k for k,i in db.items() if (i['main'] or not core) and not (ROOT/i['proof']).exists()]
    if missing:
        fail_on_success([missing[0]])
        fail_on_success([flag])
print('All applicable negative checks passed.')
