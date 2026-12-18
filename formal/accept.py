"""Check a single proof independently, audit the contracts or link a complete delivery."""
import argparse, os, re, subprocess, sys
from pathlib import Path
from make_tasks import ROOT, TOP, ACCEPTED, BUILT, SOURCES, generate, parse, check, read, gate, finish
from build_local import environment, compile_modules

ALLOW={'propext','Classical.choice','Quot.sound'}
def audit(text, names):
    for name in names:
        pat=r"'"+re.escape(name)+r"'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        lines=list(re.finditer(pat,text))
        check(len(lines)==1,'Missing or duplicate axiom report for '+name)
        uses={x.strip() for x in (lines[0][1] or '').split(',') if x.strip()}
        check(uses <= ALLOW,'Nonstandard axiom(s) in '+name+': '+str(uses-ALLOW))

def run(text,env,names):
    r=subprocess.run(['lean','-j4','--stdin'],cwd=ROOT,input=text,
        timeout=int(os.environ.get('SPHERE_TIMEOUT','1800')),capture_output=True,encoding='utf8',errors='replace',env=env)
    print(r.stdout,end='')
    if r.stderr: print(r.stderr,file=sys.stderr)
    check(r.returncode==0,'Lean rejected submission or interface')
    audit(r.stdout,names)

def validate_source(body,label):
    # Conservative review filters. The Lean proof check remains mandatory.
    check(not re.search(r'\b(?:axiom|axioms|opaque|unsafe|extern|sorry|admit|native_decide|ofReduceBool|ofReduceNat)\b|#(?:eval|exit)|\b(?:run_cmd|run_tac|run_elab|initialize|builtin_initialize)\b',body),'Disallowed command in '+label)
    check(not re.search(r'(?m)^\s*set_option\s+(?:warningAsError|debug\.|trustLevel)',body),'Compiler policy change in '+label)
    for line in body.splitlines():
        if re.search(r'\bimport\b',line) and not line.strip().startswith('--'):
            check(re.fullmatch(r'import ([A-Za-z0-9_.]+)\s*(?:--.*)?',line),'Use an ordinary import line in '+label)
def inspect_proof(i,partition=None):
    p=ROOT/i['proof']
    check(p.is_file(),'待交付 '+i['id']+' — '+i['proof'])
    t=read(p)
    # Policy checks help reviewers. They are not a security sandbox.
    check(not re.search(r'(?m)^\s*(?:(?:public|meta|private|all)\s+)*import\s+.*\b(?:SphereProofs|SphereChecks|SphereTasks\.Composition)\b',t),
          'Proof imports another delivery or assembly: '+i['id'])
    check(not re.search(r'(?m)^\s*(?:axiom|opaque|unsafe|extern)\b|\b(?:sorry|admit|native_decide|ofReduceBool|ofReduceNat)\b',t),
          'Forbidden declaration or tactic in '+i['proof'])
    check(re.search(r'(?m)^theorem\s+(?:Sphere\.Proofs\.)?verified'+ (partition or i['id'])+r'\b',t),
          'Expected an explicit theorem '+(partition or i['id']))
    ok={'SphereSpace','SphereStatements','SphereFinite','SphereAudit','SphereAssembly','SphereTasks.Common'}
    ok.update('SphereTasks.'+s.stem for s in SOURCES)
    if i['id'] in ('M576','M581'):
        ok.add('SphereTasks.CubeDeficit')
    if i['id'] in ('M637','M638'):
        ok.add('ThomsonN7.Solution')
    checked=set()
    def visit(path):
        check(path.is_file(),'Missing local helper: '+str(path))
        if path in checked: return
        checked.add(path)
        check(not path.is_symlink() and path.resolve().is_relative_to(ROOT),'Unexpected location: '+str(path))
        body=read(path)
        validate_source(body,str(path))
        for line in body.splitlines():
            if not re.match(r'^\s*(?:(?:public|meta|private|all)\s+)*import\b',line): continue
            found=re.fullmatch(r'import ([A-Za-z0-9_.]+)\s*(?:--.*)?',line)
            check(found,'Use one ordinary import per line: '+line)
            mod=found[1]
            if mod in ok or mod.split('.')[0] in ('Init','Std','Lean','Mathlib'): continue
            check(mod.startswith('SphereWork.'+i['id']+'.') and all(x.isidentifier() for x in mod.split('.')),
                  'Import outside this task: '+mod)
            visit(ROOT.joinpath(*mod.split('.')).with_suffix('.lean'))
    visit(p)
    return 'SphereProofs.'+i['id']

def batch(db,keys,env,rebuild=False):
    inputs=sorted(set(m for k in keys for m in db[k]['imports']))
    names=[inspect_proof(db[k]) for k in keys]
    compile_modules(inputs+names,env,force=rebuild)
    if len(keys)==1:
        src=read(ROOT/db[keys[0]]['gate'])
    else:
        src='import Lean\n'+''.join('import '+m+'\n' for m in inputs+names)+'\nopen Sphere.Tasks\n'
        for k in keys: src+=read(ROOT/db[k]['gate']).split('open Sphere.Tasks\n',1)[1]+'\n'
    run(src,env,[db[k]['name'] for k in keys])
    print('独立验收通过' if len(keys)==1 else '联合核验通过',*keys)

def dry_finish(db,main_only):
    # Elaborate the actual record literals even before all standalone proofs exist.
    # Each missing declaration is replaced by the identically typed field of a parameter.
    src=finish(db,main_only)
    unique='PreviewMain' if main_only else 'PreviewFull'
    src='\n'.join(line for line in src.splitlines() if not line.startswith(('import ','#print ')))
    src=src.replace('Sphere.Delivered','Sphere.'+unique)
    src=src.replace('theorem inputs :','theorem inputs (p : Core) :').replace(
        'theorem finalMain :','theorem finalMain (p : Core) :').replace(
        'Sphere.Tasks.main inputs','Sphere.Tasks.main (inputs p)').replace(
        'theorem otherInputs :','theorem otherInputs (p : Portfolio) :').replace(
        '  core := inputs','  core := inputs p.core').replace(
        'theorem finalFull :','theorem finalFull (p : Portfolio) :').replace(
        'Sphere.Tasks.full otherInputs','Sphere.Tasks.full (otherInputs p)')
    src=re.sub(r'@Sphere\.Proofs\.verified(M\d+)',lambda m:'p.'+m[1].lower(),src)
    return src+'\n'

def contracts(db,env,rebuild=False):
    for k in BUILT: inspect_proof(db[k])
    compile_modules(['SphereTasks.Composition'],env,force=rebuild)
    src='import Lean\nimport SphereTasks.Composition\nopen Sphere.Tasks\n'
    for k,i in db.items():
        # Use the exact target in each gate, with a *bound variable* for an outstanding proof.
        snippet=read(ROOT/i['gate']).split('open Sphere.Tasks\n',1)[1]
        if k not in BUILT:
            snippet=snippet.split('#print',1)[0].replace('example :','example (candidate : Goal'+k+') :').replace('@'+i['name'],'candidate')
        src+=snippet+'\n'
    src+=dry_finish(db,True)+dry_finish(db,False)
    audited=['Sphere.Tasks.main','Sphere.Tasks.full','Sphere.PreviewMain.finalMain',
             'Sphere.PreviewFull.finalMain','Sphere.PreviewFull.finalFull']
    audited += ['Sphere.Tasks.CubeDeficit.'+n for n in ('limit_deriv','uniform_bounds','multiplier')]
    for name in audited: src+='#print axioms '+name+'\n'
    run(src,env,[db[k]['name'] for k in BUILT]+audited)
    print(len(db),'个验收类型与组合一致。待交付项只验证条件类型。')

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('ids',nargs='*',help='e.g. M885')
    action=cli.add_mutually_exclusive_group()
    for flag in ['contracts','finish-main','finish-all','status','samples','coding']:
        action.add_argument('--'+flag,action='store_true')
    cli.add_argument('--rebuild',action='store_true',help='Rebuild local modules from source.')
    args=cli.parse_args()
    check(not args.ids or not any([args.contracts,args.finish_main,args.finish_all,args.status,args.samples,args.coding]),'Choose IDs or one mode')
    db=generate(verify=True)
    if args.coding:
        from coding_map import assign
        known=sorted(assign(db) & BUILT)
        env=environment()
        batch(db,known,env,args.rebuild)
        run(read(ROOT/'external/Tammes.lean'),env,['Sphere.CodingCheck.five'])
        print('Spherical codes: checked five conditional outputs, not unconditional optimality.')
        return
    if args.status:
        for core in (True,False):
            ids=[k for k,i in db.items() if i['main']==core]
            found=[k for k in ids if (ROOT/db[k]['proof']).is_file()]
            print('主线' if core else '其余','文件存在',len(found),'/',len(ids),'；文件存在不代表通过验收')
        return
    if args.contracts:
        subprocess.run([sys.executable,'-X','utf8','-B','review_check.py'],cwd=ROOT,check=True)
        contracts(db,environment(),args.rebuild)
        return
    if args.finish_main or args.finish_all:
        selected=[k for k,i in db.items() if i['main'] or args.finish_all]
        missing=[k for k in selected if not (ROOT/db[k]['proof']).is_file()]
        check(not missing,'暂不能组装。缺 '+str(len(missing))+' 项，前十项为 '+' '.join(missing[:10]))
        env=environment()
        batch(db,selected,env,args.rebuild)
        compile_modules(['SphereTasks.Composition'],env)
        target=['Sphere.Delivered.finalMain']+(['Sphere.Delivered.finalFull'] if args.finish_all else [])
        run(finish(db,args.finish_main),env,target)
        print('无条件组合及公理检查通过')
        return
    keys=sorted(ACCEPTED) if args.samples else args.ids
    check(keys and len(set(keys))==len(keys),'Pass a task ID or a mode. See --help')
    for k in keys:
        check(k in db,'Unknown task '+k)
        inspect_proof(db[k])
    batch(db,keys,environment(),args.rebuild)
if __name__=='__main__': main()
