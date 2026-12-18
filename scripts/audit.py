"""Independent structural audit of the Lean contracts and the acceptance surface."""
from pathlib import Path
import argparse,sys,re,json,hashlib,collections
R=Path(__file__).resolve().parents[1]
F=R/'formal'
sys.path.insert(0,str(F))
from make_tasks import read,check,generate,TOP,ACCEPTED,RECORDS
def hashf(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def audit(freeze=False):
    db=generate(verify=True)
    task=json.loads(read(F/'tasks.json'))
    check(task['tasks']==db,'Serialized task mismatch')
    ordered=task['order']
    check(set(ordered)==set(db) and len(db)==len(ordered)==470,'Task inventory mismatch')
    comp=read(F/'SphereTasks/Composition.lean')
    core=set(TOP)
    for k in reversed(ordered):
        i=db[k]
        deps=i['inputs']
        check(k not in deps and len(deps)==len(set(deps)) and all(ordered.index(x)<ordered.index(k) for x in deps),k+' dependency violation')
        check([x for x in sorted(db) if k in db[x]['inputs']]==i['users'],k+' reverse dependencies')
        if k in core:core.update(deps)
        typ=' → '.join(deps+[k])
        check(('abbrev Goal'+k+' : Prop := '+typ+'\n') in comp,k+' wrong goal')
        formula=comp.split('theorem build'+k,1)[1].split(':=\n',1)[1].splitlines()[0]
        check(re.findall(r'\bbuild(M\d+)\b',formula)==deps,k+' wrong application sequence')
        check('example : '+typ+' := @'+i['name']+'\n' in read(F/i['gate']),k+' wrong gate')
        check(not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',i['result']),k+' incomplete formula')
        check(all(x in db for x in re.findall(r'\bM\d{3}\b',i['guide']+i['leanStrategy'])),k+' unknown reference')
        if k in ACCEPTED:
            check(not RECORDS[k].get('digest') or RECORDS[k]['digest']==hashf(F/i['proof']),k+' proof changed')
    check(core=={k for k,i in db.items() if i['main']},'Main closure changed')
    for k,xs in json.loads(read(R/'audit/added-inputs.json')).items():
        check(set(xs)<=set(db[k]['inputs']),k+' missing reviewed prerequisite')
    check('firstRingRoot x ∧ x ≤ a' in db['M451']['result'] and 'firstRingRoot x ∧ x ≤ a' in db['M452']['result'],'Lost curvature boundary')
    check(all('M201' in i['inputs'] for i in db.values() if 'M202' in i['inputs'] and 'Spectrum f →' in i['result']),'Missing measure conversion')
    for k in ['M222','M223','M225']:check('M228' in db[k]['inputs'],k+' signed measure assumption')
    check('∀ X : Points 8, Minimum' in db['M227']['result'],'M227 all minimizers')
    check([db[k]['main']for k in 'M586 M587 M588 M590 M591 M593 M594 M595 M636 M637 M638'.split()]==[True]*5+[False]*6,'External inputs')
    for k,r in RECORDS.items():
        if r['scope']=='merged':check(r.get('digest') and r.get('reviewer') and r.get('commit') and r.get('pr'),k+' incomplete review record')
    from coding_map import assign, ENDS
    section=assign(db)
    check(len(section)==49 and len(core)==320 and set(ENDS)<=ACCEPTED,'Spherical codes boundary')
    from functools import lru_cache
    @lru_cache(None)
    def ancestors(k):
        return {k}.union(*(ancestors(j) for j in db[k]['inputs']))
    check(all('M517' not in ancestors(k) and 'M589' not in ancestors(k) for k in ['M590','M591']),'Eight-point dependencies')
    check(all('M517' in ancestors(k) for k in ['M586','M587','M588']),'Seven-point dependencies')
    check(section<=set.union(*(ancestors(k) for k in ENDS)),'Unreferenced spherical code task')
    check(all(not (set(db[k]['users'])-section) for k in section-set(ENDS)),'New bypass of a spherical code output')
    old_outputs=json.loads(read(R/'audit/coding-outputs.json'))
    check(set(old_outputs)==set(ENDS) and all(db[k]['result']==text for k,text in old_outputs.items()),'Changed original code output')
    protected=[F/'seven.py', F/'external/check_sources.py', F/'coding_map.py', F/'external/Tammes.lean', R/'audit/coding-outputs.json']+[F/x for x in ['lean-toolchain','lakefile.toml','lake-manifest.json','accept.py','build_local.py','bootstrap.py','make_tasks.py']]+list(F.glob('Sphere*.lean'))+list((F/'SphereTasks').glob('*.lean'))+list((F/'SphereChecks').glob('M*.lean'))+[R/'scripts/check_submission.py',R/'registry/partitions.json']
    hashes={str(f.relative_to(R).as_posix()):hashf(f)for f in sorted(protected)}
    frozen=R/'audit/baseline.json'
    obj=dict(interface=task['version'],core=len(core),edges=sum(len(i['inputs']) for i in db.values()),files=hashes)
    if freeze:frozen.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+'\n',encoding='utf8',newline='\n')
    check(obj==json.loads(read(frozen)),'Interface or protected verifier changed. Review the diff before freezing.')
    print('Audited',len(db),'tasks,',len(core),'core,',obj['edges'],'edges,',len(hashes),'protected files.')
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--freeze',action='store_true')
    audit(ap.parse_args().freeze)
