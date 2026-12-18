"""Route CI and restore only reviewed Lean modules. Run from the repository root."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

import check_submission as gate
from check_submission import BASE, F, accept, build_local, check, read, generate

PROOFS = ('formal/SphereWork/', 'formal/SphereProofs/')
LOCKS = {'formal/lean-toolchain', 'formal/lake-manifest.json', 'formal/lakefile.toml'}
LOG = BASE / 'logs'
ARCHIVES = BASE / 'audit/archives'


def load(p):
    return json.loads(read(p))


def digest(p):
    with p.open('rb') as stream:
        h = hashlib.sha256()
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
        return h.hexdigest()


def sources(roots):
    """Actual Lean imports, not the mathematical prerequisites passed as arguments."""
    seen = set()
    todo = list(roots)
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        for mod in re.findall(r'(?m)^[ \t]*(?:(?:public|meta|private|all)[ \t]+)*import[ \t]+(Sphere[\w.]*)', read(BASE/path)):
            todo.append('formal/' + mod.replace('.', '/') + '.lean')
    return seen


def proof(k):
    return 'formal/SphereProofs/' + k + '.lean'


def changed_since(before):
    check(re.fullmatch('[0-9a-f]{40}', before) and int(before, 16), 'Missing push base')
    return set(gate.git(BASE, 'diff', '--name-only', '-z', before, 'HEAD').decode().split('\0')) - {''}


def impacted(changed, tasks):
    return sorted(k for k in tasks if changed & (LOCKS | sources([proof(k), 'formal/SphereChecks/'+k+'.lean'])))


def verify_record(k, row, report, paths):
    check(report.get('passed') is True and report.get('incremental') is False
          and report.get('candidate') == row['commit'] and k in report['tasks']
          and sorted(report['axiomAllowlist']) == sorted(accept.ALLOW)
          and re.fullmatch('[0-9a-f]{40}', report.get('head', '')), 'Invalid reviewed report '+k)
    for f in paths:
        if f.startswith(PROOFS):
            check(report['sha256'].get(f) == digest(BASE/f), 'Unverified or modified module '+f)


def push_plan(before):
    changed = changed_since(before)
    records = load(BASE/'registry/accepted.json')
    old = json.loads(gate.git(BASE, 'show', before+':registry/accepted.json'))
    check(old.keys() <= records.keys(), 'Acceptance removed; review the migration separately')
    public = changed & LOCKS or any(p.endswith('.lean') and p.startswith('formal/Sphere')
                                     and not p.startswith(PROOFS) for p in changed)
    delivery = any(p.startswith(PROOFS + ('registry/accepted.json', 'audit/reports/', 'audit/partitions/')) for p in changed)
    if not (delivery or public):
        return 'static', []
    seen = set()
    for k, row in records.items():
        paths = sources([proof(k)])
        seen.update(paths)
        if row['scope'] == 'baseline':
            check(old.get(k, {}).get('scope') == 'baseline' and not changed.intersection(p for p in paths if p.startswith(PROOFS)),
                  'Baseline proof changed without review: '+k)
            continue
        report = load(BASE/row['evidence'])
        verify_record(k, row, report, paths)
        if k not in old or old[k].get('commit') != row['commit']:
            check(report['interface'] == load(F/'tasks.json')['version'] and report['toolchain'] == read(F/'lean-toolchain').strip(),
                  'Stale interface '+k)
            for rev in (report['head'], report['base']):
                check(re.fullmatch('[0-9a-f]{40}', rev) and subprocess.run(
                    ['git','merge-base','--is-ancestor',rev,'HEAD'],cwd=BASE).returncode == 0, 'Not merged: '+rev)
            for f in paths:
                if f.startswith(PROOFS):
                    check(gate.git(BASE,'rev-parse',report['head']+':'+f) == gate.git(BASE,'rev-parse','HEAD:'+f),
                          'PR head differs: '+f)
    # Standalone partitions have their own reviewed receipts, never whole-task credit.
    parts = load(BASE/'registry/partitions.json')
    for key, sh in parts.items():
        if not (F/sh['proof']).exists():
            continue
        r = load(BASE/'audit/partitions'/(key+'.json'))
        check(r['passed'] and not r['incremental'] and key in r['parts'] and
              sorted(r['axiomAllowlist']) == sorted(accept.ALLOW), 'Invalid partition '+key)
        for f in sources(['formal/'+sh['proof']]):
            if f.startswith(PROOFS):
                check(r['sha256'].get(f) == digest(BASE/f), 'Partition changed: '+f)
                seen.add(f)
    check(not {p for p in changed if p.startswith(PROOFS)} - seen, 'Missing delivery or partition record')
    if public:
        return 'affected', impacted(changed, records)
    return 'receipts', []


def plan(a):
    mode, ids = a.mode, []
    if mode == 'push':
        mode, ids = push_plan(a.before)
    elif mode == 'seed':
        ids = sorted(set(a.ids.split()))
        check(ids and set(ids) <= set(gate.ACCEPTED), 'Specify accepted task IDs')
    elif mode.startswith('finish-'):
        db = load(F/'tasks.json')['tasks']
        ids = sorted(k for k,t in db.items() if mode == 'finish-all' or t['main'])
        missing = sorted(set(ids)-gate.ACCEPTED)
        check(not missing, 'Missing accepted tasks: '+' '.join(missing))
    print('Mode:', mode, 'tasks:', ' '.join(ids) or 'none')
    LOG.mkdir(exist_ok=True)
    (LOG/'plan.json').write_text(json.dumps(dict(mode=mode,ids=ids)))
    if os.getenv('GITHUB_OUTPUT'):
        with open(os.environ['GITHUB_OUTPUT'],'a') as out:
            print('mode='+mode, file=out)
            print('lean='+str(mode not in ('static','receipts') and (mode!='affected' or bool(ids))).lower(), file=out)


def receipt_index():
    """Only artifacts pinned by reviewed records on the trusted base."""
    index = {}
    toolchain = read(F/'lean-toolchain').strip()
    interface = load(F/'tasks.json')['version']
    records = load(BASE/'registry/accepted.json')
    reports = {BASE/r['evidence'] for r in records.values() if r['scope']=='merged'}
    reports.update((BASE/'audit/partitions').glob('*.json'))
    for file in sorted(reports) + sorted(ARCHIVES.glob('*.json')):
        r = load(file)
        if not r.get('archive') or r.get('toolchain') != toolchain or r.get('interface') != interface:
            continue
        check(r['passed'] and not r['incremental'] and sorted(r['axiomAllowlist']) == sorted(accept.ALLOW),
              'Unverified archive '+str(file))
        archive = r['archive']
        check(re.fullmatch(r'lean-modules-\d+-\d+',archive['name']), 'Bad artifact name')
        for f, entry in archive['modules'].items():
            if (BASE/f).is_file() and digest(BASE/f)==r['sha256'][f]:
                index[f]=(archive['name'],entry)
    return index


def artifact(name, folder):
    # A locally retained copy of the original zip can outlive Actions retention.
    local = LOG/'archives'/(name+'.zip')
    if local.exists():
        return local
    if not os.getenv('GH_TOKEN'):
        return None
    run = name.split('-')[2]
    url = 'repos/{owner}/{repo}/actions/runs/'+run+'/artifacts?per_page=100'
    data = json.loads(subprocess.check_output(['gh','api',url]))
    for item in data['artifacts']:
        if item['name']==name and not item['expired']:
            dest = folder/(name+'.zip')
            with dest.open('wb') as stream:
                subprocess.run(['gh','api','repos/{owner}/{repo}/actions/artifacts/'+str(item['id'])+'/zip'],
                               stdout=stream,check=True)
            return dest
    return None


def restore(required):
    if not required:
        return
    index = receipt_index()
    missing = set(required)-set(index)
    groups = {}
    for f in sorted(required-missing):
        name, entry = index[f]
        groups.setdefault(name,{})[f]=entry
    with tempfile.TemporaryDirectory() as temp:
        for name, entries in groups.items():
            z = artifact(name,Path(temp))
            if not z:
                missing.update(entries)
                continue
            with zipfile.ZipFile(z) as archive:
                for f,entry in entries.items():
                    stem = f[len('formal/'):-len('.lean')]
                    check(f.startswith(PROOFS) and re.fullmatch(r'[\w/]+',stem), 'Invalid module '+f)
                    for ext in ('.olean','.sha256'):
                        rel = stem+ext
                        dest = LOG/'reuse'/rel
                        dest.parent.mkdir(exist_ok=True,parents=True)
                        with archive.open(rel) as src, dest.open('wb') as out:
                            shutil.copyfileobj(src,out)
                        check(digest(dest)==entry[ext], 'Artifact digest mismatch: '+rel)
            if z.parent==Path(temp):
                z.unlink()
    check(not missing,'Missing approved artifacts; no fallback compilation:\n'+'\n'.join(sorted(missing)))


def prepare():
    p = load(LOG/'plan.json')
    mode = p['mode']
    required = set()
    if mode=='pr':
        # Compute dependencies from proposed text only. No Lean execution in this step.
        proposal = BASE.parent/'proposal'
        db = load(F/'tasks.json')['tasks']
        jobs = gate.stage(proposal,db,load(BASE/'registry/partitions.json'))
        added = {f for files in jobs.values() for f in files}
        required = {f for f in sources(added) if f.startswith(PROOFS)} - added
        for f in added:
            (BASE/f).unlink()
    elif mode.startswith('finish-'):
        required = {f for f in sources([proof(k) for k in p['ids']]+['formal/SphereTasks/Composition.lean'])
                    if f.startswith(PROOFS)}
    if mode!='full' and ({'M637','M638'} & set(p['ids']) or any(
            f.endswith(('/M637.lean','/M638.lean')) for f in required | (added if mode=='pr' else set()))):
        import seven
        seven.fetch()
    restore(required)
    (LOG/'required.json').write_text(json.dumps(sorted(required)))


def finish(main_only):
    db=generate(verify=True)
    required = load(LOG/'required.json')
    with tempfile.TemporaryDirectory() as temp:
        build_local.CACHE=Path(temp)
        gate.install_cache(required)
        env=build_local.environment()
        build_local.compile_modules(['SphereTasks.Composition']+
            ['SphereProofs.'+k for k in load(LOG/'plan.json')['ids']],env)
        targets=['Sphere.Delivered.finalMain'] + ([] if main_only else ['Sphere.Delivered.finalFull'])
        accept.run(accept.finish(db,main_only),env,targets)


def run():
    p=load(LOG/'plan.json')
    mode=p['mode']
    if mode.startswith('finish-'):
        finish(mode=='finish-main')
        return
    if mode=='pr':
        args=['--proposal','../proposal','--reuse-reviewed']
    elif mode=='full':
        args=['--regress']
    else:
        check(mode in ('affected','seed') and p['ids'],'No Lean jobs requested')
        args=['--ids',*p['ids']]
    subprocess.run([sys.executable,'-B','scripts/check_submission.py',*args,'--export-modules'],check=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=['plan','prepare','run'])
    parser.add_argument('--mode',choices=['push','pr','full','seed','finish-main','finish-all'])
    parser.add_argument('--before')
    parser.add_argument('--ids',default='')
    args=parser.parse_args()
    if args.action=='plan':
        plan(args)
    elif args.action=='prepare':
        prepare()
    else:
        run()
