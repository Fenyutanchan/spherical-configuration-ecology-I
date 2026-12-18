"""Create local progress and Issue drafts. Only --publish posts to GitHub."""
from pathlib import Path
import argparse,json,re,sys,subprocess,hashlib
R=Path(__file__).resolve().parents[1]
def read(f):return (R/f).read_text(encoding='utf8')
def load(f):return json.loads(read(f))
def dump(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def need(b,msg):
    if not b:raise SystemExit(msg)
def save(f,s,verify=False):
    if verify:
        need(read(f)==s,'Stale '+f)
        return
    path=R/f
    path.parent.mkdir(exist_ok=True,parents=True)
    t=path.with_suffix('.new')
    t.write_text(s,encoding='utf8',newline='\n')
    t.replace(path)
def gh(*args):return subprocess.check_output(['gh',*args],text=True,encoding='utf8').strip()
def record(report,pr,reviewer,db,done,author):
    r=load(report)
    need(pr and re.fullmatch(r'https://github\.com/[\w.-]+/[\w.-]+/pull/\d+',pr) and reviewer,'Missing PR or reviewer')
    need(r.get('passed') is True and not r.get('incremental',True) and r.get('tasks') and r['interface']==db['version'],'Invalid evidence')
    need(author and re.fullmatch(r'[A-Za-z0-9-]+',author),'Supply PR login with --author')
    sha=r.get('candidate','')
    need(re.fullmatch('[0-9a-f]{40}',sha),'Use the PR check report')
    for file,h in r['sha256'].items():
        need(re.fullmatch('formal/(SphereProofs|SphereWork)/[A-Za-z0-9_/]+[.]lean',file),'Unexpected file')
        need(hashlib.sha256((R/file).read_bytes()).hexdigest()==h,'Proof file changed '+file)
    path='audit/reports/'+sha+'.json'
    for k in r['tasks']:
        need(k not in done,'Already accepted '+k)
        proof='formal/'+db['tasks'][k]['proof']
        done[k]=dict(scope='merged',pr=pr,reviewer=reviewer,commit=sha,evidence=path,digest=r['sha256'][proof],author=author)
    save(path,dump(r))
    save('registry/accepted.json',dump(dict(sorted(done.items()))))
    subprocess.run([sys.executable,'-X','utf8','-B','make_tasks.py'],cwd=R/'formal',check=True)
def draft(k,t):
    u='https://github.com/Phat-137/spherical-configuration-ecology-I/blob/main'
    role='主线' if t['main'] else '全文补充'
    deps='、'.join(t['inputs']) or '无'
    body=f"""**{role} · {t['tag']}**　[任务卡]({u}/formal/任务卡/{k}.md) · [贡献指南]({u}/CONTRIBUTING.md)

{t['sourceStep']}

{t['guide']}

直接输入为 {deps}。可独立证明，无须等待上游交付。

```lean
{t['signature']}
```

请交付 `formal/{t['proof']}`，在仓库根目录运行 `python -X utf8 -B scripts/check_submission.py --ids {k}`。

请核对留言和未合并 PR，回复认领范围、分区边界、模型精确版本、思考强度及协作者。人工完成可注明人工。仅交分区时请用 Refs 引用本 Issue。"""
    if t['numeric']:body+='\n\n[数值指南]('+u+'/formal/07-大数值证书任务.md)要求分别记录数据复算、Lean 证明和全域覆盖。'
    if 'codingSections' in t:body+='\n\n[专项分工和记号]('+u+'/formal/13-球面编码证明与分工.md) · [本题数学推导]('+u+'/formal/'+t['codingURL']+')。'
    if '文献' in t['recognition']:body+='\n\n请与同组协调[外部结果的接入]('+u+'/EXTERNAL.md)。'
    return dict(id=k,title='['+k+'] '+t['title'],body=body)

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--check',action='store_true')
    a.add_argument('--repo',default='OWNER/REPO')
    a.add_argument('--revision',default='main')
    a.add_argument('--publish',nargs='+')
    a.add_argument('--record')
    a.add_argument('--pr')
    a.add_argument('--reviewer')
    a.add_argument('--author')
    x=a.parse_args()
    db=load('formal/tasks.json')
    done=load('registry/accepted.json')
    claims=load('registry/claims.json')
    issues=load('registry/issues.json')
    need(sum(map(bool,[x.check,x.publish,x.record]))<=1,'Choose one operation')
    if x.record:
        record(x.record,x.pr,x.reviewer,db,done,x.author)
        db=load('formal/tasks.json')
    tasks=db['tasks']
    need((set(issues)|set(claims)|set(done))<=set(tasks),'Unknown registry entry')
    need(all(re.fullmatch(r'https://github\.com/[\w.-]+/[\w.-]+/issues/\d+',url)for url in issues.values()),'Invalid issue URL')
    drafts={k:draft(k,t) for k,t in tasks.items() if k not in done}
    if x.publish:
        need(x.repo!='OWNER/REPO' and re.fullmatch(r'[\w.-]+/[\w.-]+',x.repo) and re.fullmatch('[a-f0-9]{40}',x.revision),'Specify --repo and full --revision')
        need(set(x.publish)<=set(drafts),'Unknown or accepted task')
        remote=json.loads(gh('issue','list','-R',x.repo,'--state','all','--limit','2000','--json','title,url'))
        need(len(remote)<2000,'Remote inventory incomplete')
        for k in x.publish:
            if k in issues:continue
            matches=[i['url']for i in remote if i['title'].startswith('['+k+']')]
            need(len(matches)<2,'Duplicate Issues for '+k)
            item=drafts[k]
            body=item['body'].replace('Phat-137/spherical-configuration-ecology-I/blob/main',x.repo+'/blob/'+x.revision)
            issues[k]=matches[0] if matches else gh('issue','create','-R',x.repo,'--title',item['title'],'--body',body)
            save('registry/issues.json',dump(issues))
    if x.publish:subprocess.run([sys.executable,'-X','utf8','-B','make_tasks.py'],cwd=R/'formal',check=True)
    rows=[]
    for k,t in tasks.items():
        state=('已验收' if k in done else '已认领' if k in claims else '可认领' if k in issues else '待开放')
        rows.append(dict(id=k,title=t['title'],part=t['part'],core=t['main'],kind=t['tag'],coding='codingSections' in t,external='文献' in t['recognition'] or k in {'M593','M594','M595','M636','M637','M638'},state=state,issue=issues.get(k,''),claim=claims.get(k,{}),inputs=t['inputs'],users=t['users'],review=done.get(k,{}),card='formal/任务卡/'+k+'.md'))
        if k in done:
            files={'formal/'+t['proof']}
            if done[k]['scope']=='merged':
                report=load(done[k]['evidence'])
                files.update(path for path in report['sha256']
                             if path.startswith('formal/SphereWork/'+k+'/') and path.endswith('.lean'))
            rows[-1]['lines']=sum(len(read(path).splitlines()) for path in files)
    data={'version':db['version'],'tasks':rows}
    save('docs/progress.json',dump(data),x.check)
    save('docs/index.html',read('scripts/page.template').replace('@@DATA@@',json.dumps(data,ensure_ascii=False).replace('<',r'\u003c')),x.check)
    save('registry/issue-drafts.json',dump(list(drafts.values())),x.check)
    print('Registry:',len(rows),'tasks,',len(done),'accepted,',len(issues),'Issues,',len(drafts),'drafts')
if __name__=='__main__':main()
