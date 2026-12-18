"""Render one human-readable brief per Lean contract and cross-reference the manuscript."""
import collections, json, re
from make_tasks import ROOT,SOURCES,BUILT,ACCEPTED,RECORDS,check,digest,put,read
from numeric_map import NUM,SHORT,EXT_ROOT,EXT_CMD
from paper_map import PAPER,NOTES

PARTS={
1:('构型、维数、变分与球面编码','对称性和维数都针对完整点群与全等商空间。先区分几何条件和最低性，再使用 Gram 矩阵、切空间、分组内积与秩的条件。M113 汇总候选表中的几何维数，放在实现定理之后使用。M149–M192 处理七八点球面编码，按[专项分工](../13-球面编码证明与分工.md)查阅。'),
2:('完全单调势、有限谱与对偶','先把势变成正指数核的积分，再用零点重数和正求积控制支点数。保持一个给定最低者、严格胜过竞争集、所有最低者都没有半转，这是三个不同的量词次序。最后一项 M227 使用已组合的分类。'),
3:('球面设计与矩极值','共同起点是质心和框架算子的恒等式。七点通过互补投影和短边约束确定参照，八点通过分层、矩估计和等号条件确定设计。M333、M347 分别直接采用此前审定的两个关键命题。'),
4:('正谱比较与候选分类','把移位幂和从逐阶比较传递给任意正谱，配合低秩、对跖、高阶旋转和轨道分析得到 M466。这里列出所有仍可能的类型，尚未排除其中四种，也没有断言每种都能实现。'),
5:('约束极小与全局实现','M505 把唯一非退化最低、分组秩和整个几何族的维数上界变成相对开集。其余模块先证罚项与稳定性，再按七点或八点选择构型、参数和势。八个开集通过 M901 与各自的维数上界相接。'),
6:('七点双锥、分岔与显式势','从五边形双锥出发，先解决全局性与等号，再分析半转和平凡群分支。M607、M620、M627 交付三行实现。显式双指数势的所有最低者问题另行验收。'),
7:('驻定条件与额外对称','四个二点轨道的排除和三个指定反射的结论分开证明。必须保留指定的原反射、固定点个数与交换作用。受限变分、全空间驻点、全局最低三种前提不可交换。'),
8:('附录的数学结论与计算通用引理','A、B 讨论附加约束和严格能量比较，C 讨论等距、秩及正核方法的适用范围，D 提供可复用的区间和覆盖证明。正文的计算仍归入实际使用它的部分，所有大数值任务另有总表。'),
9:('主定理组合','四个组合证明已经给出。M901、M902 与 M903 的结论分别就是审定的三条主定理。M904 只涉及八点非平凡群部分。')}
EXTERNAL=set('M593 M594 M595 M636 M637 M638'.split())
CLAIMS=json.loads(read(ROOT.parent/'registry/claims.json'))
def status(k):
    if k in CLAIMS and k not in ACCEPTED: return '已认领'
    if k in ACCEPTED and k not in BUILT: return '已验收'
    return '已有条件证明' if k in ACCEPTED and k not in {'M187','M810','M884'} else ('已有直接证明' if k in ACCEPTED else ('文献结果待形式化' if k in EXTERNAL else '待交付'))
def link(k,prefix=''): return f'[{k}]({prefix}{k}.md)'
def refs(keys,prefix=''): return '、'.join(link(k,prefix) for k in keys) or '无'
def path(mod): return mod.replace('.','/')+'.lean'
def issue(k): return 'claim-'+k.lower()
def role(i): return '主线' if i['main'] else '全文补充'
def load_index(db):
    src=read(ROOT/'05-全文命题索引.md')
    rec=re.findall(r'^\|\[([^\]]+)\]\(([^)]+#L\d+)\)\|([^|]+)\|([^|]+)\|',src,re.M)
    check([x[0] for x in rec[:67]]==list(PAPER) and len(rec)==159,'Index mismatch')
    check(set(NOTES)<=set(PAPER),'Unmapped paper note')
    for a,s in PAPER.items():
        check(s and all(k in db for k in s.split()),'Missing '+a)
    for k,i in db.items():
        numbered=[a for a,ids in PAPER.items() if k in ids.split()]
        i['paperNames']=numbered
        i['notes']=[NOTES[z] for z in numbered if z in NOTES]
    return rec

def render(db,order,verify):
    def save(f,s):put(f,s,verify)
    check(set(NUM)=={k for k,i in db.items() if '证书' in i['tag']},'Numerical tasks out of sync')
    from guide_details import load_guides, locate, formalize, cite
    index=load_index(db)
    issue_urls=json.loads(read(ROOT.parent/'registry/issues.json'))
    from coding_map import assign, bundle, contract_details
    coding=assign(db)
    load_guides(db,verify)
    db=dict(sorted(db.items()))
    files=['lean-toolchain','lake-manifest.json','SphereSpace.lean','SphereStatements.lean','SphereAssembly.lean','SphereFinite.lean','SphereAudit.lean','SphereTasks/Common.lean']+[str(f.relative_to(ROOT).as_posix()) for f in SOURCES]
    hashes={f:digest(read(ROOT/f)) for f in files}
    rev=digest(json.dumps(hashes,sort_keys=True))
    registry=['# 认领登记表','','本表列出已关联的 Issue。认领以该 Issue 第一条仍然有效且范围不重叠的留言为准。这里的“已有”限于当前题面的直接证明或条件证明。每个节点单独记录实际复核和合并结果。','','|编号|题目|状态|Issue 与认领记录|PR 与核验记录|','|---|---|---|---|---|']
    witnesses={'M614','M712','M715','M721','M728','M729','M730','M732','M733'}
    nums=['# 大数值证书任务','','共 '+str(len(NUM))+' 项，'+str(sum(db[k]['main'] for k in NUM))+' 项进入主线。点击编号查看完整实数命题、条件、使用者和独立核验命令。所列脚本按原论文的分组执行，可能一并核验其他任务。这里没有把脚本运行结果或旧的局部 Lean 计算当作本任务的证明。','','M636 至 M638 另用[公开源码与定理定位]('+EXT_ROOT+'info/THEOREM_MAP.md)，固定提交 `25f2fa53119273458cfbb3c4230904bffdd61e53`。已核对上游题面并编译条件转接，尚未重放上游整套证明。其余程序路径以 [cert](../论文全文/cert/) 为基准。要求见 [验收办法](09-交付与验收.md)。表中的“待重放”指这一版题面的逐项核对状态。','','|任务|用途|分组|原附件与范围|本版外部复核|','|---|---|---|---|---|']
    dirs={j:[f'# {j}　{title}','',guide,'','[总表](../06-八部分任务与组合.md) · [认领登记](../认领登记.md) · [验收办法](../09-交付与验收.md)','','|任务|数学结论|直接输入|范围|类别|交付|','|---|---|---|---|---|---|'] for j,(title,guide) in PARTS.items()}
    for k,i in db.items():
        name=i['title']
        j=i['part']
        i['recognition']=status(k)
        i['signature']='theorem verified'+k+''.join(f' (h{x} : {x})' for x in i['inputs'])+' : '+k
        i['numeric']=None
        if k in NUM:
            groups,files_,limits=NUM[k]
            state={'M723':'[全树见证复核通过，Lean 待交付](m723/README.md)','M451':'已复算有限盒，解析推导待证','M869':'已独立复算全部 256 项'}.get(k,'待重放')
            if k in witnesses:
                state='[系数已复算](witnesses/M614.json)' if k=='M614' else '[见证已回读](witnesses/README.md)'
            i['numeric']=dict(group=groups,reference=files_,scope=limits,external=state)
            nums.append(f"|{link(k,'任务卡/')} {role(i)}|{name}|`{groups or '外部工程'}`|{files_}<br>{limits}|{state}|")
        claim=CLAIMS.get(k,{})
        if k in ACCEPTED:
            entry='[原 Issue]('+issue_urls[k]+')' if k in issue_urls else '不另认领'
        elif claim:
            entry='['+claim['owner']+']('+claim['comment']+')'
        else:
            entry='[认领 Issue]('+issue_urls[k]+')' if k in issue_urls else '待开放'
        proof='[证明]('+i['proof']+')' if k in ACCEPTED else '待登记'
        if RECORDS.get(k,{}).get('pr'):
            proof+=' · [PR]('+RECORDS[k]['pr']+')'
        registry.append(f'|<a id="{issue(k)}"></a>{link(k,"任务卡/")}|{name}|{status(k)}|{entry}|{proof}|')
        dirs[j].append(f'|{link(k)}|{name}|{refs(i["inputs"])}|{role(i)}|{i["tag"]}|{status(k)}|')
        src=path(i['module'])
        a=[f'# {k}　{name}','',f'**{i["tag"]}**　{role(i)}　{status(k)}　[同部分任务](部分{j}.md)　[登记位置](../认领登记.md#{issue(k)})','',
            f'[原稿第 {i["sourceSpans"][0]["start"]} 行](../{i["paperURL"]})　[输出题面](../{src}#L{i["line"]})　[公共定义](../SphereTasks/Common.lean)　[验收模块](../{i["gate"]})','',
            *locate(i),'## 数学目标','',i['guide'],'','```lean',i['result'],'```','']
        a+=['**直接输入**　'+refs(i['inputs']),'','**直接使用者**　'+refs(i['users']),'']
        if not i['users']: a+=['本项作为独立结论进入全文汇总。','']
        if i['inputs']:
            a+=['|可直接使用的命题|内容及定义|','|---|---|']
            for x in i['inputs']:
                z=db[x]
                a.append(f'|`h{x} : {x}`|[{z["title"]}](../{path(z["module"])}#L{z["line"]})|')
            a+=['','每个输入均为该题的结论。证明中通过显式形参使用，不导入上游证明。','']
        a+=formalize(i)
        if k in witnesses:
            a+=['**现成数据**　[见证、读取方法和复核命令](../witnesses/README.md) · [Lean 实测与排期](../witnesses/timing.md)。按原路线只需认证给定数据、证明覆盖并推出题面。无需重新搜索。下方原论文脚本供回查。','']
        if k in ('M576','M581'):
            a+=['[共享引理 CubeDeficit](../SphereTasks/CubeDeficit.lean) · [论文 §8.12.5](../../论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md#L4552) · [乘子公式](../../论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md#L4598)','']
        if i['notes']: a+=['**与原文的关系**　'+' '.join(i['notes']),'']
        if k in coding:
            a+=contract_details(i)
            a+=['**专项对照**　[球面编码的分工与记号](../13-球面编码证明与分工.md)　'+'、'.join(f'[补证第 {j} 节](../external/Tammes.md#code{j})' for j in i['codingSections']),'']
            if 'M160'<=k<='M169':
                a+=['**有限图复核**　可运行 `python -X utf8 -B external/check_tammes.py --witness` 查看各行及置换，见[纯 Python 程序](../external/check_tammes.py)。搜索的完整性和分支覆盖须在 Lean 内证明。','']
        if k in ('M636','M637','M638','M593','M594','M595'):
            kind='coulomb' if int(k[1:])>600 else 'riesz'
            a+=['**优先采用外部定理转接**　[原始声明与换元](../external/Sources.md#'+kind+')和[已编译的条件证明](../external/Bridges.lean)给出了整组输入。先与同组协调上游证明移植，三个输出可共用同一条已证明的上游定理。上文的直接推导作为分区备选。未取得上游证明时不能用假设填补。详见[外部协作办法](../../EXTERNAL.md)。','']
        if k in ACCEPTED and RECORDS[k].get('pr'):
            a+=['[已合并 PR]('+RECORDS[k]['pr']+')','']
        elif k in issue_urls:
            a+=['[在原 Issue 认领或查看 PR]('+issue_urls[k]+')','']
        if k in EXTERNAL: a+=['**文献输入**　先核对原定理的定义域、等号分类及归一化。在同一工具链中提供该结果的 Lean 证明或可审查的既有定理与转换证明。文献引用不能充当公理。该项适合作为独立专题协作，若再分工须先登记精确子命题。','']
        if k in NUM:
            a+=['## 计算范围','',(f'原附件位于 [cert](../../论文全文/cert/)。{files_}。' if groups else f'原论文附件不含这一组。{files_}。请按[上游说明]({EXT_ROOT}REPRODUCE.md)先在上游固定提交的工程根目录复核。原工程与本地工具链不同，需另行移植和验收。'),'',limits,'',
                '核对目标域、严格或非严格端点、变量次序和缩放。局部计算、数据与覆盖证明都留在本题内部。对外只给上述命题。外部程序需另记版本、输入摘要、运行日志及尚未覆盖的解析步骤。','',
                '```powershell',(f'python -X utf8 -B ../论文全文/cert/check.py {groups}' if groups else EXT_CMD),'```','','外部复核与 Lean 验收分别登记。若有一段计算只在外部重放，Lean 项仍待完成。','']
        if k in ('M451','M452'):
            a+=['**曲率范围**　[反例的推导](../review34.md)与[有理包围程序](../check_curvature.py)说明高次曲率为何要保留 `firstRingRoot` 这一限制。','']
        if k=='M869':
            a+=['**有限阶的独立复算**　运行 `python -X utf8 -B check_m869.py`。两共轭根满足 $t^2=2mt+D-m^2$。对 $P_n(t)$ 和 $tP_n(t)$ 分别取两根上的平均，递推后消去二次幂，故只需两列有理数。详见[程序](../check_m869.py)和[证明说明](../11-形式化说明与题面复核.md#m869)。','']
        if k in SHORT:
            g=SHORT[k]
            cmd=('python -X utf8 -B ../论文全文/cert/lean/check_lean.py .lake/packages' if g=='lean' else 'python -X utf8 -B ../论文全文/cert/check.py '+g)
            i['referenceCheck']=cmd
            a+=['**可选的局部复核**　下列命令会连同原附件的其他计算一起执行。只需核对上述数学说明所指的部分。可直接用解析证明或有理数推导完成本题，无须将整组附件移入 Lean。','','```powershell',cmd,'```','']
        a+=['[参与及合并规则](../../CONTRIBUTING.md) · [认领与进度](https://phat-137.github.io/spherical-configuration-ecology-I/#'+k+')','', '## 交付与独立验收','',('已有[证明文件](../'+i['proof']+')。' if k in ACCEPTED else '交付文件为 `'+i['proof']+'`。')+'唯一验收声明为 `'+i['name']+'`。下列为文件头和定理签名，证明紧接签名书写。','','```lean',*['import '+m for m in i['imports']],'','namespace Sphere.Proofs','open Sphere.Tasks'+(' Sphere.Tasks.Coding' if k in coding else ''),'',i['signature'],'```','',
            '验收类型为 `'+i['type']+'`。在 `formal` 目录运行','','```powershell',f'python -X utf8 -B accept.py {k}','```','',
            '原文符号的约定、可复用代码和完整环境见[交付与验收](../09-交付与验收.md)。[本版题面清单](../tasks.json)的摘要前十二位为 `'+rev[:12]+'`。']
        save('任务卡/'+k+'.md','\n'.join(a))
    for j,lines in dirs.items():save('任务卡/部分'+str(j)+'.md','\n'.join(lines))
    save('认领登记.md','\n'.join(registry))
    nums+=['','## 小规模计算与已知代数片段','','以下题面附局部复核入口。原程序只是推导的参考，解析证明同样可以交付。','',refs(sorted(SHORT),'任务卡/')]
    save('07-大数值证书任务.md','\n'.join(nums))
    rows=['# 原文与任务对照','','以下按原文位置列出 67 条编号结果的直接交付项。点击任务可继续查全部输入。这里登记的是拆解口径，证明进度单看[登记表](认领登记.md)。原文的 92 节定位及另列的无编号结果见[审定时的索引](05-全文命题索引.md)。','','|位置|原文主题|对应任务|口径说明|','|---|---|---|---|']
    for label,url,sec,title in index[:67]:
        rows.append(f'|[{label}]({url})|{title}|{refs(PAPER[label].split(),"任务卡/")}|{NOTES.get(label,"")}|')
    rows+=['','## 按原文小节查找','','本表按任务卡的行号和上表的编号位置反查。一个任务可能涉及多个小节。另见下方[逐题定位](#bytask)。附录 D 还需对照[计算表](07-大数值证书任务.md)中的程序名及覆盖范围。','','|小节|主题|任务或阅读说明|','|---|---|---|']
    for sec,url,title,_ in index[67:]:
        ks=[k for k,i in db.items() if any(span['section']==sec for span in i['sourceSpans']) or any(row[2]==sec and k in PAPER[row[0]].split() for row in index[:67])]
        rows.append(f'|[{sec}]({url})|{title}|{refs(ks,"任务卡/") if ks else ("背景及范围" if sec.startswith("1.") else "[附件分组与覆盖范围](07-大数值证书任务.md)" if sec.startswith("D.") else "按上表相邻结果及任务说明核对")}|')
    rows+=['','<a id="bytask"></a>','## 逐题定位','','点击左栏进入形式化说明。行号按重构稿的 Markdown 源文件计，从 1 开始，首尾均包含。若预览器只打开文件，请转到所示行。外部定理和补证项的行号标记正文提出问题或使用结论的位置。','','|任务|对照的推导|原稿位置|','|---|---|---|']
    for k,i in db.items():
        rows.append('|'+link(k,'任务卡/')+' '+i['title'].replace('|','&#124;')+'|'+i['sourceStep'].replace('|','&#124;')+'|'+'<br>'.join(cite(a,'') for a in i['sourceSpans'])+'|')
    save('08-原文与任务对照.md','\n'.join(rows))
    bundle(db,order,coding,verify)
    data=dict(version=rev,sourceHashes=hashes,order=order,main=['M901','M902','M903','M904'],tasks=db)
    save('tasks.json',json.dumps(data,ensure_ascii=False,indent=2))
