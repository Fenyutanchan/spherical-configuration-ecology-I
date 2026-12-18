# 从本地验收到公开协作

## 发布基线

任务开放情况以进度页和对应 Issue 为准。权利人已为其有权授权的本项目原创材料选定 [CC BY-NC 4.0](LICENSE)。公开前按 [NOTICE](NOTICE.md) 核对署名、第三方材料的授权范围及随附声明。若有文件需要移除，须同步改动指向该文件的任务、附件入口和打包清单。先复核[审计报告](audit/Release.md)，尤其是有条件的组合与仍需移植的外部定理。

建议把 `main` 作为发布分支。准备一个没有缓存的新检出，先按 [README](README.md) 获取依赖，再从仓库根目录运行

```sh
python -X utf8 -B scripts/audit.py
python -X utf8 -B scripts/community.py --check
python -X utf8 -B formal/review_check.py
python -X utf8 -B formal/check_cards.py
python -X utf8 -B scripts/check_submission.py --regress
python -X utf8 -B scripts/test_workflow.py
python -X utf8 -B formal/test_accept.py
python -X utf8 -B formal/external/check_sources.py --fetch
python -X utf8 -B formal/external/check_tammes.py
python -X utf8 -B formal/check_coding_tables.py
python -X utf8 -B formal/accept.py --coding
python -X utf8 -B formal/check_guide_refs.py
```

`--fetch` 取三个固定提交文件的声明片段进行适配检查。离线时去掉该选项，可核验本地两组条件转接。[球面编码专项](formal/13-球面编码证明与分工.md)按普通独立任务验收。表格复算只说明实现一致，不能登记成分支证明。`scripts/test_workflow.py` 创建临时 Git 仓库，演练 M518 及数值子域，使用本机的锁定依赖目录，结束后仍保留实际的登记数据。

普通证明只允许新增相应的文件。公共接口、脚本和工作流变更必须由维护者分开审阅。正式仓库应启用主分支保护、必要审阅和所需检查，设置有权审阅管理文件的维护者，禁用普通贡献者绕过保护。新仓库先用一个试验 PR 跑通远端安装、资源、权限与报告下载。只在该次运行通过后公布可认领范围。维护变更不能借普通证明 PR 绕过文件限制，应单独审阅后由维护者执行基线更新。

## 认领与进度

`scripts/community.py` 默认只更新本地，生成全部待认领任务的模板和 [HTML 进度页](https://phat-137.github.io/spherical-configuration-ecology-I/)。用 `registry/issues.json` 保存编号到 Issue 的映射，`registry/claims.json` 保存有效认领。两份文件未填时显示待开放。文献组先协调共享证明，数值组按[登记办法](registry/README.md)先约定可独立验收的子域。无需一次发布全部任务。

维护者获得对外发布授权、备好 GitHub CLI 并核对目标仓库后，才可使用下列**会实际创建 Issue** 的命令。将仓库名、提交和编号换成批准的值。

```sh
python -X utf8 -B scripts/community.py --repo Phat-137/spherical-configuration-ecology-I --revision FULL_COMMIT_SHA --publish M101 M102
```

脚本按 `[Mxxx]` 标题前缀查找已有 Issue，包括已关闭项。不会自动重开已关闭项。创建结果会逐条写入登记，发布中断时先核对 GitHub 上的实际结果。不要用同一登记表同时操作不同仓库。维护者在 GitHub 仓库 Pages 设置中选择发布分支 `main` 的 `/docs` 目录。网页中的任务卡链接指向 GitHub 上的 main 分支。

在原 Issue 核对认领顺序和分区，手工登记真实有效的认领，避免把普通评论当成认领。每次更新映射或认领后从根目录执行 `python -X utf8 -B formal/make_tasks.py` 与 `python -X utf8 -B scripts/community.py`。进度和任务卡与登记变更同批提交。当前未设置机器人自动留言或关闭 Issue。

## 合并审阅

[工作流](.github/workflows/verify.yml)以 `pull_request` 的目标提交为验收基线，另取拟合并版本的 Git 文件树。只将准许路径中的新增普通 Lean 源文件送入基线工程。删除、替换已有文件、更改验收器、未知编号、非本题辅助模块、未登记的分区和无用辅助文件都要拒绝。相同 PR 的旧运行随新提交取消。工作流仅申请读权限，不在验证时写回仓库。触发方式见 [GitHub 文档](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows)。

Lean 的编译期代码可能执行本地操作。文本筛查与公理列表不能承担隔离作用。外来 PR 只在一次性、无私密凭据的运行器上处理，不在带个人资料的常用工作区执行未知补丁。维护者须检查实际差异，特别是元编程、输入文件和生成数据。不得信任来自贡献者自行上传的过关日志。GitHub PR 工作流自身也可能被 PR 改写，须核验工作流及脚本的来源，按仓库保护规则要求可信检查。依据参见 [Lean 对证明核验的说明](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)。

依据[贡献指南](CONTRIBUTING.md)核对贡献者署名及第三方材料的来源和许可。合并时保留作者、共同作者和原有的修改说明。只在授权范围清楚时纳入第三方内容，并同步相应声明。验收报告只记录技术检查结果。

下载最新检查的 `submission.json` 并比对题面版本、基线、PR 头提交、拟合并提交、文件摘要、用时和公理输出。报告不含私密的仓库写凭据，也不授予合并权。通过代码审阅并合并源码后，在当前主分支工作目录执行下列本地登记命令。

```sh
python -X utf8 -B scripts/community.py --record logs/submission.json --pr https://github.com/Phat-137/spherical-configuration-ecology-I/pull/123 --reviewer REVIEWER --author PR_GITHUB_LOGIN
python -X utf8 -B scripts/audit.py
python -X utf8 -B scripts/community.py --check
```

脚本只接受有真实任务、非增量、带候选提交且全部源码摘要匹配的成功报告。`scope=merged` 的证明参与样例回归和最终绑定。保持 `scope=baseline` 的 30 个基线证明不动，公共组合的剩余形参表在此基线上固定。只验收分区的报告保存在父 Issue 和审阅记录中，不用 `--record` 登记成整题。混合报告也只登记通过的完整任务。更新认领、同步 Issue、提交登记和网页。

主线推送时，`scripts/ci_delivery.py` 先比较本次推送前后的 Git 树。合并时请保留 PR 头提交的祖先关系，证明文件、已复核报告和登记表应同批推送。未登记的源码、过期题面、改过的证明或辅助文件、缺失的 PR 头提交都会使核对失败。先查明原因并补正登记，不要为补登记重跑数值证明。仅改文档和进度时跳过 Lean 安装。公共模块或验收题面修改后，按每个证明及其验收文件的实际传递导入关系选择受影响的任务。数学上的输入形参不构成对上游证明文件的导入。

## 归档与组装

**每次接收证明时保存归档。** 同一次成功运行会产生 `lean-report-运行号-尝试号` 和 `lean-modules-运行号-尝试号`。前者的 `submission.json` 记录源码摘要、结果和后者各模块的摘要。后者包含编译产物及依赖签名。工作流请求保留 90 天，实际期限以仓库设置为准。大型证书合并前，将两个归档另存到可信的长期存储，保留压缩包原名。编译产物不提交到 Git。只采用检查过工作流来源和 PR 差异的成功运行。

- 整题沿用上面的 `--record`，报告进入 `audit/reports/`。独立分区在核对登记范围、固定命题、文件、报告和运行后，将成功报告原样保存为 `audit/partitions/分区编号.json`，随源码合入。保留父 Issue。后续 PR 导入已有分区时，工作流只恢复实际引用的已收模块。
- **手动补档**。早期 36 项只登记了验收结果，没有这套云端模块归档。先找同版本归档。确实缺失且需要组装时，在 Actions 的 Verify Lean submissions 中选 `seed`，在 ids 填入空格分隔的已验收编号，如 `M146 M347`。该操作明确从源码编译指定任务及依赖。核对成功运行及摘要后，把报告保存为 `audit/archives/运行号-尝试号.json`，不覆盖原作者的验收记录。接口变更产生的新归档也按此方式登记。只有维护者审核过的报告可以进入这两个目录。
- **恢复与组装**。选择 `finish-main` 或 `finish-all`。组装先检查所需任务，再按登记报告恢复产物，检查源文件、编译产物和依赖签名。只允许编译公共定义与组合层。缺件、已过期、摘要或签名不符时停止，不会自动执行 `seed` 或 `full`。如果云端归档已过期，可在相同 Linux 环境中将留存的原始 ZIP 放到 `logs/archives/`，在仓库根目录依次执行下方命令。需要在线补取尚有效的归档时，仅在 prepare 步骤使用具备 Actions 读取权限的 GitHub CLI 环境。不要在运行 Lean 时传入访问令牌。

```sh
python3 scripts/ci_delivery.py plan --mode finish-main
python3 scripts/ci_delivery.py prepare
(cd formal && python3 bootstrap.py)
python3 scripts/ci_delivery.py run
```

**手动全量复核**。在同一工作流选 `full`，从空缓存运行 `--regress` 和各专项检查。本地直接执行 `formal/accept.py --finish-main` 或 `--finish-all` 仍允许从源文件补编缺失模块。只想复用已有数值产物时，请使用上面的组装入口。

## 修订接口和封版

1. 提交接口复核记录，写出旧题面、新题面、原文依据和受影响的直接及间接使用者。锁定原证明和 PR 版本，通知相关认领者。
2. 在维护分支修订源定义、输入或分区表，重生成题卡与验收文件。审阅差异并重新验收受影响证明。已变更的已验收证明必须重新审阅并更新摘要。
3. 仅在确认改动后运行 `python -X utf8 -B scripts/audit.py --freeze` 更新受保护文件清单，再完整跑回归。清单用于发现意外漂移，信任来源仍为经过审阅的基线提交。
4. 进入 `formal`，以 `python -X utf8 -B accept.py --finish-main` 和 `python -X utf8 -B accept.py --finish-all` 分别从源码完成主线与全文的最终绑定。日常组装优先采用上方的归档模式。试编译或分区通过不足以宣称最终完成。
5. 在干净 Git 检出中运行 `python -X utf8 -B scripts/release.py` 生成带 SHA-256 文件清单的离线源码包。源码包不含依赖仓库、工具链、构建缓存或私有工作记录。

### 大数值任务并行验收

每个重型任务单独提交一个 PR。不同 PR 自动分配到独立 Runner 并行执行。同一 PR 含大数值证书或其分区时，全部模块逐个编译，普通 PR 最多同时编译两个模块。单个 Lean 进程限时 90 分钟，整个作业限时 330 分钟。

在 Actions 的 Verify selected Lean targets 日志中查看内存采样峰值和 OOM 事件增量。采样覆盖整个作业所在的控制组，包含文件缓存。主机计数可能包含其他进程。运行器中断时以最后一次采样为准。
