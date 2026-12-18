# 外部数学结果怎样进入本项目

七、八点最优球面编码用于主定理，现已按独立几何任务正式拆分。另两组公开的能量最优性证明只用于全文补充结论。下表区分了需要完成的工作和本地已有的推导。

|原文环节|公开任务|优先方案|现有组合|
|---|---|---|---|
|第 8.1 节，七点与八点最优编码|M586–M588、M590–M591|按[编码分工](formal/13-球面编码证明与分工.md)认领 M149–M192 中的待交付项。五个原接口已给出条件组合。详见[数学证明](formal/external/Tammes.md)。|[M518](formal/SphereProofs/M518.lean)、[M519](formal/SphereProofs/M519.lean)|
|第 9.2.1 节，七点库仑势|M636–M638|用一次全局比较及唯一性导出三个区域的结论。|[M608](formal/SphereProofs/M608.lean)|
|第 8.9 节，八点对数势及幂律势|M593–M595|对非负指数定理统一换元，分别导出对数比较、正指数比较及刚性。|[M557](formal/SphereProofs/M557.lean)，还须另交 M592|

出处见[论文](论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md)及[材料来源与许可](NOTICE.md)。编码专项只有 M517 由其他任务提供，五个原接口不再单独认领。以下安排适用于两组能量任务。各组保留三个独立的验收声明，同时避免三次移植同一上游证明。

## 已完成的转换

[转换证明](formal/external/Bridges.lean)已在本项目工具链上核验。上游定义和定理类型已从固定提交提取，作为局部形参检查了两份模板中的转换。详情见[定义及归一化推导](formal/external/Sources.md)。

* M636 已采用 [#849 的独立证明](formal/SphereProofs/M636.lean)。[整树验收](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50294043190/job/155168882577)汇合 144 批及种子子树，直接核对了 `verifiedM636`。
* M637、M638 的[七点专项检查](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50303343572/job/155171001024)已在 Lean 4.36.0 导入固定版本的七点证明，核对三条上游声明和两个交付定理的传递公理。[正式接入验收](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50325012792)复用同一份编译产物。M637 使用全局唯一性，M638 直接使用近对跖区域的 `capSpec_sound` 和 `Final.hcap`。
* M593–M595 的[八点上游编译](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50325290013)复用六组已通过的产物，补验第 0、3 组后继续后续验证。三条交付定理待核验。

### 复核七点外部依赖

仅 M637、M638 可以导入 `ThomsonN7.Solution`。[七点依赖脚本](formal/seven.py)按[固定提交和源码摘要](formal/external/check_sources.py)取得源码，不在仓库中再分发。按 README 准备依赖后，在 formal 目录运行 `python -B accept.py M637 M638`。本地首次编译使用 Lean 4.36.0、单线程和一千万心跳，两题共用一份上游证明。

Linux 上可将原始 Actions 归档保存在 `logs/archives/seven-50303343572.zip`，有仓库读取权限时也可从项目根目录运行 `python formal/seven.py` 下载。恢复前核对 ZIP、工具链和依赖清单的 SHA-256。归档过期后，独立源码核验可按上段命令进行。仅组装模式缺档即停止。

### 七点库仑势

采用 [Tran 的固定提交](https://github.com/huwngtran/thomson-n7-lean/blob/25f2fa53119273458cfbb3c4230904bffdd61e53/formal/lean/ThomsonN7/Solution.lean#L17884-L17893)中双锥合法性、全局最优性与唯一性三条声明，见[接入模板](formal/external/BindSeven.lean.in)。[`seven_tasks`](formal/external/Bridges.lean#L95) 证明 `SevenInput → M636 ∧ M637 ∧ M638`。

若七点构型达到双锥能量，唯一性使它包含一对对跖点，最小内积等于 $-1$。M636 和 M637 的最小内积下界分别是 $-9/10$ 和 $-99/100$，因此两个区域都严格高于双锥。M638 直接继承全局比较与取等条件。三个区域仍按题面独立验收。第 9.1 节的逆平方势证书不能替代这里的库仑势输入。

### 八点对数势和正幂律势

采用 [非负指数版本的最终定理](https://github.com/lukasliehr/Energy-Minimization-8-Points/blob/51c415bc78d4c3b164e4296d458a9d0e98c3f74d/LeanCode/AllS/ThomsonCompact/Main/Final.lean#L46-L51)，见[接入模板](formal/external/BindEight.lean.in)。[`eight_tasks`](formal/external/Bridges.lean#L207) 证明 `EightInput → M593 ∧ M594 ∧ M595`。

选定入口对正指数使用未除以指数的弦长幂和 $E_s$。本地正参数 $p$ 对应 $s=2p$，本地能量等于 $2^pE_{2p}/p-28/p$。零参数对应 $2E_0+28\log 2$。两次换元都保持比较方向和取等条件。对于题设中的族内最优高度，先与上游给出的全局最优反棱柱比较，即可得到该高度构型的全局最优性。M592 仍负责族内最佳高度的存在及唯一性。M595 的验收签名保留原有形参。

## 怎样协调认领与合并

1. **认领时登记采用的方案。** 若选用外部全局定理，在同组三个 Issue 中登记同一份维护者集成工作及负责人。逐题写清已认领范围、尚缺的输入和预定交付人。集中核对一次工具链和原始证明即可。若有参与者已在独立证明某一分区，协调后再决定采用哪份证明，保留原有认领记录。
2. **隔离外部工程。** 两份上游源码分别使用 Lean 4.34.1 和 4.33.0，本地锁定 4.36.0。维护者将原始版本保存在仓库外的独立目录，在维护分支验证兼容性。不得借普通任务 PR 改动锁文件、审定题面、验收规则或公共导入范围。未确认再分发授权时保持源码隔离，详见 [NOTICE](NOTICE.md)。
3. **审定实际导入。** 维护者核对出处、许可、固定版本、兼容改动和完整的可复现构建步骤。用同版本证明模块真正编译相应模板，核查上游定理、转换后的输入、组合结果和六个最终声明的传递公理。使用带证明的模块，排除只有题面的挑战文件。只有维护者审定并完成验收后，才能在项目里引入相应的公共证明依赖。
4. **按题交付。** 七点依次从 `installedSeven` 取 `.1`、`.2.1`、`.2.2`，八点依次从 `installedEight` 取相同分量。每题仍按原卡的参数顺序交付。审核通过后分别登记验收状态，复查 M608、M557 及全文组合。外部定理仅在上游独立验证、绑定模板只通过声明测试或本地只证明条件命题时，都不能提前关闭六个任务。
5. **备用证明。** 若依赖无法在发布环境可靠重建，按各卡原有分区和解析证明独立交付，外部项目仅作参考。任何形式的外部运行日志都不能作为 Lean 公理或占位证明。

## 本地复核

在仓库根目录运行下列命令。第一条核验条件转换。第二条按固定提交下载三个源码文件到内存，验证 SHA-256 后取出声明及定义，用局部形参检查两种转换是否确实适用。两条命令均不编译上游完整工程。

```powershell
python -X utf8 -B formal/external/check_sources.py
python -X utf8 -B formal/external/check_sources.py --fetch
```

若已有相应提交的源码，可使用 `--sources` 依次指定七点 `Solution.lean`、八点 `Main/Bridge.lean` 和八点 `Main/Final.lean` 的绝对路径。执行前须按本项目说明准备锁定的 Lean 和 mathlib。命令及预期结果见[核验说明](formal/external/Sources.md)。
