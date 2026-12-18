# 两项外部 Lean 证明的接入与核验

两个公开工程的数学约定都可以精确转换。每个工程只需接入一次全局比较和唯一性，即可导出本项目的三个任务。三项内部证明的原分工保留作独立重证方案。若采用已验证的上游最终定理，不再要求逐区间重复计算。

|原文及本地输出|首选外部入口|已在本项目中证明的定理|
|---|---|---|
|第 9.2.1 节第 4846 行，[M636](../任务卡/M636.md)、[M637](../任务卡/M637.md)、[M638](../任务卡/M638.md)|[Tran，双锥的合法性](https://github.com/huwngtran/thomson-n7-lean/blob/25f2fa53119273458cfbb3c4230904bffdd61e53/formal/lean/ThomsonN7/Solution.lean#L117)及[全局比较与唯一性](https://github.com/huwngtran/thomson-n7-lean/blob/25f2fa53119273458cfbb3c4230904bffdd61e53/formal/lean/ThomsonN7/Solution.lean#L17884-L17893)|[`seven_tasks`](Bridges.lean#L95) 证明 `SevenInput → M636 ∧ M637 ∧ M638`|
|第 8.9 节第 4318–4320 行，[M593](../任务卡/M593.md)、[M594](../任务卡/M594.md)、[M595](../任务卡/M595.md)|[Kryvonos、Liehr 与 Taylor，非负指数定理](https://github.com/lukasliehr/Energy-Minimization-8-Points/blob/51c415bc78d4c3b164e4296d458a9d0e98c3f74d/LeanCode/AllS/ThomsonCompact/Main/Final.lean#L46-L51)|[`eight_tasks`](Bridges.lean#L207) 证明 `EightInput → M593 ∧ M594 ∧ M595`|

**验收范围。** [Bridges.lean](Bridges.lean) 已在 Lean 4.36.0 下通过编译和传递公理检查。初版在 Lean 4.35.0 下对两份上游源码另把相关定义、原始定理类型按固定提交提取，将定理作为显式形参，实际检查了 [BindSeven.lean.in](BindSeven.lean.in) 和 [BindEight.lean.in](BindEight.lean.in) 中产生输入的推导。两个输入都是 `Prop` 定义。没有通过 `axiom` 加入任何外部结论。M636 采用独立证明。M637 和 M638 已在 Lean 4.36.0 下导入七点上游的实际证明，见[接入说明](../../EXTERNAL.md)。八点三项仍在校验上游依赖。两组均属全文补充，主定理的证明不依赖它们。

<a id="coulomb"></a>
## 一　七点库仑势

采用 `huwngtran/thomson-n7-lean` 的提交 `25f2fa53119273458cfbb3c4230904bffdd61e53`。[复现说明](https://github.com/huwngtran/thomson-n7-lean/blob/25f2fa53119273458cfbb3c4230904bffdd61e53/REPRODUCE.md) 锁定 Lean 4.34.1 与 mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`。使用 `ThomsonN7.Solution` 的证明，切勿导入同名的挑战题面。外部程序原提交的复核方法为在上游根目录执行 `bash formal/check.sh`，上游推荐的独立复核与在本项目重编是两项单独的检查。

### 定义转换

[上游定义](https://github.com/huwngtran/thomson-n7-lean/blob/25f2fa53119273458cfbb3c4230904bffdd61e53/formal/lean/ThomsonN7/Solution.lean#L20-L40) 使用 `EuclideanSpace ℝ (Fin 3)`。`SphereConfig` 要求各点范数为一，再要求标号映射单射。本项目 `Configuration` 将两个合取项调换。两边的全等都允许任意正交变换和一次共同的重排，故上游的全等见证可以直接传给 `Sphere.shape_eq_iff`。

[`source_order`](Bridges.lean#L30) 逐点验证上游第 $i$ 点等于本项目第 $i+2\bmod 7$ 点。上游前五个标号落在赤道，最后两个标号是两极。本项目两极在前。`Equiv.addRight (2 : Fin 7)` 给出一次重排，因而可将上游的单位条件和互异性传递到本项目的双锥。由 `Sphere.energy_eq_of_shape_eq`，该重排也不改变能量。

[`coulomb_eq`](Bridges.lean#L35) 先用 `chord_energy_eq` 把内积变量换成弦长。令 $d=\lVert x_i-x_j\rVert$。在 $i<j$ 时由单射得 $d>0$，于是
$$
\exp\left(-\tfrac12\log(2-2\langle x_i,x_j\rangle)\right)
=\exp\left(-\tfrac12\log d^2\right)
=\exp(-\log d)=d^{-1}.
$$
上游用 `Finset.Ioi i`，本项目用全集中过滤 $i<j$。两者的成员条件相同，求和只计一次。若去掉单射条件，$d=0$ 处该转换失效。

### 从一个全局结论得到三个任务

[`seven_global`](Bridges.lean#L47) 先由 `pentBipyramid_mem`、`thomson_seven` 与 `thomson_seven_unique` 推出本项目的 `M608`。对任意合法构型 $X$，若能量恰等于双锥，则双锥的全局最低性说明 $X$ 也为全局最低，故它与双锥全等。

[`has_antipodes`](Bridges.lean#L75) 对全等置换取原像，找到双锥两极对应的两个不同标号。线性映射保存取负，两点互为相反向量，内积为 $-1$。必要时交换标号，以满足 `InnerValues` 中的严格顺序条件。

- M636 的全部边内积至少为 $-9/10$。若能量取等，内积 $-1$ 违反此界，故只能严格大于双锥能量。
- M637 的全部边内积至少为 $-99/100$，同样强制严格不等式。这一步无需使用最小边至多为 $-9/10$ 的附加假设，该假设只负责区间划分。
- M638 的近对跖区域直接继承全局比较和等号唯一性，同时要给出标准双锥合法。

这里从上游的独立证明出发。`seven_global` 输出的类型虽然为 `M608`，整个推导没有导入本地 `SphereProofs.M608`，也不依赖 M636–M638 的现成证明。正式组合依然沿用本地的三段覆盖。

<a id="riesz"></a>
## 二　八点对数势与正幂律势

采用 `lukasliehr/Energy-Minimization-8-Points` 的提交 `51c415bc78d4c3b164e4296d458a9d0e98c3f74d`。[工具链](https://github.com/lukasliehr/Energy-Minimization-8-Points/blob/51c415bc78d4c3b164e4296d458a9d0e98c3f74d/lean-toolchain) 为 Lean 4.33.0，[mathlib 提交](https://github.com/lukasliehr/Energy-Minimization-8-Points/blob/51c415bc78d4c3b164e4296d458a9d0e98c3f74d/lake-manifest.json) 为 `db584cd6d46c92f209a44c0f1c829460d327499d`。

首选 `ThomsonCompact.Statement.all_s_global_optimality`。只使用非负指数版本，由 `ThomsonCompact.Main.Final` 汇集。无需把负指数定理和完全单调势反例一起引入。专用入口的[定义](https://github.com/lukasliehr/Energy-Minimization-8-Points/blob/51c415bc78d4c3b164e4296d458a9d0e98c3f74d/LeanCode/AllS/ThomsonCompact/Main/Bridge.lean#L24-L56)在正参数处对 $d^{-s}$ 直接求和。[展示版](https://github.com/lukasliehr/Energy-Minimization-8-Points/blob/51c415bc78d4c3b164e4296d458a9d0e98c3f74d/Showcase_WithProofs.lean#L29-L34) 对每项另除以 $s$。两者在零参数处都使用 $-\log d$。如阅读以前按展示版写出的公式，须先核对采用的入口。没有证明体的 `Showcase.lean` 不能作为依赖。

### 反棱柱和势的换元

两边参数都是**平方高度**。给定 $0<a<1$，半径为 $\sqrt{1-a}$。上环四点的方位为 $k\pi/2$，下环四点为 $k\pi/2+\pi/4$。上游将下环水平坐标写成 $\pm\sqrt{1-a}/\sqrt2$。由 $\cos(\pi/4)=\sin(\pi/4)=\sqrt2/2$ 和加法公式，[`square_eq`](Bridges.lean#L130) 直接证得八个标号逐点相等，无需另取置换。

令 $t$ 表示内积，$d>0$ 表示弦长，故 $1-t=d^2/2$。对数势满足 $-\log(1-t)=-2\log d+\log2$。若 $p>0$，则
$$
\frac{(1-t)^{-p}-1}{p}
=\frac{2^p}{p}d^{-2p}-\frac1p .
$$
设 $E_s$ 为本节选定的上游非负参数能量，则本项目能量分别是
$$
2E_0+28\log 2,\qquad \frac{2^p}{p}E_{2p}-\frac{28}{p}.
$$
在展示版除以 $s$ 的记法下，后一公式前面的系数变为 $2^{p+1}$。[`external_eq`](Bridges.lean#L169) 保留了常数项在所有无序边上的和。每个构型都在同一指标集上求和，故消去公共项时不必计算边数。两种系数均严格为正，从而比较方向与取等条件同时保持。

### 怎样对齐本项目指定的族内最优高度

上游给出一个平方高度 $a$ 及相应的全空间唯一最低者。本项目 M593–M595 对题设给出的任一 `bestRieszHeight p h` 作断言。单凭上游有某个最优高度，不宜直接用 $a$ 替换 $h$。

[`eight_best`](Bridges.lean#L200) 令 $X_a,X_h$ 为相应反棱柱。由族内最优和全局最优，对每个合法构型 $Y$ 有
$$
E(X_h)\le E(X_a)\le E(Y).
$$
故 $X_h$ 本身全局最优。上游的刚性推出 $X_h$ 与 $X_a$ 全等。若另有等能构型 $Y$，则 $Y$ 也是全局最优，同样与 $X_a$ 全等。传递性得 $Y$ 与 $X_h$ 全等。M593 同时使用对数比较与取等。M594 使用正参数比较。M595 使用正参数刚性，原有输入 M594 和 M101 可保留，使用这一较强的外部定理 时并非必需。M592 要求族内高度的存在和唯一，仍须按原卡另证。

## 三　复核及正式接入

在含 `build_local.py` 的 Lean 项目根目录运行。第一条仅检查本地条件证明。第二条额外联网抓取三个固定源文件，核对摘要后，用上游定义和定理类型验证两种接入。两条命令都不会下载、导入或执行上游的完整证明工程。

```powershell
python -X utf8 -B external/check_sources.py
python -X utf8 -B external/check_sources.py --fetch
```

已有本地文件时，用 `--sources` 依次传入七点 `Solution.lean`、八点 `Main/Bridge.lean` 和八点 `Main/Final.lean` 的路径即可离线进行同样的声明检查。本轮用三个文件的固定版本执行了这项检查。脚本中的摘要及行号针对表中的两次提交，更换任何一项都需人工重新核对。

正式合并按以下顺序进行。

1. 在独立的维护分支锁定原始提交，记录本项目版本上必需的兼容修改。每组只进行一次全量上游编译。七点编译 `ThomsonN7.Solution`，八点优先尝试 `ThomsonCompact.Main.Final` 及其依赖。核查所有引入模块的来源、许可证和传递公理。外部工程的旧版 `.olean` 文件不能用于本项目。
2. 把对应的 `.lean.in` 文件作为维护者集成模块在相同工具链下实际编译。此时输入必须来自上游有证明的定理。核对 `fromTran` 或 `fromCompact` 及 `installedSeven` 或 `installedEight` 的公理输出。只在正式接入并通过审核后，才将对应模块列入可导入的公共证明。当前普通交付不得自行放宽允许的导入范围。
3. 各题按原卡签名取得合取的相应分量。`installedSeven.1`、`.2.1` 和 `.2.2` 分别交付 M636、M637、M638。`installedEight.1`、`.2.1` 和 `.2.2` 分别交付 M593、M594、M595。M595 保留原有两个形参。随后逐项验收，并重验 M608、M557 和全文组合。
4. 若同版本重编成本不可接受，保留原分支单独证明方案。上游复核日志可登记为外部证据，不能视为六项的 Lean 交付。[七点复现说明](https://github.com/huwngtran/thomson-n7-lean/blob/25f2fa53119273458cfbb3c4230904bffdd61e53/REPRODUCE.md)估计完整构建需约 14 GB 内存和 10 GB 空间。[八点项目说明](https://github.com/lukasliehr/Energy-Minimization-8-Points/blob/51c415bc78d4c3b164e4296d458a9d0e98c3f74d/README.md#building)给出的约 66 GB 空间是完整工程的数据，并非本次单独选取非负指数入口的实测开销。
