# M723 四固定点根域的证书认证

[任务卡](../任务卡/M723.md) · [认领登记](https://github.com/Phat-137/spherical-configuration-ecology-I/issues/284) · [原程序](../../论文全文/cert/mirror/four/global.cpp)

先按[角变量消元表](../witnesses/angular723/README.md)合并 33421 个比较叶，余下 149455 个比较叶按[自适应次数段单割版](../witnesses/compact729/README.md)读取，保留原叶序号。下文的 45 块数据和固定尾段顺序供复现原版。两种格式共用树和高度表。

认领者只需用 Lean 认证给定证书并证明覆盖。割平面的选择、次数段的划分、线性规划和非负乘子的搜索都已完成。交付仍为 `verifiedM723`，仅以 M428–M432 为前提。无需运行导出器。

## 取一块数据

在 `formal/m723` 运行 `python decode.py 0`，即可用整数运算核对第一块的支撑向量和幂不等式。导出 Lean 常量时可直接使用以下迭代器。

```python
from decode import leaves
for v, lo, hi, bands in leaves(0):
    for a, b, p, cuts in bands:
        for mult, beta, slope, q in cuts:
            pass  # 这里可写出所选子树的整数数据
```

[序号表](index.json)把 [supports.xz](supports.xz) 分成 45 个可独立解压的块，编号 0–44，每块最多 4096 个比较叶。`first` 是从零起算的比较叶序号。它不计几何叶，也不等于树结点编号。按[原树](../../论文全文/cert/mirror/four/global.tree)先序遍历，每遇到第 5 或第 6 类叶才消费一条记录。分块是存储安排，做覆盖证明时仍须按真实二分树连接子树。

## 从整数恢复比较

1. 依照原程序 `prove` 的七个坐标区间和 `visit` 的最长加权边二分。树中零位表示分裂，一位表示叶，叶后有一位高度提示和两位旧搜索策略。按字节低位在前读出。保留高度提示，跳过两位旧策略。证明初始盒覆盖、每次二分覆盖和非比较叶的判据。第 3 类叶由驻点域接收。
2. 按 `test` 生成 18 个边内积的仿射下界和五个归一化矩分量。用 M432 处理角坐标余项。单角处还要保留二阶项的符号。若中心值为 $t$、增量绝对值至多 $W$，三阶余项给出的损失至多 $x^2(t+|x|/3)/2$。再与零截断及通用的 $W^2/2$ 界合用，得到 `singleLoss` 的 $W^2\min(1,\max(0,t+W/3))/2$。中心余弦有误差时需一并向外取界。
3. 五个整数 `v` 同除 $2^{46}$，核对平方和至多一。用它们对矩向量作内积，按 [Data.ht 和 compare](../../论文全文/cert/mirror/comparison.hpp) 对应的误差和高度提示得到同一仿射高度界 $L$。提示为 1 时增加 $\min(0.055,1.4\sum r_i^2)$。用 M428–M429 证明截断和高度范围。网格号 $j$ 对应 $(265+j)/1000$，唯独 69 对应 $1/3$。第 6 类叶使用 17–69，比较高度固定为题面指定的 $\max(0.282,h_*)$。
4. 每段给出下端 $a$、上端 $b$ 和精度 $p$。普通比较叶先给 $[64,\infty)$，记作 $(64,0)$，再从 5 连续覆盖到 63。第 6 类叶只给有限部分，同时须证明立方体邻域。不能用一段的高度代替另一段的高度。后续高次比较由 M722 接续。
5. 对每条割，令 $s_i=q_i/2^p$，$w_i$ 依次为四个 1、十个 2、四个 1。按重数展开后将 $s_i^{a-1}$ 代入 M430。核对 $\beta=\mathtt{beta}/2^{40}$ 满足
   $$\beta^a\ge (\sum_i w_i s_i^a)^{a-1}.$$
   因为 $s_i$ 可以任取非负数，证明无需恢复当初选出它们的试探点。令 $S=\sum_i w_i s_i^{a-1}$，取高度斜率 $\mathtt{slope}/2^{40}$。用 M431 依次控制高度和次数倒数。在两端分别从端点上界减去斜率乘高度，取较大的截距。低端截断和高端补偿见 [derive](witness.hpp) 的 `al, ah, c`。相等端点单独处理。
6. 令每条割的仿射式为 $c_i+u_i\cdot x$，其中 $x\in[0,1]^8$，前七维是盒坐标，最后一维是次数倒数的插值参数。若目标比较失败，每条式子都应非正。直接取所给正整数 $m_i=\mathtt{mult}$，验证
   $$\sum_i m_i c_i+\sum_{j=1}^8\min(0,\sum_i m_i u_{ij})>0.$$
   左边是组合在单位盒上的最小值，因而得到矛盾。无需换基。873063 段只用一条割，整份证书每段最多七条。

## 端点根式表

运行 `python grid.py check grid.bin` 解压 [grid.xz](grid.xz) 并精确复核 96990 项。按 $j=17,\ldots,69$、$n=5,\ldots,64$、$a=5,\ldots,n$ 的顺序，每项为 6 字节小端无符号数，分母为 $2^{44}$。设高度为 $h$，$Y$ 为原程序 `pre` 中未加浮点余量的四项幂和。表值向上取整的目标是
$$ (1+h)\left(\frac{Y}{(3(1+h)/4)^n}\right)^{1/a}.$$
当 $n=a$ 时它就是 `Yroot[j][a]`。其余情形用于 `tab[j][a][n]`。无穷端取次数比零。共轭和 $(2+\sqrt2)^n+(2-\sqrt2)^n$ 从 2、4 开始，用 $T_{n+2}=4T_{n+1}-2T_n$ 化为整数，Lean 只需核对乘幂不等式。

## 实测与复现

原树有 441137 个结点、220569 个叶，其中第 5 类 182545 个、第 6 类 331 个。C++ 复核覆盖 1130507 段、1543262 条割，线性规划调用和试探次数均为零。支撑数据从 49627494 字节压到 36529668 字节，另有 555560 字节的网格表。另可用 `python decode.py` 逐项核对所有割的幂不等式。压缩前已经去除了换基历史、失败割和未使用的试探点，按段选择精度，783961 段只需要 4 位小数。

在 Windows x86-64、Lean 4.36.0、单线程下，从第 1 段起每隔 1000 段取一段，共 1131 段、1543 条割。用 `decide +kernel` 复核上述幂不等式和整数仿射组合的严格正性，整份样本编译 6.61 秒，进程峰值工作集约 459.5 MiB。样本将 C++ 输出的仿射系数向下取整到 $2^{-40}$，以 112 位分栏进行整数累加。单栏加偏移 $2^{54}$ 后小于 $2^{55}$，乘子至多 $2^{44}$，最多九项，相加不会跨栏。

这次计时不含从几何定义推导仿射系数、证明区间误差、核对完整树及组装 M723。正式证明要在 Lean 中从盒和见证推出系数界，不能把样本提供的系数作为前提。C++ 仍用双精度复算几何部分。

仅复现 Lean 样本可在本目录运行 `python bench.py sample.log.xz Sample.lean`，然后运行 `lean -j1 Sample.lean`。原始样本每行依次是序号、起始次数、精度、割数，随后每条割包含乘子、β 的分子、18 个方向分子和 9 个仿射系数整数。

以下为可选的复现步骤。在本目录用 Clang C++17 或 Zig 0.13 的 `zig c++` 编译，保留断言。Windows PowerShell 可将 `./check` 改为 `./check.exe`，重定向日志用 UTF-8。

```sh
python generate.py check.cpp
clang++ -std=c++17 -O2 -UNDEBUG -ffp-contract=off check.cpp -o check
python archive.py unpack supports.bin
python grid.py check grid.bin
./check --check ../../论文全文/cert/mirror/four/global.tree verify supports.bin grid.bin > sample.log
python bench.py sample.log Sample.lean
lean -j1 Sample.lean
```

维护者重新生成数据时，才使用 `./check --check ../../论文全文/cert/mirror/four/global.tree export new.bin`、`python archive.py pack new.bin` 和 `python grid.py make grid.bin`。独立验收仍在仓库根目录运行 `python -X utf8 -B scripts/check_submission.py --ids M723`。
