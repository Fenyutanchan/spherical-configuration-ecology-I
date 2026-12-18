# M723、M729 的单割证书

每个次数段只使用一个支撑向量。高度仍按每个比较叶给出，同一叶的所有次数共用。以下方法与 [M430、M431](../../SphereTasks/Part4.lean#L315) 的输入一致。旧树、边顺序和高度提示沿用 [M723](../../m723/README.md) 和 [M729](../README.md) 的规定。

## 如何确定一段的范围

沿用原角盒和高度。对尚未覆盖的最小次数 $a$，先试 $[a,\infty)$，立方体例外只试到 63。若失败，在有限端点中二分试取更宽的区间。每次只保留通过的段，下一段从 $b+1$ 开始。若某一步连单次也找不到可用的割，就对整叶恢复原分段。这一搜索不要求区间可证性随右端点单调，也不保证段数最少。

[覆盖引理](../AdaptiveBands.lean)的 `Certified` 以待证比较为 $P(n)$，从 5 起依次给出每段的证明，普通叶 stop 为 0，立方体例外为 63。用 `cover` 得到各次数的结论。所有段须使用同一高度。原树的高度位保留，旧的两位分段提示仅用于再生成。

## 为什么能合并

设次数段的下端为 $a$，边重数为 $w_i$。把各边按重数展开后，每条旧割向 M430 提供非负权 $s_{ji}^{a-1}$，系数为 $m_j>0$。先求和

$$
d_i=\sum_j m_j s_{ji}^{a-1},\quad D=\max_i d_i,\quad
s_i=(d_i/D)^{1/(a-1)}.
$$

这使 $s_i^{a-1}$ 正好等于旧权的加权和除以 $D$。共轭范数满足三角不等式，因此对新权直接取范数，所得上界不会超过各旧上界的加权和除以 $D$。高度斜率也作同样的线性组合。固定斜率后，M431 给出的截距是两个端点值的最大值，先相加再取最大值仍然给出有效的上界。

[搜索程序](compress.hpp) 在这个方向附近选取二进制有理数 $s_i=q_i/2^p$，重新核对单位盒上仿射下界的最小值。取整后须以新割本身通过检查为准。Lean 直接读新割，无需形式化上述搜索。

## 如何消去一次大整数乘幂

旧式以 $\beta^a\ge(\sum_i w_i s_i^a)^{a-1}$ 验证范数。新版把旧的 45 位字段改作正整数 $u$，令 $\sigma=u/2^{44}$。核对 $0<u\le 2^{44}$ 和

$$
u^a \sum_i w_i q_i^a \le 2^{(44+p)a}.
$$

因此 $\sum_i w_i(\sigma s_i)^a\le1$。取 $\beta=1/\sigma^{a-1}$，即有 $\beta^a\ge(\sum_i w_i s_i^a)^{a-1}$。例如 $a=64$ 时，旧式把已经取过 64 次方的和再取 63 次方。新版两项都只取 64 次方。可在仿射不等式两端乘正数 $u^{a-1}$ 清除 $\beta$ 的分母。

第一个字节组为原 32 字节高度数据，随后一字节为次数段数。按 $a=5$ 起连续读取各段，每段依次为上端点 $b$、精度 $p$、固定值 1，各占一字节。其后低位在前，读 45 位 $u$、49 位偏移斜率和原编码的各 $q_i$，段末补零至整字节。斜率为（读取值减 $2^{48}$）除以 $2^{40}$。上端点 0 表示无穷。M723 的第 6 类叶止于 63，其余叶均须验证至无穷。

## 复核与实测

两份数据均通过 C++ 全树回读，未调用线性规划或试探。下表的 Lean 试验只核对支撑范数及给定仿射系数的整数余量。系数仍需从盒界推出，树覆盖与实数结论另证。

|任务|版本|全树段数|全树割数|未压缩字节|Lean 样本段数|单线程时间|峰值工作集|
|---|---|---:|---:|---:|---:|---:|---:|
|M723|原版|1130507|1543262|49627494|1131|6.21 秒|457 MiB|
|M723|单割|468055|468055|20123780|469|2.05 秒|317 MiB|
|M729|原版|5638692|9445469|327556783|5639|43.40 秒|1376 MiB|
|M729|单割|4179631|4179631|158126336|4180|17.05 秒|748 MiB|

Windows x86-64、Lean 4.36.0。每隔 1000 段抽一段，从第一段起，覆盖至两题的最后一个抽样位置。对每题的两版连续运行相同命令。按各版段数换算，M723 的两项整数核验约从 1.72 小时降至 0.57 小时，M729 约从 12.05 小时降至 4.73 小时。分段改变后，样本中的次数分布也有变化。

在本目录执行。每行生成后用同一个 Lean 命令测量。

~~~sh
python ../../m723/bench.py ../../m723/sample.log.xz Sample.lean
lean -j1 Sample.lean
python bench.py M723.log.xz Sample.lean
lean -j1 Sample.lean
python ../../m723/bench.py old729.log.xz Sample.lean
lean -j1 Sample.lean
python bench.py M729.log.xz Sample.lean
lean -j1 Sample.lean
~~~

从已归一化的 M729 文件回读，保持环境变量 NORM_OUT 未设置。M723 改用 723、four/global.tree 和 ../../m723/grid.py，网格文件从该脚本所在目录生成。

~~~sh
python ../compact.py 729 get M729.bin
python ../compact.py 729 check M729.bin
python ../adaptive.py adaptive.cpp 729
python normalize.py adaptive.cpp check.cpp
clang++ -std=c++17 -O2 -UNDEBUG -ffp-contract=off check.cpp -o check
(cd .. && python grid.py check compact729/grid.bin)
./check --check ../../../论文全文/cert/mirror/angles/narrow.tree verify M729.bin grid.bin
~~~

取单块时，在 get 命令末尾附块号。对照原树时须从第一块起按序使用全部数据。用 Python 逐叶读出整数的示例，在上一级目录运行。

~~~python
from compact import parse
from pathlib import Path
for start, end, (v, lo, hi, rows) in parse(Path('M729.bin').read_bytes(), 729):
    for a, b, p, u, slope, q in rows:
        print(a, b, p, u, slope, q)
    break
~~~

再生成时先按同一编译参数编译 adaptive.cpp，运行 `./adaptive --check ../../../论文全文/cert/mirror/angles/narrow.tree export multi.bin`。维护者从多割自适应数据重新生成单割时，设置 NORM_OUT 为新的输出文件名，在上述最后一条命令中把 M729.bin 换为自适应多割输入文件。输出路径不得与输入相同。
