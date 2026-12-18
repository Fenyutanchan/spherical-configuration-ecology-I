# M733 局部二次型证书

[题面](../../任务卡/M733.md) · [压缩见证](https://github.com/Phat-137/spherical-configuration-ecology-I/releases/download/compact-mirror-v1/C733-000.xz) · [原规则](../README.md)

## 用顶点的正余量减少方向二分

[#869](https://github.com/Phat-137/spherical-configuration-ecology-I/pull/869) 对每盒构造统一的二次型速度。区域 I、II 放宽了最大内积，整盒的矩阵判据容易丢失精度。这里在每个方向三角形上单独选速度，保留原几何树、共同速度约束及 23 次起的尾项。

记三角形的三个顶点为 $u_i$，重心坐标为 $t_i$。对任意一行，将方向的二次项极化后在 $(u_i,u_j)$ 处求值，再加该行末三列与速度 $p_{ij}$ 的内积，记为 $A_{ij}$。每对只取一个速度，供所有行共用，且每个速度分量的绝对值小于 20。用非负的二进有理数 $a_i$ 逐行检验

$$
A_{ii}>a_i^2,\qquad A_{ij}>-a_i a_j/2\quad(i<j).
$$

方向 $\sum_i t_i u_i$ 取速度 $\sum_{ij}t_it_jp_{ij}$。各权重之和为 1，所以速度界仍成立。同一行的组合满足

$$
\sum_{ij}t_it_j A_{ij}>
\sum_i (a_it_i)^2-\sum_{i<j}a_it_i a_jt_j
=\tfrac12\sum_{i<j}(a_it_i-a_jt_j)^2\ge0.
$$

Lean 中可取六个严格差值的最小值作为共同正余量 ε，再应用 [triangle_lower](../TriangleMargin.lean)，得到组合至少为 ε。这样允许交叉项略小于零，只有未通过的边才需要二分。相同的端点对只核验一次。

## 读取与形式化

在本目录执行，按需要指定输出目录。下载程序校验压缩包和解压数据的 SHA-256。以下命令使用原论文 C++ 程序，开启断言，禁用浮点收缩。

```sh
python local.py work
python fetch.py work/new.bin
clang++ -O2 -std=c++17 -UNDEBUG -ffp-contract=off work/local733.cpp -o work/check
./work/check --check ../../../论文全文/cert/mirror/regions/force.tree read work/new.bin
```

1. 沿用 [force.cpp](../../../论文全文/cert/mirror/regions/force.cpp) 的 G/S/V 树顺序。每到一个 V 叶，先取一字节。0 表示完全按原方向格式读取，1 表示使用本页规则。每叶重置缓存。
2. 模式 1 的端点对先按字典序排序。若两端相等且顶点按字典序小于零向量，给两端同时取负。用规范化后的端点对作键。命中时沿用先前结果，包含分裂标记，不读字节。
3. 新顶点对 $(u,u)$ 先取一字节，0 表示 $a=0$，1 至 8 表示 $a=2^{-j}$，随后读取原格式的一个速度。新边直接读取原格式的速度或分裂标记，查两端的 $a$ 时仍取规范化顶点。方向三角形的遍历与最长边二分见 [原规则](../README.md)。阈值比较用整个仿射区间下界。搜索器另留 $10^{-8}$ 余量。
4. 保留原始三角形的顶点符号进行重心组合。端点互换不改变极化项，同时取负只用于对角项。每个叶都须证明方向覆盖，最后将同一速度用于全部次数。

## 规模与实测

两域全部 37418 个 V 叶已用 C++ 无搜索回读，37415 个采用局部二次型，3 个按原格式核验。速度从 8664866 个降为 4593717 个，减少 47.0%。压缩包从 30695544 字节降到 20214856 字节。

取原树第一个 V 叶，用 Lean 4.36.0 单线程比较。该叶有 31 行约束。原版 337 个速度共 10447 行，用时 21.92 秒。新版 162 个速度共 5022 行，用时 10.89 秒，减少 50.3%。两次均用 `decide +kernel`。测试从 C++ 的仿射行和端点对出发，用精确二进有理数生成整数权重，Lean 核对加权中心值减去余项及七个梯度的绝对值和后严格超过门槛。八栏按每栏 256 位打包，生成器检查每栏偏移和质量上限。计时不含几何包围、极化恒等式、生成权重和树覆盖证明。

如需复现实测，可用下列两个只输出首叶的程序。

```sh
(cd .. && python chunks.py 733 get compact733/work/old.bin)
clang++ -O2 -std=c++17 -UNDEBUG -ffp-contract=off work/old733.cpp -o work/old
clang++ -O2 -std=c++17 -UNDEBUG -ffp-contract=off work/sample733.cpp -o work/new
for v in old new; do
  ./work/$v --check ../../../论文全文/cert/mirror/regions/force.tree read work/$v.bin work/$v.log
  python bench.py work/$v.log work/Sample.lean
  lean -j1 work/Sample.lean
done
```
