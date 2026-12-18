# 未验收数值任务的见证与计算预算

以主线 `734a408` 的 16 项为准。按[任务卡](../任务卡/M723.md)的原签名提交 Lean 证明。以下数据可直接取用，无需在 Lean 中搜索、调参或重写优化器。已有更短证明时可直接提交。这里的复核记录对应原论文路线，PR 的替代证明另列。

## M723、M729、M733 优先用压缩版

|任务|压缩方法|原数量|现数量|压缩文件|
|---|---|---:|---:|---:|
|[M723](angular723/README.md)|6900 组共用径向比较，其余逐叶单割|1543262 条割|402872 条割及 14938 行判号|原流 15.73 MB，另附 1.24 MB|
|[M729](prefix729/README.md)|低次保留单割，高次共用前缀比较|9445469 条割|2137871 条单割及 864793 条前缀|原流 122.57 MB，另附 4.42 MB 前缀见证|
|[M733](compact733/README.md)|先排除不可行方向，再用顶点余量补偿混合项|8664866 个速度|2690115 个速度|11.53 MB|

[M733 方向消元版](https://github.com/Phat-137/spherical-configuration-ecology-I/releases/tag/m733-cone-v1) · [M723、M729 压缩版](https://github.com/Phat-137/spherical-configuration-ecology-I/releases/tag/compact-mirror-v1)。在本目录运行 `python compact.py 723 get C723.bin 0` 只取第一块。省略最后的 0 即取整题，M729 换用 729 和独立文件名。按 [C723](C723.json)、[C729](C729.json) 中的 first 定位比较叶，每块至多 4096 叶。用 `python compact.py 723 check C723.bin` 检查整数范数。M733 使用[独立的读取方法](compact733/README.md)，无需下载前一版。

两项次数比较按[连续覆盖引理](AdaptiveBands.lean)处理。M733 的[三角形下界](TriangleMargin.lean)只需有序域。在 formal 目录可分别用 `lean witnesses/AdaptiveBands.lean` 和 `lake env lean witnesses/TriangleMargin.lean` 检查。提交证明时将需要的引理放入本题允许的辅助模块。

## 原版数据与其他任务

|任务|已有材料或本次补充|认证范围|
|---|---|---|
|M341、M342|[design](../../论文全文/cert/mirror/design/) 的 proof.tree、near.tree 已编码每个结点的 2 位指令|0 分裂，1–3 为收紧轮数。分别 601674 和 26582 个结点。符号枚举须覆盖全部可能值，不能只取一种。|
|M614|[M614.json](M614.json)，原 series.py 重新导出的精确区间|两种势、两条射线的 H、主元、W 和能量系数。逐阶核对线性方程、可逆性和余项，低阶差的区间含零不能代替等式。|
|M636、M637、M638|[七点固定版本](../../EXTERNAL.md)，[M636 并行验收](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50294043190)及 [M637、M638 共享输入](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50303343572)|已有独立证明或真实上游定理可用。七点 audit7 通过。八点库作业与此处无关。|
|M712|[M712.xz](M712.xz)，999639 个结点及次数段右端点|按指令跳过分裂结点的试算。幂比较计算行数由 5590601 降至 2089115。|
|M714|[seven_a/proof.tree](../../论文全文/cert/mirror/seven_a/proof.tree) 已保存方向号|用原 main.cpp 的 --replay 分支。0 分裂，其余字符由 symbols 解码。两组共 319690 个结点。|
|M715|[M715.xz](M715.xz)，两域共 2318934 个结点|给出各可行符号组合的方向，或普通方向表索引。|
|M721|[M721.xz](M721.xz)，12396 个结点|另有开头 20 个固定小块；正负半区和所有必验尾项均保留。|
|M723|[独立数据与详细说明](../m723/README.md)|沿用 18 边支撑、45 个存储块；第 6 类叶只验至 63 次。|
|M728|[M728.xz](M728.xz)，170410 个结点|参数由 compare.cpp 的 par 表给定。含原程序第 4 次辅助检查，正式命题从第 5 次起。|
|M729|[分卷索引](M729.json)，531992 个比较叶，5638692 段，9445469 条割|角域，沿用 narrow.tree。|
|M730|[分卷索引](M730.json)，1513982 个比较叶，15448506 段，22578584 条割|直角坐标两域。优先看 [#870](https://github.com/Phat-137/spherical-configuration-ecology-I/pull/870) 的 237 个分区替代方案，无须另验整树。|
|M732|[分卷索引](M732.json)，1526500 个通过的三维速度，361629 次待分裂标记|低端含边界。另见 [#869](https://github.com/Phat-137/spherical-configuration-ecology-I/pull/869) 的 408 个有效盒方案。|
|M733|[分卷索引](M733.json)，8664866 个通过的三维速度，1977276 次待分裂标记|区域 I、II 顺序连接，第三域另证。|

## 直接读取

在 `formal/witnesses` 下执行。大文件在[见证下载页](https://github.com/Phat-137/spherical-configuration-ecology-I/releases/tag/mirror-witnesses)，只取所需的题。分卷按原始字节流切分，卷边界可能截断一条记录。下载程序核对每卷压缩前后的 SHA-256 并按顺序拼接，目标文件须尚不存在。

```sh
python chunks.py 729 get M729.bin
python grid.py check grid.bin
```

### M729、M730

用 `readers.bands(open("M729.bin","rb"))` 顺序读取每个比较叶，返回五维高度向量、网格上下标及次数段。每段为 (a,b,p,cuts)，每条割为 (乘子,β分子,斜率分子,q)。沿用 [M723 的支撑与组合公式](../m723/README.md)，但这里 **16 组边的重数为前四个 1、后十二个 2**。高度向量分母为 2⁴⁶，β 和斜率分母为 2⁴⁰，q 分母为 2ᵖ。网格从 0 起，共 128100 个根式上界，不能混用 M723 从 17 起的表。两题都先读 (64,0) 尾段，之后覆盖 5 到 63。高度提示为 1 时 M729 取系数 1.4，M730 取 4，均以 0.055 截断。

先核对顶层树，M729 在深度 34 暂存子盒，M730 在深度 16 暂存。然后按 pending 顺序逐棵读取带零填充的子树。M730 先 Lower 再 Upper。只有比较叶消耗支撑记录。每条割由给定参数和盒界重建，再验非负组合。两题 C++ 全树回读的 LP 和试探次数均为零。

### M732、M733

`readers.directions(open("M733.bin","rb"))` 返回三个精确有理数或 None。按原树 G/S/V 处理几何排除、分裂和驻点叶。在 V 叶中，先验三个坐标顶点，然后按原符号循环依次读 (a,u)、(u,v)、(v,a)，固定这个顺序以免依赖 C++ 实参求值次序。读到 None 只表示该边不作为已证边使用。按 triang 的最长未证边二分，新点 d 依次验 (d,d)、(d,a)、(d,b)、(d,c)，其余沿用父层。三边都通过才能终止。

对给定速度 p 检验每个分量绝对值小于 20。用边的两个端点算六项二次 Bernstein 系数，再加后三列与 p 的内积，逐行证明严格正。坐标依赖及区间半径必须一并代入，不能仅验中心值。两题回读均未调用 solve。文件为小端序，标签 0 表示 None，1–6 表示每个分量占 m 字节，解码为 (整数 − 2^(8m−1)) / 2^(8m−6)，8 表示三个精确 binary64 值。

### M712、M715、M721、M728

用 Python 的 `lzma.decompress` 读取对应 xz，得到连续字节码。每结点先读一个字节，0 表示按原程序分裂。根盒顺序、切分轴、左右次序均见 [routes.py](routes.py) 引用的原程序。

- M712 正值为 test 的成功分支号。8 号从 n=3 开始，若斜率非负则证明尾段并结束，否则再读一字节 last，核对允许的范围及两端严格不等式，下一段从 last+1 开始。12 次处仍要换截断。先上半盒再下半盒。
- M715 的 1 表示几何或角向直接判据。大于等于 10 表示 opts 的零基索引加 10。2 表示按 sp、sy 各自负号在前的顺序，对每个可能的符号组合各读一个字节，指向原 T 析取式中从 1 开始的选项。不可行的组合不读字节。先下半盒再上半盒。
- M721 的 1 表示通过，2 表示排除；M728 的 1 表示 certify 通过，按栈后进先出。两题补的是树，不改变叶内判据。

## 复核命令

下列命令只用于检查现成见证。C++ 复核使用 Zig 0.13 的 C++ 前端、断言开启、禁用浮点收缩。与原附件保持相同的舍入规则。运行成功不能替代实数题面的 Lean 证明。

```sh
# 将 715 换为 712、721 或 728 亦可
python routes.py 715 check.cpp
clang++ -std=c++20 -O2 -UNDEBUG -ffp-contract=off check.cpp -o check
python -c "import lzma,pathlib;pathlib.Path('route.bin').write_bytes(lzma.open('M715.xz').read())"
./check read route.bin

# M729 先按上文下载和解压网格。M730 换成 regions/cover.tree
(cd ../m723 && python generate.py ../witnesses/bands.cpp 729)
clang++ -std=c++17 -O2 -UNDEBUG -ffp-contract=off bands.cpp -o bands
./bands --check ../../论文全文/cert/mirror/angles/narrow.tree verify M729.bin grid.bin

# M733 同理换成 regions/force.tree
python chunks.py 732 get M732.bin
python variation.py 732 variation.cpp
clang++ -std=c++17 -O2 -UNDEBUG -ffp-contract=off variation.cpp -o variation
./variation --check ../../论文全文/cert/mirror/stationary/check.tree read M732.bin
```

维护者需要再生成时，路线程序和变分程序的 read 换为 write，割平面程序的 verify 换为 export 并去掉最后的网格参数。用 chunks.py 的 pack 生成分卷。M614.json 来自原 series.py 的 series.json。原始证书和题面均未替换。

[Lean 实测与排期估算](timing.md)
