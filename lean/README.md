# 定理 3.1 和多变量消极点的 Lean 证明

[独立英文稿](../output/pdf/extensions.pdf) · [主定理](SAC/Theorem31.lean) · [消极点](SAC/Connected.lean) · [核验记录](verification.txt) · [无项目缓存重建记录](verification-clean.txt) · [复现脚本](verify_lean.py)

Antigravity 的 Gemini Neon High 编写并调试了证明。项目使用 Lean 4.37.1 和固定版本的 mathlib。这里的 SAC 是项目命名空间，证明不依赖合成算术上同调公理。原稿与独立稿的定理 3.1 编号一致。

## 主陈述

设 \(A\) 是实对称矩阵，非零支撑图连通，\(B\) 是实半正定矩阵。令 \(M=\operatorname{diag}(z)-A\)，\(p=\det M\)，\(q=\operatorname{tr}(B\operatorname{adj}M)\)，\(F=tp-q\)，\(v_i=(\operatorname{adj}M)e_i\)。任取坐标 \(i\)。

- [RayleighF.lean](SAC/RayleighF.lean) 的 `rayleighF` 在 \(z_i\) 方向加入一个形式变量，用两个一元多项式环分别对 \(t\) 和该方向求导，再在给定的点求值。由此得到 \(\Delta_{ti}F=F_tF_i-FF_{ti}=q p_i-p q_i\)。[Delta.lean](SAC/Delta.lean) 证明它等于 \(v_i^TBv_i\)。
- [Theorem31.lean](SAC/Theorem31.lean) 的 `SAC.theorem_3_1` 从上述假设出发给出恰有 \(\operatorname{rank} B\) 项的平方和。对任意 \(m\) 项实多项式平方和，它又给出一个 \(m\times n\) 实矩阵 \(R\)，证明 \(B=R^TR\)、\(\operatorname{rank}B\le m\)，并在多项式环中逐项证明 \(g_j=(Rv_i)_j\)。允许 \(B=0\) 和空平方和。
- `SAC.rayleigh_sos_length` 把最少项数直接写成自然数集合上的 `IsLeast`。平方和的定义要求对所有 \(t,z\) 取值相等。每个输入 \(g_j\) 都可以含 \(t\)，且不预设次数或线性。支撑连通条件采用非零矩阵元关系的自反传递闭包，允许对角元非零，不影响连通性。
- [GramUnique.lean](SAC/GramUnique.lean) 的 `SAC.gram_coefficients` 把上述分解的每个单项式 Gram 条目写成仅依赖 \(B\) 和 \(v_i\) 的式子。新版论文补充的抽象 Gram 矩阵唯一性还用到正半定矩阵分解与单项式基的对应。项目分别证明系数公式和分解，没有单列一个量化任意基的唯一性定理。

## 引理 2.3 怎样进入 Lean

在 [ChartData.lean](SAC/ChartData.lean) 中令
\[
 T(x)=\prod_j x_j,\qquad
 W_i(x)=\operatorname{adj}(\operatorname{diag}(Ax)-\operatorname{diag}(x) A)_{ii}.
\]
在原稿的泛型核向量上 \(W_i=T x_i k(x)\)。原稿含 \(k(x)\) 的分式可清成以坐标单项式乘 \(W_i^d\) 为分母的形式。Lean 直接证明这个清分母版本。

[Connected.lean](SAC/Connected.lean) 的 `SAC.connected_pole_removal` 允许任意自然数指数。若在一个稠密子集上有 \(|P(x)|\le g(x)|Q(x)|\)，其中 \(g\) 连续且 \(Q=(\prod_j x_j^{e_j})W_i^d\)，则 \(Q\mid P\)。它从对称性和连通性推出需要的切片条件。一般次数与平方和有两条独立的插值证明路径。

| 步骤 | 入口 | 验证的内容 |
|---|---|---|
| 核向量代入 | [CofSupport](SAC/CofSupport.lean)、[KernelAdj](SAC/KernelAdj.lean)、[ChartDense](SAC/ChartDense.lean) | 对角和支撑边上的非零余子式沿路径传播。保留第 \(i\) 个自由坐标的参数化具有足够大的像。 |
| 实根与切片 | [Pencil](SAC/Pencil.lean)、[PencilData](SAC/PencilData.lean)、[TreeIdentity](SAC/TreeIdentity.lean)、[TreeSplit](SAC/TreeSplit.lean)、[SignBox](SAC/SignBox.lean) | 实对称矩阵束的半正定斜率保证行列式多项式分裂。每个方向可使用不同的符号区域。 |
| 任意次数 | [GeneralSlice](SAC/GeneralSlice.lean)、[Interpolation](SAC/Interpolation.lean)、[MultiPoles](SAC/MultiPoles.lean) | 从连续上界得到切片整除，再用清分母的拉格朗日插值证明多变量整除。 |
| 平方和 | [UnivarSOS](SAC/UnivarSOS.lean)、[SliceExtend](SAC/SliceExtend.lean)、[Box](SAC/Box.lean)、[MultiSOS](SAC/MultiSOS.lean) | 逐个消去实线性因子，排除最高次项抵消，再用三点恒等式和逐坐标插值返回多变量。 |
| 最小秩 | [Radial](SAC/Radial.lean)、[PSD](SAC/PSD.lean)、[ChartRank](SAC/ChartRank.lean)、[ExtraVar](SAC/ExtraVar.lean) | 径向线性化、恰好以秩为行数的分解，以及去掉平方项中的额外变量。 |

## 范围与复现

英文稿定理 1.1、2.1、4.1、4.2、5.3 及其余应用尚未端到端形式化。原稿的 SAC 不变量和原始文献也没有纳入形式化。此前的 [Theta](SAC/Theta.lean)、[Gram](SAC/Gram.lean) 和 [PathMix](SAC/PathMix.lean) 等例子继续保留，分别对应原稿和 [行列式平均补充稿](../output/pdf/bordered.pdf)。

本轮项目含 31 个证明模块、81 条导出的定理或引理。已用 Lean 内核重放本项目模块，逐条检查导出声明的公理依赖，允许的集合为 `propext`、`Classical.choice` 和 `Quot.sound`。第二次在没有项目构建产物的独立目录从源文件编译，仅复用锁定版本的依赖和 Lean 工具链，内核重放及公理审计也已通过。未重放整个 mathlib。数字包括中间步骤，不能理解为 81 个独立研究结果。

## 环境和复现

- 本机为 Apple Silicon。elan 4.5.0 位于 ~/.elan/bin，默认工具链为 Lean 4.37.1。Lake 与工具链一起安装。当前项目通过 [lean-toolchain](lean-toolchain) 锁定 Lean。
- mathlib v4.37.1 锁定在 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf。其余依赖见 [lake-manifest.json](lake-manifest.json)。已下载当前证明需要的编译缓存。压缩包不含本机工具链和 .lake 缓存。
- 在本目录执行下列命令。首次在另一台已有 elan 的电脑上运行可加 --fetch 获取所需的 mathlib 缓存。已部署的本机直接运行第二条即可。

~~~sh
python3 verify_lean.py --fetch
python3 verify_lean.py
~~~

程序调用 lake build，再通过 lake env leanchecker -v SAC 让 Lean 内核从各模块的导入环境重放本项目声明。它还从入口 [SAC.lean](SAC.lean) 重新导入并逐条执行 #print axioms，核对 81 条导出声明的依赖是否只含 propext、Classical.choice、Quot.sound。输出末尾列出源文件和版本锁的 SHA-256。程序只需 Python 标准库。内核重放使用同一 Lean 工具链，未对整个 mathlib 从零重放，也未使用第三方独立内核。

纸笔稿的有限算例可在上一级目录执行下列命令，需 Python 3.10+ 和 SymPy 1.14。

~~~sh
python3 -B verify.py
python3 -B verify_bordered.py
python3 -B verify_extensions.py
~~~
