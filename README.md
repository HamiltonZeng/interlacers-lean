# Interlacers and one-element extensions of real determinantal polynomials

[最新论文 PDF](output/pdf/extensions.pdf) · [LaTeX 源稿](extensions.tex) · [定理 3.1 的 Lean 证明](lean/SAC/Theorem31.lean) · [查新与审阅笔记](review.md)

## 定理 5.5、6.1 与推论 6.6

修订稿给出二元拟阵自由扩张的半平面性质判据，以及乘子只含旧变量时半正定矩阵束的最小阶数。推论 6.3 计算任意一组旧变量的次数下界。命题 6.4、6.5 与推论 6.6 把单切片上的压缩结论推广到多变量仿射表示。详见[文献记录](prior-art.md)和 [English verification guide](verification.md)。

- 在仓库根目录运行 `python3 verify_revision.py`，需要 Python 3.12、SymPy 1.14 和 NetworkX 3.6。检查 539 张图、11 组矩阵配置的 260 个子集、297 组三点恒等式及 414 个极化等式。[精确计算结果](revision-checks.txt)
- 先进入 lean 目录按下方说明验证原项目，再回到仓库根目录运行 `python3 verify_revision_lean.py`。脚本在临时目录重新编译 31 个补充模块并调用 Lean 内核重放。[75 项公理检查及重放记录](revision-lean.txt)

### 形式化范围

- **定理 5.5 的图论部分**。[vectors_iff_deletion](lean/Revision/CutVectors.lean) 证明存在总和为零、每个极小割一岸之和长度为一的顶点向量，当且仅当二顶点删除矩阵半正定。两岸连通和剩余分量均按无向可达性定义。网络细分要求删去所选边后图连通。[直和的稳定性](lean/Revision/Products.lean) 在非零和正比例缩放前提下单独证明。从一般二元拟阵归约到网络、生成多项式展开及稳定性与割方程的联系仍依赖论文。
- **命题 6.4、6.5**。[单切片最小性](lean/Revision/Attainment.lean) 给出构造、最小阶数和压缩。[部分取倒数后的压缩](lean/Revision/Universal.lean) 对所有坐标同时成立，假设容许表示存在。
- **推论 6.6**。[frame_minimum](lean/Revision/Global.lean) 从基为单位阵、二部支撑连通的配置和非零半正定提升矩阵出发，验证最小阶数、统一压缩与同阶正交等价。[分块恒等式](lean/Revision/SchurLift.lean)、[跨切片比较](lean/Revision/Configurations.lean)和[上下界](lean/Revision/FrameSize.lean)均进入最终证明。容许乘子为正象限上只依赖旧变量的任意函数。定理 6.1 的去环、基变换、乘子多项式化和次数结论依赖论文。

## 协作入口

- 修改论文请以 `extensions.tex` 为准。`interlacers.tex` 是保留 SAC 背景的早期版本，`bordered.tex` 是补充稿。
- [Lean 项目](lean/README.md) 包含定理 3.1 和多变量消极点的证明。第 4、5 节的拟阵与图应用仍需人工复核。
- 安装 elan 和 Python 3 后，在仓库根目录执行以下命令。首次运行会获取锁定的工具链和依赖缓存。

```sh
cd lean
python3 verify_lean.py --fetch
```

要复核独立稿第 5 节的图例，请使用 Python 3.10+ 和 SymPy 1.14，在仓库根目录运行 `python3 verify_extensions.py`。

---

## 首版研究记录 · 三个环分别过关，为什么放在一起就失败了？

2026 年 12 月 28 日 · 合成算术上同调相关选题 · 研究初稿，尚未投稿

[英文论文 PDF](output/pdf/interlacers.pdf) · [LaTeX 源稿](interlacers.tex) · [精确检查记录](verification.txt) · [判据工具](screen.py)

**最新进展**　[修订英文稿，共 17 页](output/pdf/extensions.pdf) · [LaTeX](extensions.tex) · [查新与投稿判断](review.md) · [Lean 复核范围](lean/README.md) · [内核复核记录](lean/verification.txt) · [图例精确检查](extensions-checks.txt) · [行列式平均问题补充稿](output/pdf/bordered.pdf)

原稿定理 3.1 和引理 2.3 的清分母版本已在本机通过 Lean。独立稿第 4、5 节改为拟阵与图应用，保留前 3 节的原编号。原稿仍可用于查阅 SAC 方向。下文保留首版研究记录。

**判断**　值得进入独立审稿。最有希望的主结果是定理 1.1 和 3.1。前者刻画一族行列式的所有交错多项式，后者给出一个平方和表示究竟最少需要几项。它们的证明可以脱离合成算术上同调（SAC）单独阅读。与 SAC 关系最紧密的是第 6 节，那里从原手稿的差分和惯性条件推出一个重建公式。现有查新不足以宣称首创，也还没有获得独立专家对证明的确认。

## 三分钟读懂这个反例

画两个端点，连接它们的三条路径各经过一个不同的中间点，得到完全二分图 $K_{2,3}$。每两条路径围成一个四边形，共有三个四边形。把每条边的能量设为 1。

单独拿出一个四边形，它的匹配多项式允许加一个常数 $\delta$。要让新多项式保持实稳定，这个常数必须落在 $[-2,2]$，区间里的值也都可行。这里的实稳定是指所有变量同时取虚部为正的复数时，多项式不会为零。单环区间已见 [Helminen 的预印本，第 6 节](https://hexagonmath.org/pdf/2612.10132v1)。

**问题在于不同的环共享路径。** 令三个环的修正量都等于 $3/2$，每一个都严格落在允许区间里。用 $c_{ij}=-\delta_{ij}/2$ 把三项填进矩阵，得到

$$
C=\begin{pmatrix}1&-3/4&-3/4\\-3/4&1&-3/4\\-3/4&-3/4&1\end{pmatrix}.
$$

它不可能是三个单位向量的内积矩阵。假如存在这样的向量，它们相加后的长度平方就等于 $\mathbf 1^TC\mathbf 1=-3/2$。也能直接检验多项式。未修正的图有 6 条边和 6 组双边匹配。把所有变量都设为 $s$，得到

$$
s^5-6s^3+6s+3\cdot \frac32s=s\left((s^2-3)^2+\frac32\right).
$$

括号里的因子在实轴上恒正，五次多项式只有一个实根。这个构造否定了“每个环单独满足区间条件就够了”。它没有证明任何真实的算术对象会取到这组三个数。

## 从选题到论文

| 问题 | 草稿给出的结果 | 假设与位置 |
|---|---|---|
| 多个环共享一个顶点，如何同时检验修正量？ | 删去该点后若为森林，每个剩余连通分量对应一张相关矩阵。所有矩阵半正定恰好给出稳定解，连多重仿射性都能推出。 | 定理 4.1。输入为满足森林差分的实多项式。真实 SAC 是否总满足实稳定仍待证明。 |
| 如果不假设实稳定，还能算出什么？ | 奇环可用一条边两端的允许量控制误差。偶环可用相邻两条边的允许量给零宽度时的中间上同调长度作上下界。 | 命题 5.1。以 SAC I 的原始定义与差分为前提。三角形特例已由 Helminen 给出。 |
| 三条路径换为 $k$ 条两边长路径，能减少求值次数吗？ | 已知能量和固定的一组正分支宽度，只需 $\binom{k}{2}$ 个归一化二阶上同调长度，就能重建整个锚定长方体的角点值以及端点宽度的依赖。 | 定理 6.1。依赖 SAC I 对切割后图表的惯性论证。只从一个长方体的角点不能推出内部函数必定等于插值多项式。 |
| 这个办法能否离开图论，应用于受约束的行列式？ | 对包含全部对角矩阵的实对称矩阵线性空间，每个定向交错多项式都来自一个半正定矩阵。连通情形，指定 Rayleigh 差的最小平方项数就是该矩阵的秩。 | 定理 1.1、2.1、3.1。证明只用代数、矩阵和有理函数。 |

### 真正需要检查的证明步骤

所谓交错，就是沿 $X+sI$ 看行列式的根，在相邻两根之间放进次数少一的多项式的根，允许相等。Kummer、Plaumann 和 Vinzant 已证明半正定矩阵 $B$ 给出这样的多项式 $\operatorname{tr}(B\,\operatorname{adj}X)$，并刻画了纯对角和整个实对称空间两端的情形。草稿追问中间的线性空间会不会多出无法如此表示的交错多项式。

固定实对称 $A$，令 $M(z)=\operatorname{diag}z-A$。对没有零分量的实向量 $x$，设置 $z_i=(Ax)_i/x_i$，就有 $M(z)x=0$。若支撑图连通，一般位置下 $\operatorname{adj}M=k(x)xx^T$。交错保证 $q/\det M$ 沿对角平移的留数非负，且总和固定，于是

$$0\le q(z(x))/k(x)\le m\|x\|^2.$$

有界性本身不足以说明有理函数是多项式。关键在引理 2.3。逐个固定变量以外的坐标，选一个开集，使删去该坐标的矩阵沿这一个变量变化时，斜率矩阵半正定。这样分母的所有可能零点都在实轴上，有界性才足以把极点逐一去掉。再由齐次性得到二次型。第 3 节利用最短路径的余子式和全局有界性，证明 $B$ 不会随非对角参数改变。

独立审稿最值得集中在三个地方。

1. 引理 2.2 和 2.3 中，实开集上的代入能否检测全部有理因子，特别是边有不同符号、斜率矩阵奇异时。
2. 定理 1.1 中，最短路径上多个边权成比例时，分母重因子的消去是否成立。
3. 定理 6.1 中，原手稿第 109–110 页的切割图表惯性与第 111 页的差分公式是否对选定的每个正体积长方体同时适用。草稿明确使用有效的一元切割，未对一般带符号切割直接套用正性。

## 读了哪些材料

- [SAC I 原稿 PDF](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf) 共 441 页。这次精读第 67–69、108–111 页的有关部分，核对了定义 11.2、11.5、定理 13.17 和其证明后的差分公式。原稿明确留下三角形常数项未定的问题。此稿没有确定该常数，也没有验证整个 SAC 理论或 BSD。
- [Helminen，Cycle Traces and Hyperbolicity](https://hexagonmath.org/pdf/2612.10132v1) 的定理 6.1 和命题 7.1 是最直接的比较对象。前者解决单环，后者给三角形允许量界。随后的多环相容问题是本稿切入点。
- [Kummer、Plaumann、Vinzant，Hyperbolic polynomials, interlacers, and sums of squares](https://arxiv.org/pdf/1212.6696) 的命题 4.1 与例 6.1、6.2 界定了行列式部分的已知范围。已知的充分性和两个端点不能作为本稿的新意。
- [Al Ahmadieh、Vinzant，Determinantal representations and the image of the principal minor map](https://arxiv.org/pdf/2205.05267) 的定理 5.6 给出 Hermitian 平方判据。这里关心指定一个 Rayleigh 差所需的精确平方项数，涵盖一般秩。
- 另浏览了 [SAC II](https://github.com/openai/math/tree/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026)、[SAC III](https://github.com/openai/math/tree/main/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026) 和 [Li 的谱恢复预印本](https://www.alphaxiv.org/abs/2612.sampling-spectral-recovery-arithmetic-cohomology) 的摘要。谱恢复已有专门工作，比较定理与周期方向需要更多理论输入，这次优先处理可以独立验算的部分。

查新截至 2026 年 12 月 28 日。围绕 interlacer cone、restricted determinant、diagonal、adjugate、Rayleigh differences、matching polynomial、cycle corrections 等做了英文网页和论文检索。所查资料里尚未找到完全相同的一般陈述。以其他术语出现的等价定理和未被索引的同期手稿仍是重复风险。现阶段应按候选结果处理。

## 复现与复用

在本目录下使用 Python 3.10 或更高版本和 SymPy 1.14。编译 PDF 可用 Tectonic，已有 PDF 可以直接打开。

~~~sh
python3 -B verify.py
python3 -B screen.py example.json
tectonic -X compile interlacers.tex --outdir output/pdf
~~~

[verify.py](verify.py) 用精确算术检查 1 至 4 个顶点的全部 75 个带标号简单图支撑，每种支撑取一组有符号权重。还检查了 167 条 Rayleigh 恒等式、三张图的 132 条删点恒等式、长度 3 至 14 的 24 个环展开、7 组形式角点表的 508 个等式，以及判据工具与主子式法的 343 组对照。重建检查把部分角点值当作独立符号，检验的是代数推论。没有生成或测量真实的上同调对象，首版未做 Lean 形式化。后续已形式化其中一些关键步骤，明细见 [Lean 报告](lean/README.md)。

[screen.py](screen.py) 是可复用的判据。把 [example.json](example.json) 里的 A、B 填成两个端点到各分支的**能量**，b 填成正分支宽度。h 的每一项是两个端点及所选两个分支的宽度归零后，其他分支保持在 b 时的二阶上同调长度除以 $\lambda$。编号从 1 起，分数用字符串。程序检查有理矩阵 $DCD$，其中 $D_{ii}=\sqrt{A_iB_i}$，全程不需要浮点容差。若失败，它会输出使二次型为负的向量。通过只表示该角点插值实稳定。

样例中单位能量、单位分支宽度给出 $c_{ij}=1-h_{ij}/2$。固定 $h_{12}=h_{13}=7/2$，允许的 $h_{23}$ 恰为 $[0,7/4]$，原文件故意取 $7/2$ 来触发拒绝。这里的 $h$ 与上文的环修正量相差 2。样例是构造输入。

### 首版分工记录

使用了本机 Antigravity 的 Gemini Neon (High)。公开多路径问题的独立推导在 8 分钟后超时。另一次公开文献问答给出了概述，关键例号由本地对原文核实。自动审批因未公开研究内容可能被发送给外部模型，拒绝了发送新证明草稿的请求。该草稿未交给 Neon 评审。证明与代码由本次会话在本地组织、推导和检查，尚无第三方背书。

### 第二轮分工记录

经授权，Neon High 已编写 5 个 Lean 模块，并运行部分编译检查。完整项目在本机经 Lake 构建和 Lean 内核重放，另对公理依赖逐条审计。该复核覆盖列出的局部结论，尚未对整篇论文进行形式化。

### 第三轮分工记录

Antigravity Neon High 继续完成多变量整除、连通支撑到核向量参数化的证明，以及从实际 Rayleigh 差到精确平方和长度的完整证明。现在有 31 个 Lean 模块，共 81 条导出的定理和引理。本机已执行构建、内核重放和公理检查。独立论文增加了拟阵可表示性和图上的等权判据。详见 [审阅意见](review.md)、[主定理源码](lean/SAC/Theorem31.lean) 与 [检查记录](lean/verification.txt)。
