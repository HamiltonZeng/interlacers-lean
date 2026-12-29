# 定理 5.5、6.1 的文献定位与待核查问题

核查日期为 2026 年 12 月 29 日。编号对应 PR #1。检索包括公开网页、arXiv 和 Hexagon。尚无 MathSciNet 与 zbMATH 全库引文追踪，以下属于投稿前优先权初查。

## 定理 5.5

检索词包括 free extension / free coextension / principal extension / truncation、basis generating polynomial、half-plane property / real stability、series-parallel matroid、bond、two-forest 和 quadratic form on circuits。先找操作，再找等价的图论表述。

- [Choe、Oxley、Sokal、Wagner，例 4.2 与 11.4](https://arxiv.org/pdf/math/0202034) 已讨论图拟阵的自由扩张。例 4.2 的 nice 条件失败和例 11.4 的半平面性质失败是两个不同判断。稿件中四个向量的反证是对已有障碍的短证明。
- [Brylawski 的刻画，见 Oxley 1987 导言](https://www.math.lsu.edu/~oxley/o_87.pdf) 已把无 M(K₄) 子式的连通二元拟阵化为串并联网络。定理 5.5 借此选择图表示。
- [Kummer、Sert](https://arxiv.org/abs/2111.09610) 已分类不超过八个元素的拟阵，并讨论九元素案例。这一规模按拟阵基集计数。复现脚本中的七顶点上限按图的顶点计数，两者需要分开比较。
- [Slilaty、Zaslavsky §4.3](https://arxiv.org/pdf/2401.17616) 的指定零割是例 5.2 的来源。自由扩张对每个极小割要求相同的系数。

本轮没有找到将所有二元输入的等权自由扩张判定明确写成“排除 M(K₄) 后，对每个网络使用式 (6) 的二顶点删除矩阵”的已有定理。候选贡献是这个矩阵的闭式、细分更新以及把不定解排除在稳定权重之外的唯一性论证。建议审稿时交叉核查对偶串并联图中所有简单圈具有相同平方长度的二次型文献。

## 定理 6.1

检索词包括 definite determinantal multiplier、compression by boundary kernels、first derivative relaxation of the PSD cone、minimal positive pencil realization、Bessmertnyi long resolvent、Agler decomposition、Gram uniqueness 和 rank-one update。

- [Saunderson，定理 1](https://arxiv.org/pdf/1707.09150) 在无迹实对称矩阵空间上使用二次型 tr(HXH)。当提升矩阵可正规化为单位阵时，对 diag(X,w) 取 H=diag(S,−tr S)，立刻得到 tr(SXS)+w(tr S)²。这给出满秩情形已有构造的来源。将其行列式写成所需乘积还用到稿件中的行列式引理与不可约性。
- [Kummer，定理 5.5](https://arxiv.org/pdf/2008.13452) 及 [Sra，引理 4.1](https://hexagonmath.org/pdf/2611.00117v1) 使用系数张成空间或边界核对矩阵束作压缩。压缩技术本身已有先例。
- [Bessmertnyi](https://arxiv.org/abs/2111.14216) 提供多元 Pick 函数的预解式与正核背景。此处具体使用 h/p 与常向量 b 的标量表示，变量交换，系数实对称且半正定。

本轮没有定位到同时给出一般秩下精确最小阶数、任意容许表示中存在统一正交压缩、等号时合同唯一性的旧文。最值得继续检索的是在其他术语下给出相同下界的实现理论文献。推论 6.3 将单变量下界推广到所有子集。若子集的列空间维数为 t，与 V 的列空间交维数为 j，则对应系数和的秩至少为 ts−j(j−1)/2。该计算来自对称双线性型在两个子空间上的限制。论文将它作为统一压缩的推论，逐变量界和纯幂乘子的最小指数随之得到。

适用范围必须保留。行支撑连通，提升秩为正，线性束齐次，乘子只依赖旧变量，且所有系数实对称半正定。扩大到含新增变量的乘子后，新增矩阵可以有更高秩，证明中从标量留数到多项式向量的步骤需要重做。结果只比较规定形式的多项式恒等表示，不能直接套到只要求定义相同凸锥的任意线性矩阵不等式上。
