# 交错多项式和拟阵扩张的投稿判断

2026 年 12 月 28 日。审阅对象为 [独立英文稿](output/pdf/extensions.pdf) 与 [证明项目](lean/README.md)。这是一次文献排查和内部数学检查，尚未取得外部专家意见，也未投稿或发布。

## 我的判断

**值得按研究论文推进。优先送做稳定多项式或拟阵的研究者预审，随后考虑 Algebraic Combinatorics。** 最有说服力的组合是定理 1.1、3.1 和 4.2。前两条给出逆命题和最优化结论，第三条把解析性质转成一个明确的域可表示性问题。若删掉拟阵应用，矩阵版仍有独立价值，可以考虑 Electronic Journal of Linear Algebra。没有依据给录用概率。

| 结果 | 读者能带走的结论 | 对新颖性的判断 |
|---|---|---|
| 定理 1.1、2.1 | 从全部含对角矩阵的实对称矩阵空间的交错条件，反推出唯一的分块半正定矩阵。固定非对角部分时甚至允许最初的分子只有总次数上界。 | 旧文献含正向构造和两端特例。任意中间子空间的满射性值得主打。 |
| 定理 3.1 | 一条指定的 Rayleigh 差就给出精确平方和长度，任意分解都来自同一半正定矩阵的分解。 | 重要区别在于任意项数的下界与所有平方项的刚性。仅说有平方和或给出秩一、二构造价值较小。 |
| 定理 4.2 | 如果删去或收缩某个元素后是二元拟阵，则原拟阵有 WHPP 当且仅当能在有理数域表示。 | 最值得让拟阵专家核查的推论。基于旧的权重正规化，加上本文的提升及有理线性代数。 |
| 例 5.2、定理 5.3 | 已有不可赋增益的指定扩张无法靠正权重补救。等权自由扩张另有全路径长度判据。 | 是可复核的应用，建议保留。给定 Gram 矩阵后，三对角矩阵的计算本身很初等。 |
| 原 SAC 题目 | 研究动机来自森林公式和环修正。 | 正文不依赖 SAC，也不主张真实上同调不变量满足稳定性。原稿第 5、6 节需要单独核对其输入，建议暂作研究笔记。 |

## 原始文献对照

1. [Kummer、Plaumann、Vinzant，Hyperbolic polynomials, interlacers, and sums of squares](https://arxiv.org/pdf/1212.6696) 的命题 4.1 给出半正定矩阵产生交错多项式的方向，定理 4.2 提供平方和构造，例 6.1、6.2 涉及对角和全对称两端。本文反向证明的关键是沿核向量控制留数，再消去有理分母。不能把所有方向都称为新结果。
2. [Al Ahmadieh、Vinzant，Determinantal representations and the image of the principal minor map](https://arxiv.org/pdf/2205.05267) 的定理 5.6 在其规范化条件下用所有成对 Rayleigh 差的 Hermitian 平方刻画表示。本文固定连通的实对称核心，考察一条差的任意实多项式平方和分解，并求最短长度。
3. [Choe、Oxley、Sokal、Wagner，Homogeneous multivariate polynomials with the half-plane property](https://arxiv.org/pdf/math/0202034) 的定理 6.1 和 8.1 是系数同相及复表示构造的来源。第 4 节与例 11.4 已讨论主扩张及 \(M(K_4)\) 的自由扩张反例。不能把首次研究自由扩张稳定性当作卖点。
4. [Brändén、González D'León，On the half-plane property and the Tutte group of a matroid](https://arxiv.org/pdf/0906.1071) 的定理 1.4 处理整个拟阵已经二元的情形。定理 2.1、3.3 与命题 3.6 推出二元删去拟阵的正权重可用变量缩放正规化。新稿明确引用这些步骤。
5. [Kummer、Sawall，Three results related to the half-plane property of matroids](https://arxiv.org/pdf/2402.01272) 第 4 节同样讨论权重空间与弱半平面性质。它是投稿定位的直接近邻。
6. [Slilaty、Zaslavsky，Cobiased graphs](https://arxiv.org/pdf/2401.17616) 定理 3.1 与第 4.3 节给出例 5.2 的扩张及不可赋增益结论。本文对这一已有例子推出 WHPP 障碍，没有把例子归为自己的构造。

本轮检索覆盖公开网页和 arXiv 全文检索，关键词包括 interlacer cone、restricted determinant、Rayleigh difference、Gram uniqueness、single-element extension、binary deletion、weak half-plane property、cobiased graph、free extension 及 theta graph。没有定位到完全相同的一般定理。这无法排除用不同语言发表的等价结果、尚未收录的新预印本或未公开稿件。未对 MathSciNet 和 zbMATH 做穷尽的引文追踪。

## 可能被审稿人追问的地方

- **泛型切片能否使用不同开集。** 每个坐标可用不同开集。先清分母，把该方向的插值恒等式延拓到全部基点，再在同一个分母非零的盒子内逐坐标插值。英文稿引理 2.3 已改写，避免把互素性在特殊化下不变当作默认事实。
- **非单射的矩阵参数化。** 定理 4.1 选择一组基列，沿其余实变量固定切片。最高齐次部分确定迹，最短路系数逐步强迫矩阵常值。这一步同时处理表示中重复列、零列和线性相关的秩一矩阵。
- **实的平方和如何给出有理表示。** 仅要求保留基的支撑。零系数给出有理解空间，正系数排除其中有限个真子空间。最终有理向量一般不会恢复原权重。这一点是定理 4.2 的边界。
- **不能混淆同一图上的不同扩张。** 例 5.2 给指定三条零割，定理 5.3 的自由扩张要求每条割的权重均为一。二者在 \(K_{2,4}\) 上有不同答案。
- **形式化与优先权。** 当前 [Lean 复核记录](lean/verification.txt) 覆盖的具体陈述见 [说明](lean/README.md)。论文的其余部分仍需逐行人工核实。

## 独立有限检查

[脚本](verify_extensions.py) 从图直接枚举双侧连通的割，对每个长度元组核对所有割方程及系数矩阵秩，再用有理数行列式检验惯性和秩。130 组中有 81 组 Schur 补为正，9 组为零，40 组为负。还从图重建了例 5.2 的 93 个基，在 8649 个有序基对上检查了交换公理，并核对迫使第四个零割出现的线性关系。见 [结果](extensions-checks.txt)。这些是对推导的检查，不能替代一般证明。

## 投稿路线

[Algebraic Combinatorics 的范围](https://alco.centre-mersenne.org/)适合同时包含实代数、矩阵和拟阵结果的版本。[其期刊政策](https://alco.centre-mersenne.org/page/journal-policy_en/)要求作者自行检查 AI 辅助获得的论证。本文的研究思路、英文写作和形式化均有生成式工具参与。投稿前需要具名研究者能够独立解释并承担整篇文章的责任，尤其是尚未形式化的定理 1.1 和 4.2。矩阵版另可考虑 [Electronic Journal of Linear Algebra](https://journals.uwyo.edu/index.php/ela/about)。GitHub 适合随文提供代码、固定的工具链版本和复现记录。当前未在 GitHub 公开发布，也未向期刊投稿。
