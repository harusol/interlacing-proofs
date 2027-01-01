# 多项式根的交错性

[English](README.md) · [Python 自动检查](https://github.com/harusol/interlacing-proofs/actions/workflows/checks.yml)

把两个多项式的实根分别染成红、蓝两色，再把它们从小到大排在数轴上。如果两种颜色能轮流出现，就称它们的根交错。这里允许相等的根按合适的顺序排列。这里的三篇笔记和一篇预印本研究了哪些操作会保留这种规律。

**预印本** · [均匀剖分完全交错性的有限判据](finite-test/) · [英文全文](finite-test/preprint.pdf) · [Lean 和 Python 附件](finite-test/S1/)

## 1. 交换相邻的两个数值，交错性会消失吗？

[SymCat 的左弱序问题](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#keyHStarRealRootedConjecture)有一个 29 阶反例。把排列里数值 19 和 20 的位置对调，得到一对相邻的左弱序元素。相应的两个分子多项式分别有 397 和 398 个互不相同的负实根。最左边两个根的顺序恰好反了，交错性因此失效。

这个例子可以推广到所有 $n\ge 29$。这里没有断言 29 是最小阶数。两条多项式各自都只有实根，因此单个多项式的实根性猜想仍然未决。

[排列、推导和整数验证](staircase/) · [Lean 主定理](staircase/lean/Combined/FiniteRoots.lean) · [原题讨论](https://github.com/PerAlexandersson/RealRooted/issues/1396)

## 2. 强交错性能推出完全交错性吗？

这两个术语有各自的数学定义。[Athanasiadis 和 Wagner 的论文第 6 节](https://arxiv.org/pdf/2404.12989v2#page=17)提出了两个相关问题。

- **问题 6.3** 的答案是肯定的。对任意正整数种颜色，彩色重心细分都具有完全交错性。Lean 证明了显式多项式对应的矩阵满足要求。把这些多项式与细分对应起来时，用到了[文献中的公式 (8) 和 (9)](https://arxiv.org/pdf/2003.13372#page=8)。
- **问题 6.4 后半问** 的答案是否定的。我们构造的四面体剖分有 30 个顶点、58 个小四面体，满足强交错性。但对应矩阵有一个四阶子式等于 **−232**，而且整个无限矩阵的一至三阶子式全部非负，所以恰好在第四阶首次失败。
- **问题 6.4 前半问** 有了[适用于任意维度的充要判据](finite-test/)。给定一个有 $n$ 个顶点的单形及其均匀剖分，只需检查无限矩阵中指定的 $2n$ 行、$n$ 列。这个有限矩阵还能确定负子式首次出现的阶数。对于四面体，若只问是否完全交错，检查八个指定子式就够了。

[证明与构造](subdivision/) · [八个子式](subdivision/tetrahedron.md) · [Lean 验证范围与命令](subdivision/lean/)

## 3. 沿边细分能保留强交错性吗？

[同一篇论文的问题 6.2](https://arxiv.org/pdf/2404.12989v2#page=16)从已经证明的二等分情形出发，问结论能否推广到任意整数 $r\ge 2$。答案是肯定的。第三篇给出了两种证明。Lean 验证了矩阵方法，证明对所有这样的 $r$，细分后仍然满足强交错性。形式化以文献中的几何与多项式对应公式为起点。这些公式本身的几何推导不在本次验证范围内。

[短证明](edgewise/) · [矩阵证明](edgewise/sections.md) · [Lean 主定理](edgewise/lean/proofs/Edgewise.lean) · [测试代码](edgewise/check.py)

第二篇和第三篇用到了同一个矩阵。[英文摘要](RESULTS.md)列出了各题的结论、验证范围及相关文献。

## 如何复算

在 Linux 或 macOS 上使用 Python 3.9 或更高版本，无需额外安装 Python 包。

```sh
git clone https://github.com/harusol/interlacing-proofs.git
cd interlacing-proofs
python3 -B check.py
```

以上命令会运行 11 项 Python 检查。若只想重建第二篇的反例，可以单独运行 `python3 -B subdivision/tetra.py`，查看输出末尾的 `"det":-232`。Lean 验证需要单独运行。[第一篇](staircase/README.md#lean-4)和[第二篇](subdivision/lean/README.md)使用 Lean 4.29.1。[第三篇](edgewise/lean/README.md)使用 Lean 4.36.0。第二篇验证 93 个模块，第三篇验证 23 个模块，其中 13 个与第二篇共用。预印本的[验证说明](finite-test/S1/)列出了 49 个模块的复验方法，部分几何证明沿用第二篇。

由 [harusol](https://github.com/harusol) 维护。研究、计算、形式化和写作使用了 OpenAI Codex，第二篇另有通过 Claude Code 使用的 GPT-6.3 Astra 参与。欢迎[指出问题或提供相关文献](https://github.com/harusol/interlacing-proofs/issues)。
