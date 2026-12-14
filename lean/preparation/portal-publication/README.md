# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A purely combinatorial proof of Kumar’s Gaussian binomial identity

## Original statement

    Consider the Ferrers diagrams in a rectangle of height $n-k$ and width $k$, given by weakly decreasing row lengths padded with zeros. A decorated partition consists of a partition $\lambda=(s=\lambda_1\ge\cdots\ge\lambda_\ell>0)$ of $n+1$ together with one Ferrers diagram $D_i$ for each adjacent pair $(c,d)=(\lambda_i,\lambda_{i+1})$, where $\lambda_{\ell+1}=0$. The diagram $D_i$ has at most $c-d$ rows of length at most $s-c$.
    
    Exhibit a bijection sending each input diagram $B$ to a decorated partition of weight equal to its area:
    $$|B|=\sum_{i=1}^{\ell}\bigl(|D_i|+(s-\lambda_i)\lambda_{i+1}\bigr).$$
    Here $|D|$ is the number of cells of a diagram. The final pair $(\lambda_\ell,0)$ contributes its decoration and has offset zero.
    
    The corresponding weight enumeration gives Kumar’s equation (1.5) at every prime $p$:
    $$G_p(n,k)=\sum_{\lambda}\prod_{i=1}^{\ell}p^{(s-\lambda_i)\lambda_{i+1}}\,G_p(s-\lambda_{i+1},s-\lambda_i),$$
    where the sum is over the partitions just described and
    $$G_p(a,b)=\frac{\prod_{j=0}^{b-1}(p^{a-j}-1)}{\prod_{j=0}^{b-1}(p^{j+1}-1)}\qquad (0\le b\le a).$$
    The quotient uses the empty product convention and is defined to be zero for $b>a$.

## Source or original work

    C P Anil Kumar, A combinatorial identity for the p-binomial coefficient based on abelian groups, arXiv:1912.10725v2 (21 September 2020), printed pp. 5–6.

## Definitions and assumptions

    Let $n,k\in\mathbb{N}$ satisfy $k\le n$ and set $s=k+1$. In the Gaussian quotient identity, $p\in\mathbb{N}$ is prime and the quotients are evaluated in $\mathbb{Q}$.

## Source attribution

Authors: C P Anil Kumar

Location: Printed p. 6, paragraph after Example 1.11, asking for a purely combinatorial proof of Theorem 1.10 and equation (1.5) on p. 5.

C P Anil Kumar posed the proof-method question and proved the prime-valued identity by counting finite abelian groups. Trureturing subsequently supplied a direct weight-preserving Ferrers diagram bijection and the Gaussian quotient identity in the cited fixed Lean declaration.

Previous manuscript commit: `f14a6b3ae6ec95589f17cf1f10831c513a3cd1af`

## 中文题名

库马尔高斯二项式恒等式的纯组合证明

## 中文题面

考虑高为 $n-k$、宽为 $k$ 的矩形内的费雷尔图。各行长度弱递减，缺少的行用零补齐。带装饰的分拆由 $n+1$ 的一个分拆 $\lambda=(s=\lambda_1\ge\cdots\ge\lambda_\ell>0)$ 和每对相邻部件 $(c,d)=(\lambda_i,\lambda_{i+1})$ 所配的一个费雷尔图 $D_i$ 组成。约定 $\lambda_{\ell+1}=0$。图 $D_i$ 最多有 $c-d$ 行，每行长度最多为 $s-c$。

构造一个双射，使输入图 $B$ 的面积等于其对应的带装饰分拆的权重。
$$|B|=\sum_{i=1}^{\ell}\bigl(|D_i|+(s-\lambda_i)\lambda_{i+1}\bigr).$$
其中 $|D|$ 表示图的格子数。最后一对 $(\lambda_\ell,0)$ 所配的图也计入权重，该对的偏移量为零。

由此按权重计数，在每个素数 $p$ 处得到库马尔的等式（1.5）。
$$G_p(n,k)=\sum_{\lambda}\prod_{i=1}^{\ell}p^{(s-\lambda_i)\lambda_{i+1}}\,G_p(s-\lambda_{i+1},s-\lambda_i),$$
其中求和遍及上述分拆，且
$$G_p(a,b)=\frac{\prod_{j=0}^{b-1}(p^{a-j}-1)}{\prod_{j=0}^{b-1}(p^{j+1}-1)}\qquad (0\le b\le a).$$
空乘积取一。当 $b>a$ 时，约定商式的值为零。

## 中文假设

设 $n,k\in\mathbb{N}$，且 $k\le n$，记 $s=k+1$。在高斯二项式商式的等式中，$p\in\mathbb{N}$ 为素数，商式在 $\mathbb{Q}$ 中求值。

## 中文来源说明

C P Anil Kumar，基于阿贝尔群的高斯二项式系数组合恒等式，arXiv:1912.10725v2（2020 年 9 月 21 日），印刷页码第 5 至 6 页。
