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
