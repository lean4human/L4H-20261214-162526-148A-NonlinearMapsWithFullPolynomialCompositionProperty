# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nonlinear maps with the polynomial composition property for every constant coefficient

## Original statement

    Does there exist a family $(\gamma_j)_{j\ge 0}$ of local shift-invariant maps on $V$ with at least one nonlinear member such that, for every $j,s\ge 0$, every $\alpha_0,\ldots,\alpha_s\in\mathbb F_2$, and every $x\in V$, the following identity holds?
    
    $$
    \gamma_j\!\left(\sum_{i=0}^{s}\alpha_i\gamma_i(x)\right)
      =\sum_{i=0}^{s}\alpha_i\gamma_{i+j}(x).
    $$
    
    The constant coefficient $\alpha_0$ may be either $0$ or $1$.

## Source or original work

    Björn Kriepke, Shift-invariant functions with the polynomial composition property, first arXiv version, 2026. Open Problem Three dot Sixteen on page twenty-six.

## Definitions and assumptions

    Let $V=\mathbb F_2^{\mathbb Z}$, the space of two-sided binary sequences with pointwise vector space operations. The left shift satisfies $(Sx)_t=x_{t+1}$. Each $\gamma_j\colon V\to V$ commutes with $S$. For each $j$ there are nonnegative integers $k,m$ such that $\gamma_j(x)_0$ depends only on the entries $x_{-k},\ldots,x_m$.
    
    A map is nonlinear over $\mathbb F_2$ if it fails additivity, so there are $x,y\in V$ with $\gamma_j(x+y)\ne\gamma_j(x)+\gamma_j(y)$.
