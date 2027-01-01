# The conditional Gram matrix of the regular posterior velocity

27 December 2026 · Proof for review · [Continuity equation](WILSON_POSTERIOR_CONTINUITY.md) · [Local comparison](WILSON_LOCALIZED_RELAXATION.md) · [Flat norm](WILSON_TRANSVERSE_VELOCITY.md)

## 1. One extra power after averaging

Use the [velocity decomposition](WILSON_POSTERIOR_CONTINUITY.md#1-statement) on the true law with arbitrary deterministic retained list $F$. Write $A$ and $B$ for the matrices with entries $A_{ev}$ and $B^{\rm reg}_{ev}$ in that result, in orthonormal frames. Include each scalar direction separately. For every fixed finite $q\ge1$ the following hold with polynomials $P$ in $N$ independent of $b\ge P$ and of all periods. There are indicators $J_e(D)$ with $\Pr(J_e=1)\le e^{-b/P}$ such that
$$
  |\mathbb E_{\nu_D} B_{ev}|+
        \mathbb E_{\nu_D}|B_{ev}|^2
       \le P e^{-d(e,v)/P}\left(\frac1b+J_e\right).                 \tag{1}
$$
In particular the first conditional moment has order $1/b$ in $L^q(D)$, even though the absolute first moment of the fluctuation bound is of order $1/\sqrt b$.

Take $J_e$ to indicate failure of the following sufficient test. Every cell in the radius-$2b$ neighborhood of $e$ is clean for $n$ steps in the sense of [the finite propagation estimate](WILSON_LOCALIZED_RELAXATION.md#1-finite-propagation-and-coupling). The probability bound follows by (1) there, with a larger polynomial. Under the comparison posterior $\nu_D^\circ$, for every $D$ the **cut** logs $x_i$ of [the compact construction](WILSON_POSTERIOR_CONTINUITY.md#2-regular-field-on-the-compact-product) satisfy
$$
            |\mathbb E x_i|+\mathbb E|x_i|^2\le P/b .                \tag{2}
$$
The second bound follows from the comparison tails. For the first use the uniform [local expansion](WILSON_PROTECTED_ACTION.md#2-marked-expansions) at order zero on this single smooth cut log, whose value at the stationary center vanishes. Equivalently the scaled log identity from integration by parts with constant test has a leading zero and remainder $O(P/\sqrt b)$. The cutoff equals the log on its smaller chart and costs exponentially little under the comparison posterior. Thus (2) holds also under $\nu_D$ for indices within distance $b$ of $e$ when $J_e=0$, by [the comparison (4)](WILSON_LOCALIZED_RELAXATION.md#2-local-laws-and-a-local-score) on the individual stencils. For the other indices use boundedness.

On the good chart at $e$ the entry $B_{ev}$ is a smooth function of the cut $x$ with derivative bounds of every fixed order $k\le2$ of the form
$$
        P e^{-\operatorname{diam}(v,e,j_1,\ldots,j_k)/P}
$$
and value at zero at most $(P/b)e^{-d(e,v)/P}$. This function may be extended in $x_e$ on the bounded box, for instance using a smooth multiplier restricting the differential of the exponential to its regular region. Outside that local chart, the actual compact entry and the extension are bounded by $P e^{-d(e,v)/P}$, and the probability of leaving the chart is at most $e^{-b/P}$ when $J_e=0$, by the same comparison and local exponential tail. Other links may be anywhere, since their only appearance is through $x$. Take Taylor's formula through the linear term, with second derivative remainder along the segment from zero. Use (2) in the linear term and Cauchy in the quadratic one. For indices beyond distance $b$ the exponentially small coefficients pay for the crude bound. The constant and linear terms and the absolute mean of the remainder then give (1) for the mean. The first derivative estimate and (2) give the same order for the second moment. On $J_e=1$ just use the uniform bound.

## 2. Comparison of positive matrices

Let $C=A+B$, temporarily omitting the measurable residual of the continuity equation. Multiply each row by $1-J_e$ and call the result $C_g$. Then
$$
             \mathbb E_{\nu_D}(C_g^* C_g)
                     \preceq A^* A+(P/b) I                         \tag{3}
$$
for every $D$ where the preceding conditional estimates hold. Indeed the $A$-only term is at most $A^* A$ in positive order. Entries with one $B$ use the first moment in (1), and the term with two $B$'s uses the second moment and Cauchy. The row and column sums in the difference from the $A$-only term are at most $P/b$ by the exponential factors and a fixed number of shell sums. The same proof holds with $A$ replaced by any data-dependent matrix with the same deterministic localization bound, provided the same replacement is made in $C$.

For $h=(\nabla_e f)_{e\in I}$ use (3) on deterministic output vectors and Cauchy in $\nu_D$. For example
$$
   \left|\mathbb E_{\nu_D} C_g^*h\right|^2
                  \le \left(\|A\|_{\rm op}^2+P/b\right)
                                         \mathbb E_{\nu_D}|h|^2 .    \tag{4}
$$
The omitted regular rows satisfy
$$
  \left|\mathbb E_{\nu_D} (C-C_g)^* h\right|^2
              \le P\sum_e J_e \mathbb E_{\nu_D}|h_e|^2
$$
by the uniform absolute row and column bounds. The $Y$ contribution obeys [the residual estimate (3)](WILSON_POSTERIOR_CONTINUITY.md#1-statement) summed over output links. Apply the squared triangle inequality with factors $1+1/b$ and $1+b$ to (4) and the residual contributions. The factors of $b$ in the latter are absorbed by their exponentially small norms. For a reading independent of the output this gives
$$
 \mathbb E\big|\nabla_V\mathbb E[f\mid D]\big|^2
 \le\mathbb E\!\left[(\|A(D)\|_{\rm op}^2+P/b)|\nabla_I f|^2\right]
            + e^{-b/P}\sum_{e\in I}\|\ |\nabla_e f|\ \|_{2(P+1)}^2 .  \tag{5}
$$
Take just the $V$ columns of $A$ for this assertion. One can use an arbitrary subset of the columns and $f$ independent of the corresponding data. The polynomial absorbs $\|A\|_{\rm op}^2/b$ when expanding the leading factor.

This isolates a deterministic question about the geometry of the stationary interpolation. The bound $\|A\|_{\rm op}\le P$ on the tree section does not give the physically expected scaling. In a gauge-invariant reading one can change its representative by infinitesimal gauge transformations, an important freedom at this step.
