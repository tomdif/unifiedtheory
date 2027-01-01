# Matching local errors for variance and successive gradients

27 December 2026 · Proof for review · [Local variation](WILSON_LOCAL_READING_ERRORS.md) · [Leading variance bound](WILSON_SHARP_POSTERIOR_GAP.md) · [Weighted gradients](WILSON_SUCCESSIVE_GRADIENT_COSTS.md)

## 1. Conditional variance without a high gradient moment

Take $0\le i<s$ in the [sampled stack](WILSON_LOCAL_READING_ERRORS.md#1-actual-probabilities-and-local-variation) with $N=2^s$, any periodic fine lengths divisible by $N$, no extra retained links, and a smooth gauge-invariant reading at level $i$. Write $\mathcal E_{i,q}(f)=\sum_e\|\,|\nabla_e f|\,\|_{L^q(\mu_i)}^2$. For a polynomial $P$ in $N$ and $b\ge P$,
$$
 \boxed{\displaystyle
 \mathbb E\operatorname{Var}(f(U^i)\mid V)
  \le (P/b)\mathcal E_{i,2}(f)
       +e^{-b/P}\min\{\mathcal E_{i,2(P+1)}(f),\mathcal V_{i,P}(f)\}.}   \tag{1}
$$
The gradient alternative is [the sharp posterior estimate (2)](WILSON_SHARP_POSTERIOR_GAP.md#1-result). The section gradient uses the free links at level $i$, bounded by the full original one in the gauge-invariant case. Here we prove the local alternative.

Suppose a positive measure on two sampled histories in the simultaneous section has marginals each dominated by the actual joint law on one history, total mass $m$, and both level-$i$ arrays agree outside $B(x,r)$. Then
$$
                  \int |f(U)-f(U')|^2\le 4m^{1/2} d_{x,r}(f)^2 .     \tag{2}
$$
Subtract a common gauge-invariant exterior approximant on the two sides. Use the squared triangle inequality, Cauchy and domination of both marginals to bound each side by the fourth moment on the original level-$i$ law. Take the infimum. As in the local estimate we suppress the level in the two evaluations of $f$.

Use [the proof by smoothing §§2–3](WILSON_SHARP_POSTERIOR_GAP.md#2-smoothing-the-variance), including its coupling with finite propagation up to $n\in[b,2b]$ steps of the true block operator $K$. For each component $C$ of size $k$ the restricted pair in (5) there has mass at most
$$
                 \min(\Pr(E_C),\,P k(n+1)^4 e^{-b/P}).
$$
It satisfies the domination in (2) and agrees outside a ball about any chosen site $x$ of its starting tile with radius $r_k=\lceil P_0(1+k+b)\rceil$. Indeed each step spreads disagreements at most polynomially far, and the original component and the forward transformation support have diameter at most $P_0(1+k)$ after an increase of this polynomial.

Use (2) on that pair. Its cost is bounded by
$$
                P(k+1)(b+1)^2 e^{-b/P}\Pr(E_C)^{1/4}
                                           d_{x,r_k}(f)^2 .
$$
For each starting tile, at most $(2+D_*)^{2k}$ connected sets of size $k$ can occur, with probability at most $e^{-A_0 k}$ for $k\ge2$ and $A_0>100(1+\log(2+D_*))$. Thus after averaging and summing (5) there, we have
$$
       \mathbb E\operatorname{Var}(K^n f\mid V)
         \le P(b+1)^2 e^{-b/P}
                   \sum_x\sum_{k\ge1}e^{-c k}d_{x,r_k}(f)^2 ,
$$
where $x$ ranges over final cells. We may take $P_0\ge1$. Choosing $P_1$ sufficiently large gives $r_k/P_1\le b/(4P)+ck/2+C$. The radii are distinct as $k$ varies for fixed $b$. Absorbing prefactors, this bounds the smoothed variance by $e^{-b/P_2}\mathcal V_{i,P_2}(f)$ for some polynomial $P_2$.

Apply the spectral splitting in §3 of that proof with $\lambda=1/(16 P_2)$. The factor $e^{2\lambda n}$ consumes at most a quarter of the exponential rate. For the remaining update form, use the restricted block gradient estimate there and (2) on every exceptional pair in the raw redraw. These pairs have mass at most $e^{-b/P_3}$, the same domination, and agree outside one block of polynomial side. For each fixed translation the blocks are disjoint, hence representatives can be chosen with at most polynomial multiplicity per cell. A ball of radius $P_4$ suffices about each representative, and this term in (1) of [the local estimate](WILSON_LOCAL_READING_ERRORS.md#1-actual-probabilities-and-local-variation) has weight at least $e^{-1}$ after increasing its polynomial. The leading gradient coefficient is polynomial times $1/b$, since the spectral splitting uses $1/(1-e^{-\lambda})\le C P_2$. Sum and average as in the original proof. This proves (1).

## 2. Weighted gradients

For precision $\alpha=12$, take exactly the consecutive metrics $\mathfrak E_i,\mathfrak D_s$ of [the weighted theorem (1)](WILSON_SUCCESSIVE_GRADIENT_COSTS.md#1-statement-including-a-bounded-reading-version). With $n_*=2^{s-i}$ and $H=\mathbb E[f\mid V]$ one has
$$
 \boxed{\displaystyle
   \mathfrak E_s(H)+\tfrac1{80}\mathfrak D_s(H)
     \le (n_*^2+P/b)\mathfrak E_i(f)
       +e^{-b/P}\min\{\mathcal E_{i,2(P+1)}(f),\mathcal V_{i,P}(f)\}.} \tag{3}
$$
Use the proof of the weighted theorem through its estimate (9) of the conditional transport and the duality with $a=W_s\nabla H$. In its §4 replace the last estimates of the two errors as follows,
$$
  b\,\mathbb E|\mathcal Y|^2\le e^{-b/P}\mathcal V_{i,P}(f),\qquad
   \sum_v\mathbb E q_v|a_v|^2\le
                  \sup_v\|q_v\|_3\sum_v\|\,|a_v|\,\|_3^2
                          \le e^{-b/P}\mathcal V_{i,P}(f).
$$
The first inequality uses [the residual bound (2)](WILSON_LOCAL_READING_ERRORS.md#1-actual-probabilities-and-local-variation). For the second, (6) of the weighted proof gives $\sup_v\|q_v\|_3\le e^{-b/P}$ after changing $P$, and $W_s$ has a deterministic exponential envelope with bounded row and column sums, so the first line of the same local bound applies with a constant. Polynomial powers of $b$ are absorbed as usual. This proves the local alternative in (3). The other alternative is the weighted theorem itself.

The new terms measure variability of $f$ at its actual law. Neither estimate asserts an error of order $e^{-b/P}$ times its ordinary variance for all readings. A reading with order-one size on an exceptional event can have much smaller variance than its squared fourth norm. The depth constraint also remains.
