# A simultaneous derivative estimate in spatial plaquette variables

27 December 2026 · Proof for review · [Local recovery](WILSON_LOCAL_JACOBIAN_TRANSFER.md) · [Circle moments](WILSON_CIRCLE_REVERSE_MOMENTS.md) · [Prediction](WILSON_PLAQUETTE_PREDICTION_COST.md)

## 1. Result

Use the Wilson setting of [the local estimate](WILSON_LOCAL_JACOBIAN_TRANSFER.md#1-statement). In a spatial slice take the scalar variables $t_f=(1+b)(1-\operatorname{Re}U_f)$ on all spatial plaquettes $f\in\mathcal F$. Write $\mathcal O$ for all spacetime links outside the slice, including time links. For any polynomial $F$ in those variables of total scalar degree at most $m\ge1$, put
$$
       g=F(t),\qquad \mathcal V(g)=\mathbb E\operatorname{Var}(g\mid\mathcal O),
       \qquad s_j=2-\frac{j}{2m^2}\quad(0\le j\le m).
$$
For every $1\le j\le m$,
$$
  \boxed{\displaystyle
  \sum_{f_1,\ldots,f_j\in\mathcal F}
    \left\|(\partial_{f_1}\cdots\partial_{f_j}F)(t)\right\|_{s_j,\pi}^2
                      \le [C(1+m)]^{C j}\mathcal V(g).}              \tag{1}
$$
The sum includes arbitrary repetitions, and all norms are in the actual slice probability. There is no factor depending on $b$, the spatial volume or the number of plaquettes used. Each derivative differentiates the **formal scalar polynomial before evaluation**. In particular the estimate at $j=m$ detects the ordinary top coefficients separately.

## 2. One step with a small change of exponent

Use any scalar polynomial $G$ of degree at most $m$ and $v=G(t)$. Assign each face $f$ to a particular one of its vertices $x(f)$, for example the base of the two positive edges. By [local recovery (2) and (6)](WILSON_LOCAL_JACOBIAN_TRANSFER.md), for $p=s_{j-1}$, $q=s_j$,
$$
 \sum_{f\in\mathcal F}\|(\partial_f G)(t)\|_q^2
       \le [C(1+m)]^C h^2\sum_{f\in\mathcal F}\||\nabla_{x(f)}v|\|_p^2,
              \qquad h=(1+b)^{-1/2}.                               \tag{2}
$$
In fact $1/(1/q-1/p)=2m^2pq\le8m^2$. Each link belongs to the stars at its two ends and each end has at most twelve assigned faces. For $p\le2$ the right side sum of norms is at most $24\||\nabla v|\|_p^2$. Indeed Minkowski applied to the list of $p$-th powers with sequence norm $\ell^{2/p}$ gives
$$
        \left(\sum_\ell\|Y_\ell\|_p^2\right)^{1/2}
           \le\left\|\left(\sum_\ell|Y_\ell|^2\right)^{1/2}\right\|_p .
$$
This placement of the spatial sum permits summation before any loss depending on the volume.

Use (2) first with $j=1$ and $G=F$. The link polynomial $g$ has total degree at most $4m$. By [the one-slice variance inequality](WILSON_PREDICTABLE_SLICE_GRADIENTS.md#1-statement), its full gradient satisfies
$$
   h^2\|\nabla g\|_2^2
        \le 27 h^2[6b+(4m+2\sqrt{48mb})^2]\,\mathcal V(g)
        \le C(1+m)^2\mathcal V(g) .                                  \tag{3}
$$
This proves (1) at the first order. For the other steps apply [the reverse-moment gradient estimate (3)](WILSON_CIRCLE_REVERSE_MOMENTS.md#4-gradient-for-the-original-wilson-marginal) to $v$ at $p=s_{j-1}$. Since $2-p\le1/(2m)$ and the total link degree is at most $4m$,
$$
              h\,\||\nabla v|\|_p\le C(1+m)\|v\|_p .                  \tag{4}
$$
Apply (2) and (4) to each $G=\partial_{f_1}\cdots\partial_{f_{j-1}}F$, sum over these indices and iterate. This proves (1).

## 3. A coefficient consequence

If $F(t)=\sum_\alpha c_\alpha t^\alpha$ has degree at most $m$, (1) at order $m$ reads
$$
                m!\sum_{|\alpha|=m}\alpha! |c_\alpha|^2
                           \le [C(1+m)]^{Cm}\mathcal V(g) .          \tag{5}
$$
Indeed each of the $m!/\alpha!$ orders yields $\alpha!c_\alpha$. In particular the spatial scalar face variables satisfy no nonzero polynomial relation in the indicated tori. If a polynomial vanishes almost surely, take its highest order in (5) and descend, including the constant. The real statement also follows from the full-rank local variations, but (5) supplies a quantitative estimate in the conditional variance.

The same argument for $j<m$ gives the norms of all Taylor coefficients of order $j$ centered at the **random** list $t$. Controlling these lower coefficients at the sampled center avoids a large change of basis to a deterministic configuration.
