# Shorter time periods on a single spatial shape

27 December 2026 (New York) · Conditional proof for review · [Corrected lag calculation](WILSON_BRIDGE_GRADIENT.md#2-the-two-reversals) · [Clock variance](WILSON_CLOCK_VARIANCE.md) · [Triangular comparison](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison) · [Finite lists of clocks](WILSON_FINITE_CLOCKS.md)

## 1. A sufficient condition

Use the common reference, rectangular extraction, pressure, field approximation and reconstruction hypotheses of [the earlier three-shape criterion §1](WILSON_CONSTANT_THRESHOLD.md#1-statement). Every rectangle in the comparison has the bare coefficient of the reference at that cutoff. All sectors of the ordinary transfer are retained.

Let $P_j=2^jP_0$, with $P_0$ above the reference. One spatial side length at each $j$ suffices, with all three sides equal. Here is the complete list of geometries on which a new covariance bound is required, for all sufficiently large $j$:
$$
      \boxed{\qquad
        (P_j,P_j,P_j),\qquad P_j/(256j)\le w\le P_j .
                   \qquad}                                       \tag{1}
$$
Thus no test needs a time period longer than the side of the cube. On the ring of time period $s$ ticks with $16\mid s$ use
$$
      D_s=\sup_{|f|\le1,\ f=f^{\rm op}}
        \operatorname{Cov}\big(f(X_0,X_{s/4}),f(X_{s/2},X_{3s/4})\big),
$$
with the full spatial cuts, real readings, gauge invariant on both cuts separately. Use the mesh lower limit of $D_s$ at the specified physical lengths, written $D(w)$. The supremum precedes that limit. A sufficient **open** hypothesis for a positive selected mass gap is
$$
                    \boxed{\displaystyle D(w)\le10^{-20}.}        \tag{2}
$$
A dense subset together with $w=P_j$ is enough, or one can use [the finite grid](WILSON_FINITE_CLOCKS.md). Away from the exact cube, the readings can also be required to be invariant under simultaneous spatial symmetries preserving the transfer. In fact it suffices to have (2) up to $4P_j/5$ and at the exact cube just
$
       \liminf_{\rm mesh}\sup_{f=\pm1}\operatorname{Cov}
                        (f(X_0),f(X_{s/2}))\le .002               \tag{2a}
$
with gauge-invariant signs. This follows from (2) there by testing the mean of the signs of the two records and using nonnegative cross terms. The proof uses a separate estimate for each period. There is no required uniformity in the mesh at different physical sizes.

The argument uses a pressure estimate from **one short side** and a single integrated curvature estimate. In particular the loss at the earliest time can be charged to a rectangle four sizes earlier. There is no separate hypothesis about the rate of decay of the one-period thermodynamic pressure.

## 2. A pressure estimate with one short side

Write $F$ for the limiting log partition above bulk and $p_r$ for pressure per four-volume above bulk with $r$ finite sides. Use A6 and A69–76 as in [the triangular comparison (2)](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison). Set
$$
   P=P_j,\quad \ell_j=(128j)^{-1},\quad
   X_j=F(P,P,P,P),\quad c_j=P^4 p_3(P,P,P),
$$
$$
   G_j(t)=F(tP,P,P,P)=t c_j+Y_j(t),\qquad
                     Z_j=G_j(\ell_j).
$$
Here $Z_j$ is a **log** partition and $Y_j(t)$ is the thermal log trace in Perron units at time $tP$. The functions and constants are nonnegative, $Y_j$ is decreasing and convex. For $u\ge1$,
$$
     P^4p_3(uP,uP,uP)\le 3\ell_j Z_j/u^2 .                         \tag{3}
$$
Indeed, applying the triangular estimate to one of the $r$ equal finite lengths at each $r=3,2,1$ gives
$$
 p_r(uP,\ldots,uP)
 \le (\ell_j/u)^2 p_r(\ell_j P,uP,\ldots,uP)
                             +p_{r-1}(uP,\ldots,uP).
$$
Each short-side term is at most $p_4(\ell_j P,P,P,P)=Z_j/(\ell_j P^4)$ by monotonicity, and $p_0=0$. This does not apply the triangular estimate at $r=4$.

Consequently
$$
     c_j\le3\ell_j Z_j,\qquad X_{j+1}\le X_j+18\ell_j Z_j,\qquad
                    G_j(1/2)\le X_{j-1}+7c_{j-1}.                 \tag{4}
$$
For the second bound integrate the diagonal upper derivative $4u^3P^4p_3(uP,uP,uP)$ from 1 to 2, using (3). For the last bound start at the $P/2$ cube and increase three sides to $P$. In each direction the derivative of $F$ is at most the product of the other lengths times their three-period pressure. That pressure is at most its initial value. The increase in four-volume is $7(P/2)^4$.

## 3. Integrate the curvature once with a linear weight

Abbreviate $\ell=\ell_j$, $Y=Y_j$ and $a=4\cdot10^{-7}$. For $\ell\le t\le3/4$ the [thermal variance bound (1)](WILSON_CLOCK_VARIANCE.md#1-thermal-notation-and-statement) gives
$$
       0\le t^2Y''(t)\le a[1+Y(t/8)-Y(2t)].                       \tag{5}
$$
The required window around each $tP$ fits in (1), and all earlier times needed in the proof are eventually above the reference. There is room in $a$ for the factor four in the finite grid version. The [one-anchor estimate](WILSON_ANCHORED_REVERSAL.md) is an alternative local bound, and is unnecessary for (5).

Taylor expansion of $G_j$ backward from $3/4$ to $\ell$, using the secant from $1/2$ to $3/4$ as a lower bound on its final derivative, gives
$$
 Z_j\le 3G_j(1/2)+\int_{\ell}^{3/4} tY''(t)\,dt .
$$
Here the coefficient of $G_j(3/4)$ is nonpositive for $\ell\le1/2$ and $G_j''=Y''$. Since $b(x)=-Y'(x)$ is nonnegative and decreasing,
$$
    Y(t/8)-Y(2t)\le2t b(t/8),\qquad
     \int_{\ell}^{3/4} tY''(t)\,dt
                  \le a\log(1/\ell)+16aY(\ell/8).                  \tag{6}
$$
This is why the decrement in (5) is useful. Replacing it by an upper bound for the earlier trace everywhere could multiply the propagated error by a growing logarithm.

For $j\ge8$ the time length $\ell P/8$ is at least $\ell_{j-4}P_{j-4}$, since $P_{j-4}=P/16$ and $\ell_{j-4}/\ell_j\le2$. Compare pressures per four-volume on the two boxes. Their volume ratio is $2^{16}\ell_j/(8\ell_{j-4})\le8192$. Thus $Y(\ell/8)\le8192 Z_{j-4}$. Combining (4)–(6),
$$
    \boxed{\displaystyle
    Z_j\le 3 X_{j-1}+21c_{j-1}
                     +a\log(128j)+2^{17}a Z_{j-4}.}               \tag{7}
$$
The coefficient of the old log partition is less than $0.053$.

## 4. Growth and finding one useful size

Choose $j_0\ge20$ large enough for the comparisons and covariance hypothesis. Put
$$
       R_j=R_*+\log(128j)+\max_{0\le k\le j} X_k
$$
where $R_*\ge1$ dominates the four $Z_k$ preceding $j_0$. These finite numbers are bounded using the reference if the start of the hypothesis is uniform. We claim $Z_j\le4R_j$. Indeed (7) and $c_{j-1}\le3\ell_{j-1}Z_{j-1}$ give the induction since
$$
     3+\frac{252}{128\cdot19}+a+4\cdot2^{17}a<4 .
$$
Equation (4) gives
$$
    R_{j+1}\le (1+9/(16j))R_j+1/j.
$$
Adding $16/9$ to both $R$ terms absorbs the additive term. Iteration and $\log(1+x)\le x$ show
$$
           R_j=O(j^{9/16}),\qquad c_j=O(j^{-7/16}).               \tag{8}
$$

The last inequality of (4) bounds the thermal decrement on the spatial cube:
$$
  0\le Y_j(1/2)-Y_j(1)
        \le X_{j-1}-X_j+7c_{j-1}+\tfrac12 c_j .                   \tag{9}
$$
Its average on $J\le j<2J$ is $O(J^{-7/16})$, since $X_{2J-1}\ge0$ and $X_{J-1}=O(J^{9/16})$. Choose a size with decrement no greater than that average. It is enough for this decrement to be at most $0.020$.

Indeed, apply [the cosine estimate (1)](WILSON_CUT_COSINES.md#1-the-ratio-test) at the exact cube, with (2a). This gives
$$
       1-e^{-Y_j(1)}\le .020+.001\pi,\qquad Y_j(1)<.024 .
$$
Thus $2Y_j(1/2)-Y_j(1)<.064<-\log(.9369)$. This is the negative log purity at the **same** spatial size. Put $2n$ ticks on the spatial cube with $2n/D_{\rm fine}\to P_j$. By trace convergence with slack the [purity criterion (1)](WILSON_ENTROPY_SEED.md#1-results) gives a rate at least $1/(60n)$ on all sufficiently large volumes, on sufficiently fine meshes. Hence under the [field and reconstruction assumptions](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion) the selected gap is at least $1/(30P_j)$. With uniform data one can use the largest $P_j$ in the finite interval for a uniform lower rate.

This is a sufficient condition. It does not estimate the actual covariances in (2). In particular convergence of a few cut observables, or of empirical values of the covariance on a coarse box, would not supply (2).
