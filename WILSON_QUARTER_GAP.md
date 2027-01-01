# A square-tube condition with a decreasing lower bound

23 December 2026 AST · Conditional research proof for review · [Complex secant proof](WILSON_SECTOR_SECANT.md) · [Earlier square test](WILSON_SQUARE_GAP.md) · [Thermal estimate](WILSON_BULK_TRACE.md) · [Real-period extraction](WILSON_SYM27_TERMINAL_TEST.md)

## 1. What this reduces

Consider **one** real rectangular table with the positive spectral, common bulk, reference pressure and comparison hypotheses of the earlier square test. In particular use the regularized determinant (GBR1188–91) and the comparison (A76). All gaps include every electric and neutral sector and count a repeated highest level as gap zero. Lengths in the statement are physical, in fixed units.

**Claim.** There is a finite $K$ depending on the reference data such that the following lower bound along any unbounded sequence of $r$ suffices for a uniform positive transfer gap at all sufficiently large spatial rectangles,
$$
 \boxed{\displaystyle
       \gamma(r,r,sr)\ge K\,r^{-1/4}
       \qquad\left(\tfrac14\le s\le K r^{5/4}(1+\log r)\right).}       \tag{1}
$$
In fact one sufficiently large successful $r$ suffices. The conclusion also holds on every sufficiently fine lattice of the extraction, with a common positive lower bound in physical units. A short-clock seed is obtained explicitly in §2. There is **no separate smallness assumption on $D_\infty$**, the limiting coefficient of the inverse-square one-period pressure. Its vanishing follows from success. The coefficient $K$ is existential and may be very large. A range with $s$ up to $r^{5/4+\sigma}$ and a gap $r^{-1/4+\sigma}$ for any fixed $\sigma>0$ suffices eventually as well.

Equivalently, if there is no uniform large-rectangle gap on this table, every sufficiently large cross section has at least one rectangle in (1) with an excitation below $K r^{-1/4}$. Conversely a uniform large-rectangle gap implies (1) for all sufficiently large $r$. This is a quantitative reduction of the infrared question. It supplies no dynamical estimate establishing (1) in the actual Wilson law. A proof for one extracted table would also require checking the other ingredients for the intended continuum theory and gauge group.

## 2. A version at a single scale

Write $U(t;X)$ for the excited trace in Perron units and $Y=\log(1+U)$. Use
$$
  P=1+Y(r/8;r,r,r),\quad Q\ge Q_*,\quad
  B=C_B(1+P/Q)\,[1+\log(1+P/Q)].
$$
Here $C_B$ is a sufficiently large numerical constant, and the pressure reference range must extend below $r/32$. For absolute $c_*,c>0$, $Q_*<\infty$, it suffices that
$$
      P\le c_* Q^{8/3},\qquad
      r\,\gamma(r,r,sr)\ge Q\quad(1/4\le s\le11B).                  \tag{2}
$$
Then with $t=1+2P/Q$,
$$
 \begin{split}
     U(rt;2rt,2rt,2rt)&\le e^{-cQ},\\
     \gamma(X)&\ge cQ/(4rt)\qquad(\min_i X_i\ge2rt). 
 \end{split}                                                        \tag{3}
$$
One may choose a larger $B$ if the gap bound covers the larger interval. The improvement from $Q^2$ in the earlier test to $Q^{8/3}$ is what makes an input tending to zero possible.

### 2.1. The large-aspect bound

Use units of $r$ for the rest of §2, including rescaling pressures by $r^4$ and gaps by $r$. For $p_j$ the pressure above bulk with $j$ finite lengths and $F$ the log partition above bulk, set
$$
 \begin{split}
 D(s,v)&=F(1,1,s,v)-sv p_2(1,1)=v h(s)+Y(v;1,1,s),\\
 h(s)&=s[p_3(1,1,s)-p_2(1,1)] .
 \end{split}
$$
As in §2 of the earlier test, $h\ge0$ is nonincreasing and convex, $s h(s)$ is nonincreasing, $h(1/8)\le2P$ and $D(s,s)\le 2P+(P/2)\log s$ for $s\ge1$. In particular for $B\le s\le3B$,
$$
       Y(s/2;1,1,2s)\le4D(s/2,s/2)\le C P(1+\log s)\le Qs/4 .
$$
The last inequality follows uniformly for $P/Q\ge0$ by choosing $C_B$ large, since $1+\log(3B)\le C(1+\log C_B)[1+\log(1+P/Q)]$. Thus $U(s;1,1,2s)\le e^{-Qs/4}$ by the gap at $2s$. Exchanging the two readings gives
$$
 \begin{split}
    s h(s)&\le s[2h(s)-h(2s)]\\
           &=Y(s;1,1,2s)-Y(2s;1,1,s)\le e^{-Qs/4}
                                     \qquad(B\le s\le3B).           \tag{4}
 \end{split}
$$

### 2.2. Excluding a transition at a macroscopic aspect

We claim $h(1/4)\le\epsilon Q$ with $\epsilon=e^{-100}$. Otherwise take $s_0\in[1/4,B]$ with $h(s_0)=\epsilon Q$, which exists by (4) and continuity. In the units of [the transition lemma](WILSON_SECTOR_SECANT.md#4-a-lower-bound-on-the-earlier-pressure-required-for-a-transition) use
$$
       H(x)=h(s_0+x/Q)/Q,\qquad A=Q/8,\qquad T=QB.
$$
The gap in these units is at least one from $0$ through $10T$ by (2). The tail from $T$ to $2T$ has $H\le e^{-T/4}$ by (4). The left endpoint $s_0-1/8$ is at least $1/8$. Thus
$$
            M=1+H(-A)/A\le1+16P/Q^2.
$$
Since $P\le c_* Q^{8/3}$ and $T\ge Q$, the hypotheses on $A$ and $T$ in that lemma hold for sufficiently large $Q_*$. Its conclusion gives
$$
                 Q^2/64\le C_* (1+16P/Q^2)^3 .
$$
Dividing by $Q^2$ makes the right side at most $C_*(Q^{-2/3}+16c_*)^3$. First choose $c_*$ small and then $Q_*$ large. This is a contradiction. The proof uses no gap assumption at lengths to the left of $1/4$.

### 2.3. Recovering an absolute pressure and growing the box

Now apply [the vacuum-tail estimate](WILSON_VACUUM_TAIL.md) from $1/4$, with gap $Q$ and range $B$, to obtain $h(1/2)\le C Q e^{-c_1 Q}$. For $p_*=p_3(1,1,1/2)$ the two uses of (A76) in §3 of the earlier test give
$$
 p_2(1,1)\le\tfrac14 p_2(1/2,1)+\tfrac34 p_1(1)
       \le (7/16)p_*,\qquad
 p_3(1,1,1)\le p_*\le (32/9)h(1/2).
$$
This controls the entire vacuum slope after restoring the planar term. The gap at the cube gives $U(t;1,1,1)\le e^{P-Q(t-1/8)}\le e^{-Qt/2}$. Increase the three spatial lengths to $2t$ at that clock. The derivative in each length of $F$ is bounded above by its limiting slope, at most the product of the other lengths times $p_3(1,1,1)$ by monotonicity. Consequently
$$
   Y(t;2t,2t,2t)\le F(t,2t,2t,2t)
       \le e^{-Qt/2}+8t^4 C' Q e^{-c_1 Q}.
$$
Here $t\le1+2c_*Q^{5/3}$. Absorb this polynomial and convert $Y$ to $U$, proving the first line of (3) for a smaller $c>0$.

At a clock $v$, grow each still active side from $2v$ to at most $4v$ or stop it at its target. The permutation comparison in §4 of the earlier test gives a cost at most $4^3$ in $Y$. Doubling the clock squares the weights, so $U_{\rm next}\le2^{14}U_{\rm old}^2$ for $U_{\rm old}\le2^{-14}$. Iteration and the large-clock limit after the targets are reached give the second line of (3), restoring units and reserving a fixed factor in the exponent. At each original cutoff round $rt$ to the nearest mesh clock and take sides **twice that rounded clock**. Fixed-geometry convergence gives $U\le e^{-cQ/2}$ there eventually. The same iteration at that cutoff covers all integer targets above these rounded lengths. No simultaneous mesh and infinite-volume convergence rate is used.

## 3. Eliminating the short trace input

By (1) of [the thermal estimate](WILSON_BULK_TRACE.md), at $t=r/8$, $P\le1+(35/4) C_0 r^2$, where $C_0$ depends only on a reference pressure. Take $Q=K_0 r^{3/4}$ with $K_0$ large enough to ensure the first inequality in (2). This gives $B\le C' r^{5/4}(1+\log r)$ for large $r$. Choosing $K\ge\max(K_0,11C')$ in (1) supplies (2). A successful seed in (3) implies $D_\infty=0$ by §5 of [the earlier square test](WILSON_SQUARE_GAP.md). At no step was smallness of the reference coefficient compared with a putative positive limiting gap required.

This argument uses the ordered real-period spectra including their integer multiplicities. Macroscopic pressure convexity and Laplace positivity on their own do not supply the determinant or the sector in (4) of the secant proof. A rate on the right side of (1) still has to be proved, including the neutral channel.
