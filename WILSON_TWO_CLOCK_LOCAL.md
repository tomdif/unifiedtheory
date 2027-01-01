# From two ordinary partition functions to a local gap on four-cubes

26 December 2026 · Proof for review · [Projected version](WILSON_POLYNOMIAL_INVARIANT_TEST.md) · [Product matrices](WILSON_PRODUCT_RANK.md) · [Straight spatial isolation](WILSON_MOMENTUM_PARALLELOGRAM.md#3-an-isolated-mark) · [First cone](WILSON_MOMENTUM_UPPER.md)

## 1. Statement

Use ordinary isotropic $SU(2)$ Wilson integrals on periodic four-cubes of physical side $P$, $D$ ticks per unit, $s=PD\in4\mathbb N$, $P,D$ integers. For the **full** spatial transfer at the same coefficient and spatial side $P$ put
$$
     Y(u)=\frac{Z(u;P^3)^2}{Z(2u;P^3)},\qquad
     z(u)=\sum_i e^{-uE_i},\quad E_i=-D\log(\lambda_i/\lambda_0).
$$
Here and below clocks inside $z$ are physical. Take any $\alpha>0$ and $u\sim\alpha\log P$ with $uD$ even. We can simply take $u=2\lceil\alpha(\log P)/2\rceil$. The hypothesis is
$$
                    Y(u)\le P^k                                   \tag{1}
$$
for some finite $k$ on the ordered extraction, first $D\to\infty$, then $P\to\infty$. A constant multiplier in (1) can be absorbed by increasing $k$.

**Conclusion.** In every such local limit of the four-cubes the positive part of each reflected local spectral measure is supported at
$$
                         E\ge 3/\alpha.                            \tag{2}
$$
The zero-energy part can only be at zero momentum. The conclusion also holds on the corresponding boxes of time $T=MP$, integer $1\le M\le P^a$ for any fixed $a$, with the same spatial sides. The proof uses the original lattice transfers including both diagonals, without any independent bound on pressure at fixed physical size. It gives a finite inequality for the differenced readings before using the diagonals.

This is a sufficient condition. In particular it does not assume that a limit is common to all box shapes. A family of nontrivial continuum observables, a physical scale and the other reconstruction issues are separate. The use of unprojected $Z$ here makes the input stronger than in the projected test.

## 2. An ordinary finite inequality

Write $t=u/2$, $T=MP$. Let $|F|\le1$ be real in a fixed positive-time box of physical radius at most $w$, with its edges strictly in the positive half-space. Allow variation with $P,D$. For an even $n\ge2$ put $d=3n+1$ and
$$
                 G=\prod_{a=1}^3 ((1-U_a^2)/2)^d F,
$$
where $U_a$ translates by one physical unit. Let $c_G(t)$ be the normalized expectation of its reflected pair at delay $t$ on the box of time $T$. Write $R=Y(u)$. Whenever $0<u\le P/4$ and $P$ is large enough depending on $n,w$, we have
$$
 \boxed{\displaystyle
      c_G(t)^n \le C_{n,w} P^{-3n/2}
                       R^{1+4M/D}\,P^{3n u/(T-u)} .}                \tag{3}
$$
Here $1\le z(u)\le R\le z(u)^2$, by monotonicity in Perron units. Constants in (3) do not depend on the coupling. The small exponent $4M/D$ is a rounding allowance. It may be omitted in ordered upper limits with (1). For $M=1$ arbitrary refinement speeds are allowed in (3).

Use the matrices (4) of [the product argument](WILSON_PRODUCT_RANK.md#3-a-positive-matrix-in-each-thermal-column), taking all $n$ centers independently in the **whole** integer spatial cube $\Lambda=\{0,\ldots,P-1\}^3$, with $N=P^{3n}$ tuples. With $A_{\mathbf x}$ the insertion of the product in a common padded slab of physical thickness $b$, write $a_{ij}$ for the vector of $(A_{\mathbf x})_{ij}$ over tuples, conjugating entries if necessary. Use Perron units and let $K(r)$ be the **thermal mean** of the column matrices at delay $r$. Then
$$
 K(r)=\sum_{ij} w_{ij}(r)a_{ij}a_{ij}^*,\qquad
 w_{ij}(r)=z(T)^{-1}\exp[-r E_i-(T-2b-r)E_j] .
$$
Free padding at both ends removes transfer kernels at zero eigenvalue. Jensen's inequality for the even power in [the product argument (5)](WILSON_PRODUCT_RANK.md#3-a-positive-matrix-in-each-thermal-column) gives
$$
                        N c_G(t)^n\le\operatorname{tr}K(t).          \tag{4}
$$

First, at the **same** period $T$,
$$
                \operatorname{tr}K(0)^2\le C_{n,w} N R^{8M/D}.      \tag{5}
$$
The left side denotes the trace of the square. Here there is just one list of $2n$ spatial centers in an entry of $K(0)$. Let $r$ be the largest, over the three axes and all entries of that list, of the distance to the nearest other center in that axis. At large $r$ apply [straight isolation](WILSON_MOMENTUM_PARALLELOGRAM.md#3-an-isolated-mark) to the winning mark. Use the same proof with a difference of order $d$ and step two. The support margins, including the other differences, are bounded depending on $w,d$. The interpolation shifts a single mark by up to $r/2$ on either side along the chosen axis. On either edge choose the least even $m\ge3P/r$, so $m\le4P/r$. A translation of the equal-cell grid avoids cutting any of the marks once $r\ge C_{n,w}$, since the fraction of forbidden starts is at most $2n(m(C_{w,d}D+4)+m)/s$. The selected cell contains only the moving mark. The unmarked remainder has $j<m$ ticks. The Cauchy estimate for the difference gives
$$
 |K(0)_{\mathbf x\mathbf y}|
     \le C_{n,w}(1+r)^{-d}\exp(8\Delta/(rD))
$$
for large $r$, where $\Delta=\log z_x(P/2)-\log z_x(P)$ in the reading along that axis. This uses the cell Hölder bound $z_x(P-j/D)/z_x(P)\le\exp(2j\Delta/s)$, with $z_x$ in its own Perron units. For small $r$ use the bound one.

By positivity and exchange of axes,
$$
 \begin{aligned}
   0\le\Delta
    &\le\log Z(P/2;T,P,P)-\tfrac12\log Z(P;T,P,P)\\
    &\le M\log Z(P/2;P,P,P)-\tfrac12\log Z(T;P,P,P)\\
    &= M\log z(P/2)-\tfrac12\log z(T)
     \le M\log R .
 \end{aligned}
$$
The middle inequality raises the period $P$ to $MP$ in a positive trace and uses the power inequality. Hence for $r\ge2$ the squared exponential factor is at most $R^{8M/D}$. The number of entries with $r\le l$ is at most $C_nN(1+l)^{3n}$ by [the forest count (9)](WILSON_PRODUCT_RANK.md#4-the-squared-matrix-norm), since a circle interval of radius $l$ still costs at most $2\lfloor l\rfloor+1$ choices. Summing the squares on doubling shells proves (5).

Next put $e=3n\log P/(T-u)$. The thermal initial indices $E_j>e$ have total probability at most $z(u)e^{-(T-u)e}\le RP^{-3n}$. The column second moment on each diagonal entry is at most one by [the two-copy inequality (7)](WILSON_PRODUCT_RANK.md#4-the-squared-matrix-norm), since two copies fit for large $P$. Thus these indices contribute at most $N R^{1/2}P^{-3n/2}$ to (4).

On the rest apply Cauchy–Schwarz to the **individual rank-one terms** of the trace. Their squared diagonal weights at zero delay sum to at most the trace of the square there, since the cross terms are nonnegative. Consequently
$$
 \begin{aligned}
  \sum_{i,j:E_j\le e}w_{ij}(t)\|a_{ij}\|^2
   &\le \sqrt{\operatorname{tr}K(0)^2}
        \left(\sum_{i,j:E_j\le e}e^{-u(E_i-E_j)}\right)^{1/2}\\
   &\le \sqrt{\operatorname{tr}K(0)^2}\, z(u)\,e^{ue}.
 \end{aligned}
$$
The second line uses $\sum_{j:E_j\le e}e^{uE_j}\le e^{2ue} z(u)$. Finite partial sums suffice by monotonicity. Substitute (5), divide by $N$ and include the earlier discarded part. This proves (3).

In particular (1) implies that for each fixed $v<3/\alpha$ and all sufficiently large fixed even $n$ the zero-delay spectral weight of **$G$** at signed differences $E\le v$ vanishes in the ordered limits. Indeed it is at most $e^{tv}c_G(t)$, whose log divided by $\log P$ has upper limit at most
$$
                 -3/2+k/n+\alpha v/2<0 .                           \tag{6}
$$
This reasoning only used positive axial transfers. Recovering all of the positive-energy part of **$F$** needs an additional argument about the zeros of the spatial differences.

## 3. Why the two-clock hypothesis supplies the needed diagonal bounds

Instead of subtracting a true bulk pressure, multiply every partition function by the same per-site factor chosen to make the Perron value on the spatial $P$ cube equal to one. Write hats for these partition functions. Thus
$$
         \widehat Z(T;P^3)=z(T)\ge1,\qquad
         \widehat Z(P/4;P^3)=z(P/4)\le R .
$$
The log per site is nonincreasing in each integer side by positive transfer. For any rectangular torus with one side at least $P/4$ and the other three at least $P$, this gives
$$
           \log\widehat Z\le
                    4(\operatorname{Vol}/P^4)\log R .               \tag{7}
$$
Only an upper bound on these auxiliary boxes is needed. The normalization for the measured ring itself is at least one.

For either diagonal in any pair of axes, the two-height clock has $s/2$ ticks, spatial diagonal period $BD$ where $B=P$ or $T$, and the other two periods $L_3,L_4\ge P$. The shifted closing is retained. By [the long-box geometry (3)](WILSON_LONG_TIME_COLUMNS.md#2-geometry-for-the-first-cone), for the per-site normalized diagonal transfer $K$,
$$
             \operatorname{Tr}K^{s/4}
                \le\widehat Z(P/4,2B,L_3,L_4)
                \le R^{2M}.                                       \tag{8}
$$
The count of sites is identical in the first comparison. This is enough for the separate diagonal continuations of any reflected pair with fixed physical support. Indeed the occupied strips are extended to $s/4-1$ ticks each. The Hilbert–Schmidt and remaining norm estimates in the cited argument cost at most $(\operatorname{Tr}K^{s/4})^2$ in total. Under (1) this gives log cost at most $4Mk\log P$, bounded by a fixed power of $P$. The ordinary vertical edges cost one by the two equal half-cell bound. Thus [the first cone proof §§2–4](WILSON_MOMENTUM_UPPER.md#2-two-diagonal-motions-and-the-joint-domain-of-continuation) works unchanged in every axial reading, losing only $O(\log P)$ in the imaginary height. In particular the weight at $E\le v_0$ and $|p_a|\ge k_0$ tends to zero for every fixed $0<v_0<k_0$ in each reading.

By [the invariant projection argument (7)](WILSON_MOMENTUM_PARALLELOGRAM.md#4-the-invariant-sigma-field-of-bounded-local-limits), the weak limits of powers of the unit translations in the four directions in the limiting probability law are the same projection. Hence the positive-energy part of the local measure gives zero mass to $p_a\in\pi\mathbb Z$ for each $a$. To see this average the translations by $2j$ in that axis in the reflected pairing at fixed positive integer delay. The limit is independent of the delay by the common projection. The spectral formula gives the Laplace transform of the restriction to these planes. Its values at delays one and two can coincide only if this restriction has no positive energy. All uses of limiting measures here are at **fixed** delays. The growing delay in (6) bounded finite-grid band weights before taking limits.

The multiplier of the differenced measure is $\prod_a|\sin p_a|^{2d}$. Equation (6) and positivity on the complement of its zero set exclude weight of $F$ in $0<E<v$ for every $v<3/\alpha$. This proves (2). Complex readings follow by the positive quadratic form and splitting into real and imaginary parts. The [spectral boundary argument](WILSON_SPECTRAL_ROUNDNESS.md) also gives $E\ge\sqrt{|\mathbf p|^2+(3/\alpha)^2}$ on positive support, since it needs the same first cone in the four readings.

The missing estimate (1) is a statement purely about the original periodic Wilson integrals at the chosen physical scaling. Nothing above proves (1) at unbounded bare coupling.
