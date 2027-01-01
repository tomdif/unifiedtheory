# A three-period gap test on a spatial cube

[Rectangular assumptions](WILSON_RECTANGLE_DEFICIT.md#1-the-test) · [Ordered levels](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary) · [Finite checks](scripts/wilson_pressure_exit.py) · [Record](data/wilson_pressure_exit.json) · [Slab estimate](WILSON_SLAB_TRUNCATION.md)

The test uses one spatial shape and three time periods. An average over sizes suffices. A cancellation in the derivative of thermal entropy plus half the energy variance is what makes a nearly inverse-logarithmic estimate useful.

**The needed bound on the refining Wilson integrals remains open.** The conclusion is conditional on that bound and the physical hypotheses below. Compared with the [three-shape test](WILSON_FEWER_SHAPES.md), this trades different spatial shapes at a geometric sequence for size averages on cubes.

The [integral count of ordered levels](WILSON_PRESSURE_SEARCH.md) gives a stronger criterion when clock ratios can vary. A [directional version](WILSON_DIRECTION_TEST.md) uses spatial shifts in the temporal closure.

## 1. The estimates to prove

Use ordinary periodic isotropic four-dimensional $SU(2)$ Wilson integrals, with all sectors and the same actual reference coefficient on all auxiliary tori at a given cutoff. Take the common physical extraction with [A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md), the symmetric positive discrete readings [K1344](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) and the [individual-level comparison](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary) including the restored planar slope. For the field consequence use also the [ordered limits, approximation and reconstruction assumptions](WILSON_SCALE_CLOSURE.md#5-the-remaining-wilson-input).

Write $L=L_0 e^u$ in physical units with $L_0$ large enough for the shorter comparisons. For fixed $u$, let $F_u(t)$ denote the limiting log partition on the spatial cube of side $L$ at time $tL$, after common bulk subtraction. For $u\in[j,j+1)$ choose $r=r_j\ge1/2$ and put
$$
 \begin{split}
 d(u)&=F_u(1/2)-F_u(1)+\frac{F_u(1+r)-F_u(1)}{2r},\\
 \delta(u)&=e^{d(u)}-1,\qquad e_j=\int_j^{j+1}d(u)\,du .
 \end{split}                                                     \tag{1}
$$
Clock convexity gives $d\ge0$. Either of the following estimates is sufficient for a gap above finitely many levels, and under the field assumptions for exclusion of an open positive energy interval next to zero.

| Choice of $r_j$ | Sufficient upper limit |
|---|---|
| $1/2$ | $\displaystyle\limsup_{j\to\infty} j\log j\ e_j<1/20$ |
| $\lceil 12\log j\rceil$ for $j\ge2$ | $\displaystyle\limsup_{j\to\infty} j\ e_j<48/2017$ |

For the first row a weaker sufficient pair is
$$
         e_j=O(j^{-\epsilon})\quad(\epsilon>0),\qquad
         \limsup_{J\to\infty}
          \frac{\sum_{j=j_0}^{J} e_j}{\log\log J}<\frac1{20}.       \tag{2}
$$
Both rows use the **log ratio**. No pointwise smallness is assumed within the size intervals. [Section 6](#6-if-the-area-term-survives) gives a lower bound over every sufficiently wide window of sizes if the area pressure coefficient is positive.

All logs are natural. The first row uses only aspect ratios between $1/2$ and $3/2$ in the time direction. The second allows the longest time divided by the spatial side to grow as $12\log\log(L/L_0)$.

**Finite Wilson form.** At even spatial side $n$, denote by $Z_s$ the ordinary integral at time $s$ on this cube. Use the integrand
$$
 d_n=\log\left[\frac{Z_{n/2}}{Z_n}
                   \left(\frac{Z_{(1+r)n}}{Z_n}\right)^{1/(2r)}\right].  \tag{3}
$$
Every term linear in the clock cancels. In the first row $e^{d_n}-1$ is exactly $\chi^2(\pi_n\Vert\pi_{n/2})$, for the spectral probabilities $\pi_s(i)=\lambda_i^s/\sum_k\lambda_k^s$ of the transfer on this spatial cube. Zero eigenvalues can be omitted. Equation (3) can be computed without diagonalizing the transfer. For $4\mid n$ and $r=1/2$ the [affinity identity](WILSON_CLOCK_CURVATURE.md#1-what-to-measure) gives $e^{d_n}$ as the inverse squared affinity of the two complete opposite-cut laws on periods $n/2$ and $3n/2$ on the same spatial cube. Their square-root densities are the kernels of powers $n/4$ and $3n/4$ divided by their Hilbert–Schmidt norms.

For $D$ ticks per physical unit, average (3) over even $n$ with $j\le\log(n/(DL_0))<j+1$, with weights $\log((n+2)/n)$. Its limit is $e_j$ on the common extraction. Indeed at each **fixed** $j$ these shapes range over a compact interior set. Separate convexity of the bulk-subtracted log and the reference bounds give uniform secant bounds there by using a slightly larger compact set. Hence convergence on a dense grid gives uniform convergence on these shapes, and the endpoint rounding costs tend to zero. Equivalently use finite Riemann sums after taking the limits at their fixed nodes. Ordered upper limits of the size averages suffice in the tests. There is no interchange of the large-$j$ limit with mesh refinement.

## 2. A cancellation in the spectral sum

Let $\eta_i(L,L,L)$ be the bulk-subtracted time exponents, repeated by multiplicity. With primes denoting differentiation in $u$, set
$$
 D_i=-L\eta_i,\quad c=-D_1\ge0,\quad
 X=F_u(1)=\log\sum_i e^{-D_i},\quad
 p_i=e^{-D_i-X},\quad B=\mathbb E D_i,\quad Z_i=D_i-B .
$$
Expectations below use $p_i$. The indexed $Z_i$ here are centered dimensionless energies. Write $V=\mathbb E Z_i^2$, $S=-\sum p_i\log p_i=X+B$, and $A=S+V/2$. By four-axis symmetry and differentiation in the time reading at the cube,
$$
 X'=-4 B=-\mathbb E D_i',\qquad
 p_i'=p_i(4B-D_i').
$$
As in the [entropy argument](WILSON_RECTANGLE_DEFICIT.md#4-entropy-cannot-follow-a-positive-degree), $S'=-\operatorname{Cov}(D_i,D_i')$. Differentiating the variance gives
$$
 V'=2\operatorname{Cov}(D_i,D_i')-\operatorname{Cov}(Z_i^2,D_i'),
 \qquad
 \boxed{ A'=-\tfrac12\mathbb E[Z_i^2(D_i'-4B)]. }                 \tag{4}
$$
The square on the right matters. A direct Cauchy bound on $S'$ costs a square root of variance.

For clarity let $h=\log2$, $c_-=c(u-h)$ and $H$ denote the top exponent as a function of the three spatial lengths. Apply the [ordered one-axis inequality (7)](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary) with auxiliary length $L/2$. In each spatial direction it gives
$$
 L^2|\partial_x\eta_i|\le 2c+2 L H(L/2,L,L)+2D_i
                        \le 2c+16c_-+2D_i .
$$
The first term bounds the restored slope. The second bound uses normalized pressure monotonicity. Telescope spatial increments in the three coordinates and take the diagonal derivative, retaining the term $D_i$ from the prefactor $L$. Thus
$$
 |D_i'-4B|\le |D_i-4B|+6c+48c_-+6D_i
            \le 7|Z_i|+9B_++6c+48c_-,                           \tag{5}
$$
where $B_+=\max(B,0)$. The last step uses $3|B|+6B\le9B_+$. These bounds hold almost everywhere for the locally Lipschitz ordered lists. Telescoping uses the continuous upper bounds approached on the coordinate segments, so does not require coordinatewise differentiability on the diagonal. On every compact interval an earlier clock gives uniform summability after multiplication by any fixed polynomial in $|D_i|$. In fact $i e^{-aD_i}$ is bounded by that earlier trace for some fixed $a<1$, and the negative energies are bounded below. This justifies the derivatives and absolute continuity used in (4).

For $M(s)=\mathbb E e^{s Z_i}$, one has
$$
 d=\log M(1/2)+\frac1{2r}\log M(-r),\qquad
 1+\delta\ge M(1/2)M(-1/2).
$$
Use log convexity between $-r$ and zero. Both factors are at least one by centering. Consequently
$$
 \delta\ge\mathbb E[2\cosh(Z_i/2)-2],\qquad
 V\le4\delta,\qquad \mathbb E|Z_i|^3\le14\delta.                \tag{6}
$$
Indeed $2\cosh x-2\ge x^2+x^4/12\ge |x|^3/\sqrt3$. Combine (4)–(6) to obtain
$$
       |A'|\le \delta(49+18B_++12c+96c_-).                    \tag{7}
$$
A further consequence, useful when $r$ grows, comes from the single top term in $M(-r)$,
$$
 0\le c+B\le2d+(X-c)/r,
 \qquad c\le 4\delta+X/r+|A-X|.                              \tag{8}
$$
Indeed $\log M(-r)\ge r(c+B)+c-X$, and $B=A-X-V/2$.

## 3. A derivative bound for large log ratios

Define another nonnegative integrand and a modified entropy,
$$
 \Delta=\min\{e^d-1,6d(1+d)\},\qquad
 A_* = S+\tfrac12\min(V,4).
$$
Here are details to track the cost of large values. Put
$$
 R=9B_+ +6c+6 L H(L/2,L,L)\le9B_++6c+48c_-.
$$
We claim
$$
 \begin{split}
 V&\le4\Delta,\qquad \min(V,4)\le7d,\\
 |A_*'|&\le(49+2R)\Delta,\qquad
 |A_*'|\le (252+56d+7R/2)d.                                  \tag{8a}
 \end{split}
$$
For $d\le1$, $V\le4(e-1)d\le7d$. For $d\ge1$, by the nonnegative even power series for the hyperbolic cosine,
$$
 e^{\sqrt V/2}\le 2\cosh(\sqrt V/2)\le 1+e^d,
 \qquad \sqrt V\le 2(d+1/3)\le8d/3 .
$$
Here $\log(1+1/e)<1/3$ follows from $e>8/3$ and $e^{1/3}>25/18$. Thus $V\le8d^2$ in this range. Together with (6) this proves both variance bounds.

When $V\le4$ use (4). In addition to (6) we have $\mathbb E|Z_i|^3\le72d$. For $d\le1$ this follows from (6). For $d\ge1$ the part with $|Z_i|\le12d$ contributes at most $12dV\le48d$. The rest contributes at most
$$
 (12d)^3 e^{-6d}\mathbb E e^{|Z_i|/2}\le3456 d^3 e^{-5d}\le24d
$$
since $x^3e^{-x/2}$ decreases for $x\ge12$, $\mathbb E e^{|Z_i|/2}\le1+e^d$ and $e^5>144$. Hence $|A_*'|\le(252+7R/2)d$ as well as $(49+2R)\delta$.

When $V>4$ the derivative is $S'$ and (5) gives $|S'|\le7V+R\sqrt V$. Now $\sqrt V\le V/2\le2\delta$ and $\sqrt V\le7d/2$ by the two ranges above. Use $V\le4\delta$ or $V\le7d+8d^2$ to finish (8a). The derivative formulas hold almost everywhere, including on the level set $V=4$ where $V'=0$ almost everywhere.


For any $r\ge1/2$ use $d\le F_u(1/2)-X+c/2\le8X(u-h)$ by the top slope in time. The last estimate in (8a) therefore implies
$$
 |A_*'|\le[252+448X(u-h)+(63/2)B_++21c+168c_-]d.               \tag{8b}
$$
This bound is linear in the measured log ratio. From (8) we also have
$$
 c\le 2d+X/r+|A_*-X|+\min(V,4)/2\le (11/2)d+X/r+|A_*-X|.       \tag{8c}
$$

## 4. From size averages to pointwise estimates

Assume $e_j=O(1/j)$ for the moment. The estimates here also work with $O(j^{-\epsilon})$ in place of $O(1/j)$, with the same replacement in the errors. The [wide-box bound](WILSON_BULK_TRACE.md#2-a-two-sided-remainder) gives $0\le c\le X=O(e^{2u})$. From the time tangent and pressure monotonicity,
$$
 X+B/2\le F_u(1/2)\le 8X(u-h).
$$
Thus $A_*=S+\min(V,4)/2=O(e^{2u})$. Since $X'=4(X-S)$, there is the exact future integral
$$
                X(u)=4\int_0^\infty e^{-4t} S(u+t)\,dt .       \tag{9}
$$

We give the details of the comparison needed when the integrand in (1) can have spikes. Fix a large integer $U$, choose $N\ge1$ above the maximum of $X$ on $[U-h,U]$, and put
$$
     P(u)=\sup_{v\ge U} e^{-3|v-u|}\,[N+A_*(v)]\quad(u\ge U).
$$
This is finite. It satisfies $P(v)\le e^{3|u-v|}P(u)$, $X(u)\le4P(u)$ by (9), and $X(u-h)\le32P(u)$ also when $u-h<U$. Since $B_+\le A_*$, (8b) gives $|A_*'|\le C d P$ with an absolute $C$. Integrate from $u$ to $v$, multiply by $e^{-3|v-u|}$ and take the supremum. This yields
$$
 P(u)\le N+A_*(u)+CP(u)\sup_{v\ge U}\int_U^\infty e^{-3|v-w|}d(w)\,dw .
$$
The supremum is $O(\sup_{j\ge U}e_j)$ by summing unit intervals. Fix $U$ so the last coefficient is at most $1/2$. Now $P(u)\le2(N+A_*(u))$.

For $u\in[j,j+1)$, $A_*$ varies by $O(P(u)/j)$ on $[u-1,u+1]$ at large $j$. Also by (9),
$$
 |X(u)-A_*(u)|\le
   \int_0^\infty e^{-4t}|A_*'(u+t)|\,dt+
   2\int_0^\infty e^{-4t}\min(V(u+t),4)\,dt
      =O(P(u)/j).
$$
Here $P(u+t)\le e^{3t}P(u)$ leaves a summable exponential, and $\min(V,4)\le7d$. Thus uniformly on the interval, with $a_j=A_*(j)$,
$$
 A_*(u),\ X(u),\ X(u-h)=a_j+O((1+a_j)/j),\qquad
 B_+(u)=O((1+a_j)/j).                                          \tag{10}
$$
The constant can depend on the fixed initial range and extraction. For (2) the errors in (10) instead have denominator $j^\epsilon$.

**From the average to a uniform bound.** Within each interval, keeping $r_j$ fixed,
$$
 |d'|\le C(1+a_j),\qquad
 \sup_{j\le u<j+1}d(u)\le C\left[e_j+\sqrt{(1+a_j)e_j}\right].     \tag{10a}
$$
Indeed for $F_u(t)$ with $t\ge1/2$, varying one length between half and double its value gives nonnegative logs bounded by $C t X(u-\log 4)$. Use normalized pressure monotonicity from the cube of side $L/4$ and compare four-volumes. The two secants bound each partial derivative times the corresponding length by the same order. In (1) the coefficient $1/(2r)$ absorbs $1+r$. Equation (9) and $P(u-\log4)\le 4^3 P(u)$ give the first inequality. For the second, integrate the lower bound given by the value at a point minus the Lipschitz constant times distance, on the longer side of that point inside the interval. No derivative across a change of $r_j$ is needed.

Under (2), (8b) and (10) imply $1+a_{j+1}\le (1+a_j)(1+C e_j)$ for all large $j$. Thus $1+a_j\le (\log j)^{O(1)}$ and (10a) gives $\sup d\to0$ on the intervals.

For $r_j=\lceil12\log j\rceil$ with $e_j=O(1/j)$, (10a) first gives $d=o(1+a_j)$ uniformly. Hence (8c) gives $c=o(1+a_j)$, also at $u-h$ by (10) and the same estimate in the preceding interval. Thus $R=o(1+a_j)$ and (8a) gives
$$
 a_{j+1}-a_j\le [252+o(1+a_j)]e_j.
$$
For each $\xi>0$ this is eventually at most $(C_0+\xi a_j)/j$ for a fixed $C_0$. Adding $C_0/\xi$ and iterating proves $1+a_j=O_\xi(j^\xi)$. Taking $\xi<1$ in (10a) gives $\sup d\to0$ again. Consequently in both cases
$$
 \delta=(1+o(1))d,\qquad V=o(1),\qquad A_*=A
$$
uniformly at all sufficiently large sizes, the last equality holding exactly.

## 5. Keeping the number of thermally occupied levels bounded

**Fixed periods.** Retain $L H(L/2,L,L)$ in (5), so (4) yields $A'\le(49+2R)\delta$. By exchange of axes and the top term in the clock sum,
$$
 L H(L/2,L,L)\le F_u(1/2)\le X+B/2+d .
$$
Use also the *longer* time on the original cube. Since $r=1/2$,
$$
 \tfrac32 c\le F_u(3/2)\le X-B/2+d .
$$
Both upper bounds follow from the two nonnegative terms in $d=\log M(1/2)+\log M(-1/2)$. By (10), $B=A-X-V/2=o(1+a_j)$ uniformly. It follows that $2R\le(12+8)a_j+o(1+a_j)$. Hence
$$
 a_{j+1}-a_j\le [49+20a_j+o(1+a_j)]e_j .
$$
Thus for every $\eta>0$, eventually $3+a_{j+1}\le(3+a_j)(1+(20+\eta)e_j)$. Under (2) this gives $3+a_j=O((\log j)^q)$ for some $q<1$. In particular $X=o(\log j)$.

**Longer third period.** Use $r_j=\lceil12\log j\rceil$, $e_j=O(1/j)$. For $\alpha=2/5$ the [one-sided ordered-level estimate (8)](WILSON_SCALE_CLOSURE.md#3-transport-when-all-three-spatial-lengths-vary) gives, with $k=3/(1-\alpha)-1=4$,
$$
 -D_i'\le kD_i+6c+\frac{3\alpha^{-3}}{1-\alpha}c(u+\log\alpha).
$$
Insert this into (4), use $D_i=Z_i+B$ and (6). This gives
$$
 A'\le\delta\left[28+16B_++12c+\frac{625}{4}c(u+\log\alpha)\right].
$$
For fixed $0<\ell<1$, (8c) and (10) give
$$
 \frac1\ell\int_{u-\ell}^u c(v)\,dv
 \le \frac{a_j}{12\log j}+o_\ell((1+a_j)/\log j),
                         \qquad j\le u<j+1 .
$$
The same holds on the interval ending at $u+\log\alpha$, by the unit-interval variation estimate. Both uses of (8c) include only a bounded number of adjacent intervals. Normalized pressure monotonicity gives $c(u)\le e^{4(u-v)}c(v)$ for $v\le u$. Hence for every $\eta>0$, using sufficiently small fixed $\ell$ then sufficiently large $j$,
$$
 a_{j+1}-a_j\le \left[28+\eta+(673/48+\eta)\frac{a_j}{\log j}\right]e_j .   \tag{11}
$$
Here $(12+625/4)/12=673/48$. Choose $b$ strictly between $\limsup j e_j$ and $48/2017$, then $\eta$ small. Put $p=b(673/48+\eta)<1$ and choose $q<1$ with $q(1-p)>b(28+\eta)$. For all large $j$, $q\log j$ is a supersolution to (11) with $e_j$ replaced by $b/j$, since $j\log(1+1/j)\to1$. The positive excess of $a_j$ over this solution grows by at most the product of $1+p/(j\log j)$, which is $O((\log j)^p)$. Thus $X\le q'\log j$ eventually for some $q'<1$.

**Rounding.** In the fixed case write $\alpha=\epsilon$ from (2), and in the longer-period case write $\alpha=1$. In both cases $W=e^X$ satisfies
$$
 \sup_{j\le u\le j+1}W(u)(1+a_j) j^{-\alpha}\longrightarrow0.
$$
On each such interval choose $u_j$ with $d(u_j)\le 2e_j$ (use any interior zero if $e_j=0$). Equations (6) and (10) imply $V(u_j)=O(j^{-\alpha})$ and $|B(u_j)|=O((1+a_j)j^{-\alpha})$. Hence $W(|B|+\mathbb E D_i^2)\to0$ there. Since the ground term contributes $c^2 e^c$ to $W\mathbb E D_i^2$, we get $c(u_j)\to0$, and normalized monotonicity extends this to every large $u$ using the preceding selected point.

For any real $x$,
$$
 |e^x\mathbf1_{x\le1}-1-x|\le2x^2 .
$$
Use Taylor's theorem on $x\le1$ and $1+x\le2x^2$ on $x>1$. Multiply by the thermal probabilities and sum to obtain
$$
       |\#\{i:D_i\le1\}-W|\le W(|B|+2\mathbb E D_i^2).
$$
Thus $W(u_j)$ approaches the integers. By (10) the oscillation of $W$ on the entire interval tends to zero. Continuity forces $W$ to tend to one finite integer. This proves the sufficient special case of K1345. The [four-length theorem K1346](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) then gives exponential separation above a finite low cluster. With the stated field inputs, $E_{\mathsf H}((0,\mu))=0$ for some $\mu>0$. This gives neither vacuum uniqueness nor a numerical value for $\mu$.

## 6. If the area term survives

Here we only assume the common rectangular pressure and level inputs of §1. Let $p_k$ denote the [excess pressure per physical four-volume with $k$ finite periods](WILSON_PRESSURE_DYNAMICS.md#1-same-coefficient-pressures). If $D_\infty=\lim_{s\to\infty}s^2p_1(s)>0$, for every fixed $T>11$ and either choice of periods in §1 we obtain
$$
 \boxed{\begin{aligned}
 \liminf_{U\to\infty}\int_U^{U+T} \Delta(u)\,du&\ge (T-11)/216,\\
 \liminf_{U\to\infty}\int_U^{U+T} d(u)\,du&\ge (T-11)/658 .
 \end{aligned}}                                                  \tag{12}
$$
In particular the long-run lower averages are at least $1/216$ and $1/658$, by taking consecutive windows and then letting $T$ grow. A smaller upper estimate on one unbounded sequence of suitable windows would rule out the area coefficient. Its vanishing alone is weaker than a physical gap.

Write $D_*=D_\infty$. The [triangular pressure estimates](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison) give
$$
 s^2 p_k(s,\ldots,s)\le kD_*+o(1)\qquad (k=1,2,3).
$$
For $k=2$ integrate $(s^4 p_2(s))'\le4s^3p_1(s)$ and use the definition of $D_*$. The third case follows by integrating the next inequality there. Thus
$$
 D_*\le X/L^2\le6D_*+o(1),\qquad c/L^2\le3D_*+o(1)
$$
by pressure monotonicity and $X'\le4c$. For $s=L/2$ and $s\le y\le L$, apply the [one-axis pressure comparison](WILSON_PRESSURE_DYNAMICS.md#2-a-triangular-pressure-comparison) to each $y$, with weight $w=s^2/y^2$ on the shorter side. The three coefficients of $p_k(s,\ldots,s)$ are $(1-w)^2,2w(1-w),w^2$. This yields
$$
 p_3(s,y,y)\le (D_*+o(1))(s^{-2}+2y^{-2})
$$
uniformly on this interval. In particular $L H(s,L,L)=sL^3 p_3(s,L,L)\le(3D_*+o(1))L^2$. The derivative of the bulk-subtracted log on $(s,y,y,y)$ in $y$ is at most $3s y^2p_3(s,y,y)$ by the three limiting slopes. Integrate from $s$ to $L$, starting at most at $(6D_*+o(1))s^2$. We get
$$
 F_u(1/2)\le (D_*+o(1))(L^3/s+6sL-s^2)
                =(19D_*/4+o(1))L^2 .
$$
The time tangent yields $B_+\le(15D_*/2+o(1))L^2$ and $S\le2F_u(1/2)-X\le(17D_*/2+o(1))L^2$. Hence $A_*\le(17D_*/2+o(1))L^2$. Using $8D_*$ for the limiting upper bound on $B_+/L^2$ gives $R/L^2\le108D_*+o(1)$. Also $d/L^2\le5D_*+o(1)$ by the same top slope as in (8b). Thus (8a) implies
$$
 A_*'/L^2\le (216D_*+o(1))\Delta,\qquad
 A_*'/L^2\le (658D_*+o(1))d .
$$
For the reverse direction integrate by parts on $[U,U+T]$. Since $A_*\ge S=X-X'/4$,
$$
 \int \frac{A_*'}{L^2}\,du\ge
 \left[\frac{A_*-X/2}{L^2}\right]_U^{U+T}+\int\frac{X}{L^2}\,du
 \ge (T-11)D_*-o(1).
$$
The left endpoint costs at most $(17/2-1/2)D_*$ in the limit, the right at most $3D_*$. Dividing by the positive $D_*$ proves (14).

## 7. What remains

If the reconstructed spectrum reaches arbitrarily small positive energies under these hypotheses, the first and second upper limits in §1 must be at least $1/20$ and $48/2017$ respectively. These are bounds on ordinary, bulk-independent periodic ratios at the actual coefficients. They still require dynamical estimates on physical cubes. The one-reference pressure control used in (9) permits $X$ of order $L^2$ and does not supply either smallness condition.

Run `python3 -B scripts/wilson_pressure_exit.py` to reproduce the [record](data/wilson_pressure_exit.json). It checks the finite derivative cancellation, moment and clock comparisons and the constants. The tests do not calculate the physical Wilson ratios.
