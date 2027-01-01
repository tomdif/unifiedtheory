# A four-dimensional Wilson patch test at the inverse-square scale

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Finite matrices](WILSON_PATCH_DISCRETIZATION.md) · [Heat-bath response](WILSON_HEAT_RESPONSE.md) · [Exact checks](scripts/wilson_patch_gap.py) · [Record](data/wilson_patch_gap.json) · [Lean](UnifiedTheory/Audit/WilsonPatchGap.lean) · [Averaged boundaries](WILSON_TYPICAL_PATCH.md) · [Limitation near corners](WILSON_PATCH_EXIT.md#8-a-wilson-counterexample-when-the-patch-is-small-compared-with-the-coupling) · [Block updates](WILSON_BUFFER_GAP.md)

A Poincaré estimate on a single type of open patch implies a gap and an upper bound on the low-energy signals of arbitrarily large periodic boxes. The local estimate is for the **full four-dimensional conditional Wilson law**. The rate required of the local heat bath is of order $L^{-2}$. The resulting transfer gap is of order $L^{-1}$. No uniform local estimate at the physical scale is proved here.

## 1. A concrete sufficient inequality

Use all sectors of the four-dimensional isotropic periodic $SU(2)$ Wilson action at one coefficient $\beta\ge0$, with real quaternion plaquette readings and probability Haar. Each geometric link is represented once in its positive orientation. For an integer $L\ge64$ take all links $e$ with **at least one endpoint** in the vertex patch $\{1,\ldots,L-1\}^4$. Hold the exterior links fixed at arbitrary values. Include every plaquette touching a variable link, with its usual Wilson weight.

Use the profile and the link weights
$$
 f(t)=2t(1-t)[1+4t(1-t)],\qquad
 v(x)={\bf1}_{x\in\{1,\ldots,L-1\}^4}
                 \left[\prod_{i=1}^4 f(x_i/L)+1/L\right],
 \qquad w(e)=\tfrac12[v(x)+v(y)]\quad(e=xy).
$$
The small floor avoids weights of order $L^{-4}$ near corners. Let $\mathbb E_e$ integrate just link $e$ given the others. The test asks for the following inequality for every square-integrable real function $F$ of the patch links and every fixed exterior, in the corresponding conditional law,
$$
 \boxed{\displaystyle
      \frac{b_*}{L^2}\operatorname{Var}(F)
           \ \le\ \sum_e w(e)\mathbb E[(F-\mathbb E_e F)^2] .}  \tag{1}
$$
This is the total continuous-time heat-bath Dirichlet form. There is no division by the number of links.

If (1) holds at **one** size $L$ in a row, on every spatial triple of sides at least $2L+4$ the transfer gap in lattice units is at least
$$
       g=\operatorname{asinh}\left(\frac{\sqrt{c_*}}{12L}\right).
$$

| Minimum $L$ | Required $b_*$ | Certified $c_*$ | Lower bound on $Lg$ |
|---:|---:|---:|---:|
| 64 | 2 | 0.03 | 0.0144 |
| 96 | 2 | 0.20 | 0.0372 |
| 128 | 2 | 0.29 | 0.0448 |
| 256 | 2 | 0.42 | 0.0540 |
| 1000 | 2 | 0.52 | 0.0600 |
| 2000 | 2 | 0.54 | 0.0612 |
| 2000 | 1.95 | 0.40 | 0.0527 |
| 2000 | 1.90 | 0.25 | 0.0416 |
| 4096 | 1.85 | 0.13 | 0.0300 |
| 10000 | 1.81 | 0.02 | 0.0117 |

In particular (1) with $b_*=2$ at $L\ge1000$ gives $g\ge0.06/L$. With this same coupling let $T\ge2L+4$ be even and $F$ a real reading on a slab of width $w$ in the time-$T$ ring. For $t=T/2-w\ge2$, the [signed spectral mass](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling) satisfies
$$
 \boxed{\displaystyle
 \nu_{F-\mathbb E F}((-\infty,\mu))
   \le 2e^{3g} e^{-(g-\mu)t}\operatorname{Var}(F)
                   \qquad (0\le\mu<g).}                         \tag{2}
$$
This includes the diagonal, all negative differences and transitions between excited states. The reading may use all spatial links. The proof does not need a trace bound.

## 2. From local to global relaxation

On a periodic four-torus with sides at least $2L+4$ put
$$
 Q_e=I-\mathbb E_e,\qquad H=\sum_e Q_e,\qquad H_z=\sum_e w(e-z)Q_e .
$$
These are positive bounded operators on the Gibbs $L^2$ space. Each $Q_e$ is an orthogonal projection. Two projections commute unless their links share a plaquette, because the two conditional laws then factor given the remaining links. Their product is positive whenever they commute. Each link has 18 other links sharing a plaquette.

Condition on the exterior of the translated patch. Within it constants form the kernel of $H_z$ and (1) bounds its spectrum on the orthogonal complement by $\lambda=b_*/L^2$ from below. Hence $H_z^2\ge\lambda H_z$ on the full space by integration. Also $\sum_z H_z=B H$ with $B=\sum_x v(x)$. In particular
$$
                         \sum_z H_z^2\ge\lambda B H .             \tag{3}
$$
The kernel of $H$ consists exactly of constants. Indeed invariance under each one-link conditional expectation makes the function independent of each coordinate, almost surely. At finite volume the density and its reciprocal are bounded relative to product Haar, so this assertion also holds in the product space.

### Overlaps of the weights

Write $R(a)=\sum_x v(x)v(x+a)$ on the lattice. Set $R_0=R(0), R_1=R(e_1), R_{11}=R(e_1+e_2), R_2=R(2e_1)$ with $e_i$ unit coordinate vectors. Define
$$
 D=(R_0+R_1)/2,\qquad O=(R_1+R_{11})/2,\qquad
 A=(D+O)/2,\qquad J=\max(0,(R_0+R_2-2R_{11})/4).
$$
Here $D>O>0$. For a pair of links $e,f$ let $C_{ef}=\sum_z w(e-z)w(f-z)$. Four endpoint products give the following comparisons.

| Pair | $C_{ef}$ |
|---|---:|
| identical | $D$ |
| opposite links of a face | $O$ |
| perpendicular links sharing a vertex | $A$ |
| other perpendicular links | $\le A$ |
| consecutive collinear links | $\le O+J$ |
| other distinct parallel links | $\le O$ |

For detail, $R$ is even in each coordinate and nonincreasing in each absolute coordinate. Each one-dimensional profile at fixed spectators is symmetric decreasing from a common center, so writing it as a positive sum of indicators of concentric intervals proves this assertion by intersection length. The same argument works for periodic distance because the profiles have support shorter than half the period. For perpendicular links the overlap averages $R$ at the four corners of a unit square, maximal when one corner is zero. For parallel links with displacement $a$ and direction $i$, it is $[2R(a)+R(a+e_i)+R(a-e_i)]/4$. With any transverse displacement it is maximized at displacement one in a transverse coordinate and zero in the others, by the same monotonicity after convolution with $[1,2,1]$ along axis $i$. With no transverse displacement the one-step value is $O+(R_0+R_2-2R_{11})/4$, and at distance at least two the average is at most $[R_1+3R_2]/4$.

Here $R_2\le R_{11}$. To see this, the one-dimensional sequences $f(i/L)$ on $1\le i<L$ and the interval indicator, both extended by zero, are log concave with no internal zeros. Indeed $t(1-t)$ and $1+4t(1-t)$ are positive concave on the interior, so their product is log concave. Every correlation of two of the sequences is log concave. One elementary proof uses the Toeplitz matrix of each sequence. Its two-by-two minors are nonnegative by decreasing consecutive ratios. Convolving two such sequences preserves this by the two-by-two minor formula for a matrix product, also after reversing one sequence. Now $R$ is a positive sum of tensor products of four identical such correlations, by expanding the two terms of $v$. Apply $p_0p_2\le p_1^2$ to each product. Thus the preceding distance-two bound is at most $O$.

### Matching both types of noncommuting pairs

The two distinct cofacial overlaps can be made identical at a small cost. Let $H_{z,i}$ be the part of $H_z$ using only links in direction $i$, and set
$$
 \tau=(D-O)/(2O),\qquad
 Y=\sum_z H_z^2+\tau\sum_{z,i}H_{z,i}^2 .
$$
Adding positive squares multiplies every parallel-pair coefficient by $1+\tau$ and leaves perpendicular pairs unchanged. Since $(1+\tau)O=A$, all cofacial pairs now have coefficient $A$, irrespective of the signs of their mixed quadratic forms.

Compare $Y$ with $A H^2$. The diagonal difference contributes $(1+\tau)(D-O)H$. For distinct commuting pairs a smaller coefficient can only decrease the form. The only possible positive excess comes from consecutive collinear pairs. Each link has two such neighbors, and $Q_eQ_f+Q_fQ_e\le Q_e+Q_f$ by squaring the difference of the projections. It follows that
$$
 \lambda B H\le Y\le A H^2+(1+\tau)(D-O+2J)H,
 \qquad
 H^2\ge\Gamma H,\qquad
 \boxed{\Gamma=\lambda B/A-(D-O+2J)/O.}                          \tag{4}
$$
When $\Gamma>0$, the spectral theorem gives $H\ge\Gamma I$ on centered functions. This proof uses the whole four-dimensional Gibbs measure. It requires no estimate on a vacuum slice marginal.

## 3. Converting a four-dimensional rate to a transfer gap

Suppose $\Gamma>0$ in (4). Apply each $\mathbb E_e$ exactly once in some order to a centered function $f$, yielding $Sf$. Write $b_j$ for the norm lost as an orthogonal component at update $j$, the norm of the difference of the successive functions. Then
$$
                \sum_j b_j^2=\|f\|^2-\|Sf\|^2 .
$$
Just after updating $e$, the residual under $Q_e$ is zero. Each later commuting projection can only decrease its norm. Any later update $j$ on a link sharing a face with $e$ can increase it by at most $b_j$, by the triangle inequality and contractivity of $Q_e$. Thus
$$
 \Gamma\|Sf\|^2\le \sum_e \|Q_e Sf\|^2
       \le18^2\sum_j b_j^2 .
$$
Indeed each residual uses at most 18 terms and each term occurs in at most 18 residuals. This yields a contraction for any order. We can improve $18^2$ to $12^2$ for a specific order.

### An ordered sweep

Take even time period $T$. In order of application, sweep first through spatial links at even times, then all temporal links, then all spatial links at odd times. Order the temporal links within each time step lexicographically by their spatial base coordinates, using the key $(\min(j,m-j),j)$ on an axis of period $m$ with coordinates $0\le j<m$. The two spatial groups may use any internal order.

Let $U$ have entry one in row $e$, column $j$ if $j$ is a later cofacial neighbor of $e$, and zero otherwise. With $r_e=\|Q_e Sf\|$ the preceding argument gives $r\le Ub$ coordinatewise. Bound the operator norms of the blocks of $U$ in the three groups as follows.

* In a spatial diagonal block, split each row sum along the four purely spatial faces at the link. Squaring costs a factor four by Cauchy–Schwarz. Within a face ordered by the sweep the row sums are the strictly upper triangular four-by-four matrix of ones applied to the four losses. Its first column and last row vanish. The remaining three-by-three matrix $D_3$ has ones on and above its diagonal and zeros below. The leading principal minors of $(81/16)I-D_3^*D_3$ are $65/16,2929/256,1169/4096$. Thus the squared norm per face is at most $81/16$. Each link occurs in four spatial faces. The block norm is at most $4\cdot9/4=9$.
* In the temporal diagonal block the neighbors in each axis form a cycle in each time step. The specified order orients each cycle with one source and one sink, at distance at least two. This follows by following the two arcs in increasing distance from zero, with the tie broken by the last coordinate of the key. For a row of two outgoing edges apply $(a+b)^2\le2(a^2+b^2)$. Both target columns have just one incoming edge. All other rows have at most one term and every column has at most two incoming edges. The squared norm on each cycle is at most two. Summing the three directions gives norm at most $3\sqrt2<17/4$.
* Between temporal links and either spatial parity there are four temporal links per spatial link and six spatial links of that parity per temporal link. The row and column bounds give norm at most $\sqrt{24}<49/10$. From even to odd spatial links the only neighbors are parallel at the two adjacent times, giving norm at most two.

Taking the three group norms of the input and output gives the upper comparison matrix
$$
 M=\begin{pmatrix}9&49/10&2\\0&17/4&49/10\\0&0&9\end{pmatrix}.
$$
The leading principal minors of $144I-M^*M$ are $63,1790649/400,159051519/10000$, all positive. Thus $\Gamma\|Sf\|^2\le144(\|f\|^2-\|Sf\|^2)$, so the positive self-adjoint contraction $P=S^*S$ has centered spectrum in $[0,u]$ with $u=144/(144+\Gamma)$.

### Time propagation

In $P$ the groups return in reverse. We track the support in Euclidean time, allowing unlimited propagation in space.

* Updating temporal links inside an integer slab can only add spatial links at the ends of those time steps or temporal links in the same steps. This does not extend the slab.
* Updating spatial links at one parity extends a slab by at most one tick on each end. An endpoint can extend only if it has the updated parity. The new endpoint then has the opposite parity. A repeat of the same group cannot extend it again.

Therefore $P^j$ acting on a slab enlarges it by at most $2j+1$ ticks on each side for $j\ge1$. In the repeated sweep and its reverse the spatial groups of matching parity at each join count only once. This bound holds at intermediate updates too.

Take centered readings $F,G$ on two slabs with at least $t\ge2$ vacant time steps from one slab endpoint to the other on both sides, measured as the difference of the endpoint cut times. For every $j\le k=\lfloor(t-2)/2\rfloor$,
$$
                      \langle F,P^jG\rangle=\langle F,G\rangle .
$$
At each update the current support of the second reading is disjoint from the first. At least one reading therefore does not depend on the updated link and is fixed by its projection. Move the projection to that side of the pairing.

Use the first-kind Chebyshev polynomial $p(x)=T_k(2x/u-1)/T_k(2/u-1)$. It has value one at $x=1$, hence preserves this pairing exactly. Its supremum on $[0,u]$ is at most $2e^{-2kg_0}$ for $g_0=\operatorname{asinh}(\sqrt\Gamma/12)$, since $2/u-1=\cosh(2g_0)$. Thus for every $0<g\le g_0$,
$$
                |\langle F,G\rangle|
             \le 2e^{3g}e^{-gt}\|F\|\|G\| .                      \tag{5}
$$
Here $2k\ge t-3$. This is the step that retains the square root of the local rate. Applying a stochastic sweep only once per two ticks without the polynomial would lose that scaling.

**Transfer spectrum.** At fixed spatial volume choose a real eigenfunction $\psi$ with eigenvalue $\rho\lambda$, $0<\lambda<1$, where $\rho$ is the leading transfer eigenvalue. Let $\phi$ be the positive Perron vector, both vectors normalized. Apply (5) to the centered readings of $\psi/\phi$ on two opposite spatial cuts of a time-$2t$ ring. This reading is bounded at fixed volume by continuity and strict positivity. Its transfer covariance contains a nonnegative summand $\lambda^t/z_{2t}$ from the vacuum paired with $\psi$, where the normalized trace $z_{2t}$ tends to one. The same expansion is given in [the direct link proof](WILSON_LINK_INFLUENCE.md#3-the-whole-transfer-spectrum). Taking $t$-th roots proves $\lambda\le e^{-g}$ in all sectors.

**Signed band.** For $G$ the time reflection of the slab reading with the two free intervals both of length $t=T/2-w$, the centered covariance is $\int e^{-tE}d\nu(E)$ by inserting the two free transfer powers into the [touching trace](WILSON_SLAB_PERIODS.md). Explicitly a positive pair of levels $i,j$ has its touching weight multiplied by $(\lambda_i/\lambda_j)^t$, since the exponent on $i$ increases by $t$ and that on $j$ decreases by $t$. A null row contributes nothing after separation. All remaining weights are nonnegative, so the mass below $\mu$ is at most $e^{t\mu}$ times this covariance. Equation (5) proves (2) directly, even for spatially extensive readings.

## 4. Integer certificate and scale of the test

For each row in §1 we check $\Gamma L^2\ge c_*$ for every $L$ at or above its starting value. It suffices to check the two inequalities with $i=0,2$,
$$
 (b_* B-c_* A)O-L^2 A(D-O+i J_0)>0,\qquad
 J_0=(R_0+R_2-2R_{11})/4.
$$
Multiply $B,D,O,A,J_0$ by $4L^{32}$. Each is an integer polynomial in $L$ of degree at most 36 in the sense of taking integer values at integer sides. Indeed $L^4 f(j/L)=2j(L-j)[L^2+4j(L-j)]$. The profile products separate by axis. Summing two factors over $j=1,\ldots,L-1-a$ with shift $a=0,1,2$ costs degree at most nine in one dimension, by the polynomial power-sum formula. The cross and floor terms obey the same bound after denominator clearing. The two expressions to test thus have degree at most 74. The [integer checker](scripts/wilson_patch_gap.py) takes the consecutive values from the first $L$ through $L+75$. Their forward differences at the starting side are positive through order 72 and zero at orders 73 through 75. Expansion in nonnegative binomial coefficients proves the inequalities on the full integer tail. The last column follows by $\operatorname{asinh}x\ge x/\sqrt{1+x^2}$.

For orientation, let $I_1=\int_0^1 f=3/5$, $I_2=\int_0^1 f^2=146/315$ and $I_d=\int_0^1(f')^2=164/35$. Then $B/L^4\to I_1^4$, $A/L^4,O/L^4\to I_2^4$ and $(D-O)/L^2\to I_d I_2^3/2$, while $J/L^2\to0$. For the last two limits use $R_0-R(a)=\frac12\sum_x(v(x)-v(x+a))^2$. After division by $L^2$ the interior is a Riemann sum with limit $|a|^2 I_d I_2^3/2$ since the mixed derivative products integrate to zero. The $O(L^3)$ boundary terms have squared differences $O(L^{-2})$ each. Thus the critical coefficient in (4) tends to
$$
                 \frac{I_d}{2I_2}(I_2/I_1)^4
                            =1.7999801\ldots .
$$
This is a sufficient threshold for these weights. No optimality is claimed.

## 5. What remains at a physical scale

Suppose at every sufficiently fine cutoff the actual coefficient admits (1) at some $1000\le L\le UD$, with $D$ the ticks per physical unit and $U$ fixed, using $b_*=2$. There is no need to know the gap at intermediate coefficients. On all sufficiently large physical boxes (5) then gives a decay rate of at least $0.06/U$ in physical units. For example one can apply (5) with the smaller lattice rate $0.06/(UD)$ at every cutoff. The prefactor is uniformly bounded.

For the reconstructed-field conclusion use the common-parameter, bounded cylinder approximation, separated-copy, ordered-limit and density hypotheses of [the clock argument following D55](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/clocks.md#2-spectral-conclusion-at-bounded-observations). The new input replaces the distant-end covariance estimate there. For a fixed bounded approximation take a difference with a fixed positive physical time translate, so the mean vanishes by periodic translation. Apply (5) to the difference and its reflection at a distant separation with the outer box much larger. The variance prefactor may depend on the approximation, held fixed. Interpolate the positive, log-convex reflection pairing between zero and the distant separation, then send that separation to infinity as in D56. This gives the same exponential rate with the actual zero-separation pairing as prefactor. Pass to the separated field limits under the cited hypotheses. The spectral multiplier of the difference is nonzero at each positive energy, giving separation of the positive spectrum from zero. This step needs the hypotheses for the same sequence of coefficients and even time periods.

The remaining input is a lower bound on the local weighted Poincaré constant, uniform over exterior configurations, along the refining sequence. It includes possible slow modes on rare boundaries. An estimate for the mean boundary or for a three-dimensional slice alone does not imply (1). The [Lean audit](scripts/CheckWilsonPatchGap.lean) checks 18 finite scalar and incidence results under their stated inputs, including the order-independent sweep bound. The sharper ordered sweep uses the exact rational checks in the Python record. The operator comparison, locality, spectral and field passages are analytic arguments for review.
