# Testing a Wilson gap on four pairs of parallel cuts

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Rough plaquettes](WILSON_RG_EXIT_AUDIT.md) · [Single-link patch comparison](WILSON_PATCH_GAP.md) · [Finite checker](scripts/wilson_buffer_gap.py) · [Rational record](data/wilson_buffer_gap.json) · [Lean](UnifiedTheory/Audit/WilsonBufferGap.lean) · [Finite-range extension](WILSON_SLAB_TRUNCATION.md#4-combining-this-with-the-four-open-box-tests)

Each update in this argument resamples **every fine link in a block**. The test uses correlations across the overlap of two blocks. This includes a slow mode even if a proposed coarse observable loses all information about it. Each of four open-box tests has a fixed dimensionless threshold as the lattice is refined. We verify them directly in a strong-coupling range. Their validity at physical widths on the weak-coupling sequence is open.

A [quadratic obstruction](WILSON_CUT_SEARCH.md) shows why one cannot take the first box too small at weak coupling. It leaves the test at physical widths open.

## 1. Concrete target

Use the ordinary periodic four-dimensional $SU(2)$ Wilson measure with log weight $\beta\operatorname{Re} U_p$ per plaquette in unit quaternions. No electric sector is selected. Divide each coordinate into cells of $d\ge2$ lattice ticks. Start with periods that are multiples of $d$. A rectangle in cell units has as free variables **all links with at least one endpoint strictly inside** the corresponding vertex rectangle. Hold the remaining links fixed. Retain all action terms meeting the free variables.

Take these four open rectangles, in units of $d$,
$$
  (3,65,65,65),\qquad (3,2,65,65),\qquad
  (3,2,2,65),\qquad (3,2,2,2).
$$
At positions $1,2$ along the first axis record all free links tangent to the respective planes. Write $X,Y$ for these cuts. Under the conditional probability given the exterior define
$$
 \rho(X,Y)=\sup\{|\mathbb E[f(X)g(Y)]|:
     \mathbb E f=\mathbb E g=0,\quad\mathbb E f^2=\mathbb E g^2=1\}.
$$
Take zero if no such pair exists. The test asks for $\rho\le1/8$ in the four rectangles, for every exterior. Equivalently use the second singular value of conditional expectation between the cuts. An exact formula with open integrals and a sufficient cross-ratio test appear in §5.

**If the four tests pass**, the lattice transfer gap on every spatial triple with at least 128 cells per side is at least
$$
      \boxed{\gamma\ge 0.006/d.}                                      \tag{1}
$$
In particular if $d/D\le U$ on the actual history with $D$ ticks per physical unit, this gives a floor $0.006/U$ in physical units, subject to the geometric and field conditions of §7. Only the four boxes at the actual coefficient are tested. We never assume the same tests on successively blocked actions.

More generally replace 65 by $k+1$ and 128 by $2k$. Use any one row. The last two columns give the lower bound for the sum of the block heat-bath generators and the transfer exponent per cell.

| $k$ | Required $\rho$ at most | Block gap $\Gamma$ | Rate $\sigma$ |
|---:|---:|---:|---:|
| 16 | $1/32$ | $0.150$ | $0.0059$ |
| 32 | $1/10$ | $0.095$ | $0.0047$ |
| 64 | $1/8$  | $0.160$ | $0.0060$ |
| 128 | $1/5$ | $0.048$ | $0.0033$ |
| 512 | $1/8$ | $0.160$ | $0.0060$ |

The last row needs no optimized coefficients. For time period $T$ an even number of cells at least $2k$, let $F$ be any real square-integrable slab reading of width $w$ and $t=T/2-w\ge0$. In the notation of the [signed spectral measure](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling),
$$
 \nu_{F-\mathbb E F}((-\infty,\mu))
 \le 2 e^{4\sigma}e^{-(\sigma/d-\mu)t}\operatorname{Var}(F),
                      \qquad 0\le\mu<\sigma/d .                         \tag{2}
$$
The estimate includes the diagonal and negative energy differences and works for readings using all spatial links. The large box need not have small total excited trace.

## 2. From open cuts to a local variance bound

For any collection of links $B$, let $P_B$ integrate them given all remaining links and put $Q_B=I-P_B$. These are orthogonal projections in the equilibrium $L^2$ space. Write $h_B(f)=\langle f,Q_B f\rangle=\|Q_B f\|^2$.

First work on a rectangle with one side $k+1$ cells long. The other sides are held fixed. Use $k$ consecutive two-cell intervals along that side, taking the free links of the corresponding full transverse slabs. These sets cover the parent. Indeed each strictly internal vertex lies strictly inside one of the two-cell intervals along the split axis, including vertices on cell divisions. Intervals whose starts differ by two or more give commuting projections. Their interior vertices are separated by at least two lattice ticks in the split coordinate. A plaquette uses at most one tick there, so no plaquette can touch both free sets. This argument applies also to the periodic coarse grid at the stated minimum sizes.

Adjacent slabs $A,B$ give the three-cell parent $A\cup B$. In its conditional law, $P_A$ and $P_B$ project onto the two exclusive ends. The free links tangent at the first division belong to the left exclusive end and those at the second to the right. Fixing these two cuts separates the left, middle and right actions since a face has extent at most one tick. In particular the exclusive ends form a Markov chain through $X,Y$. Their maximal correlation is exactly the one between $X,Y$, by conditioning in one direction and restricting to cut tests in the other.

Center a test $x$ on this parent, write $p=P_Ax,q=P_Bx$ and suppose $\rho\le r<1/2$. Then
$$
 \|p+q\|^2\le (1+r)(\|p\|^2+\|q\|^2),\qquad
 \langle x,p+q\rangle=\|p\|^2+\|q\|^2.
$$
Cauchy–Schwarz gives $h_A+h_B\ge(1-r)\|x\|^2$. Applying it to $\langle x,(Q_A+Q_B)x\rangle$ gives $\|(Q_A+Q_B)x\|^2\ge(1-r)(h_A+h_B)$. Constants on the parent cancel from both sides. Integrating the result over the exterior yields
$$
  2\langle Q_A f,Q_B f\rangle\ge -r(h_A(f)+h_B(f)).
$$
For the sum $H_1$ along this open chain, nonadjacent cross terms are nonnegative by commutation and each interval has at most two neighbors. Therefore $H_1^2\ge(1-2r)H_1$. Its kernel is precisely the functions of the exterior of the parent. At finite cutoff the density is equivalent to product Haar with bounded density and reciprocal, so invariance under every covered resampling removes every covered coordinate. The spectral theorem gives $H_1\ge(1-2r)Q_{\rm parent}$.

Apply this form inequality first in one axis of a $(k+1)^4$ cell patch, then in each of the three remaining axes of each child. The four shapes in §1 are exactly the shapes used by the pair comparisons. Let $Q_z$ denote the update residual of the two-by-two-by-two-by-two cell block starting at coarse site $z$. The patch sum and its bound are
$$
 H_a=\sum_{z\in a+\{0,\ldots,k-1\}^4} Q_z,\qquad
 H_a\ge\lambda Q_{\rm patch},\qquad H_a^2\ge\lambda H_a,
             \qquad \lambda=(1-2r)^4.                              \tag{3}
$$
The second inequality uses that $H_a$ kills all functions of the patch exterior. No mixing rate for single-link dynamics inside a block is required.

## 3. Passing to any larger torus

Set $H=\sum_z Q_z$, $h=\langle f,H f\rangle$ and $V_u=\sum_z\langle Q_z f,Q_{z+u} f\rangle$. Thus $V_0=h$, $|V_u|\le h$ by Cauchy–Schwarz, and $V_u\ge0$ at torus displacements of maximum norm at least two by commutation. In particular $\sum_u V_u=\|H f\|^2$. Use the shortest componentwise representatives. For ties the overlap below vanishes. Summing $\|H_a f\|^2$ over translations and dividing by $k^4$, the coefficient of $V_u$ is
$$
                  h_k(u)=\prod_{i=1}^4(1-|u_i|/k)_+ .
$$
This counts ordered pairs within a patch. Every torus period has at least $2k$ cells, so the unwrapped displacements of contributing pairs are unique. The lower bound from (3) on this sum is $\lambda h$.

To reduce the loss from unequal overlaps, add nonnegative squares. With $J=\{0,\ldots,k-1\}^4$, a frequency vector $\theta$ contributes the average over independent signs $\epsilon_i=\pm1$ of
$$
 k^{-4}\sum_a\left\|\sum_{j\in J}
         e^{\mathrm i\sum_i\epsilon_i\theta_i j_i}Q_{a+j}f\right\|^2.
$$
These are the sums of the cosine and sine squares in the real space. Average also over permutations of the four coordinates of $\theta$. Call the resulting multiplier of $h_k(u)$ in the coefficient $B_\theta(u)$. It is the permutation average of $\prod_i\cos(\theta_i u_i)$. Frequencies are local to a patch, so they need no relation to the periods.

With nonnegative weights $w_\theta$ the new coefficients are $C(u)=h_k(u)(1+\sum_\theta w_\theta B_\theta(u))$. For any $A>0$ put
$$
 \mathcal E=C(0)-A+\sum_{\|u\|_\infty=1}|C(u)-A|
           +\sum_{\|u\|_\infty\ge2}(C(u)-A)_+ .
$$
The two signs of a displacement are counted separately. Then
$$
 \lambda h\le\sum_u C(u)V_u
       \le A\|H f\|^2+\mathcal E h,\qquad
 H^2\ge\frac{\lambda-\mathcal E}{A}H.                               \tag{4}
$$
The kernel consists of constants, by the same product-space argument since the blocks cover every link. This yields the asserted block gap whenever $\mathcal E+A\Gamma\le\lambda$.

For example take $k=512$ and add no squares. Write $v=1-1/k$ and $A=v^2$. Every commuting offset at distance at least two has overlap at most $1-2/k\le A$. There are $8,24,32,16$ neighboring offsets with respectively one through four nonzero entries. Thus
$$
 \mathcal E=1-v^2+8(v-v^2)+32(v^2-v^3)+16(v^2-v^4)<0.144 .
$$
With $r=1/8$ this already gives $\Gamma\ge0.16$.

For the four shorter tests the [record](data/wilson_buffer_gap.json) specifies rational weights in units of $10^{-8}$. Each digit from 0 through 6 encodes a cosine, respectively $1,0.8660254,1/2,0,-1/2,-0.8660254,-1$. The [checker](scripts/wilson_buffer_gap.py) computes every multiple by the polynomial recurrence $c_{j+1}=2c_1 c_j-c_{j-1}$. Once $h_k(u) C(0)\le A$, a commuting displacement costs zero. The finite enumeration groups the rest by sorted absolute coordinates, with their exact sign and permutation counts. The weights were selected by linear programming. Only the checked rational inequalities matter.

| $k$ | $A$ | $\mathcal E$ at most |
|---:|---:|---:|
| 16 | 0.84718 | 0.634520349 |
| 32 | 0.92245 | 0.317991016 |
| 64 | 0.96084 | 0.159789335 |
| 128 | 0.98030 | 0.080132958 |

## 4. Transfer and physical rate

Order one sweep $S$ of the projections $P_z=I-Q_z$ by even starting times in cell units first, then odd, with any order within each group. At each update let $b_j$ be the norm removed. Its square is the loss of squared norm. Immediately after updating $i$ the residual $Q_i$ vanishes on the current test. Later commuting updates cannot increase its norm, and each later noncommuting one can increase it by at most $b_j$. Bound the column of final residual norms by the matrix of later potentially noncommuting neighbors acting on $b$.

Within either parity there are at most 26 such neighbors per row and column. Between the parities there are at most 54, all from early rows to late columns. A matrix with entries zero or one and both degrees bounded by $c$ has norm at most $c$ by two applications of Cauchy–Schwarz. Thus the squared residual sum is bounded by $65^2\sum b_j^2$ since
$$
             (26x+54y)^2+(26y)^2\le65^2(x^2+y^2).
$$
Apply (4) to $Sf$ for centered $f$, and put $R=S^*S$. Then
$$
          0\le R\le u I\quad\text{on centered tests},\qquad
          u=65^2/(65^2+\Gamma).
$$

For centered readings $F,G$ on two time slabs with both free intervals at least $t$, the pairing $\langle G,R^jF\rangle$ is unchanged from $\langle G,F\rangle$ whenever $t\ge(2j+2)d$. To see this, group consecutive sweeps with the same parity. There are $2j+1$ alternating groups for $j\ge1$. Within one group the time intervals of the updates are disjoint or identical, touching only at fixed planes. Each updated function can gain dependence only within the corresponding closed two-cell time interval. The first group extends each end to at most the next boundary of its parity, costing at most $2d$. Each new parity costs at most one additional cell at each end. An update with no variable in the current support acts trivially. All other updates leave $G$ fixed, so they preserve the pairing by self-adjointness. At equality, tangential links on the final plane are fixed. The same conclusion for $j=0$ is immediate.

Take $j=\max(0,\lfloor(t/d-2)/2\rfloor)$. Use $T_j(2R/u-1)/T_j(2/u-1)$ where $T_j$ is the first-kind Chebyshev polynomial. Its value at one is one. Its norm on centered tests is at most $2\exp(-2j\operatorname{asinh}(\sqrt\Gamma/65))$. All chosen rates satisfy $\sigma^2(65^2+\Gamma)<\Gamma$, so $\sigma\le\operatorname{asinh}(\sqrt\Gamma/65)$. Consequently
$$
     |\langle G,F\rangle|\le2 e^{4\sigma-\sigma t/d}\|G\|_2\|F\|_2.   \tag{5}
$$
For a slab and its reflection the signed spectral expansion weights each energy $E$ by $e^{-tE}$ with nonnegative coefficients. This gives (2). For an excited transfer eigenfunction $\psi$ of eigenvalue ratio $q>0$ choose the test $\psi/\phi$ on the spatial cut, where $\phi$ is the strictly positive Perron vector and both vectors are normalized. On an even ring with opposite cuts separated by $t$, the centered pairing is at least $q^t/z_{2t}$ by the vacuum-to-excited summand, where $z_{2t}$ is the normalized trace. The test is bounded at fixed spatial volume by continuity and compactness. Let $t$ grow through multiples of $d$ on this volume, use $z_{2t}\to1$, and take roots. This yields (1) and its other rows. This last step uses the **same coefficients** for arbitrarily long clocks.

## 5. A test using ordinary open integrals

For each pinned box write the joint cut measure as $a(dx)K(x,y)b(dy)/Z$ where $a,b$ include the left and right caps and $K$ is the positive integral over the middle cell with its lateral walls fixed. Any one-end factors can be moved into the caps. The operator giving the singular values is the integral operator with kernel
$$
         \frac{K(x,y)}{\sqrt{K b(x)K^*a(y)}}
$$
from $L^2(b)$ to $L^2(a)$, by conjugating the conditional expectation with the square roots of the marginal densities relative to $a,b$. It is compact, with top singular value one. This is an exact test on the finite lattice.

Here is a sufficient test which uses **only the middle cell**. For each of the four cross sections and each lateral wall, bound
$$
    \Omega(K)=\sup_{x,x',y,y'}\log
        \frac{K(x,y)K(x',y')}{K(x,y')K(x',y)}
       \le 4\operatorname{atanh} r .                               \tag{6}
$$
For $r=1/8$ it suffices to use $1/2$ on the right. Indeed for two conditional laws of $Y$ at $x,x'$ the likelihood ratio lies in $[a_0^2,b_0^2]$, where $b_0/a_0\le e^{\Omega/2}$. It has mean one. If $b_0>a_0$, bounding its positive excess above one by the linear secant gives total variation at most
$$
        \frac{(1-a_0^2)(b_0^2-1)}{b_0^2-a_0^2}
        \le\frac{b_0-a_0}{b_0+a_0}\le\tanh(\Omega/4).
$$
The middle inequality reduces to $(a_0 b_0-1)^2\ge0$. The constant case has zero variation. This works in both directions, so a round trip contracts oscillations by at most $\tanh^2(\Omega/4)$. Each nonzero eigenfunction of the round trip has a bounded continuous version at finite cutoff. Applying the oscillation bound to the nonconstant eigenfunctions gives $\rho\le\tanh(\Omega/4)$.

This gives a precise way to use a coarse calculation. If
$$
  \log K(x,y)=s(x)+t(y)+\log K_0(U(x),V(y))+\mathcal R(x,y),
$$
then $\Omega(K)\le\Omega(K_0)+4\|\mathcal R\|_\infty$, and one can instead use just the supremum of the mixed difference of $\mathcal R$. For the main row a coarse diameter $0.4$ and a residual at most $0.025$ suffice. A gap in the pushforward law of $U,V$ alone gives no such comparison. For example take a product channel with one perfectly independent visible bit and a second hidden fair bit copied with a small error probability $\epsilon$. Its visible correlation is zero and its full correlation is at least $1-2\epsilon$.

## 6. Direct verification at small coefficient

Use the [single-link chord estimate](WILSON_LINK_DIAMETER.md#1-one-flux-suffices-for-the-chordal-estimate). Each shared face costs at most $\beta/4$, so the sum of influences on a link, counting fixed boundary links too, is at most $s=9\beta/2$. Take $s<1$. Interpolate the bottom action linearly between cut values $x,x'$ in the logarithms of the two middle integrals with top cuts $y,y'$. This preserves the influence bound since the modified face at each endpoint is a convex combination. The derivative of the log integral is the expectation of the change in bottom action. The mixed log difference in (6) is therefore an integral of differences of expectations between the two top specifications.

Under these two specifications, any test with coordinate chord constants $c_i$ has expectation difference bounded by $2\sum_i c_i s^{\ell_i}$ where $\ell_i$ is the shortest number of cofacial moves from link $i$ to a varied upper link. Indeed the single-link iteration sums the nonnegative influence weights of paths stopped upon hitting the boundary. Give each transition its influence divided by $s$ as probability and kill the unused mass. A contributing path has at least $\ell_i$ steps, giving the factor $s^{\ell_i}$ since total hitting probability is at most one. This is also the conditional-expectation telescoping argument of the [line comparison](WILSON_LINK_DIAMETER.md#2-one-tube-and-its-exterior). At $\beta=0$ the claim is immediate.

Disregard terms depending only on the bottom. There are at most $3V_\perp$ normal faces there with $V_\perp$ the product of transverse side lengths in ticks. Indeed each free tangential cut link gives one such face. Each uses at most three other links, with change in coordinate constant at most $2\beta$ for the difference test. Their midpoint times are at most one tick above the bottom, so $\ell_i\ge d-1$. For $k=64$ this gives
$$
       \Omega(K)\le36\beta(65d)^3 s^{d-1}.                         \tag{7}
$$
Exact rational calculations give less than $1/2$ for $0\le\beta\le0.20,\ d\ge310$ and for $0\le\beta\le0.22,\ d\ge4100$. The ratio of successive bounds in $d$ is $s(1+1/d)^3$, decreasing and below one from the indicated starting points. This verifies the four open tests in these ranges. The [direct star method](WILSON_STAR_GAP.md) already gives better periodic rates there. The loss of the factor $s<1$ prevents applying (7) at weak coupling.

## 7. Physical limit and the remaining estimate

At a given coefficient one needs a **single** cell size, which may change with the cutoff. With equal cells, use compatible periods. If exact divisibility is unavailable, put down $m$ cells of integer lengths differing by at most one, with $m$ the largest even integer at most the period divided by $d$. For periods at least $2kd$, every cell has length in $[d,2d]$. In this variant test each of the four types with the actual cell lengths, orientations and ordering of consecutive triples, including both shorter and longer cells. This is an additional geometric range. Overlaps and incidence counts use cell indices and are unchanged. The bound (5) uses the largest time cell width $d_{\max}$ in place of $d$. For the lattice gap at fixed spatial volume one can still take equal time cells. Formula (7) was for equal cells.

In a physical sequence suppose $d_{\max}\le UD$ for fixed $U$, and all large reference boxes meet the tests at their actual coefficients. Then (5) gives a rate $\sigma/U$ in physical units. Use the common-parameter, bounded cylinder approximation, reflection, density and ordered-limit assumptions in the [physical argument](WILSON_PATCH_GAP.md#5-what-remains-at-a-physical-scale). In particular use differences with a fixed positive time translate to remove static components. For each fixed approximation, reflection positivity gives a positive log-convex pairing as a function of separation. Interpolating from zero to a remote separation and then sending the latter to infinity removes the bounded prefactor in (5). Passage to the separated field limits yields the same exponential rate, and the time-difference multiplier is nonzero at every strictly positive energy. The conclusion is separation of positive spectrum from zero under these assumptions. A construction and uniqueness of the continuum vacuum require their own arguments.

The [Lean checks](scripts/CheckWilsonBufferGap.lean) cover projection angles, chain and overlap inequalities, sweep estimates, and the likelihood-ratio secant. The graph, conditional measure, Chebyshev and reconstruction arguments above are written proofs. The [Python check](scripts/wilson_buffer_gap.py) reproduces the rational overlap and rate certificates including (7). None of these checks establishes the required cut comparison at the refining coefficients.
