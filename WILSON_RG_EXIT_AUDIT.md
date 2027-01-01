# A Wilson bound on simultaneous defects before blocking

[Wave 10 large-field proposal](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE10_SHARP_BRG_PINCH.md) · [Finite-size exit proposal](mass_gap_swarm_20261221/route_a_pressure/WAVE10_FINITE_BOX_RG_EXIT.md) · [Arithmetic checks](scripts/wilson_rg_exit_audit.py) · [Record](data/wilson_rg_exit_audit.json) · [Slab extension](WILSON_SLAB_TRUNCATION.md)

## 1. Result and scope

Work on the ordinary periodic four-cube of even side $n\ge6$ with $V=n^4$ vertices, independent probability Haar as base measure and $SU(2)$ links. Put $d_p=1-\frac12\operatorname{Tr} U_p$. Write
$$
 Z(\mathbf c)=\int\exp(-\sum_p c_p d_p)\,dU,\qquad
 f_n(s)=V^{-1}\log Z(s)
$$
where $Z(s)$ has constant coefficient $s$. Let $w(t)$ be the one-plaquette integral of $\exp[-t(1-\frac12\operatorname{Tr}U)]$ against probability Haar and $L_b=-\log w(6b)$. For **any** $0\le c_p\le b$,
$$
 \boxed{\displaystyle
 \log\frac{Z(\mathbf c)}{Z(b)}
 \le\sum_{p:c_p\ne b}
 \left[\frac{f_n(c_p)-f_n(b)}6+\frac{72L_b}{n}\right].}             \tag{1}
$$
The main term is exact for a spatially constant isotropic change. [Section 6](#6-compressing-the-transfer) applies the same estimate on long tori. At the nominal running slope it allows removal of spatial rough components of size 345 and up with vanishing error in bounded physical energies, at a fixed physical volume and with roughness $d_p\ge1/32$. The error is proportional to the number of modified faces even for one isolated defect. This comparison uses axial and diagonal transfers on the actual Wilson measure.

Here is a consequence for the events in Wave 10 Route D §2.3. At a vertex $v$, let $B_v$ mean either

* $\sum_{p\ni v}d_p\mathbf1_{d_p\le\delta}>E$ over the 24 incident faces, or
* $d_p>\delta$ on at least one of the six positive faces based at $v$.

For each row below, all $b\ge b_0$, all even $n\ge2^{18}$ and **every** specified set of vertices $\Gamma$,
$$
 \boxed{\displaystyle \mathbb P_b\left(\bigcap_{v\in\Gamma} B_v\right)
                    \le (0.0228)^{|\Gamma|}.}                     \tag{2}
$$

| $b_0$ | $E$ | $\delta$ | Lower bound on $M(E,\delta)$ |
|---:|---:|---:|---:|
| 142 | 0.710 | 0.071 | 0.015 |
| 175 | 0.580 | 0.058 | 0.26 |
| 180 | 0.560 | 0.056 | 0.30 |
| 220 | 0.460 | 0.046 | 0.50 |

Here $M=2-8\delta-6\delta\tan(\arccos(1-\delta)/4)-\sqrt{8E/3}$ is the **scalar expression** used in the proposed small-field test, even omitting its positive curvature correction. These bounds replace the Gaussian probability assumption of (2.6) there at the indicated parameters. They do not establish the proposed curved Hessian lower bound, a polymer representation, or the same estimates under conditioning or subsequent changes of action.

## 2. Repeating one layer and choosing a signed vertex

Consider a coordinate direction of period $h\ge2$. It can close with a translation of the transverse torus. Record crossings at layer $t$ by the transfer $T_t$ from one spatial link configuration to the next. Record the within-layer Boltzmann weights by a multiplication operator $D_t$. Place all couplings on their actual plaquettes.

For clarity, before integrating temporal links the one-edge kernel at coefficient $c$ in temporal gauge is $e^{-c}e^{c u\cdot v}$ on unit quaternions. It is positive as an operator by the series of tensor powers, including $c=0$. The product over the spatial edges commutes with vertex gauge projection since simultaneous gauge transformations on both copies preserve each dot product. Temporal integration supplies that projection. Thus $T_t$ is positive trace class, also for varying transverse coefficients. The tensor series gives trace one before projection. Gauge averaging and the bounded multipliers are legitimate on the full spatial Haar space.

Take the trace of the ordered product of $D_t^{1/2}T_tD_{t+1}^{1/2}$ with the closing translation, using the shifted copy of $D_0$ at layer $h$. Split each crossing by $T_t^{1/2}$. Schatten Hölder with $2h$ equal exponents and the terminal unitary gives
$$
 \log Z\le\frac1{2h}\sum_{t=0}^{h-1}\sum_{\epsilon=0,1}
           \log\operatorname{Tr}[(D_{t+\epsilon}T_t)^h].             \tag{3}
$$
Each trace is an ordinary untwisted torus with the selected crossing layer and the selected static layer repeated. The formula follows by taking the $2h$ norm of $D^{1/2}T^{1/2}$ or its adjoint. The static multiplier at the shifted end is read in the covering coordinates of that strip.

On an ordinary torus apply (3) once along each axis. The resulting pressure per site is bounded above by the **mean** pressure per site of a theory homogeneous in position with six possibly different coefficients. To sample them, choose one uniform vertex $x$ and four independent uniform bits $\epsilon_i$. For orientation $ij$ use the face based at $x-\epsilon_i e_i-\epsilon_j e_j$. In fact along axis $i$ the crossing layer has lower coordinate $t_i$ while all other faces have coordinate $t_i+\epsilon_i$. Thus $x_i=t_i+\epsilon_i$ works simultaneously for all six choices. Each orientation samples its original faces uniformly.

## 3. Mixing the six orientations by diagonal reflection

Let $P_n(c)$ denote pressure per site on the cube with six constant orientation values $c=(c_{ij})$. Choose two distinct axes $i,j$. Use height $u=x_i+x_j$ and $d_\pm=e_i\pm e_j$. The ordinary cube has periods $n d_-$ and $(n/2)d_++(n/2)d_-$ in their plane.

We use the diagonal strip factorization [of (A4)–(A5)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#3-a-second-positive-transfer-for-the-very-same-wilson-weights). The two paths around an $ij$ face between its equal-height vertices have transports $q,r$ along the same chord. Give that wall one standard four-dimensional Gaussian $w$ per such chord and split the face exactly by
$$
 e^{-c_{ij}(1-q\cdot r)}
  =\int e^{\sqrt{c_{ij}}w\cdot q-c_{ij}}
        e^{\sqrt{c_{ij}}w\cdot r-c_{ij}}\,d\gamma(w).
$$
All other faces lie in a strip or a wall. Split wall multipliers in halves. The resulting one-height strip operators are Hilbert–Schmidt by Gaussian integrability. For anisotropic coefficients successive strips need not be adjoints. Instead apply Schatten Hölder with exponent $n$ to the $n$ operators and drop the unitary closing shift. The $n$th power of each norm is the trace of an alternating strip and its adjoint, repeated $n/2$ times. Reflection through a height wall fixes the transverse links and the oriented chord variables. It sends $e_i$ to $-e_j$ and $e_j$ to $-e_i$, preserving the real face prices under reversal. Hence this repeated trace is the partition function with

* periods $n d_-,(n/2)d_+$ in the plane, the other two periods unchanged,
* $c_{ij}$ and the fully transverse coupling unchanged, and
* $c_{ik},c_{jk}$ interchanged on alternate strips for each $k\ne i,j$.

Here $ik$ and $jk$ faces belong to the strip at their lower height. Which parity swaps depends only on the starting strip. Both resulting tori have volume $V$.

The two planar periods also have basis $(n/2)(e_i+e_j),2ne_j$. Apply (3) along $i$ first, with $h=n/2$, transverse period $2n$ along $j$, and closing shift $n/2$ in $j$. Apply it along the other axes on the resulting ordinary torus. In the signed-vertex rule each $ik$ face now comes from height $x_i+x_j-\epsilon_i$ and each $jk$ face from $x_i+x_j-\epsilon_j$. This works at the seam too by taking $x_i=t_i+\epsilon_i$ in covering coordinates. Conditional on the bits, $x_i+x_j$ has uniform parity because the $j$ period is even. Consequently the new orientation array $c'$ is sampled as follows.

1. Retain $c_{ij}$ and the complementary orientation.
2. For $a=i,j$ independently choose $r_a$ uniformly from $\{i,j\}$. Set $c'_{ak}=c_{r_a k}$ for both $k\notin\{i,j\}$, using the same choice for those two entries.

Thus the mean count of each coefficient is preserved. The rectangular output has sides $n/2,2n,n,n$.

**Cost of returning to the cube.** For an ordinary homogeneous orientation array with entries bounded by $b$, let $K$ be the transfer along $i$ with $m$ transverse sites. Write $\lambda$ for its norm. Its trace is at most one by §2. Also $\log\lambda\ge -3m L_b$. To see this, on a periodic box of volume $W$ gauge a spanning tree to identity by successive vertex frames. The remaining $3W+1$ links have product Haar as base. Use for each the trial density $e^{-6b(1-\operatorname{Re}U)}/w(6b)$ with mean quaternion $a\in[0,1]$ real. Each face with $k$ remaining links has mean price $1-a^k\le k(1-a)$. Each remaining link belongs to six faces. Jensen after changing measure gives
$$
                 \log Z\ge (3W+1)\log w(6b),                     \tag{4}
$$
since the trial entropy term $6b(3W+1)(1-a)$ covers the action cost. Here periods are at least three and $\operatorname{Re}$ is half the fundamental trace. Let the time length tend to infinity to obtain the claim.

Since $1\le\operatorname{Tr}(K/\lambda)^s\le1/\lambda$ for $s\ge1$, lengthening $i$ from $n/2$ to $n$ loses at most $\Delta=6L_b/n$ in pressure per site. Shortening $j$ from $2n$ to $n$ can only increase pressure by monotonicity of Schatten norms in that direction. In particular
$$
                  P_n(c)\le\mathbb E P_n(c')+\Delta.               \tag{5}
$$

## 4. From the orientation estimate to sparse modifications

Choose $\{i,j\}$ uniformly among the six pairs at each step of §3. Regard orientations as edges of the complete graph on four axes. Let $D(c)$ count the 12 unordered adjacent edge pairs having different values. For one adjacent pair, its two source edges under the random replacement coincide precisely when the chosen axes are the two unshared endpoints and both choices pick the same source. This has probability $1/12$. Otherwise they remain adjacent. Indeed a changed common endpoint is moved the same way in both edges, and if one of the edges is $ij$ that edge retains both possible endpoints. Permutation symmetry gives
$$
                \mathbb E D(c')=\tfrac{11}{12}D(c).
$$
The minimum positive $D$ is at least four. The adjacency graph has degree four. A nonempty color class of size $r\le3$ contributes at least $r(5-r)\ge4$ crossing pairs. Thus the expected number of steps until all colors agree is at most $\sum_{s\ge0}(11/12)^sD(c)/4=3D(c)$.

Stop (5) at agreement. The pressures are bounded for fixed $b$ and the expected final pressure is $\tfrac16\sum_{i<j} f_n(c_{ij})$ by preservation of expected counts. Therefore
$$
 P_n(c)\le\tfrac16\sum_{i<j} f_n(c_{ij})+3D(c)\Delta.
$$
Since $D(c)\le4\#\{ij:c_{ij}\ne b\}$, averaging this over the signed vertex in §2 and multiplying by $V$ proves (1). This also proves the homogeneous anisotropic upper by the six isotropic pressures with vanishing error as $n\to\infty$ at fixed $b$.

For example, take $c_p=\lambda_p b$ on a set $F$, with $\lambda_p\in[\lambda_*,1]$, $\lambda_*>0$ fixed. For $n\ge b$ the [direct Wilson mean estimate](WILSON_MEAN_DIRECT.md) integrated in the coefficient gives
$$
 \log \mathbb E_b\exp\left(b\sum_{p\in F}(1-\lambda_p)d_p\right)
 \le \tfrac34\sum_{p\in F}\log(1/\lambda_p)
      +O_{\lambda_*}\left(|F|\,b^{-1/29}\log b\right).
$$
This recovers the Gaussian determinant upper to leading order uniformly over arbitrary sets. The explicit results below use only (1) and elementary finite estimates.

## 5. Explicit finite bounds

For $0<r<b$ put
$$
 A(b,r,n)=\tfrac34\log\frac{6b}{r+1/4}
  -\tfrac12\log(1-1/(8b))+\frac{73}{n}
       \left(\tfrac32\log(6b)+\tfrac12\log(\pi/2)-\log(1-1/(8b))\right).
$$
For $b\ge1$ this bounds the summand in (1) at $c_p=r$. Indeed, retain only the $3n^3(n-1)$ axial faces between successive layers excluding the seams and drop all other factors in the numerator. After gauging the open axial links to identity the successive increments of each transverse link are independent Haar under the base measure. This gives $f_n(r)\le3(1-1/n)\log w(r)$. Combine with (4). Direct integration of the price density $(2/\pi)\sqrt{y(2-y)}$ on $[0,2]$ gives
$$
 \sqrt{2/\pi}\,t^{-3/2}(1-3/(4t))
 \le w(t)\le\sqrt{2/\pi}\,(t+1/4)^{-3/2}.
$$
Use $1-y/2\le\sqrt{(1-y/2)_+}\le e^{-y/4}$ on $y\ge0$. The boundary contributions beyond $\tfrac12\log(w(r)/w(6b))$ cost at most $(72/n+1/(2n)+1/(6V))L_b\le73L_b/n$.

Fix a type assignment on $\Gamma$. Let $m_0$ vertices require the truncated sum and let $m_1$ require a specified high face each. These $m_1$ faces form a set $F_1$ of distinct faces. For $p\notin F_1$ let $\theta_p$ be one quarter of the number of type-zero vertices on $p$. Then $\theta_p\in[0,1]$ and $\sum\theta_p\le6m_0$. On the assigned event,
$$
     \sum_{p\notin F_1}\theta_p d_p>m_0 E/4,\qquad
     \sum_{p\in F_1}d_p>m_1\delta
$$
when the respective count is positive. The high faces give zero truncated price. Use exponential Markov with coefficients $b-r_0$ and $b-r_1$ respectively. For the fractional changes on $p\notin F_1$, replace each coefficient $b-\theta_p(b-r_0)$ by $r_0$ with probability $\theta_p$ and $b$ otherwise. Convexity of $\log Z$ in all couplings bounds it by the average of the endpoint logs. This scales even the boundary cost in (1) by $\theta_p$. Summing over assignments yields (2) with base
$$
  q=\exp[-(b-r_0)E/4+6A(b,r_0,n)]
               +6\exp[-(b-r_1)\delta+A(b,r_1,n)].                \tag{6}
$$
Take $r_0=18/E-1/4,\ r_1=3/(4\delta)-1/4$. Both lie in $(0,b_0)$. The [outward arithmetic](scripts/wilson_rg_exit_audit.py) checks $q<0.0228$ at each starting point. The bound decreases for larger $n$ and larger $b$ by $\partial_b A\le(3/4+109.5/n)/b$ and the checked strict inequalities on the two slopes.

In particular the probability that the bad component of a specified vertex has size at least $m$ is at most $(8^2)^{m-1}q^m$ by encoding a depth-first walk. A more useful bound follows by counting rooted subtrees of the degree-eight covering tree. Fix an ordering and lift one spanning tree of each connected set containing the root. Its projection recovers the set. The branch series satisfies $B=y(1+B)^7$ and the root series is $y(1+B)^8$. At $y=(1/6)(6/7)^7$ the iterates from zero stay at most $1/6$, so the probability is at most
$$
                    \tfrac7{36}(q/y)^m,\qquad q/y<0.403 .
$$
A component of size at least $m$ contains a connected subset of size exactly $m$ through the chosen vertex, so no sum over larger sizes is necessary. The bound on $q$ also falls below the numerical neighbor-incompatibility threshold of Wave 10 at its trial parameter $B=1/16$. That comparison of numbers alone gives no convergent expansion for an interacting field.

## 6. Compressing the transfer

### 6.1 Long tori

Both (1) and its explicit upper $A$ in §5 hold on $n^3\times H$ for every positive integer multiple $H$ of $n$, replacing $V$ by $n^3H$ and $f_n$ by the pressure on that rectangle. Keep $n$ even. The signed-vertex step is unchanged. For the diagonal step on two spatial axes, $H$ is an untouched spectator. For two axes of lengths $n,H$ respectively, use $i$ for the shorter one. In their plane the original periods have basis
$$
       H d_-=(H/n)n e_i-H e_j,\qquad
       n e_i=(n/2)d_++(n/2)d_- .
$$
These vectors have determinant of absolute value $nH$ and generate both original periods. In particular there are $n$ height strips and each wall has $H$ sites per transverse coordinate pair. Diagonal Hölder removes the closing translation, leaving periods $H d_-$ and $(n/2)d_+$. Subtract the first from $2H/n$ times the second to get $2H e_j$. This is a unimodular basis change. The ordinary $i$ transfer now has length $n/2$ with closing shift $n/2$ in the $j$ circle of length $2H$. Its signed-vertex rule again has uniform parity conditional on the bits. Restoring the $n,H$ rectangle costs at most $\Delta$ by lengthening $i$ and shortening $j$. In (4) and the axial upper of §5 the estimates only improve, using the long direction for the axial upper. Thus all error bounds used in $A$ are independent of $H$.

There is also a short comparison covering arbitrary rectangular periods, useful when the times are not multiples of $n$. Let $l\ge6$ be the largest even integer at most the shortest period. Apply (3) on the original rectangle in all axes. Each resulting orientation array $c$ is spatially constant. When $c$ differs from the baseline $b$ in at least one entry, shorten all periods to $l$ for an upper bound on its pressure. Compare the baseline on the rectangle with that on this cube by changing one period at a time. The loss is at most $3L_b/l$ per direction by the bound on $\operatorname{Tr}(K/\lambda)$ in §3. Thus the pressure difference on this rectangle is at most
$$
 \sum_{ij:c_{ij}\ne b}\left[
       \tfrac16(f_l(c_{ij})-f_l(b))+\tfrac{84L_b}{l}\right].
$$
Indeed §4 contributes $72L_b/l$ per changed entry and there is at most $12L_b/l$ additional cost for the entire array. When no entries change the pressure difference is exactly zero. Average over the signed vertex as before. For arbitrary modified faces the same bound on the **log** ratio follows by summing over those faces. This yields a version of $A$ with $73/n$ replaced by $85/l$.

### 6.2 From a repeated event to an operator bound

Let $P$ be the positive self-adjoint one-tick transfer at coefficient $b\ge1$ on the spatial cube of side $n$, divided by its largest eigenvalue. Work in the symmetric Haar realization. All cutoffs here are gauge invariant, so the bounds also hold in the gauge-invariant sector. Let $M_F$ multiply by the indicator of $d_p\ge R$ for every face in a prescribed spatial set $F$ of size $m$, with $0<R<2$. Put
$$
             a=\exp[-(b-r)R+A(b,r,n)],\qquad 0<r<b .
$$
At each of the $H$ times impose this *same* event. Cyclic integration and (1) with all $mH$ marked coefficients equal to $r$ give
$$
 \frac{\operatorname{Tr}[(P^{1/2} M_F P^{1/2})^H]}
      {\operatorname{Tr}P^H}
 =\mathbb P_{n,H,b}\{\text{event at every slice}\}\le a^{mH}.     \tag{7}
$$
Here and below the trace in the numerator is of the indicated operator raised to the $H$th power. Both operators are positive trace class. Let $H\to\infty$ through multiples of $n$ at fixed $n,b$. Taking $H$th roots gives
$\|P^{1/2}M_F P^{1/2}\|\le a^m$. No conditional probability bound on the exterior is needed.

Connect spatial plaquettes sharing a link. Let $M$ be the indicator of a connected component of at least $m$ faces with $d_p\ge R$. There are $3n^3$ roots. Each face has at most 12 neighbors, so a depth-first traversal of a chosen rooted spanning tree of a connected $m$-set takes $2m-2$ steps with at most 12 choices per step. Its visited set recovers the original set. Using an exact $m$-subset of any larger component and summing positive operators gives
$$
      \|P^{1/2} M P^{1/2}\|\le \varepsilon
        :=3n^3\,12^{2m-2}a^m.                                    \tag{8}
$$
The same estimate works for a graph of larger uniformly bounded degree by replacing 12 by that degree. When $m>3n^3$ the event is empty.

Take the hard cutoff $Q=1-M$, or any real multiplication $0\le Q\le1$ equal to one outside the event in (8). Write $\widehat P=QPQ$ and $T=P^{1/2}Q^2P^{1/2}$. Since $0\le1-Q^2\le M$, we have $0\le P-T$ and $\|P-T\|\le\varepsilon$. Also $\|(1-Q)P^{1/2}\|\le\sqrt\varepsilon$. The compact operators $\widehat P$ and $T$ have the same nonzero eigenvalues with multiplicities by reversing the two factors. Hence in decreasing order, padding with zeros as needed,
$$
 \boxed{\quad
  0\le\lambda_j(P)-\lambda_j(\widehat P)\le\varepsilon,\qquad
  \|P^k-\widehat P^k\|\le2\sqrt\varepsilon+(k-1)\varepsilon
      \quad(k\ge1).\quad}                                       \tag{9}
$$
The first claim is min–max. For the second use $\widehat P^k=Q P^{1/2} T^{k-1} P^{1/2}Q$ and telescope the middle product of contractions. The square root is paid only at the two ends.

### 6.3 Physical scaling and cutoff conventions

Take $D$ ticks per physical unit, $\log n/\log D\to1$, $n$ even, and **assume** $\liminf b/\log D\ge\xi>0$. Keep $m,R,r$ fixed. Since $A=O(\log b)$ uniformly here, $\varepsilon\le D^{3-mR\xi+o(1)}$ in the upper logarithmic sense. This uses a lower slope, which would not follow from an upper calendar alone. At the nominal $\xi=11/(3\pi^2)$ of [the companion J2–J3 hypotheses](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/refine/calendar.md#1-histories-and-the-extra-inputs), the following integer choices suffice.

| Threshold in the support of the removed part | One-tick norm error $o(1)$ | Bounded physical energies and powers $k=O(D)$, error $o(1)$ | One-tick norm error $o(1/D)$ |
|---|---:|---:|---:|
| $d_p\ge1/32$ | 259 | 345 | 431 |
| $d_p\ge1/64$ | 517 | 690 | 862 |

The columns require $mR\xi>3,4,5$ respectively. In the middle column, $D\varepsilon\to0$. For all levels with $-D\log\lambda_j(P)$ bounded, $\lambda_j(P)$ stays above $1/2$ eventually, and (9) controls their log energies by $O(D\varepsilon)$ uniformly. Dividing $\widehat P$ by its own largest eigenvalue changes the log energies and the powers $k=O(D)$ by at most $O(D\varepsilon)$ as well, since $1-\varepsilon\le\|\widehat P\|\le1$.

**Trace ratios on physical rectangles.** For a spatial cube and any time $H$ let $l$ be the even lower rounding in §6.1 and suppose $l\ge6$. Let $\varepsilon'$ be the quantity (8) with the more general $A$ of that section. The same spatial counting argument on a single time layer and a union bound over time give
$$
 0\le1-\frac{\operatorname{Tr}\widehat P^H}{\operatorname{Tr}P^H}
    =\mathbb E_{n,H,b}\left[1-\prod_{t=1}^H Q(X_t)^2\right]
    \le H\varepsilon' .                                           \tag{10}
$$
This uses the original Perron normalization on both sides. Consequently when $n,H$ are both of order $D$ the middle column also makes the error in the log partition tend to zero, including at clocks $n/2,n,3n/2$ in the [pressure test](WILSON_PRESSURE_EXIT.md). This is an absolute error at fixed physical sizes. It does not upper bound the retained log partition.

The first row uses the hard event or a cutoff supported there. For comparison with [Route D §3.3](mass_gap_swarm_20261221/route_d_rg_bridge/REPORT.md), the [Lean spatial defect](UnifiedTheory/Clay/YangMills/SpatialWilsonPlaquetteKernels.lean#L18) with the [fundamental character](UnifiedTheory/Clay/YangMills/WilsonSingleLinkStaples.lean#L188) is $2d_p$. Its [continuous ramp](UnifiedTheory/Clay/YangMills/WilsonPlaquetteColumnTail.lean#L48) at parameter $1/32$ starts immediately above $d_p=1/64$ and reaches one at $d_p=1/32$. Thus for a cutoff built by taking products of these ramps on connected patterns and a union supported where at least one product is nonzero, use the second row. This argument concerns the ordinary symmetric one-tick realization specified above.

## 7. What still separates this from a physical gap

The compression gives no gap for the retained operator. Smooth configurations and smaller rough components remain. The probability estimate controls the original Wilson measure before blocking. In particular it permits scattered defects in large volume. It gives neither a uniform estimate at arbitrary pinned exteriors nor a bound on signed connected contributions to a coarse action. The one-step Gaussian calculation in Route D and the stability of a non-flat pinned Hessian are distinct issues. A finite Monte Carlo sample at smaller $b$ does not imply a mathematical lower threshold for all blocking schemes.

In the [finite-box route](mass_gap_swarm_20261221/route_a_pressure/WAVE10_FINITE_BOX_RG_EXIT.md), the required error is a *difference* of free energies on two shapes after a common bulk subtraction. The positive local estimates above allow costs proportional to volume. They do not cancel contractible contributions between those shapes. A bound of the required size along the refining trajectory or an iteration that produces such a bound remains open.
