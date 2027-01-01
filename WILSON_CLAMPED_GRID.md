# A pressure test with only a sparse grid fixed to the identity

23 December 2026 · Research proof for review · [Why the final small-field truncation fails](WILSON_EXIT_MASKS.md) · [Arb calculations](scripts/wilson_clamped_grid.py) · [Record](data/wilson_clamped_grid.json) · [Transfer criterion](WILSON_ASPECT_SEED.md)

## 1. The test

Use the four-dimensional periodic $SU(2)$ Wilson law with log weight $b\sum_p\operatorname{Tr}(U_p)/2$ and probability Haar. Optionally include $J$ levels of **normalized** gauge-equivariant polar pins as in [the integral calculation](WILSON_SYM27_INTEGRAL.md), with the last of strength $h$. There is no requirement on the earlier strengths. All electric sectors are kept. The output is the bare field when $J=0$.

Consider two fine tori of size $(2^J m N)^3\times(2^J m q)$ with $q=t,N$, $4\le t\le N/2$, $v=N/t$. On the output lattice take the grid of sites divisible by $m$ in every direction, and the straight paths of length $m$ joining neighboring grid sites. Let $G_q$ be the partition function with **every positive output link on those paths fixed to one**, all other links integrated. Equivalently fix just the products on the paths to one, using the density relative to product probability Haar (§2). Set
$$
 \mathcal H_v^{\rm grid}=v\log G_t-\log G_N,\qquad
 \mathcal H_v^{\rm fine}=v\log Z_t-\log Z_N .
$$
Here $Z_q$ denotes the unrestricted fine partition function. Define the parameters
$$
 (H,r)=
 \begin{cases}
   (6b,m-2) & J=0,\quad m\ge3,\\
   (h,m) & J\ge1,\quad m\ge1 .
 \end{cases}
$$
For positive $H$ let
$$
 x=\exp\{-r\,\operatorname{arsinh}(3/(2H))\},\quad
 D=(1+x)/(1-x)^3-1,\qquad p=2D/(1+D).
$$
Use $x=0$ when $H=0$. For $a=6+\mathbf1_{t=4}$ and $l=5$ if $t\ge6$, $l=4$ otherwise, set
$$
 P=a p^3+7^{l-1}p^l/(1-7p),\qquad
 A=a p^3/4+7^{l-1}p^l/((l+1)(1-7p)).
$$
When $7p<1$ and $DP<1$,
$$
 \boxed{\displaystyle
 |\mathcal H_v^{\rm fine}-\mathcal H_v^{\rm grid}|
          \le 8N^4 D A/(1-DP).}                                      \tag{1}
$$
The exponent in $D A=O(D^4)$ comes from the shortest cycle. No decay assumption on the fine measure or on its blocked fields is used in (1).

For the [test at aspect $v$](WILSON_EXIT_MASKS.md) write
$$
 B_v=v\log(1+e^{-6.785/v})-\log(1+e^{-6.785}).
$$
Each row below makes (1) at most $B_v/4$ as soon as $r\,\operatorname{arsinh}(3/(2H))$ reaches the indicated value. The example lengths use the unrounded threshold and specify $r$, so add two for $m$ in the bare case. The final column is a sufficient upper bound on $\mathcal H_v^{\rm grid}$ itself.

| $N$ | $t$ | Sufficient exponent | $r$ at $H=14.76$ | $r$ at $H=18$ | $r$ at $H=180$ | Grid ceiling |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 4 | 5.854346580786 | 58 | 71 | 703 | 0.048759874380 |
| 16 | 8 | 6.342674638592 | 63 | 77 | 762 | 0.048759874380 |
| 40 | 16 | 7.024943737560 | 70 | 85 | 844 | 0.119466949503 |
| 80 | 16 | 7.224099503800 | 72 | 87 | 867 | 0.858170568390 |
| 160 | 20 | 7.687847680175 | 76 | 93 | 923 | 2.137713766516 |
| 400 | 54 | 8.637158168276 | 86 | 104 | 1037 | 1.868943944884 |

These are sufficient lengths for this elementary estimate. In particular $14.76=18\cdot0.820$ is a possible **pin** strength, not an assertion about the true running coupling.

If the grid ceiling holds, put $n=2^J m N$ and assume $39\lceil n/40\rceil\le n$. Then the fine gap is at least $1/(25n)$ on all spatial sides at least $n$. Indeed $\mathcal H_v^{\rm fine}\le B_v$. For normalized transfer probabilities $p_i$ at time $2^J m t$ one has $\sum p_i^v=e^{-\mathcal H_v^{\rm fine}}\le p_0^{v-1}$. Since $B_v<(v-1)\log 2$, $p_0>1/2$. Using $\sum p_i^v\le p_0^v+(1-p_0)^v$, increasing there, gives $p_0\ge(1+e^{-6.785/v})^{-1}$ as in [Gemini's Lemma 17.1](mass_gap_swarm_20261221/route_a_pressure/WAVE17_ALL_DEPTH_SJ_EXIT_AND_INTEGRAL_BRIDGE.md). Apply [the aspect theorem](WILSON_ASPECT_SEED.md). Only the original fine transfer needs positivity.

## 2. Conditional smoothing along the straight paths

Let $W_e$ denote each path product, indexed by grid edges. All internal vertices of a path belong to that path alone. By independent gauge changes at these vertices the joint density of the individual path links depends only on the products. The change to partial products preserves product Haar. Thus fixing every such link to one or fixing the products to one gives the same partition function. It is also unchanged if we additionally fix links of a forest attaching all other vertices to the paths, with one root on the paths per tree. Integrate external leaves by gauge invariance. Densities of the path links are continuous by bounded convergence, since in the blocked case the final output occurs only in the final factors.

For $J\ge1$ condition on all the pre-output fields. Each path product has the distribution of a fixed group element times a product of $m$ independent central noises with densities $k_h(g)=e^{h\tau(g)}/w(h)$, $w(h)=2I_1(h)/h$. This uses invariance of each noise under conjugation. Different paths are conditionally independent.

For $J=0$ condition on all links except those in positions $2$ through $m-1$ on each path. No two of these remaining links lie on one plaquette. Parallel ones on distinct lines are at least $m$ apart in a transverse coordinate. Perpendicular ones could meet only at a grid vertex, and all incident path links were excluded. Each conditional density is a translate of $k_{h_i}$ with $0\le h_i\le6b$ by the one-link calculation. They are independent. The same description of the product therefore holds with $m-2$ factors of possibly different concentrations, with fixed translates absorbed by conjugation.

For $n\ge1$ the central Fourier multiplier of $k_H$ on the representation of dimension $n+1$ is $I_{n+1}(H)/I_1(H)$ by [character integration](WILSON_SMALL_EXIT.md#3-correcting-the-rectangle-character-calculation). For $\nu\ge1$ integer put $z=I_{\nu+1}(H)/I_\nu(H)$. The series or Bessel derivative identities give
$$
 z'=1-(2\nu+1)z/H-z^2,\qquad
 z<\exp[-\operatorname{arsinh}((\nu+1/2)/H)] .
$$
Indeed the upper function is the increasing positive root of the right hand side. At zero the leading slopes are $1/(2\nu+2)$ and $1/(2\nu+1)$, so a first crossing is impossible. Multiplication of the consecutive ratios bounds the $n$th multiplier of the convolution by $x^n$. Since $|\chi_n|\le n+1$, every conditional product density $f_e$, with any translate, satisfies
$$
              \|f_e-1\|_\infty\le\sum_{n\ge1}(n+1)^2 x^n=D .           \tag{2}
$$
This proof applies directly to any mixture of independent path laws with these conditional bounds, provided the unconditional law is gauge invariant at the grid vertices.

## 3. Inserting the edges and counting paths

Keep the conditioning environment fixed. The conditional density of all $W_e$ need not be gauge invariant. Average over an independent gauge variable $g_u$ at each grid vertex and consider
$$
             Z(F)=\int \prod_{e=uv\in F} f_e(g_u^{-1} g_v)\prod_u dg_u .
$$
The expectation over the conditioning environment of $Z(E)$ equals $G_q/Z_q$, because the **unconditional** joint product density is invariant under all grid gauge changes. We will bound the gauge integral uniformly in the environment before taking this expectation.

For a set $F$ of already inserted edges decompose each factor as $(1-D)+(f_e-1+D)$ with both parts nonnegative. Regard the selection of the second part as an active edge, jointly with the gauge variables under the normalized integral. Given the gauges, these choices are independent with probabilities at most $1-(1-D)/(1+D)=p$. Given instead the active graph, the gauge variables on distinct components are independent with a free common left rotation on each component. Thus for a new edge $e$ between different components the conditional expectation of $f_e$ is one. In every case its difference from one is at most $D$. Consequently
$$
 \left|\frac{Z(F\cup\{e\})}{Z(F)}-1\right|
  \le D\sum_{\text{simple paths in }F\text{ joining ends of }e}
                                      p^{\rm length} \le D P.           \tag{3}
$$
The last count is the one in [the deletion estimate](WILSON_EXIT_MASKS.md#4-an-interpolation-with-no-reference-law). Count each unoriented path once, starting from the fixed initial endpoint. The first step excludes $e$, later steps exclude reversal and the last step is forced. A three-edge path is a face detour or winds around a period four.

Sum the logarithms of (3) along a uniformly random permutation of the edges. The logarithm costs at most the first sum in (3) times $D/(1-DP)$, with $D$ counted once. A given path of length $k$ appears before its missing edge with probability $1/(k+1)$. The averaged sum is therefore bounded by $A$ per edge. This proves
$$
           |\log Z(E)|\le 4N^3 q\, D A/(1-DP).
$$
Averaging the positive integral over the environments preserves its two exponential bounds. Take the signed two-period difference to prove (1).

The script searches a rational grid with mesh $10^{-12}$ in $x$, checks the inequalities by Arb and checks the path geometry on two sample tori. Its 160-bit and 256-bit records agree.

## 4. What can be proved for the clamped integral at fixed spacing

For $J,m$ fixed, with penalties $h_j=\alpha_j b$, $4\le\alpha_j\le A_0$ when $J>0$, there are $b_0,C,c>0$ depending only on $J,m,A_0$ such that
$$
   \boxed{\displaystyle |\mathcal H_v^{\rm grid}|\le C N^4 e^{-c t}
                                      \quad(b\ge b_0).}                 \tag{4}
$$
In this section one can take any $m\ge1$, without the hypothesis on $p$ in §1. For $m=1$ this also bounds the flat-output difference in [the insertion identity](WILSON_EXIT_MASKS.md#4-an-interpolation-with-no-reference-law).

Here is the argument, including the dependence on the period in the fluctuation expansion. Use the grid links fixed to one. Attach each vertex off the grid on the output lattice to it by a periodic rooted forest within cells of side $m$. For example for offsets in $\{0,\ldots,m-1\}^4$ move by decreasing the last nonzero coordinate until reaching the grid. Each path has length at most $4m$. Fix these links to one as well by §2. For an upper count on gauge-fixed links in a given grid cell there are $4m$ fixed grid edges and $m^4-1-4(m-1)$ forest edges, leaving $3(m^4-1)$ free output links. At levels below this output use the simultaneous cell trees of [the integral proof, §2](WILSON_SYM27_INTEGRAL.md#2-one-gauge-and-one-comparison-for-the-entire-stack). The output forest gauge acts on all finer copies before these finer gauges are chosen. The free base law is independent Haar.

For any output link take its two endpoint forest paths and join their roots by grid links in a bounded enlargement on the cover. The displacement must be the one joining the chosen lifts. All these auxiliary links equal one. Reduce the closed path by adjacent swaps and backtracks. Thus the link chord to one costs at most a local sum of output face chords with constants depending on $m$. By (5) of [the integral result](WILSON_SYM27_INTEGRAL.md), with the all-identity reference and $\Delta=0$, the output face chords are bounded by local sums of the original face chords and pin errors. Substitute the resulting link bound at the top and use its downward link recurrence. This controls every free link by a local sum of those same errors. Multiplicities and ranges are bounded for fixed $J,m$. The only minimum is the identity, and the Hessian on the free links is uniformly positive in volume. The bound for the **optimal** gauge at $J=0$ is analyzed more sharply in [the grid coercivity result](WILSON_GRID_COERCIVITY.md).

Center the action at zero, dropping constants per cell, and add the artificial outside-chart terms of [the integral result, (6)](WILSON_SYM27_INTEGRAL.md). Each cost is a square vanishing at the origin. Moving a slowly varying weight by the local recovery radius costs at most a constant times its nearest-neighbor variation times the squared norm of all link coordinates. This proves the weighted mixture bound there, by applying the weighted nonlinear estimate also to a rescaled field and taking its quadratic limit for the complementary weights. The Taylor estimates at zero, Haar factors, local supports, analytic covariance perturbations and all counting in §§4–7 of that proof now apply verbatim in grid coordinates. No motion of the center or Jacobian correction $B$ is needed. If there are no free links the claim is immediate. Otherwise one obtains
$$
 \log G_q=d_b N^3 q-\tfrac12\log\det H_q+\log\mathcal Z_q ,
$$
where $d_b$ is common, $H_q$ is the positive finite-range Hessian in grid-cell coordinates with the factor $b$ removed, and the absolute connected series for $\log\mathcal Z_q$ touching any specified label has bound $C/b$, even with an exponential weight in diameter. It remains to compare the coefficients. An estimate only on the size of each separate remainder would lose the exponential in (4).

The finite-range Hessians are periodizations of one common translation invariant matrix on the grid cover with finitely many entries per cell. The uniform spectral bounds pass to real momenta by density of periodic grids. The convergent series in $I-H/L_0$, $L_0$ a common spectral upper bound, gives exponentially decreasing coefficients for $H^{-1}$ and $\log H$ on the infinite grid. Periodize these series for the finite matrices. In the trace per grid cell the two log determinants differ by at most $C e^{-c t}$, since the image terms with nonzero time winding have length at least $t$. This applies also to entries of the two covariances lifted into a ball of radius $t/8$, with a smaller exponent.

For the connected series, assign the value of each tuple equally to its label occurrences, including multiplicities. Summing the rooted values per cell gives the log per cell. The activities are translation invariant. In the proof by adding covariance variables the assignment of coordinates to containing labels is only used in the estimates. Connectivity itself is between the short connected components and is independent of that assignment. For a root at the origin, tuples with a label outside the ball of radius $t/16$ have total absolute value at most $(C/b)e^{-c t}$ by the diameter estimate. For $t$ large enough compared with the fixed support and separation radii, every tuple in this ball corresponds identically in the two tori. Label supports, weights, short components, distances there, and incompatibilities agree.

For these tuples replace the covariance of one torus by that of the other on the lifted ball with its support margin. In the covariance polydisks of (14) in [the integral proof](WILSON_SYM27_INTEGRAL.md), the difference of each selected marginal has norm at most $C e^{-c't}$ uniformly in the tuple. Indeed take the radius exponent smaller if necessary compared with the inverse decay, and absorb the polynomial number of coordinates in the ball. The fixed extra norm margin in (12) permits Cauchy's estimate in this difference direction. Thus each connected activity changes by at most $C e^{-c't}$ times the same summable majorant as in (17), with enlarged constants if needed. The singleton improvement is valid throughout that norm margin. Telescope over the activities of a tuple and absorb the count by the exponential spare factor in §7 of that proof. The total difference per cell is at most $(C/b)e^{-c''t}$. For bounded $t$ use the individual per-cell bounds and increase $C$. This proves (4).

## 5. The two limits

The regimes of (1) and (4) are different. In the bare case (1) asks for $m$ at least of order $b$ for fixed $N,t$ using the displayed test. In the pinned case the sufficient spacing grows linearly with $h$ at fixed $N,t$. The constants in (4) have no adequate uniformity in this regime. Even the flat constrained inverse at $J=0$ has norm at least $(m^3-1)/6$ in ordinary link norm by [the matching example](WILSON_GRID_COERCIVITY.md#6-matching-obstructions-and-the-flat-hessian). The sparse grid has very little influence on the unconstrained partition function where (1) is useful. A proof of locality for that constrained pressure at the required growing spacings would be substantial new dynamical information. Neither (1) nor (4) provides it.

