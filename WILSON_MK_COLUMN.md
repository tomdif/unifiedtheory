# An open time column bounds the original Wilson log ratio

22 December 2026 · [Six signed terms](WILSON_MK_WINDOW.md) · [Star comparison](WILSON_STAR_GAP.md) · [Integer checks](scripts/wilson_mk_column.py) · [Record](data/wilson_mk_column.json)

## 1. Results

Take the ordinary four-dimensional periodic $SU(2)$ Wilson model with probability Haar measure and plaquette weight $\exp(b\,\operatorname{Tr}(U_p)/2)$. Include all electric sectors. In each row the conclusions hold for **all** $0\le b\le B$. Let $g$ be a lower bound on the gap per fine time tick. The gap statement applies to all fixed spatial rectangles with sides at least five. The last two columns are for the [original two rings](WILSON_MK_WINDOW.md#1-the-test) of time $40960$ and spatial side $81920$ with a window of length $w$.

| $B$ | $w$ | $g$ | Bound on $\lvert\mathbb E L_0\rvert$ | Bound on $\left\lvert\sum_{j=0}^5\mathbb E(L_j-L_{j+1})\right\rvert$ |
|---:|---:|---:|---:|---:|
| 0.431 | 64 | 0.290 | 0.480 | 0.492 |
| 0.4348 | 128 | 0.149 | 0.260 | 0.272 |
| 0.4358 | 256 | 0.079 | 0.300 | 0.312 |

These prove the $0.600$ estimate for $w=64$ through $0.431$, and the corresponding $0.540$ and $0.500$ estimates for the two longer windows on their intervals. Each implies $D_0<0.065013$ on its interval. The last column uses the exact telescope $\mathbb E L_0-\mathbb E L_6$ with the [coarse endpoint estimate](WILSON_MK_WINDOW.md#4-the-sixth-open-kernel-on-the-original-samples). It bounds the sum with its signs, without bounding the individual absolute changes.

The method updates one entire **open time column** while keeping the two spatial cuts fixed. Inside that column gauge freedom removes every interior temporal link from the response. The remaining comparison is finite in time and independent of the spatial volume. We use it twice, once on the original short open kernel and once to bound the change in the distribution of a cut. The proof uses the Wilson action directly and needs no path determinant or assumption that an MK transformation preserves the Gibbs law. The result remains a fixed-coupling lattice estimate. The upper bound on the signed sum at $b=2.5$ is still open.

## 2. A comparison for a finite block system

Let $c_i(F)$ denote the Lipschitz constant when only variable $i$ changes, in Euclidean chord distance on unit quaternions. Distinguish free coordinates from boundary coordinates. Suppose each free coordinate is updated by one or more blocks. For the conditional average $P_A$ on a block $A$ assume the bounds
$$
 c_j(P_A F)=0\ (j\in A),\qquad
 c_j(P_A F)\le c_j(F)+\sum_{i\in A}M^A_{ij} c_i(F)\ (j\notin A).
$$
All coefficients are nonnegative and independent of the boundary values. Write $d_i$ for the number of blocks containing $i$. A sufficient condition on positive free weights $v_i$ and nonnegative boundary weights $v_j$ is
$$
        \sum_{A\ni i}\sum_{j\notin A} M^A_{ij}v_j < d_i v_i
                      \quad\text{for each free }i.                   \tag{1}
$$
Let $H$ denote expectation over all free coordinates at fixed boundary. For an input $F$ on the free variables only there is a nonnegative matrix $R$, with rows indexed by free sites and columns by boundary sites, such that
$$
     c_j(HF)\le\sum_i c_i(F)R_{ij},\qquad
                       \sum_j R_{ij}v_j\le v_i.                     \tag{2}
$$
Here and below a fixed boundary variable with zero weight may just be held constant.

For a proof choose a block uniformly from the $J$ blocks and average its update. For a row vector of coordinate constants the bounding matrix with free coordinates first is
$$
 \begin{pmatrix}P&Q\\0&I\end{pmatrix}.
$$
In a free row $i$ put $1-d_i/J$ on the diagonal and add $J^{-1}\sum_{A\ni i,j\notin A} M^A_{ij}$ in column $j$. Then (1) gives $Pv_{\rm free}+Qv_{\rm bdry}<v_{\rm free}$ and $P$ contracts in the weighted maximum norm. Iterating proves (2) with $R=\sum_{s\ge0}P^sQ$. Indeed the free oscillation tends uniformly to zero by the vanishing sum of free coordinate constants and the diameter two. Each update preserves the conditional Gibbs law, so the iterates converge to $HF$. The boundary Lipschitz inequalities pass to that limit. This proves a simultaneous coordinate bound, which will matter when averaging over different boundary displacements. A non-strict weighted inequality is sufficient for any further weights once this convergence is known.

## 3. The open column

On an interval $[0,L]$ fix all spatial links at levels $0,L$. Use one block for each spatial vertex, consisting of every link incident to that vertex's line at levels $1,\ldots,k$ with $k=L-1$. There is no wrap in time. A spatial link at an interior level belongs to two blocks, and a temporal link belongs to one. For each column separate the $k-1$ internal time links from the six spatial legs at each interior level and the two outward time legs (at $1/2,L-1/2$).

Use the [gauge deletion and incidence calculation](WILSON_LINK_DIAMETER.md#2-one-tube-and-its-exterior). In detail, each face meeting the column contains two legs, possibly also an internal time link. A change of a single exterior link affects just one such face. Set the internal time links and one of the two legs $l$ of that face to identity by the tree of vertex frame changes rooted at the external end of $l$. The frame variables are independent Haar, independent of the remaining legs, by triangular Haar changes of variables and gauge invariance. This is valid with fixed spatial boundaries because all frame changes are at strictly interior vertices. Averaging a test in those frames costs at most its original chord constants on the remaining legs. Internal time links and $l$ have no response. The choice of deleted leg may depend on the exterior coordinate being varied.

The reduced graph before deletion has degree six. Within each level, legs of distinct axes are adjacent. Consecutive levels join identical signed directions. Each end leg is adjacent to the six spatial legs at its end. After deletion the exterior change enters only as a change of one external field at the partner $a$ of $l$.

### Diagonal improvement from stars

For the row endpoint $B$ set
$$
 u=B/4,\quad t=\frac{10B^2}{8+26B^2},\qquad
 d=\frac{25 B^4}{12(8+26B^2)}
              \left(1+\frac{t}{3(1-t)}\right),\qquad
 C=10^{-10}\lfloor10^{10}(u^2-d/4)\rfloor.
$$
Use the [star response proof](WILSON_STAR_GAP.md#4-the-response-at-a-fixed-deletion) with its single-site and leaf variance estimates. Its previously stated range can be enlarged here. The [tangent subtraction](WILSON_STAR_GAP.md#tangent-subtraction) uses $1/(1+tsv)\le1+tv/(1-t)$ for $|s|\le1$, $0\le v\le1$, requiring only $t<1$. We check $t<3/20$, $25B^2<8$, $4d<1$ and all the star contractions directly.

We also allow a spatial link of the fixed initial cut to lie anywhere in the unit ball for the chord interpolation in §5. This merely multiplies one face interaction by its length $\lambda\in[0,1]$, with the orthogonal map arbitrary at zero. For a leaf with other field length $h\le5$ the curvature proof now has $a=8+b^2(h^2+\lambda^2)$, tangent ratio $2b^2h\lambda/a$ and curvature numerator $b^4h^2\lambda^2$. Both ratios $2b^2h\lambda/a$ and $b^4h^2\lambda^2/a$ increase in $h,\lambda,b$ on these ranges. Thus the same $t,d$ work. The linear-tilt Lipschitz comparisons only decrease when a coupling is shortened. In the application the shortened exterior variable stays fixed when comparing the two final cuts.

At each deletion the checker chooses disjoint induced stars with $a$ a center. Let $q_i$ be its number of leaves at a center and zero elsewhere. At $q$ leaves the center factor is $E_q=(1-qd/4)^{-1}$. Using the bounding coefficient $u$ on all edges before eliminating any leaf, a center row sums to at most $E_q[(6-q)u+5qu^2]$, a leaf row to at most $5u+uE_q[(6-q)u+5qu^2]$, and a singleton row to at most $6u$. Each is strictly below one. Eliminating the leaf equations gives the following sufficient nonnegative response column for a unit change of the exterior link,
$$
 x_l=0,\qquad (1+q_i C)x_i\ \ge\
              u\left({\bf1}_{i=a}+\sum_{j\sim i} x_j\right)
              \quad(i\ne l).                                     \tag{3}
$$
The original diagonal coefficient after elimination is $u^2-d/4$. Rounding it down enlarges the bound by positivity of the inverse, since $6u<1$. No monotonicity of the subtracted expression in $b$ is assumed.

## 4. Reducing the slab to a finite matrix

Use the spatial level $i=1,\ldots,k$ and the two outward times $1/2,L-1/2$ as $L+1$ row indices. Label the outward rows by $0,L$ for convenience. Let $x$ solve (3) as an upper bound in a representative orientation. Compress it by retaining the two outward entries and **summing** the six spatial entries on each level divided by **three**. There are three spatial links per spatial site. Equivalently, each spatial link occurs in two columns and sees the average over the six directions at its level twice. Average the comparison over all signed spatial permutations about the column to ensure this equality for each target direction. The comparison maps agree after relabeling the local incidence graph, even for different spatial side lengths. Translation gives the same count at every vertex.

Define columns of a matrix $A$ by the following rules, using the order of legs in the [tube enumeration](scripts/wilson_link_diameter.py).

* For a spatial level $j$ there are 12 transverse faces with two exterior spatial links apiece. Use 24 times the compressed response to a representative pair of perpendicular legs at this level. Choose the pair with indices $6(j-1),6(j-1)+2$, deleting the second, and transport this choice by the spatial symmetries. The labels of the two exterior links give the same unit coefficient.
* At each end there are six faces, each with one exterior time link and one boundary spatial link. Use six times the compressed response for a source on the first spatial leg at that end, deleting the outward time leg. This same column is charged once to exterior time links and once to the corresponding spatial pin.
* Between consecutive levels the six longitudinal faces have only an exterior **interior time** link each. All internal time links have response zero as targets by the frame change. We can therefore give these exterior links weight zero in the limiting inequalities. More formally, a strict comparison in the retained rows allows their weights to be increased from zero to a sufficiently small positive number. The missing coefficients are finite by the same deletion or single-site comparison, and the omitted rows have zero left side. Thus the use of positive free weights in §2 is valid.

Let $D$ be diagonal with entries $1,2,\ldots,2,1$. For boundary weights $\sigma_0,\sigma_L$ write $s=(\sigma_0,0,\ldots,0,\sigma_L)$. For fixed $L$ the spatial and outward rows of (1) reduce to
$$
                   (D-A)v>As,\qquad v>0 .                         \tag{4}
$$
For $L=w$ take $(0,1)$ and write $\ell$ for an upper bound on $2v_0+v_1$. For $L=2w$ take $(1,1)$ and write $p$ for an upper bound on $v_w$. The bounds are

| $B$ | $w$ | $\ell$ | $p$ |
|---:|---:|---:|---:|
| 0.431 | 64 | $5.90\cdot10^{-8}$ | $1.70\cdot10^{-8}$ |
| 0.4348 | 128 | $5.24\cdot10^{-8}$ | $9.90\cdot10^{-9}$ |
| 0.4358 | 256 | $2.08\cdot10^{-7}$ | $2.91\cdot10^{-9}$ |

For (3) the checker uses the [disjoint-star template](scripts/wilson_star_gap.py) called `PLANE` when there are at least six levels on either side and a greedy selection elsewhere. It checks disjointness, adjacency, independence of leaves and the source choice. With $S=10^{26}$ it proposes integers $X_i$ for $Sx_i$ by a sparse solve and residual correction. A common upward shift on the undeleted coordinates absorbs any remaining positive deficit using $1-6u>0$. It then tests every inequality of (3) in integers and $X_l=0$. Next $3SA$ is an integer matrix. For the proposed integer vector $V=Sv$ it tests $V>0$ and
$$
                   (3SD-3SA)V>S(3SA)s .
$$
The two solvers need no accuracy assumption. Only the exact residual signs and rational bounds on $\ell,p$ are used. There are $3w+2$ deleted systems per row.

## 5. Two applications to the signed logarithm

Write $C(x,y)$ for the length-$w$ open kernel with spatial weights omitted at the two ends. The normalized transfer and the open kernel give the same cross ratio. For spatial links $e$ at the first cut put
$$
             F_{y,y'}(x)=\log C(x,y)-\log C(x,y').
$$
Differentiating in the four real coordinates of $x_e$ gives $b$ times the difference of the conditional expectations of its temporal staple in the first tick, up to a fixed orthogonal transformation. Against a unit vector this staple is a function of two outward time links and one spatial link at level one, with chord constants at most one on each. Apply (2) on $[0,w]$ and hold the first boundary fixed. The same nonnegative coefficients work for every point on the chord between two choices of $x_e$ by §3. Summing the three response rows and integrating along that chord gives a matrix $A'$ independent of $x,y,y'$ with
$$
 c_e(F_{y,y'})\le b\sum_f A'_{ef}d_f,\quad
 d_f=|y_f-y_f'|,\qquad \sum_f A'_{ef}\le\ell .                    \tag{5}
$$
This step bounds the variation of the score itself. The boundary action has canceled.

Next retain every $w$-th spatial cut on the original ring. Its exact density is the cyclic product of $K^w$, with $K$ the original one-step transfer. Conditional on its two neighboring retained cuts, a retained cut is the midpoint of a length-$2w$ slab. By (2), each row of its response to both neighbors sums to at most $p$. Time reflection of that conditional kernel and averaging its two bounds gives row sums at most $p/2$ to **each** neighbor.

Let $\mu_y$ be the law of the next retained cut given a retained cut equal to $y$. Pin just this one cut and update individual retained cuts in the remaining chain of length $m-1$, $m=T/w$. Apply (1) again at the level of those updates, with weight one on the pin and weights $r^j+r^{m-j}$ at $1\le j<m$, where $r=0.501p$. Indeed $p(r+r^{-1})/2<1$ and the pin weight is bounded by $1+r^m$. The first weight is less than $0.502p$ since $m\ge4$. Thus (2) supplies another fixed nonnegative matrix $B'$ with
$$
  |(\mu_y-\mu_{y'})F|\le\sum_{e,h}c_e(F) B'_{eh}d_h,\qquad
                               \sum_h B'_{eh}\le0.502p.            \tag{6}
$$
The conditional expectation in (6) acts on $F$ with the parameters $y,y'$ in (5) held fixed.

Finally use the two independent pins $y,y'$ from the actual rings. Symmetry and the Markov gluing give exactly
$$
                 \mathbb E L_0=\mathbb E_{y,y'}(\mu_y-\mu_{y'})F_{y,y'} .
$$
The opening of time at either cut preserves arbitrary spatial vertex gauge changes there. In particular (5)–(6) may be evaluated using **any representatives** of the pins. Choose a spanning tree of the spatial cube, randomize it by a uniform translation and cubic symmetry independently of the pins, and fix both pins to identity on that same tree by separate vertex rotations, with a prescribed root frame. For each fixed tree the two representatives are independent and identically distributed. The mean squared distance at a non-tree link is $2-2|\mathbb E y_f|^2\le2$ conditional on the tree. At a tree link it is zero. With $V=81920^3$ every link has tree probability $(V-1)/(3V)$. Therefore
$$
       \mathbb E d_f d_h\le\sqrt{\mathbb E d_f^2\,\mathbb E d_h^2}
                        \le 2\left(1-\frac{V-1}{3V}\right)<1.334 .
$$
The fixed response matrices were chosen before these representatives. Combining (5) and (6) yields
$$
 \boxed{|\mathbb E L_0|\le 3\cdot1.334\cdot0.502\, bV\ell p .}      \tag{7}
$$
The checked upper bounds in table order are $0.477451032,\ 0.249118884,\ 0.291336020$. Adding the $0.012$ level-six bound proves §1. No independence of the two cuts within a ring has been used.

## 6. Uniform lattice gap

On any fixed spatial rectangle of the stated sizes use the retained cuts on a time ring of $m$ steps of length $w$, where $m>2j$ can be arbitrarily large. For the rate $g$ in the first table put $r=e^{-wg}$. The numerical condition is now $p\cosh(wg)<1$. The same supersolution as in (6) gives, at distance $j$ from a fixed cut,
$$
      |(\mu_y^{(j)}-\mu_{y'}^{(j)})F|
                  \le 2(r^j+r^{m-j})\sum_e c_e(F).
$$
This implies the corresponding decay of connected correlations of any fixed Lipschitz cut function at fixed volume. The spatial sides only need to preserve the local incidence of the column. There is no comparison of different spatial volumes here.

The symmetric transfer in Perron units is positive semidefinite by the Wilson character expansion, temporal gauge projection and application of the spatial half weights. Its continuous strictly positive kernel has simple largest eigenvalue one with an everywhere positive eigenfunction $\psi_0$. Each eigenfunction $\psi$ of a positive excited eigenvalue $\lambda$ is Lipschitz by differentiation under the integral, and so is $F=\psi/\psi_0$ by compactness. Choose real normalized eigenfunctions. First send $m$ to infinity for fixed $j$. The connected correlation of $F$ becomes $\lambda^{wj}$ by the spectral expansion. The comparison gives $\lambda^{wj}\le C_F r^j$, so $\lambda\le e^{-g}$ by taking roots. This step includes all sectors.

Run `python3 -B scripts/wilson_mk_column.py` or add `--bits 256`. The [saved record](data/wilson_mk_column.json) is identical at both precisions. The certificate verifies the finite inequalities in the comparison. The [Lean module](UnifiedTheory/Audit/WilsonMkColumn.lean) and [axiom audit](scripts/CheckWilsonMkColumn.lean) include the iteration and limit for (2), the two-row product, tree correction, geometric weights, 64-tick arithmetic and the [bounded-score endpoint](WILSON_WINDOW_GAUGE.md). The gauge change of variables, conditional expectation estimates and passage to the transfer spectrum are analytic arguments.
