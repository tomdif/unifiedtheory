# A bounded test of the sparse wall records at one exact momentum

31 December 2026 · Proof for review · [Continuum report §§3–9](wilson_swarm/results/continuum-20261231T204955432517Z.md) · [Ordinary axial norm estimate](WILSON_SHIFT_INFRARED.md#2-a-finite-estimate-for-several-groups) · [Face estimates](WILSON_FACE_LAPLACE_ORDER.md)

The [compressed operator estimate](WILSON_ALIGNMENT_WALL.md) allows deletion of selected labels and directions.

## 1. Main result and scope

Take the ordinary periodic Wilson cube in the [continuum report](wilson_swarm/results/continuum-20261231T204955432517Z.md), including all electric sectors. The period is $P$ in physical units and $L=PD$ in ticks. The transfer $Q$ is in Perron units and $Q_u=Q^{uD}$. Use the actual coefficient of the cube throughout. The additional input for an implication about the selected mass $m$ is the bounded local detector conclusion of §3 of that report, including the identification of its spectral weight. The argument below states exactly what is needed from it. It does not give another construction or verify the upstream approximation machinery.

Take two windows of width one with facing gap $t$, reflected ordering and the sparse spatial wall records of the report §§8–9. Translate the second window **and its grid** by $a\in(\mathbb Z/L)^3$ ticks and align back to local coordinates. Let $\mu$ be the marginal of a window, $\eta$ that of its wall record, and $k_a$ the joint density of the two records relative to $\eta\otimes\eta$. For a prescribed exact fine label $v$, $|v|_\infty=o(P)$ in principal coordinates, define
$$
 f_v=L^{-3}\sum_a e^{-2\pi i v\cdot a/L} k_a .
$$
This projection on the ordinary two-window law selects a **momentum difference**. It includes neither an unobserved fallback cut nor the offset in the record. Let $\nu_v$ denote the same Fourier average on the aligned windows themselves. The two marginals of $|f_v|\,d\eta\,d\eta$ are each dominated by $\eta$, by the triangle inequality. The corresponding fact holds for $|\nu_v|$ and $\mu$.

For a complex kernel $T$ put
$$
 \mathcal D(T)=
 \sup_{|u|,|w|\le1}
 \left|\int \overline{u(y)} w(y') T(y,y')\,d\eta(y)d\eta(y')\right|.
$$
These are arbitrary measurable bounded functions on the individual records. For $\Lambda\ge1$ put
$$
 d_\Lambda=\inf_g\mathcal D(f_v-g),\qquad
 |g|\le\Lambda,\quad
 \int |g(y,y')|\,d\eta(y')\le1,\quad
 \int |g(y,y')|\,d\eta(y)\le1.                                    \tag{1}
$$
The constraints hold almost everywhere. In particular
$$
  0\le d_\Lambda\le
  \mathcal D(f_v{\bf1}_{|f_v|>\Lambda})
  \le B_\Lambda:=\int_{|f_v|>\Lambda}|f_v|\,d\eta\,d\eta\le1 .        \tag{2}
$$
Thus (1) allows sign cancellation and any bounded approximation with the stated marginal bounds. Testing the residual against indicators of rectangles instead of the functions in $\mathcal D$ costs at most a factor 16 by integrating the positive and negative level sets of the real and imaginary parts of each function.

**Result.** Suppose on arbitrarily large retained periods, with arbitrarily late meshes there on which the detector input holds, that
$$
 t\sim(\alpha/2)\log P,\qquad
 1+\log\Lambda\le P^{1-\delta+o(1)},\qquad d_\Lambda\le P^{-\gamma+o(1)}
 \qquad (0<\delta\le1,\ \gamma>0,\ \alpha>0).
$$
Rounding $tD$ to integral ticks is harmless. Then for every fixed even $k\ge2$,
$$
 \boxed{\displaystyle
      m\ \ge\ \min\left\{
       \frac{3(k+1)\delta-6}{\alpha k},\
       \frac{2\gamma}{\alpha k}\right\}.}                            \tag{3}
$$
In particular when $1+\log\Lambda=P^{o(1)}$:

* Any polynomial decay $P^{-\gamma+o(1)}$ of the tail in (2) gives $m\ge \min(3/2,\gamma)/\alpha$ by $k=2$. The tail can be replaced throughout by the smaller bounded statistic $d_\Lambda$.
* Decay $P^{-9/2+o(1)}$ gives $m\ge 2.25/\alpha$ by $k=4$. The example $P^{-12}$ in §9 of the report gives $m\ge 2.625/\alpha$ by $k=8$.
* If only the unapproximated $\mathcal D(f_v)$ is tested and it is at most $P^{-\gamma+o(1)}$, the conclusion is $m\ge\gamma/\alpha$ without the cap $3/(2\alpha)$. In this case use $g=0$ and $k=2$.

The key is to multiply the signal by $P^3$ while keeping the marginal moments of each separate detector bounded. An average over ordinary spatial translates with exact compensating phases does this. A second counting argument for independent windows gains a further factor $P^{-3/2}$ compared to applying the triangle inequality to that average.

## 2. The input from the records and the bounded detector

We use the uniform variation approximation from §§8–9 of the report. With $K(y,dA)$ the ordinary one-record conditional law of the corresponding window, it reads
$$
 \left\|\nu_v-\int f_v(y,y')K(y,dA)K(y',dA')\,d\eta(y)d\eta(y')\right\|_{\rm TV}
                     =o_D(1)                                        \tag{4}
$$
at fixed $P$. Here the norm is against all functions of modulus at most one. This follows by the triangle inequality under the Fourier average. The conditionals are independent of the offset after alignment. The same argument permits deleting records of marginal probability $o_D(1)$ while retaining the original denominator. The estimates below spend at most $P^3$ times this error, which still vanishes in the specified order. There is no passage from small variation to small Hilbert–Schmidt trace.

The argument only needs the following detector input. For any $m<a_0<a_1$ and sufficiently large **fixed** integer $d$, take a real window reading $G$ of modulus at most one supported in a fixed spatial box and strictly inside a width-one time window. It contains $d$ normalized unit spatial differences in each axis of a bounded reading with fixed support. A fixed multiplicative constant in the bound before differencing is allowed. For the insertion $B$ let $\lambda_i=e^{-E_i/D}$, $p_j=e^{-PE_j}/\operatorname{Tr}Q_P$, and $m_i$ be the fine momentum labels. Require at least $c>0$ mass of
$$
       \sum_{ij}p_j e^{2E_j}|B_{ij}|^2
$$
on $0<E_i-E_j<a_0$ and $|2\pi(m_i-m_j)_{\rm pr}/P|_\infty\le C_0$. This is the bounded part of (4)–(5) and the following momentum truncation in the report. All physical conclusions below are conditional on this detector input on the same mesh and period sets as the proposed upper test.

### Review of the sparse record reduction

For clarity, the finite comparison in (4) uses a feature of the simultaneous-success proof that matters for bounded metrics. The wall strips must separate the boxes for all plaquette factors outside the central interval. Include the spatial wall links tangent to each wall and the time links on its vertices, with all spatial wall data on both end planes of each trial crossing. Place any blank end tick on the central side of the trials. Then the links left at a crossing separate by boxes, conditional on the fixed walls. At a junction of walls the shared fixed terms may be assigned once. A kinetic face has a single spatial edge and its translate. Both are in the same box or fixed by a wall.

The positive order comparison (16) in the report follows by restricting the two Euclidean Gaussian kernels to the group. In a fixed clock the marked row operator uses the same gauge projection and spatial half weights. The convolution for each link commutes with the gauge action since the price is central and invariant under inversion. Tensor order, positive compression and trace Hölder give the marked bound, with the four-factor scalar Hölder exponents giving exactly $(1-2u_f)^{-p/4}$ per face in (17). This justifies applying the one-box cost estimate to either member of the conditional pair after averaging the walls. One must not assume a uniform cost tail conditional on each exterior.

For the large-coupling alignment in §8 the terminal axial products need a boundary correction. In the axial frame the mismatch $T_v$ is identity on the transverse boundary. The sum of the squared covariant edge differences times the coupling is $O(R L_0)$ for $L_0=C_1 R^3$. Along each transverse line, successive conjugations are isometries fixing identity. The maximum squared distance from identity thus costs $O(R^2 L_0/b)$ and the sum over vertices costs $O(R^3 L_0/b)$, by Cauchy–Schwarz on each line and summation. At $b>C_3R^5$ the equivariant logarithm interpolation is inside a fixed chart. Summing its axial increments costs $O(R^3 L_0/R)$ in action. The transverse error uses the covariant edge differences repeated $O(R)$ times, plus the two original axial transport errors, also $O(R^2 L_0)$. Hence the bound $O(R^5)$ is consistent. The forest rooted at fixed boundary vertices is needed to match the free temporal-link cap powers in the trial lower bound.

In the two-copy exchange, integrate the free temporal links of the trial crossings before selecting the flags. The event of many cheap crossings with feasible walls depends only on the retained arrays and fixed wall links. The unintegrated paths witness this event outside the cost error. Each simultaneous success has probability at least $\exp(-C R^8)$ on these crossings. On a successful crossing the two rank-one factors allow switching the two interior ends independently of the exterior ends. Earlier flags are interchanged in pairs. The first simultaneous crossing therefore stays first. The success involution is applied on the whole success event, **without** further conditioning on the cost bound. It preserves the product law of copies conditional on the walls. With $R=\lfloor(\log\log L)^{1/10}\rfloor$ and $h=\lceil\log L\exp((\log\log L)^{9/10})\rceil$, the union bound (18) in the report tends to zero faster than any inverse power of $L$. Repeating at the other disjoint window gives (4). This audit found no additional trace assumption in this step.

## 3. A lower bound with just two slots allowed

Take a fixed even $k\ge2$ and choose $d>3k+6$. Pick a sufficiently large integer spacing $H$ divisible by eight compared with the entire support and difference shifts. Let $\Omega$ be an $H$-spaced physical grid cube of side at most $P/4$ inside a middle quarter of the spatial torus, with $J\asymp P$ points on each axis. Use $N=|\Omega|^k$ ordered tuples $\mathbf x$ and
$$
    F_{\mathbf x}(A)=\prod_{i=1}^k G_{x_i}(A).
$$
Keep just the good tuples $\mathcal G$ with all distinct slots separated by at least $\epsilon P$ in **each** axial projection. Choose the fixed $\epsilon>0$ below. The denominator remains $N$ in all sums. For a fine displacement $h$ in physical units let
$$
 C(h,t)=N^{-1}\sum_{\mathbf x\in\mathcal G}
                  \mathbb E F_{\mathbf x}(A)F_{\mathbf x+h}(A')
$$
in the ordinary ring, with the second window reflected. Write $A_v(t)=\int N^{-1}\sum_{\mathbf x\in\mathcal G}F_{\mathbf x}(A)F_{\mathbf x}(A')\,d\nu_v$. This is the Fourier coefficient of $C$ on the fine translation group. By the transfer expansion it is the Laplace transform of a positive measure on the **signed** differences $E_i-E_j$, selecting the relative character $v$ up to orientation. Its mass at zero delay is $A_v(0)$, and its transform at the reverse end $P-2$ is at most one by boundedness.

For these tuples one has, writing $h_*=|h|_{\rm circ,\infty}$,
$$
             |C(h,t)|\le C_k(1+\min(h_*,\epsilon P))^{-d}.             \tag{5}
$$
Indeed take a maximizing spatial axis, oriented so its shortest displacement is positive. The least center of the unshifted list in that coordinate is at distance at least $\epsilon P$ from its companions. Every shifted center is at forward distance in $[h_*,h_*+P/4]$, so has circular distance at least $h_*/2$ from this least center. One isolated word suffices for the ordinary axial estimate of §4 of the report. Equivalently, for $h_*$ and $\epsilon P$ larger than a support constant, vary that word on a polydisc in the free gaps of the chosen clock. The other marks can be grouped into bounded slabs as in that estimate. The resulting derivative bound costs no shorter trace. In particular the constant in (5) is independent of $\epsilon$. Consequently the tail of $D^{-3}\sum_h |C(h,t)|$ outside $h_*\le R_0$ is at most $C_k(R_0^{3-d}+P^3(\epsilon P)^{-d})$ for $R_0\ge1$.

For fixed even delay $t_0$ restore **all** tuples on a fixed ball. Before the Fourier phase the average there is $\mathbb E X_h^k\ge0$, with $X_h=|\Omega|^{-1}\sum_z G_z(A)G_{z+h}(A')$. Its integral with mesh volume $D^{-3}$ on a small fixed ball is at least $c_k e^{-ka_0t_0}$. To see this average the one-reading correlation over the difference of two independent uniform fine translations in a small physical cube. Its Fourier multiplier is nonnegative and at least $1/2$ on the bounded momentum range of §2. Jensen gives the stated $k$-th power after using the point probability bound $C D^{-3}$. Choose the large fixed radius $R_0$ so that the first tail term in (5) is much smaller than this signal. On that ball the real Fourier factor is at least $1/2$ for the specified $v$ on large periods. The discarded fraction is $O_k(\epsilon+P^{-1})$ and costs at most $C_k R_0^3(\epsilon+P^{-1})$ there. Choose $\epsilon$ small after $R_0$ is fixed. The second tail term vanishes for this choice. Thus
$$
           P^3 A_v(t_0)\ge c'_k e^{-ka_0t_0},\qquad
           P^3 A_v(0)\le C'_k
$$
on the ordered tail, with constants independent of $t_0$ before fixing the required tails. Take $t_0$ large enough that the part $E_i-E_j\ge ka_1$ costs at most a quarter of the first lower bound by the second upper bound. The part below $-1$ costs at most $e^{-(P-2-t_0)}$ by the reverse end. On the remaining interval the multiplier at $t_0$ is at most $e^{t_0}$. This proves, for all later allowed delays,
$$
                         P^3 A_v(t)\ge c e^{-ka_1t}.                  \tag{6}
$$
The choice of $\epsilon$ can depend on the fixed $t_0$. No moving delay is passed through a continuum limit.


## 4. Exact phase cancellation with bounded marginal moments

Let $\Gamma$ be an $H$-spaced cube with $J'\asymp P$ points per axis and side at most $P/8$. Choose the same grid orientation as $\Omega$ so $\Omega+\Gamma$ is in a common $H$-spaced cube of side less than $P/2$ without wrapping. Put
$$
 \begin{split}
 U_{\mathbf x}(A)&=\frac{P^{3/2}}{|\Gamma|}
       \sum_{u\in\Gamma} e^{-2\pi i v\cdot u/P} F_{\mathbf x+u}(A),\\
 Y(A,A')&=N^{-1}\sum_{\mathbf x\in\mathcal G}
                   \overline{U_{\mathbf x}(A)} U_{\mathbf x}(A').
 \end{split}
$$
Choose the Fourier convention in which translating the second window by $h$ gives $F_{\mathbf x+h}$ as above. Then
$$
                       \int Y\,d\nu_v=P^3 A_v(t).                    \tag{7}
$$
Indeed for fixed translations $u,u'$ the displacement changes from $h$ to $h+u'-u$. Reindex the sum over **all** fine offsets. The resulting phase cancels the two phases in the product. This identity holds termwise before averaging $u,u'$. Neither grid must generate the full fine translation group. In particular the coarse averaging introduces no alias in (7).

The two moment bounds needed below, for even $2\le q\le c_k P$, are
$$
 \begin{aligned}
 \sup_{\mathbf x\in\mathcal G}\|U_{\mathbf x}\|_{L^q(\mu)}
       &\le C_k q^{3/2},\\
 \|Y\|_{L^q(\mu\otimes\mu)}
       &\le C_k P^3(C_k q/P)^{3(k+1)/2}.
 \end{aligned}                                                       \tag{8}
$$
Constants may depend on the chosen $\epsilon,H$ and detector. We detail the proof, in particular the extra power obtained from the second list of translates.

### Projected rows of one ordinary window

For any list of $n$ marks $G_{y_i}$ on the grid of $\Omega+\Gamma$, let $r_{ia}$ denote the distance, in grid units, to the nearest **other index** in projection $a$. Coincident projections have distance zero. For $n\ge2$,
$$
 \left|\mathbb E_\mu \prod_i G_{y_i}\right|
         \le C^n\prod_{a=1}^3\prod_{i=1}^n(1+r_{ia})^{-d/3}.           \tag{9}
$$
For one axis use that direction as transfer time. In each occupied row put all its words in a slab of physical length $H/4$, centered on the projected position. For a row with one mark keep its $d$ differences in the chosen axis, expanding the other differences. For a repeated row use the whole bounded product. For a slab operator $J_0$ of width $u$, with kernel modulus dominated by $Q_u$ in that clock, and even $p$ with $P/p\ge u$, the one-sided bound gives
$$
 \|J_0 Q_{P/p-u}\|_p^p
     \le\operatorname{Tr}[(J_0^*J_0)^{p/2} Q_{P-pu}]
     \le z(P).
$$
The last inequality uses integral ticks and absolute kernel integration. A fixed bound on the undifferenced reading inserts the corresponding constant to power $p$. Choose $p=2\lceil P/H\rceil$, so $H/3\le P/p\le H/2$ eventually. Extend all slabs on the right to this size. Vary each singleton row independently by a complex displacement of radius $c H r_{ia}$ about its original center. Positive free gaps remain even when both adjacent singletons move, since each radius is at most $c$ times the corresponding center separation. Choose $H$ large so the prescribed difference shifts lie in the inner half of the discs. Hölder with the remaining complex gap powers bounds the normalized trace by $C^n$ on this polydisc, since the total real clock is unchanged. Cauchy's derivative estimates and integration over the unit steps give $C^n\prod_i(1+r_{ia})^{-d}$ on this axis. Take the geometric mean over the three axes. No fixed bound on the number of repeated marks in a row is needed for this argument.

### Counting the near projections

Fix one axis and write $p_0=d/3>1$. The following two estimates will be used. Each random grid index is uniform on an interval of at least $cP$ grid points. Offsets in grid units may be deterministic.

1. For $n$ independent grid positions plus fixed offsets, the mean of $\prod_i(1+r_i)^{-p_0}$ is at most $(Cn/P)^{n/2}$ for $2\le n\le c'P$. Direct each index to a nearest other one. Delete one edge of each cycle, leaving $c\le n/2$ roots. Dropping the deleted factors increases the product. There are at most $\binom nc n^{n-c}$ resulting directed forests with specified parents. For a fixed forest sum successively from the leaves, at cost $C/P$ per edge by summability on the one-dimensional grid. Sum over $c$ and absorb exponential constants.
2. Take $q$ rows indexed by $b$, each containing $k$ fixed offsets $x_{bi}$ separated within the row in this axis by $\epsilon P$ physically. Add one independent random shift $u_b$ to every position in row $b$. The mean of the product of the $q$ nearest-distance weights **for just the first slot of each row**, among all $kq$ entries, is at most $(C_k q/P)^{q/2}$. In fact if a nearest neighbor for this slot is in the same row, use a fixed terminal with cost $C_\epsilon/P$ since $p_0>1$. Otherwise direct the edge to its row and record the target slot. The cycles of ordinary row edges have length at least two. Delete one edge per cycle. With $c\le q/2$ deleted edges, there are at most $\binom qc (kq+1)^{q-c}$ choices of the remaining edges, including terminals. Each nondeleted factor costs $C_\epsilon/P$ by the same leaf summation, now over the independent row shifts. This proves the claim. The other slots' weights can be discarded since they are at most one.

For the first line of (8), expand the even absolute moment, drop phases after the ordinary expectation, and apply (9) and count 2 with $x_{bi}=x_i$ in each axis. The random shifts are the independent occurrences in the expansion of the average over $\Gamma$. The three coordinate sums separate. The moment is bounded by $P^{3q/2} C_k^q(C_k q/P)^{3q/2}$.

For the second line of (8) expand the even moment with $q$ independent tuples $\mathbf x_b$ and two sets of independent translates $u_b,u'_b$. The independent window laws give **two** factors of (9) for lists $y_{bi}=x_{bi}+u_b$ and $y'_{bi}=x_{bi}+u'_b$. First hold all $x_{bi}$ and all $u_b$ fixed and sum the primed bound over $u'_b$. The tuples are still good, so count 2 applies uniformly and gives $(C_k q/P)^{3q/2}$. Now drop the good-tuple restriction for the remaining nonnegative bound. This is legitimate because the normalization was by all tuples. Conditional on the unprimed translates, the $kq$ base positions are independent. Count 1 applied in all three axes gives $(C_k q/P)^{3kq/2}$. Multiplication by the normalization $P^{3q}$ and taking the $q$-th root proves the second line. The second list is not independent of the first list of positions. Only its extra translations were independent.

## 5. Using the bounded information test

For any admissible $g$ in (1), write
$$
  \widetilde U_{\mathbf x}(y)=\int U_{\mathbf x}(A)K(y,dA),\qquad
  \widetilde Y(y,y')=N^{-1}\sum_{\mathbf x\in\mathcal G}
       \overline{\widetilde U_{\mathbf x}(y)}\widetilde U_{\mathbf x}(y').
$$
Both estimates (8) continue to hold for the tilded functions on the corresponding one-record and independent two-record laws by conditional Jensen. In particular the law of the windows under independent conditional draws from independent records is exactly $\mu\otimes\mu$. This avoids assuming translation symmetry of the wall grid. From (4), (6), (7) and $|Y|\le P^3$,
$$
               c e^{-ka_1 t}\le
                  \left|\int f_v\widetilde Y\,d\eta\,d\eta\right|
                            +P^3 o_D(1).
$$
For the contribution of $g$ choose $q$ even with $q\asymp 1+\log\Lambda$, $q\ge\log\Lambda$, in the range of (8) when $\log\Lambda=o(P)$. Since $\|g\|_1\le1$ and $\|g\|_\infty\le\Lambda$, Hölder gives
$$
             \left|\int g\widetilde Y\,d\eta\,d\eta\right|
        \le C_k P^3\left[\frac{1+\log\Lambda}{P}\right]^{3(k+1)/2}.
$$
For $T=f_v-g$, both marginals of $|T|\,d\eta\,d\eta$ are bounded by $2\eta$. Given any fixed $M>0$, truncate each $\widetilde U_{\mathbf x}$ radially at $C_{M,k}(1+\log P)^{3/2}$. The $L^2(\eta)$ norm of the discarded part is $O(P^{-M})$ uniformly in the good tuple. Use the first line of (8) with an even exponent comparable to $(M+1)\log P$ and the moment tail inequality. By Cauchy–Schwarz with the marginal bounds, the cost in the $T$ pairing of the product is $O(P^{-M})$ per tuple. After truncation (1) applies up to a factor $C_{M,k}(1+\log P)^3$. Taking the infimum gives
$$
 \boxed{\displaystyle
  c e^{-ka_1 t}\le
     C_k P^3 \left[\frac{1+\log\Lambda}{P}\right]^{3(k+1)/2}
       +C_{M,k}(1+\log P)^3 d_\Lambda
       +O(P^{-M})+P^3 o_D(1).}                                     \tag{10}
$$
If one uses $\mathcal D(f_v)$ itself, set $g=0$ and drop the first term. For any fixed $P$ the last error tends to zero along arbitrarily late meshes, including at the chosen rounded gap. Taking $M$ large and comparing exponents proves (3), since $a_1$ can decrease to $m$.

An equivalent useful obstruction follows for a gapless hierarchy. At $t\sim(\alpha/2)\log P$ and $1+\log\Lambda=P^{o(1)}$, the bounded residual $d_\Lambda$ would have to be larger than $P^{-\gamma}$ for every fixed $\gamma>0$ on the ordered tails. This conclusion uses the actual Wilson probes of the detector input. The argument does not prove a polynomial upper bound on this residual, on the likelihood tail, or on the mass itself. Establishing the needed decay on the ordinary wall records remains open.


## 6. A test with only one bounded reading or event

Reflection of the two extended windows and common translation give $k_a(y,y')=k_{-a}(y',y)$ in the reflected record convention. Thus $f_v$ and its hard tail $T=f_v{\bf1}_{|f_v|>\Lambda}$ are Hermitian kernels. In (1) the comparison kernel may be symmetrized with its adjoint without increasing the error. For each such residual,
$$
 \mathcal D(T)\le 2\sup_{|u|\le1}
     \left|\int\overline{u(y)}u(y')T(y,y')\,d\eta(y)d\eta(y')\right|.
$$
Indeed rotate one testing function by a constant phase so the mixed pairing is real and use the difference of the quadratic forms on the sum and difference of the two functions. The bound requires only one function on the two records, and those functions may be complex.

For $T=f_v$ itself the kernel is positive semidefinite. Enclose each record in its window enlarged by the wall strips, still separated by a positive gap on each side for the clocks considered here. Translate the whole second insertion, sum its translates with the exact character and use the ordinary transfer expansion. For the same function on both reflected records the coefficient is a sum of nonnegative absolute squares in the selected difference character, with positive free-gap powers. The same conclusion holds on a common one-record restriction by multiplying the function by its indicator. Cauchy–Schwarz for this form and the level-set argument in §1 show that
$$
 \mathcal D(f_v)\le16\sup_{E}\left| L^{-3}\sum_a e^{-2\pi i v\cdot a/L}
                   \Pr_a\{y\in E,\ y'\in E\}\right|.
$$
Thus a polynomial decay bound for the largest exact Fourier coefficient of a **single binary wall event tested on both sides** would suffice for the unapproximated version of (3). Positive semidefiniteness is not asserted for the hard tail. For that tail the two-function test or the preceding complex quadratic test is needed here.
