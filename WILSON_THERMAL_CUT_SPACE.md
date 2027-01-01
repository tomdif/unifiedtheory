# A complete cut space and a positive semigroup at fixed physical size

27 December 2026 (New York) · Proof for review · [Hypotheses and compactness](WILSON_CUT_PARTITIONS.md) · [Earlier cut laws](WILSON_MUTUAL_CUT_LAWS.md) · [Recovering the kernels](WILSON_SHORT_TIME_KERNELS.md)

## 1. Scope

Use one fixed admissible physical cube of side $P$ as in [the partition argument](WILSON_CUT_PARTITIONS.md). For this step the precise inputs from that argument are its partition approximation (1), normalized spectral tightness (3) and the event inequality (6). The first two follow there from the stated history and sampling estimates. The last can use P53 or S1. The construction below requires neither an earlier clock bound nor a separately chosen joint limit on physical rectangles.

After a subsequence there is a standard probability space $(\Omega,\nu)$ of cut records on which the finite limiting energy modes form a **complete orthonormal basis**. Their evolution gives an injective compact self-adjoint semigroup $T_t$ for all $t>0$, strongly continuous at zero and positivity improving. The eigenvalue 1 is simple with positive eigenfunction. The thermal trace at $P$ is finite, including all sectors. For any fixed finite list of distinct physical times on the circle, with arbitrary approaching tick positions, the full density of the fine cut list converges in $L^1$ under independent copies of a coupling of the one-cut laws. The limiting density depends only on the $\Omega$ coordinates. [The following argument](WILSON_SHORT_TIME_KERNELS.md) shows that it is strictly positive and determines the short-time transition kernels even without a short-time trace bound.

This is a subsequential construction for a compact spatial volume. It does not assert that $\Omega$ consists of pointwise continuum gauge connections or that different extractions are identical.

## 2. Thermal coordinates and a common coupling

Use [the thermal normalization](WILSON_MUTUAL_CUT_LAWS.md#2-uniformly-bounded-low-eigenfunctions-in-the-right-reference). In $L^2(\pi_N)$ let $f_{i,N}$ be the real orthonormal eigenfunctions of the conjugated transfer at its positive eigenvalues. Write $p_{i,N}$ for the eigenvalue probabilities at $P$ as in [§3](WILSON_CUT_PARTITIONS.md#3-no-loss-of-thermal-mass-at-the-actual-period). Then almost everywhere
$$
          \sum_i p_{i,N} f_{i,N}(x)^2=1 .                         \tag{1}
$$
This follows by squaring the half-time kernel and integrating out the other cut. The vector
$$
               v_N(x)=\big(\sqrt{p_{i,N}}f_{i,N}(x)\big)_i
$$
takes values in the unit sphere of real $\ell^2$ and has diagonal second moments $p_{i,N}$. Work along an extraction with $p_{\cdot,N}\to p$ in $\ell^1$ and $Z_N\to Z\ge1$. The laws of $v_N$ are tight in the **norm** topology. For any $\delta>0$ choose successive cutoffs with expected squared tails below $\delta 2^{-3j}$ uniformly. Except on probability $\le\delta$ the corresponding tail norms are all at most $2^{-j}$. These closed tail bounds give a compact subset of the sphere by total boundedness.

Pass to a further subsequence and take an almost surely convergent coupling of $v_N$ to $v$ with law $\nu$. This uses the usual Skorokhod representation on the separable complete sphere. Lift to the original $x_N$ by disintegration, retaining the one-cut distributions. Denote the common probability space by $(\Xi,\xi)$ and use independent copies of it for different cut positions. Coordinates with $p_i=0$ vanish almost surely in $v$. For $p_i>0$ put
$$
             g_i(v)=v_i/\sqrt{p_i},\qquad
             e_i=-P^{-1}\log(p_i/p_0).
$$
Then $f_{i,N}(x_N)\to g_i(v)$ in every finite $L^q$ by the uniform bound $p_{i,N}^{-1/2}$ at this index. The $g_i$ are orthonormal and $\sum p_i g_i^2=1$ almost surely. Use the sphere with this probability as $\Omega$, completed modulo null sets.

## 3. Why no other functions on the records are needed

On $L^2(\nu)$ put
$$
            T_t=\sum_{p_i>0}e^{-t e_i}|g_i\rangle\langle g_i|,
                     \qquad t>0 .                                 \tag{2}
$$
Initially allow this operator to vanish on the orthogonal complement of the span. View any operator on a single marginal space as acting on $L^2(\xi)$ by inclusion of its subspace and projection back by conditional expectation. With this convention for the finite transfers as well,
$$
       \|K_{N,k_N}-T_t\|_{\rm op}\longrightarrow0
                \qquad(k_N/D_N\to t>0).                           \tag{3}
$$
Indeed the finite rank convergence follows from the coupling, including vanishing coefficients at escaping indices. The remaining operator norms tend to zero uniformly by ordering and $q_{i,N}^{P D_N}=Z_N p_{i,N}\le C_P/(i+1)$. Equation (3) proves positivity preservation on $L^2(\nu)$ since the approximants at the integer times preserve positivity and the cone is closed.

The strong limit as $t\downarrow0$ is the orthogonal projection $J$ onto the closed span. It preserves positivity too. If $Jf=f$ then $|f|\le J|f|$ almost everywhere, and contractivity forces equality. Thus the real range is closed under finite maxima and minima. In particular it contains $(\sum_{i\le n}p_i g_i^2)^{1/2}$ by taking maxima of linear combinations over increasingly fine finite nets on a Euclidean unit sphere. At zero indices omit the term. These functions converge in $L^2$ to 1 by (1) in the limit. Clipping and taking limits now gives the indicators of all coordinate half-spaces, and taking minima gives their finite intersections. They generate the Borel sigma field modulo null sets. Density of simple functions gives
$$
                               J=I .                              \tag{4}
$$
Thus (2) is an injective strongly continuous semigroup. It is compact for $t>0$ since the positive weights $p_i$ tend to zero on an infinite list. We have not proved trace class below $P$.

## 4. Full convergence on the actual circle

It is convenient to divide $K_{N,k}$ by $Z_N^{k/(P D_N)}$ and $T_t$ by $Z^{t/P}$. Write $R_{N,k}$ and $R_t$ for these operators on $L^2(\xi)$. On a list of $b\ge2$ positions let $a_{j,N}=k_{j,N}/(P D_N)\to a_j=t_j/P>0$ be their consecutive arc fractions, summing to one. For product tests $h_j$ with $|h_j|\le1$ on $\Xi$ the lifted density satisfies
$$
    \int W_N \prod_j h_j\,d\xi^{\otimes b}
            =\operatorname{Tr}\prod_j (M_{h_j}R_{N,k_{j,N}}).       \tag{5}
$$
Here $M_h$ is multiplication. The independent copies of the coupling ensure that between successive arcs the extra coordinates are integrated out at the same position. The formula is just the positive finite Wilson kernel formula in this enlarged space. On each fixed finite lattice the required kernels at these positive integer powers are Hilbert–Schmidt.

The singular values of $R_{N,k_{j,N}}$ are $p_{i,N}^{a_{j,N}}$. In the Schatten norm of index $1/a_{j,N}$ the operator has norm one and the norm of its rank-$m$ tail is $(\sum_{i\ge m}p_{i,N})^{a_{j,N}}$. The analogous formulas hold at the limit. By the trace Hölder inequality, truncating each product in (5) to its first $m$ modes costs at most the sum of these tail norms. Use the actual fractions on each mesh, so the reciprocal exponents always sum exactly to one. The fixed rank products converge uniformly in the tests to the corresponding products with $R_{t_j}$ by convergence of rank-one terms in trace norm. This proves
$$
 \sup_{|h_j|\le1}\left|\int W_N \prod_j h_j -
                  \operatorname{Tr}\prod_j(M_{h_j}R_{t_j})\right|
                    \longrightarrow0 .                            \tag{6}
$$
There is no claim that any single short arc converges in trace norm.

The lifted densities are Cauchy in the rectangle norm of [the partition argument §4](WILSON_CUT_PARTITIONS.md#4-from-separate-tests-to-arbitrary-events). By (5) there they converge in $L^1(\xi^{\otimes b})$ to a density $W$. In (6) replacing each test by its conditional mean given $v$ leaves the limiting trace unchanged. Rectangles determine the measure, so $W$ is a function only of the $b$ limit variables. No further subsequence was chosen for the times, which may be any positive spacings with sum $P$. The proof works on every such approaching list in the same one-cut coupling. This is stronger than weak convergence of smooth or cylindrical tests.

## 5. Irreducibility in the limit

At the half period $s/2$ in ticks, (3) also holds in Hilbert–Schmidt norm when the physical time is exactly $P/2$. This follows by (3) of the partition argument for the squared tails. Let $K_{P/2}$ be the resulting $L^2$ kernel of $T_{P/2}$. It is nonnegative, and $W=K_{P/2}^2/Z$ on the opposite pair. In particular its squared row norm is $Z$ almost everywhere.

No nontrivial measurable subset $A\subset\Omega$ can have zero opposite disagreement. Indeed approximate $\mathbf1_A$ in $L^1(\nu)$ by bounded continuous functions on the sphere with values in $[0,1]$. For each such function, its values at $v_N$ converge in mean to those at $v$. By a diagonal choice followed by thresholding at $1/2$ one obtains one-cut events whose indicators converge in mean to $\mathbf1_A(v)$. In the lifted two-cut law each one-position marginal is $\xi$, so the same error controls disagreement. Equation (6) of [the partition argument](WILSON_CUT_PARTITIONS.md#5-an-event-cannot-split-off-at-a-fixed-period) excludes zero disagreement at the limit when $0<\nu(A)<1$. Hence $T_{P/2}$ cannot vanish between $A$ and its complement.

Here is the remaining positivity argument in detail. It is a version of [the irreducibility criterion for self-adjoint semigroups, Appendix A](https://arxiv.org/pdf/1101.0373#page=20). For nonzero $g\ge0$ form
$$
                      h=\sum_{n\ge1}2^{-n}T_{r_n}g
$$
over a countable dense list of positive times. On $A=\{h>0\}$ its support contains those of every $T_t g$ by strong continuity. Hence $T_{P/2}h$ also vanishes off $A$. Nonnegativity of the kernel implies zero opposite disagreement, so $A$ has full measure. For any nonzero $f\ge0$ some $\langle f,T_{r_n}g\rangle$ is positive. This function of the time variable is analytic on the right half-plane by (2) and Cauchy–Schwarz. Thus there are positive values arbitrarily near zero. Once one value at $a$ is positive, put $u=\min(f,T_a g)$. It is nonzero and
$$
         \langle f,T_{a+d}g\rangle
                 \ge\langle u,T_d u\rangle>0\qquad(d>0)
$$
by injectivity and (2). This proves positivity improvement for every $t>0$.

In particular the top eigenvalue is simple. For a real top vector with both signs present, replacing it by its absolute value would strictly raise its quadratic form, which is impossible. A nonnegative top vector is positive almost everywhere and two orthogonal such vectors cannot exist. Choose its unit representative $g_0$. Dividing by $g_0$ gives the usual probability-preserving semigroup $f\mapsto T_t(g_0 f)/g_0$ in $L^2(g_0^2\,d\nu)$. The equilibrium law in this formula can differ from the thermal marginal $\nu$.

For a fixed $P$ the argument rules out an energy degenerating to zero along the mesh limit, since every such sequence would have an extraction with two top vectors. This conclusion was already available quantitatively by [P54](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/fixed.md) and [S2](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/splice.md). The additional conclusions here concern completeness, absence of invariant pieces at **any** surviving energy, and statistical convergence for arbitrary separated cuts. The constants and compactness estimates may deteriorate as $P$ increases.

