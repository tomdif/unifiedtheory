# Slow neutral excitations on the ordinary four-dimensional Wilson lattice

25 December 2026 AST · Proof for review · [Corrected displacement](WILSON_CORRECTED_ROTATIONS.md) · [Observable and one-step bound](WILSON_AVERAGED_COLORS.md) · [Earlier scale](WILSON_OPEN_PATHS.md)

## 1. Scope and statement

Use the fully coupled isotropic $SU(2)$ Wilson lattice at strength $b$, probability Haar and real unit-quaternion plaquette reading. Write $\gamma$ for the first transfer energy above the Perron state in lattice units and $z_0(n)$ for the neutral trace divided by the Perron eigenvalue to the power $n$. Put $B=\sqrt b$ and take the largest dyadic $R\le B^{15/14}=b^{15/28}$. For sufficiently large $b$,
$$
 \boxed{\begin{split}
        &\gamma\le C b^{-15/28}
                               &&\text{on every spatial rectangle},\\
        &\log z_0(n)\ge c(V/R^3)e^{-C n/R}
                               &&(\min N_i\ge100R,\quad n\ge1).
 \end{split}}                                                       \tag{1}
$$
Here $N_i$ are the three spatial periods and $V$ their product. In the second range at least $c V/R^3$ **excited neutral** states have energy $\le C/R$. A bounded gauge-invariant neutral observation in a patch of diameter $O(R)$ has centered stationary autocorrelation at least $c e^{-C n/R}$. The result also yields a necessary scale $s\ge c b^{15/28}$ for the near-one neutral purity tests on $(s,2s,2s,2s)$ as explained in §6.

These are upper bounds on the first energy in the stated sectors. They do not imply a positive lower bound on the mass or failure of a positive physical mass. They improve the earlier scale $\sqrt b$ for the true transfer. The short-period part of the first bound uses winding states.

## 2. The observation and its one-step variation

First assume all four periods at least $100R$. Use the local observation of [the color averaging proof](WILSON_AVERAGED_COLORS.md#3-the-observable), with fixed power four. Here is the notation needed. On a time slice let $\mathcal A=[R,2R)^3$, $\mathcal H$ the real color vectors at its sites with the **average** Euclidean inner product. At $v\in\mathcal A$ take $X_v$ to be the imaginary part of the square loop of side $6R$ starting at $v$ in positive $x$, then positive $y$, before returning on the two remaining sides. All loops are based at their initial point. Let $K_{\rm av}$ be the symmetric transport average over $w\in\mathcal A$,
$$
 (K_{\rm av} f)_v=\operatorname{av}_w
                \mathbb E_{\rm paths}\operatorname{Ad}_{D_{vw}} f_w,
       \qquad (Ja)_v=\operatorname{Ad}_{P_{0v}^{-1}} a .
$$
Here each endpoint uses independent dyadic anchors in three spatial coordinates with displacements uniform in $[d,2d)^3$ at scales $1,2,\ldots,R/4$ as in [the path construction](WILSON_AVERAGED_COLORS.md#2-choice-of-paths). Join successive points and the last two anchors by coordinate paths, reversing the chain at the second endpoint and symmetrizing the central path under reversal. $P_{0v}$ is the ordered coordinate path from the origin on this slice. All these transports stay at $x<5R/2$. Thus $J$ is an isometry, $P=JJ^*$ a rank-three projection and $K_{\rm av}$ a self-adjoint contraction. By [the rectangle comparisons](WILSON_CORRECTED_ROTATIONS.md#2-colors-and-path-estimates),
$$
       \mathbb E\|K_{\rm av}-P\|_{\rm op}^2
            \le\mathbb E\|K_{\rm av}-P\|_{\rm HS}^2
                             \le C (R^{8/15}/B)^2 .                 \tag{2}
$$
Indeed each conjugation differs from comparison through the root by that order in $L^2$, and in orthonormal coordinates each block carries the factor $1/|\mathcal A|$. The paths have $O(\log R)$ legs and all fit inside the comparison box.

Define
$$
    Y=B K_{\rm av}^4 X,\quad H=K_{\rm av}^4 J,\qquad
    U=(1+\|Y\|^2)^{1/2},\quad f=\exp(i U).                           \tag{3}
$$
The phase is smooth, gauge invariant and neutral under the three electric center flips. Every loop is contractible and the connectors use adjoints. The ordinary one-step estimate remains
$$
                    \mathbb E |f(X_{\rm slice}')-f(X_{\rm slice})|^2
                                                       \le C/R ,    \tag{4}
$$
where the arguments denote full consecutive spatial configurations. For completeness apply [the derivative estimates (9)–(12)](WILSON_AVERAGED_COLORS.md#4-one-tick-in-time) to $W=K_{\rm av}^4 X$ with regularization $1/B$. Their deterministic bounds depend only on the path loads and fixed power, with $\|X\|\le1$. The first derivative costs $C/R$. The second costs $C/B^2+C/R$. For $j\ge3$ the bound is
$$
                  C^j(R^{j-2}B^{2-2j}+R^{j-3} B^{4-2j}).
$$
The first such term is at most $C/B^2$ and the ratio $C R/B^2$ tends to zero. These bounds use $R/B^2\to0$ and so still give (4).

## 3. An infinitesimal test for variation

Use the fields of [the corrected rotation](WILSON_CORRECTED_ROTATIONS.md) with colors $a$ from a fixed orthonormal basis of three units. In this section write $\partial_a=\mathcal D_{A(a)}/(2R)$ and $S_a=\delta A(a)/(2R)$. The denominator is the length of the varied segment of the first side of each square. Then
$$
    \mathbb E\partial_a F=\mathbb E S_a F,\qquad
    \|S_a\|_2\le C,\qquad
    \partial_a H=0,\qquad
                  \|\partial_a Y-Ha\|_{L^2(\mathcal H)}=o(1).       \tag{5}
$$
The first two assertions use integration by parts on the full torus and the corrected divergence estimate. For the third, all connectors and the root paths avoid the differentiation indices, since $s=O(B^{2/7})=o(R)$. For the fourth, the contribution from the correction on each loop, after normalization, has $L^2$ norm $O(s/R)$ by the $O(R)$ length and (2) in that proof. On the uncorrected variation exactly $2R$ links are affected, all on the first side with $h=1$. The prefix along the square transports each color to the initial vertex. By (3) of that proof and comparison of coordinate paths this gives $J a$ there to error $O_2(R^{8/15}/B)$ per insertion. In the differentiated imaginary part the remaining square may be replaced by one at the same cost by the rectangle estimate. The factor $B$ in $Y$ cancels the $1/B$ in the scaled derivative. Average the errors and use contraction of $K_{\rm av}^4$ to obtain (5). These estimates hold uniformly in the time period.

We use (5) to lower bound the squared error of **every** prediction of $f$ from variables untouched by the three fields. Define the real functions
$$
                    u_a=\langle Y,Ha\rangle/U .
$$
They satisfy $|u_a|\le1$ and
$$
   \partial_a f=i f(u_a+e_a),\qquad
   \partial_a u_a=
      \frac{\langle\partial_a Y,Ha\rangle}U
           - \frac{\langle Y,Ha\rangle\langle Y,\partial_a Y\rangle}{U^3},
      \qquad \|e_a\|_2=o(1),\quad \|\partial_a u_a\|_2\le C .        \tag{6}
$$
Let $Q=\sum_a\mathbb E u_a^2$. There is an absolute $c_0>0$ with $Q\ge c_0$ for sufficiently large $b$. This requires checking the possible concentration near $Y=0$.

By (2) an event of probability at least $7/8$ has $\|K_{\rm av}-P\|_{\rm op}\le\alpha=C_0 R^{8/15}/B$. Here $\alpha\to0$ and $B\alpha^4\to0$. On this event the spectral projection $E$ of $K_{\rm av}$ above $1/2$ has dimension three, the eigenvalues there are at least $1-\alpha$ and the complementary operator norm is at most $\alpha$. Thus $\|(1-E)Y\|\le B\alpha^4$ and $\|H-J\|_{\rm op}\le4\alpha$ by telescoping. Also $\|(1-P)E\|\le\alpha/(1-\alpha)$ by applying $(1-P)K_{\rm av}$ on this space and inverting the restriction. Consequently
$$
                 \|H^*Y\|\ge\tfrac12\|Y\|-2B\alpha^4               \tag{7}
$$
for all sufficiently large $b$, and $\|Ha\|\ge1/2$ there for all three colors.

If the event just described with $\|Y\|\ge1$ has probability $\ge1/4$, (7) and $\sum u_a^2=\|H^*Y\|^2/U^2$ give the assertion. Otherwise the same good event with $\|Y\|\le1$ has probability at least $5/8$. By (5)–(6) and Cauchy–Schwarz,
$$
        C\sqrt{\mathbb E u_a^2}\ \ge\ \mathbb E S_a u_a
            =\mathbb E\partial_a u_a
            \ge\mathbb E\frac{\|Ha\|^2}{U^3}-o(1) .
$$
Indeed replacing $\partial_a Y$ by $Ha$ costs $o(1)$ in mean, and the squared inner product is at most $\|Ha\|^2\|Y\|^2$. The last expectation is bounded below by a positive constant in this second case. This proves the lower bound on $Q$ in both cases.


For a bounded complex $Z$ reading only untouched variables, apply the adjoint rule once more to pair $\partial_a f$ with $i f u_a$. Its real pairing is $\mathbb E u_a^2+o(1)$ by (6). But
$$
     \mathbb E\overline{i f u_a}\,\partial_a f
        =\mathbb E(f-Z)\left[S_a\overline{i f u_a}
                                      -\partial_a\overline{i f u_a}\right].
$$
The bracket is bounded in $L^2$ by (5)–(6). This identity also holds for Borel predictors by integrating in the varied coordinates with the others fixed, and extends by truncation in $L^2$. Sum in $a$ and use the lower bound on $Q$ to get
$$
                    \mathbb E|f-Z|^2\ge c>0 .                     \tag{8}
$$
Thus it is enough to control the infinitesimal cost. No claim of bounded entropy of a finite displacement is needed.

## 4. Spectral and entropy consequences

Take the time period to infinity at fixed spatial periods first. The transfer is positive, compact, and has a simple strictly positive Perron state by its strictly positive continuous kernel on the gauge-invariant space. The normalized periodic law on any fixed cuts converges by the spectral theorem. Thus (4) and (8) pass to the stationary vacuum law, first for fixed bounded Borel predictors and then for square-integrable predictors by approximation. The constants in the inequalities are uniform.

Here are the details of applying [the spectral counting argument](WILSON_SPREAD_RECTANGLES.md#6-spectral-weight-and-a-volume-factor-in-the-logarithm-of-the-trace). Conjugate the normalized transfer by the Perron function to obtain the positive self-adjoint Markov operator $P_t$ of one time step on the stationary law. Take disjoint translates of the spatial observation with buffers of size comparable to $R$, so that the variation indices of each miss all other observations. One can use $M\ge c V/R^3$ translates by packing cubes of side $20R$ including the support and collar. Set $g_i=f_i-\mathbb E[f_i\mid f_1,\ldots,f_{i-1}]$. They are orthogonal in the neutral space and orthogonal to constants. With absolute $d,A>0$,
$$
   |g_i|\le2,\quad
   \langle g_i,f_i\rangle=\|g_i\|^2\ge d,\qquad
        \langle f_i,(1-P_t)f_i\rangle\le A/R .
$$
In particular $\|g_i\|\le1$. Choose $a_0\ge4A/d^2$ and let $E_t$ be the spectral projection on $[1-a_0/R,1]$. Then $\|(1-E_t)f_i\|\le d/2$ and $\|E_t g_i\|\ge d/2$. Bessel gives at least $M d^2/4$ nonconstant neutral dimensions in this interval, all at energy $\le 2a_0/R$ for large $R$. Also $\langle g_i,P_t^n g_i\rangle\ge(d^2/4)e^{-2a_0 n/R}$ for every $n\ge1$. Take $i=1$ for the local correlation.

For the trace, in the stationary pair at separation $n$ apply the neutral projection, a Markov average of the eight center flips. Its mutual information is at most $\log z_0(2n)$ by Jensen and the Hilbert–Schmidt formula for the joint density. Conversely use the chain rule on the $f_i$ of the initial state. Conditional on the earlier phases, the test $\operatorname{Re}(\overline{g_i(X)}g_i(Y))$ for the initial and final states is bounded by four and has zero mean under the corresponding conditional product. Thus the conditional information, averaged over those phases, is at least a constant times $\langle g_i,P_t^n g_i\rangle^2$ by Pinsker and Jensen. Summing gives (1) at even times, and monotonicity with a change of constants gives all times. All these steps use only the ordinary positive transfer with the exact symmetry projection.

## 5. Short spatial periods

There is a useful bound for unequal spectators. Take the shortest period $m$ with $m\log(2m)\le c b$ for a sufficiently small absolute $c$. On one spatial slice take $m^2$ parallel straight winding lines on an $m$ by $m$ square of the other two coordinates. Let $p_j$ denote their real parts and $\bar p$ the average. As in [the one-momentum calculation](WILSON_WINDING_INFRARED.md#2-one-transverse-momentum), $\mathbb E p_j=0$, $\mathbb E p_j^2\ge1/4$, and
$$
                  \mathbb E(\bar p(1)-\bar p(0))^2
                           \le\frac{(1+4/b)^m-1}{4m^2}.
$$
For this last inequality the derivative arrays in the Gaussian estimate have disjoint link supports, also for the restricted square of observation sites. For any two of them,
$$
              \mathbb E|p_i-p_j|^2\le C m\log(2m)/b .
$$
Indeed compare first in one transverse coordinate and then in the other, using [the winding version of the perimeter estimate](WILSON_OPEN_PATHS.md#1-result) on separations at most $m-1$, with transverse periods at least $m$. Conjugating a line does not change its real part. Taking the time period to infinity, $\|\bar p\|^2\ge1/8$ by the variance identity on the list of lines. For $m=1$ this uses just one line. The Rayleigh quotient now gives an electric excitation with
$$
                           \gamma\le C/(b m).                       \tag{9}
$$
Every $m<100R$ is in this range once $b$ is large. Thus (9) completes the first line of (1). It makes no assertion about the short-period neutral gap.

## 6. Necessary scale for a near-one neutral test

A lower bound on the neutral transfer gap at **all sufficiently large** spatial sizes must respect the large-box upper bound in (1). Thus [the matching criterion](WILSON_MATCHING_TWISTS.md#1-finite-test-without-an-electric-vacuum-assumption), with neutral purity $\ge0.97$ and disjoint twist difference $\le0.004$, requires $s_{\rm box}\ge c b^{15/28}$ for its tested clock $s_{\rm box}\ge3500$. This follows by taking any output side larger than both $2s_{\rm box}$ and $100R$. Likewise [the effective neutral-only criterion](WILSON_EFFECTIVE_NEUTRAL.md), with any one fixed admissible pair of its parameters and both of its size and purity conditions, requires the same power. In particular there is no sequence $s_{\rm box}\to\infty$ with $s_{\rm box}=o(b^{15/28})$ and neutral one-box purity tending to one. The fixed-parameter threshold for this last inference is extremely close to one. A lower bound at a physically refining scale is still open.


## 7. Checks

[The common script](scripts/wilson_corrected_rotations.py) with the option `--check` includes 600 numerical tests of the projection and regularized radial derivative, as well as the [exact checks of the displacement](WILSON_CORRECTED_ROTATIONS.md#8-finite-checks). All 21 Lean deductions compiled with the standard axioms. They check scalar implications including the radial derivative and lower bounds on the weight in the spectral window.

