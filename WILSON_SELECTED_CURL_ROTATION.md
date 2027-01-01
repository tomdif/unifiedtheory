# Rotation of the actual scaled plaquette curvature in a selected Wilson field

28 December 2026 · Analytic result for review · [Collective force rotation](WILSON_LOCAL_FORCE_ROTATION.md) · [Ordinary local limit](WILSON_LOCAL_CURL_LIMIT.md) · [Midpoint domination](WILSON_MIDPOINT_DOMINATION.md)

## 1. Result for fixed loops

Use the [same correction, volumes and dense sampling](WILSON_LOCAL_FORCE_ROTATION.md#1-local-result-at-physical-range), including $c\beta\le\log R\le C\beta$, $\beta^5\le r\le R/64$, and the same selecting weights. Let $L_y$ transport from the sampled site $x$ to a nearby site $y$ on any fixed local paths, so that $L_y$ maps colors at $y$ back to $x$. For a fixed list of oriented plaquettes and other fixed contractible loops, set
$$
             \mathcal F_\gamma=\sqrt\beta\,
                    \operatorname{Ad}_{L_y}\operatorname{Im}U_\gamma
$$
if the loop starts at $y$. With $a_x=\operatorname{cof}(T_x)^\top e$ from the [shared-anchor construction](WILSON_MATCHED_TRANSPORT.md), the actual Wilson correction satisfies
$$
        \boxed{\displaystyle
            d\mathcal F_\gamma[Z]-[a_x,\mathcal F_\gamma]
                                    \longrightarrow0
                          \quad\text{in selected probability}.}      \tag{1}
$$
The scaled plaquette list converges in distribution to the centered Gaussian with covariance the orthogonal projection onto the closed range of free curl, with three independent color components. In every joint subsequential limit it is independent of $T_x$. Thus on the full-box sampling the response on a plaquette is nontrivial. In particular for each fixed unit $e$ the left term $d\mathcal F_p[Z]$ alone does **not** tend to zero in probability.

Here the differential of a loop is evaluated on the actual nonlinear configuration. The result holds for arbitrary fixed displacements from the sampled site and lengths fixed before refinement. It does not cover loops of fixed nonzero physical diameter.

## 2. The selected local field equations

Use the common local frames at $x$ for all fixed offsets. Every fixed face has uniformly bounded second moment for its scaled chord in the selected law. To see this, sum the prices for this face offset over all $N$ sampled sites for a given root and apply [the simultaneous Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at parameter $1/4$. The log moment is $O(N)$ and selection adds at most $\log(4n/F)=O(\beta)$. Divide by $N\gg\beta$ after Jensen. This is uniform in the fixed offset and orientation. Fixed loop fillings give the same conclusion with a loop-dependent constant for other loops.

Take a joint subsequential limit on countably many fixed offsets of the plaquette array $\mathcal F$, force array $\mathcal X$ and $T_x$, possible by tightness and compactness of the contraction ball. Write the limits as $F_0,X_0,T$. Using the [force integration by parts](WILSON_LOCAL_FORCE_COMPATIBILITY.md#2-flat-patches-and-force-statistics-in-the-selecting-law), $X_0$ is centered Gaussian of covariance $K=d^*d$ in each color, independent of $T$. Indeed each entry of $T_x$ is bounded and each single-link derivative is uniformly bounded by shortest routing, so differentiation in that proof costs $O(\beta^{-1/2})$. There is no need to differentiate the full list of paths simultaneously.

In the limit, with ordinary lattice exterior differences,
$$
                       d F_0=0,\qquad d^* F_0=X_0 .                \tag{2}
$$
For the first identity, in the common frames all fixed links differ from one by $O_{\Pr_*}(\beta^{-1/2})$ using fixed loop fillings. Thus the plaquette products linearize to the ordinary curl of the scaled imaginary link entries up to $o_{\Pr_*}(1)$, and two successive exterior differences vanish. For the second, the force is a signed sum of incident imaginary plaquettes transported to the link tail. At identity the signs are those of $d^*$. Replacing the extra local transports by identity in the common frames costs $o_{\Pr_*}(1)$ by tightness. Equivalently linearize the force itself with differential $K$. Each component of $F_0$ has uniformly bounded $L^2$ norm by lower semicontinuity.

## 3. Removing the harmonic ambiguity after selection

For fixed positive integer $k$ take a line of $k$ faces of type $\mu\nu$ with consecutive bases in a direction $\lambda$ different from both. We prove for every fixed starting offset $v$,
$$
    \mathbb E\left|\frac1k\sum_{j=0}^{k-1}
                   F_{0,\mu\nu}(v+j\hat\lambda)\right|^2
                                                    \le C/k .       \tag{3}
$$
The ordinary-law expectation estimate does not by itself pass through the selecting density. The large number of sample sites is used here.

Choose $\mu$ as time. On one crossing test all $\nu$-oriented transverse slots in [the midpoint estimate](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on). For a line starting at $y$ on its initial slice, bring all its imaginary faces back to $y$ along the $\lambda$ links using the auxiliary untested normalized midpoints. Average the resulting colors multiplied by $\sqrt\beta$ and denote this vector by $B_y$. Take all starts in a transverse cube of side at most $C_0 r$ containing the relevant line starts. Conditionally on the untested midpoints the concatenated real vector $B$ has exponential moments
$$
             \mathbb E\exp\langle u,B\rangle
                        \le\exp(\langle u,M M^\top u\rangle/2)
$$
in conditional expectation, where $M$ is the linear averaging map with these fixed rotation blocks. Its squared operator norm is at most one by Jensen and overlap at most $k$ of the lines. Its squared Hilbert–Schmidt norm is at most $C r^3/k$ by summing the squared entries. The period exceeds $k$ eventually.

For small fixed $t>0$ integrate the bound at $u=\sqrt{2t}\,g$ against an independent standard Gaussian vector. The log moment of $t\sum_y|B_y|^2$ is at most $C' t r^3/k$, by diagonalizing $M M^\top$ and using $-\log(1-2t a)\le C t a$ for $0\le a\le1$. Thus the sum is at most $C'' r^3/k$ outside probability $\exp(-c' r^3/k)$. Sum the event over $O(r)$ time layers. Their auxiliary draws can be taken independently conditional on the original field. There is no need for independence of the layers. The loss $4n/F$ under selection is harmless at fixed $k$ by $\log(4n/F)=O(\beta)$ and $r\ge\beta^5$. Averaging over the at least $c_1 r^4$ sample sites bounds the second moment of the sampled $B_y$ by $C/k+o(1)$ since always $|B_y|\le\sqrt\beta$.

At a sampled line start and fixed $k$, each untested normalized midpoint differs from its initial link by $o_{\Pr_*}(1)$. Indeed its chord discrepancy is bounded by the local face chord plus the Gaussian auxiliary norm divided by $\sqrt\beta$, and the selecting weight does not use the auxiliary noise. Join the start to $x$ first by the fixed local path. Replacing the midpoint transports by the actual paths, and then using the given paths to the individual faces, changes the vector by $o_{\Pr_*}(1)$ by the fixed-fill bounds and tightness. The joining rotation preserves its norm. Passing by lower semicontinuity proves (3) without any assumption on the tails of a product of selected local fields.

## 4. Determination by the force

Let $\Delta$ be the positive scalar lattice Laplacian and $P=I-\Delta/12$, $g_m=\sum_{j<m}P^j/12$. Put $H_m=d g_m X_0$. This converges componentwise in $L^2$ to a Gaussian array $H$ independent of $T$. In Fourier variables the covariance of $X_0$ is $\widehat K$ with $K=d^*d$ and $K^2=\Delta K$. The covariance of $H_m$ is
$$
        (1-p^m)^2\,\widehat d\,\widehat d^*/\widehat\Delta ,
                       \qquad p=1-\widehat\Delta/12.
$$
The matrix fraction is the orthogonal projection onto the image of $\widehat d$ off zero. The same computation for differences of two $m$ gives $L^2$ convergence by dominated convergence. Thus $H$ has the claimed projection covariance. Also $dH=0$ and $d^*H=X_0$, since $K g_m$ equals $1-p^m$ on the support of the force covariance in Fourier variables.

Consequently $F_0-H$ is harmonic componentwise and uniformly bounded in $L^2$. It is constant in space as an $L^2$-valued field. Indeed apply $P^j$ to this harmonic field and subtract neighboring values, using the $O((1+j)^{-1/2})$ sum norm of the walk kernel difference from [the damped estimate](WILSON_DAMPED_STAPLES.md#2-linear-estimate-in-maximum-norm). By projection contraction the squared norm of the line average of $H$ is at most $3/k$ in expectation. Together with (3), the constant difference has norm at most $C/\sqrt k$ for all $k$, hence vanishes. This identifies $F_0$ with $H$ on the **same** limiting probability space.

## 5. The curvature derivative

Use $B_l=\psi_l T_l X_l$ and $Y=G_\infty B$ as in [the force proof](WILSON_LOCAL_FORCE_ROTATION.md#3-the-derivative-reduces-to-a-free-stencil-on-a-transported-source). These are the transported link source and its potential, unrelated to the auxiliary line averages in §3. Linearizing the derivative of the fixed plaquettes in local frames gives
$$
           d_{\rm conf}\mathcal F_p[Z]
                   =T_x^\top\operatorname{ad}_e(d Y)_p+
                                                     o_{\Pr_*}(1).  \tag{4}
$$
Precisely, after division by $\sqrt\beta$ the configuration differential of the scaled imaginary face has the free curl stencil up to $O(1/s)$ on an unmarked neighborhood, including differentiation of the fixed paths. Substitute [the velocity factorization (2)](WILSON_LOCAL_FORCE_ROTATION.md#2-factorization-of-the-force-sum) and use $Y_l/s=o_{\Pr_*}(1)$ on the finite stencil and the $O(1/s)$ coherence of the output frames. This gives (4).

The tail of $dG_\infty$ after replacement by $d g_m$ has squared row norm at most $C/(1+m)$. Indeed its Fourier multiplier has squared norm bounded by $|p|^{2m}/\widehat\Delta$, integrable with that bound on the integral in dimension four. The [ordered estimate](WILSON_ORDERED_FORCE_SUMS.md#1-a-triangular-integration-by-parts) gives the same bound with an absolute factor for the selected second moment of the tail applied to $B$. At fixed $m$, $(d g_m B)_p$ converges jointly along the subsequence to $T(d g_m X_0)_p$ by local coherence and tightness. Sending $m$ to infinity shows that $(dY)_p$ converges jointly to $T F_{0,p}$. It follows by (4) and the [cofactor identity](WILSON_MATCHED_TRANSPORT.md#2-a-correction-with-a-matched-diagonal) that the defect in (1) has limit zero on every subsequence. This proves convergence in probability. A fixed loop has a finite plaquette filling and its linearization is the corresponding signed sum, with the same vanishing derivative errors, proving the loop statement.

For one plaquette the color covariance is $I_3/2$ by the rank-three projection on six orientations at each nonzero frequency and lattice symmetry after integration. On a fixed positive fraction of the full sampling box $|a_x|\ge1/4$. By independence in the limit, the law of $[a_x,\mathcal F_p]$ has a nonvanishing tail at some fixed positive threshold. This establishes the nontriviality claim.

This agreement on fixed local loop measurements does not control observables of growing diameter or the sum of inverse-weight velocity errors. A [comparison at the two ends of a growing segment](WILSON_ANCHOR_OBSTRUCTION.md) shows that this particular proposal fails the global residual test.
