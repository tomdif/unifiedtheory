# Spatially weighted link updates on a growing bare Wilson cube

28 December 2026 · Proof for review · [Earlier unweighted comparison](WILSON_LINK_RATE_SCALING.md) · [Conditional modes](WILSON_CONDITIONAL_RATE_QUANTIZATION.md) · [Application](WILSON_BARE_BALL_RESPONSE.md)

## 1. Statement

Use the homogeneous four-dimensional $SU(2)$ Wilson law with coefficient $\beta$ on the real quaternion part, $b=\sqrt\beta$, $b\le m=2R-1\le b^{1+1/2000}$ and periods exceeding $400m$. Let $F$ be the links touching the $m^4$ interior vertices. All norms include the true exterior. Write $P$ for expectation given it, $Q_i$ for identity minus averaging one link, $D_i$ for the Riemannian gradient on the unit sphere at that link, $L_i=D_i^*D_i$ in the conditional law and $\mathcal L=\sum_{i\in F} L_i$. Use
$$
   A_w=R^2\sum_{i\in F}w_i Q_i,\qquad
   G_w=\frac{R^2}{\beta}\sum_{i\in F} w_i L_i,\qquad G=G_1 .
$$
Here $w$ is any fixed nonnegative Lipschitz function on the closed cube $D=[-1,1]^4$ sampled by averaging its values at the endpoints in the centered coordinates of mesh $1/R$. Use $\mathcal Q_w$ of [the Gaussian comparison](WILSON_MAXWELL_BALL_RESPONSE.md#1-two-quadratic-forms-on-the-same-space), with this $w$. For $w\ge\eta>0$ put
$$
       \mathcal D_w(f)=\inf_{g\in\mathcal D}
                         \{\|f-g\|^2+\mathcal Q_w(g)\}.
$$

Take any sequence of real, uniformly bounded, interior-gauge-invariant readings $h$ with $\langle h,A_1h\rangle=O(1)$. Allow arbitrary exterior dependence, and also a varying independent public random index treated as part of the exterior. Along a subsequence the centered readings have a Gaussian representation $f$ with coefficients in a separable Hilbert space $\mathcal K$ as specified below. We prove
$$
 \begin{aligned}
        \|(1-P)h\|^2&\longrightarrow\|f\|^2,\qquad
                                    \mathcal Q_1(f)<\infty,\\
        \liminf\langle h,A_w h\rangle&\ge\mathcal Q_w(f),            \tag{1}\\
        \langle h,A_w(1+A_w)^{-1}h\rangle&\longrightarrow
                     \mathcal D_w(f)\qquad (w\ge\eta>0).            \tag{2}
 \end{aligned}
$$
These are deductions from the earlier analytic estimates for the bare cube. The lower bound (1) does not require a positive floor. No convergence of the generator on raw nonlinear mode readings in squared norm is required.

## 2. Compactness and exterior coefficients

Center $h$ by subtracting $Ph$. This leaves all the forms unchanged and at most doubles its sup bound. The [operator inequality (1)](WILSON_LINK_RESOLVENT_COMPARISON.md#1-statement) gives
$$
                 A_1\succeq G(14+G/R^2)^{-1}.
$$
Hence the squared $L^2$ norm above a fixed spectral cutoff $J$ of $G$ is at most $C(14/J+1/R^2)$. The [spectral projection expansion (2)](WILSON_CONDITIONAL_RATE_QUANTIZATION.md#1-statement) for $G$ uses limiting rates $r_\alpha=\sum_a\alpha_a r_a$, $r_a=\pi^2|q_a|^2/4$, since $R/m\to1/2$. Endpoints off that list are handled by sandwiching between fixed intervals for the old normalization. The assertion extends to a public index by uniformity and conditioning.

Use $H_{\alpha,b}$ for the realized normalized Hermite polynomials. Then $h$ is approximated in $L^2$ by
$$
       \sum_{0<r_\alpha<J} h_{\alpha,b} H_{\alpha,b},\qquad
            h_{\alpha,b}=P(h H_{\alpha,b}),
$$
with limiting error tending to zero as $J\to\infty$. Each coefficient is uniformly bounded at fixed index by the [conditional moment estimates](WILSON_CONDITIONAL_PATH_BOUNDS.md#3-moments-of-mode-readings). Extract limits of all the pairwise inner products of this countable collection of exterior coefficients. The resulting positive semidefinite Gram matrix is realized by vectors $h_\alpha$ in a separable Hilbert space $\mathcal K$, using the quotient by the null space and completion. Define $f=\sum_{\alpha\ne0}h_\alpha H_\alpha$ in the Gaussian space with these coefficients. Conditional finite Gram convergence gives the norm assertion in §1. Applying the comparison to bounded spectral intervals, approximating the multiplier there by step functions and then increasing $J$, gives $\sum r_\alpha\|h_\alpha\|^2<\infty$. In particular $f$ is in the full form domain and its finite sums converge there.

The construction works jointly for countably many bounded-energy sequences by extracting their cross inner products too. The realizations of finite sums with coefficients in the algebraic span of the resulting vectors use the same linear combinations of the original exterior coefficients. This set of finite tests is dense in the full Gaussian form norm. Sup bounds on a finite sum in configuration space may grow polynomially in $b$. Its coefficients are uniformly bounded, and its conditional moments of every fixed order are uniformly bounded. We call these finite tests $g_b$ and their limits $g$. A sequence converging to a particular finite test in squared norm has that same coefficient representation, with the evident addition of its coefficient vectors.

## 3. A replacement for one-link residuals of finite tests

The [mode gradient estimates](WILSON_CONDITIONAL_SLOW_READINGS.md#2-variances-distributions-and-gradients) and the chain rule give
$$
      \langle k_b,G_w g_b\rangle\ \longrightarrow\
                                    6\mathcal Q_w(k,g)               \tag{3}
$$
for finite tests, using polarization notation. In the conditional frames, each scaled gradient $(R/\sqrt\beta)D H_{\alpha,b}$ is the sum of the normalized discrete directions times $\sqrt{\alpha_a r_a}\,H_{\alpha-\mathbf e_a,b}$ up to vanishing error in mean square. This follows by Hölder using the fixed-order moments of both factors. Bounded weights preserve the estimates, the frames are linkwise isometries, and the endpoint sums converge to the integrals on the side-two cube. Exceptional exteriors have probability smaller than every inverse power. Thus conditional Gram convergence also applies with the exterior coefficients.

Regularize $g_b$ term by term. For a term $u_b$ of limiting rate $r$ replace it by
$$
                     v_b=(1+r)(1+G)^{-1} u_b .
$$
Write $v$ temporarily for the sum of the regularized terms on the lattice. The [spectral concentration of each fixed Hermite](WILSON_CONDITIONAL_RATE_QUANTIZATION.md#3-returning-the-projections) and (3) imply
$$
  \|v-g_b\|^2+\langle v-g_b,G(v-g_b)\rangle=o(1),\qquad
                         \|Gv\|=O(1).                              \tag{4}
$$
For detail, for each term the mass outside every neighborhood of $r$ vanishes and its first moment is $r\|u_b\|^2+o(1)$. The first moments on the high tail therefore vanish by positivity, first shrinking the neighborhood in the limit. Integrate the squared regularization error with weight $1+x$. Exterior coefficients commute with the resolvent. Also $v,Gv$ have polynomial sup bounds by Markov contractivity and the resolvent equation.

We claim the following approximation in the direct sum over free links.
$$
     \boxed{\displaystyle
        R^2\sum_i\left\| Q_i g_b-\frac{L_i v}{6\beta}\right\|^2=o(1).
          }                                                        \tag{5}
$$
For the first squared term use the [staple estimate in (4)](WILSON_LINK_RATE_SCALING.md#3-two-form-bounds-and-continuous-functions), rescaled to $R$, to bound it by $\langle g_b,Gg_b\rangle/6+o(1)$. The exceptional error absorbs the polynomial sup bound. For the other squared term use
$$
      \sum_i\|L_i v\|^2\le\|\mathcal L v\|^2+
                (6+o(1))\beta\,\mathbb E|Dv|^2+O(b^{-\infty}).
$$
Indeed expand the squared sum as in [the diffusion comparison](WILSON_LINK_RESOLVENT_COMPARISON.md#4-distributing-the-diffusion-over-the-links), dropping the nonnegative mixed derivative squares. In the signed face cost $k_i$ one has $k_i\le6(1+b^{-1/2})$ off the rare event of an incident chord larger than $b^{-1/2}$. The gradient integral on that event is smaller than every inverse power by [the ramp test](WILSON_LINK_RATE_SCALING.md#2-rare-faces-and-bounded-resolvents) with unit mobility and $v,\mathcal L v$ polynomially bounded. In the scaled square, $\|\mathcal L v\|^2$ costs $O(1/R^2)$ by (4). This proves the same upper bound as for the first square. Finally the mixed pairing before doubling is exactly $\langle g_b,Gv\rangle/6$ because $Q_i L_i=L_i$. Using (4) proves (5).

## 4. Why the weighted pairing has a controlled limit

One needs the uniform graph bound
$$
                             \|G_w v\|=O_w(1).                     \tag{6}
$$
It cannot be inferred merely from $w\le\|w\|_\infty$. Put $s_i=1/4+w_i/(2(1+\|w\|_\infty))$ and form the unit vector with components $s_i,1-s_i,\sqrt{2s_i(1-s_i)}$. Between cofacial links its difference is $O_w(1/R)$. The [generator splitting identity](WILSON_RELATIVE_BLOCK_IDENTITY.md#1-a-finite-identity) gives
$$
     \|G_s v\|^2\le\|Gv\|^2+C_w\langle v,Gv\rangle .
$$
For this application one can omit the gauge correction in that proof. Apply the weighted Bochner identity there to the three covectors obtained by multiplying $dv$ by the components of the unit list. The connection and Ricci contributions sum unchanged. The difference in the Hessian term uses half the squared list difference, and the mixed Hessian of the action has norm at most $\beta$ on at most 18 other links per row. Drop the exterior-derivative squares and unused generator squares and scale by $(R^2/\beta)^2$. This proves the bound and (6) by linearity. The identities hold on the graph domain by compact elliptic approximation at each mesh.

Now (5) and the energy bound on $h$ give
$$
      \langle h,A_w g_b\rangle
           =\tfrac16\langle h,G_w v\rangle+o(1)
                      \longrightarrow \mathcal Q_w(f,g).           \tag{7}
$$
For the limit first replace $h$ by a finite spectral sum from §2 using (6). Use (4) in the form pairing against that finite sum, then (3), and finally let the cutoff tend to infinity. The same argument with $h=g_b$ uses its bounded energy from the staple bound, giving convergence of the test energies themselves. In particular this procedure does not differentiate the varying sequence $h$.

Apply positivity to $h-g_b$ for every finite test, then approximate $f$ in the unweighted form norm. This proves the lower bound (1).

## 5. Resolvent response

Write $h$ centered as above. The response is the minimum of
$$
                   \|h-u\|^2+\langle u,A_w u\rangle .
$$
Use finite tests for $u$ and (7) for the upper limit. For the lower limit take the actual minimizer $u=(1+A_w)^{-1}h$. It is centered, invariant and uniformly bounded by Markov contractivity. Its unweighted energy is bounded by $\|h\|^2/\eta$, so §2 applies jointly to $h,u$ along any further subsequence attaining the lower limit. The norm of their difference converges, and (1) bounds the second term below by its Gaussian counterpart. An enlargement of the coefficient space cannot reduce the infimum for a given $f$, by orthogonal projection onto the original coefficient space. Thus both bounds agree and prove (2).

A fixed bounded nonlinear reading of finitely many modes can also be used when it is uniformly approximable in $L^2$ by finite tests. This follows by the contraction bound on the response. For example a bounded smooth function of a fixed linear combination with converging coefficients has this approximation by Gaussian polynomial density, the finite-dimensional conditional convergence and uniform moments. This observation will be used for clipped linear witnesses.
