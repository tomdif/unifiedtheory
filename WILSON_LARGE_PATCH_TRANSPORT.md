# A curvature average up to the cube root of the Wilson coefficient

29 December 2026 · Proof for review · [Interior coefficient](WILSON_INTERIOR_SECOND_PRICE.md) · [Shorter stencil](WILSON_COULOMB_FORCE_SQUARE.md) · [Midpoint inequality](WILSON_TIME_TRANSPORTED_CURVATURE.md)

## 1. Scales and chart

Use probability Haar and the homogeneous four-dimensional periodic $SU(2)$ Wilson weight with $b=B^2$ multiplying each half trace. Throughout let
$$
             g=B^{-1},\qquad c_0 B^{1/2}\le R\le C_0 B^{2/3}.       \tag{1}
$$
Allow any fixed positive $c_0,C_0$. The open patch $P$ has side $L$ comparable to $R$, with fixed room for every stencil used. For definiteness one may take $L=1000R$ for integer $R$, centering the target face, and use a smaller fixed proportion of $R$ in any inner stencil as necessary. Assume all periods are even and at least $C_* R\log(2b)$ for sufficiently large $C_*$. The estimates are uniform under these hypotheses. An interior list has a fixed positive fractional margin in $P$. All radii and margins can be changed by fixed factors. Use $O_p$ for a bound in every fixed finite probability moment norm and $K_k(i,j)=(1+|i-j|_\infty)^{-k}$ between cell bases, allowing bounded shifts.

Use the small open Coulomb representative of [the patch calculation](WILSON_COULOMB_PATCH_MOMENTS.md), with scaled link logs $a$, $D_0^*a=0$ for the vertex gradient $D_0$, and $F_i=B\operatorname{Im} U_i^C$ on faces. Fix the transformation at a root $o$ by constant conjugation and write $r_x$ for the vertex rotations into this frame. Use the tail for a link and the base for a face. We use
$$
             a_l,F_i=O_p(1),\qquad \max |a_l|< B^{1/1000}
                          \quad\text{except with probability }O_A(B^{-A})
                                                                        \tag{2}
$$
for every fixed $A$, and the rooted derivatives (2) of [the force calculation](WILSON_COULOMB_FORCE_SQUARE.md#2-local-estimates-and-the-initial-error).

Here are the details needed for the range of use of these earlier estimates. The displayed side in the patch calculation was $B^{7/10}$ on cubes of period at least $b$. In §§2–6 there, the open-grid bounds have constants independent of side. The initial [fourth-norm bound](WILSON_SQUARE_ROOT_GAUGE_MOMENTS.md#1-a-bound-without-logarithms) needs only periods larger than $2L+2$ and $L\le C B$. The contractions and absorptions there use $g L B^{2/1000}$ times fixed logarithmic powers tending to zero. The high counting moment estimate to obtain a maximum uses $L$ polynomially bounded and all fixed moments. The summed annulus estimates use $g L B^{2/1000}=O(1)$. The one-step [conditional midpoint bound](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on) and [face moments](WILSON_FACE_LAPLACE_ORDER.md) apply on the stated periods. No use is made of the final infinite-grid limit in §6. The derivative proof uses $g L B^{1/1000}=o(1)$ as in [the local score](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives). All these conditions hold in (1). We use nested smooth cutoffs as in the force calculation, extending by zero. Polynomial chart errors on the exceptional events are negligible in any fixed moment.

For raw derivatives $D_e=g\nabla_e$ by left multiplication, let $\delta=D^*$ with the Wilson weight. A useful input is the following uniform short-stencil estimate in this **same** representative. Use a dyadic $r\asymp B^{1/2}$ with $r\le B^{1/2}$ and $r$ a sufficiently small fraction of the available room. Write $\beta_{i,r}(e)$ for the translated oriented row $d^*G_r(\cdot-i)$ of the cutoff Green function. Then
$$
             F_i=\delta(\beta_{i,r} r_{\cdot})+\rho_i,\qquad
                        \|\rho_i\|_p\le C_p g.                       \tag{3}
$$
In this vector notation a component $u$ of the adjoint uses direction $\beta_{i,r}(e)r_e^{-1}u$. This is [the compact force bound (1)](WILSON_COULOMB_FORCE_SQUARE.md#1-a-single-linear-vector-suffices). Its proof localizes to $O(r)$ inside the larger chart. In (2) there one has the larger logarithm $\log(2L)$, still $O(\log(2r))$. Only differentiation indices $e$ in the $O(r)$ support of a force row enter the product calculations. The sum of $K_3(x,e)$ over that support is $O(r)$ even when the root lies outside it. Norms of the transported vectors are independent of the initial vertex for rooting the larger chart. This verifies (3) with no frame substitution.

## 2. Accurate averages on the interior

We prove that for any deterministic real row on one orientation, supported in an interior box of side $O(R)$ and satisfying $|w_i|\le C R^{-4}$,
$$
                        \boxed{\left\|\sum_i w_i F_i\right\|_p
                                       \le C_p R^{-2}.}              \tag{4}
$$
A bounded partition into smaller boxes is allowed to give room for the following paths. Thus the weights need no first difference bound. This gives a power estimate in the range where just $o(g)$ was sought in [the earlier smoothing step](WILSON_LAST_SMOOTHED_CURVATURE.md).

For orientation $\mu\nu$ take $\mu$ as time. Test one parity of the $\nu$ slots in a spectator coordinate at a time and reserve the opposite parity and both spectator directions. Choose a common transverse root on the reserved parity at each time, with the roots joined on one clock line. From each root move along $\nu$ first, then in the two spectator directions, to the initial endpoint of a measured slot. The paths use only reserved slots with no repetitions. They and the clock prefix are a bounded number of straight segments of length $O(R)$. They fit in $P$.

Use the normalized noisy midpoints on the reserved slots. The [many-step inequality (2)](WILSON_TIME_TRANSPORTED_CURVATURE.md#2-paths-of-untested-links) gives an $O_p(R^{-2})$ estimate after transport by those paths. Indeed $\sum w_i^2=O(R^{-4})$ and the clock cost is bounded by the lower period bound. Average out the auxiliary noise. The link factors on any one transverse path are independent given the raw field since no slot repeats. The resulting mean transport product can be replaced in the estimate by the product using **normalized arithmetic midpoints** at a total $O_p(R g^2)$ cost. To see this, work in the representative (2). For a reserved link let $M$ be half the sum of its link and the parallel link on the next slice transported to the original endpoints using the time links. Its norm is at least $3/4$ on the chart. The map $q\mapsto\operatorname{Ad}_{q/|q|}$ has bounded second derivatives there and in a fixed neighborhood. The mean after adding isotropic Gaussian noise of standard deviation $g/2$ differs by $O(g^2)$ by Taylor expansion and the Gaussian tail. Noise rotations to this frame preserve the conditional product law. Telescope the product of contractions and use $\sum |w_i|=O(1)$ and (2). The exceptional event is negligible. Since $R g^2\le C R^{-2}$ this is within (4).

## 3. Comparing the deterministic transports

Write $P_i$ for the deterministic rotation into the common starting point in the representative, using the clock prefix and normalized arithmetic midpoints just described. Set $H_i=I-P_i$. We must bound
$$
                         Y=\sum_i w_i H_i F_i .
$$
We record the needed cancellation explicitly. Let $m_i(e)$ count appearances of raw slot $e$ in the clock prefix, ordinary links and three-link alternatives of all arithmetic midpoints on the path. It is supported on boundedly many line neighborhoods with bounded multiplicity. With $o'$ the starting vertex of the clock prefix put
$$
      l_i(e)=m_i(e)+K_3(o',e)+K_3(i,e)+K_3(o,e).
$$
Then
$$
 \begin{split}
 H_i&=O_p(gR),\qquad
    D_{e,r_e^{-1}u}H_i
       =g\,c_{ie}\operatorname{ad}_u+O_p(g^2R\,l_i(e)),\\
 |c_{ie}|&\le C l_i(e),\qquad
    \sum_{e\in P} l_i(e)\le C R,\qquad
    \sum_{e\in P}|\beta_{i,r}(e)|\,l_i(e)\le C .                  \tag{5}
 \end{split}
$$
Use fixed unit $u$. To verify the derivative, freeze the chart rotations in the path first. Every link in that frame is within $O_p(g)$ of identity. On a single factor the derivative divided by $g$ at identity in color $u$ is a scalar times $u$, including a signed half for either midpoint word, since normalization has differential the tangent projection there. The error is $O_p(g)$ per occurrence by smoothness. For the adjoint matrix this gives a scalar times $\operatorname{ad}_u$ with the same error before multiplication by $g$. All the other factors in an insertion differ as a product from identity by $O_p(gR)$. Now restore the chart. Equivariance cancels every interior frame derivative. The two endpoint changes in the rooted chart have scalar leading parameters times $u$ and error $O_p(g K_2)$ before the factor $g$, by (2) of the force calculation. On $P$, $K_2\le C R K_3$. This proves the first line. Use the line sums and Cauchy–Schwarz on the two $K_3$ factors for the last assertion. Products are differentiated on the chart only, so a singular normalization on an excluded configuration causes no problem.

Apply (3) to one $F_i$ in the $2l$-th moment of a component of $Y$. Its residual costs $O_l(g^2 R)$ times the $(2l-1)$st power of the norm. In the derivative hitting $H_i$ in the same term, the leading contraction vanishes since $\operatorname{ad}_u u=0$ for each basis vector. By (5) the remaining cost is again at most $C_l g^2 R$ times that power. For the partner derivative,
$$
 \sum_{e\in P}\|D_e Y\|_p\le C_p gR,\qquad
   \sup_e\sum_i |w_i|\,\|H_i\|_p\,|\beta_{i,r}(e)|
                         \le C_p gR\cdot R^{-4} r .
$$
The first bound follows from (5) and the derivative bound for $F$ with row sum $O_p(1+gR)$, the second from summing $K_3$ out to $r$. Hölder thus bounds the coefficient of the $(2l-2)$nd power by $C_l g^2/R$. Taking roots in the moment inequality gives
$$
                       \|Y\|_{2l}\le C_l(g^2 R+g/\sqrt R)
                                          \le C'_l R^{-2}.
$$
The last comparison is exactly where the upper scale in (1) enters. This proves (4) after adding the reserved parity back by applying the argument with the opposite masks. We use no conditional independence of measured curvatures on different steps.

## 4. What is local here

The use of the entire periodic lattice is in the moment estimates before taking conditional expectations. The score vectors in (3) differentiate only within the open patch. Consequently the bound (4) can be used as a residual in any such integration by parts with a distant exterior held fixed, by conditional Jensen afterward. The assertion (4) itself is an ordinary probability norm estimate, with no uniformity over fixed exterior link values.
