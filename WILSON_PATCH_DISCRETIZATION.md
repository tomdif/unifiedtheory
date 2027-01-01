# A finite matrix test for the open Wilson patch

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Local gap criterion](WILSON_PATCH_GAP.md) · [Lean](UnifiedTheory/Audit/WilsonPatchDiscretization.lean) · [Checks](scripts/wilson_patch_discretization.py) · [Record](data/wilson_patch_discretization.json)

A bound on finite matrices at the **actual coefficient** suffices for the uniform open-patch Poincaré inequality. The required number of states per variable link grows at most as $O((1+\beta)^3(1+\log L)^3)$. The exponent of the logarithm comes from a local analytic estimate for a resolvent. The total matrix dimension is still exponential in the patch volume. The lower bound on these matrices along a refining sequence remains open.

## 1. The finite test

Use the [patch and weights](WILSON_PATCH_GAP.md#1-a-concrete-sufficient-inequality) with integer $L\ge1000$ and coefficient $\beta\ge0$. Every face of the conditional action contains an interior vertex, so it lies in $\{0,\ldots,L\}^4$. In each direction the other three coordinates of an active link are interior and the starting coordinate has $L$ possible values. There are
$$
 N=4L(L-1)^3,\qquad N_\partial=4L(L+1)^3-N=24L^3+8L
$$
active and exterior links in this cube, respectively. Some exterior links may be unused. Each active weight satisfies $1/(2L)\le w_e\le 1+1/L<2$.

* For each exterior link take an arbitrary finite net in chord distance on the unit three-sphere of radius of coverage $\eta=1/[2400(1+\beta)N_\partial]$. One can take the images of the centers of angular boxes of side at most $\eta/2$ in the coordinates below. Test every assignment from these nets.
* On every active link use a positive angular quadrature in place of Haar. Write the quaternion coordinates and Haar probability as
$$
 x=(\cos\theta\cos\phi,\cos\theta\sin\phi,
      \sin\theta\cos\psi,\sin\theta\sin\psi),\qquad
 d\mu=\sin(2\theta)d\theta\,\frac{d\phi}{2\pi}\frac{d\psi}{2\pi}.
$$
Here $0\le\theta\le\pi/2$ and $0\le\phi,\psi\le2\pi$. The coordinate tangents are orthogonal with lengths $1,\cos\theta,\sin\theta$, giving this normalized volume. Subdivide each interval uniformly into the least number of cells of length at most $h$. Use in each product cell tensor Gauss quadrature of order $s$ for the three restricted measures, keeping their masses, where
$$
 h=\frac1{256(1+\beta)},\qquad
 p=18+\lceil 6\log_2 L\rceil,\qquad s=\lceil(p+1)/2\rceil .
$$
Call this discrete probability $\nu$. Its support has at most
$\lceil\pi/(2h)\rceil\lceil2\pi/h\rceil^2 s^3$ points. For $\beta=O(\log L)$ this is $O((1+\log L)^6)$.

For completeness, on each interval the monic orthogonal polynomial of degree $s$ has $s$ distinct interior zeros. Otherwise multiplication by the polynomial of its interior sign changes would give a nonzero fixed-sign function of integral zero by orthogonality. Interpolate at these zeros and integrate the interpolant. Division by the orthogonal polynomial proves exactness up to degree $2s-1$ and integrating each squared Lagrange polynomial proves positivity. In particular all angular polynomials of total degree at most $p$ are integrated exactly on each product cell.

Use the ordinary Wilson density $g=\exp(\beta\sum_{\square}\operatorname{Re} U_{\square})$ relative to the product of the discrete probabilities. Each $E_e$ is the conditional average with all other links fixed, using these node weights and $g$. Form the reversible finite matrix
$$
                 H=\sum_e w_e (I-E_e).
$$
**Sufficient condition.** If, for every assignment in the exterior nets, the least nonconstant eigenvalue of $H$ is at least $2.02/L^2$, then the corresponding Haar patch has gap at least $2/L^2$ for **every** exterior configuration. This proves the hypotheses of the $L\ge1000$ row of the [patch test](WILSON_PATCH_GAP.md). In particular the transfer gap on all spatial triples with sides at least $2L+4$ is at least $0.06/L$ and [the signed low-energy bound](WILSON_PATCH_GAP.md#1-a-concrete-sufficient-inequality) holds.

The condition is sufficient at any one side length at each cutoff. A physical conclusion still needs $L$ bounded by a fixed multiple of the number of ticks per physical unit and the [field and limit hypotheses](WILSON_PATCH_GAP.md#5-what-remains-at-a-physical-scale).

## 2. Comparing one link through a common operator

Fix the exterior. Change just the prior $\sigma$ on one active link $e$, from $\mu$ to $\nu$ or conversely, keeping any product of the two types on the remaining links. Write $x$ for this link, $dy$ for the remaining product probability, $w=w_e$, and
$$
 D_\sigma(y)=\int g(x,y)d\sigma(x),\qquad
 (V_\sigma \zeta)(x,y)=\sqrt{g(x,y)/D_\sigma(y)}\,\zeta(y).
$$
Work with the unnormalized Gibbs measure and identify its $L^2$ with product $L^2$ by multiplication by $\sqrt g$. Then $V_\sigma$ is an isometry from $L^2(dy)$ and the conditional expectation at $e$ becomes $V_\sigma V_\sigma^*$. In this representation
$$
 H_\sigma=wI+H_{\widehat e}(x)-wV_\sigma V_\sigma^*,
$$
where $H_{\widehat e}(x)$ is the transformed nonnegative sum over the remaining links at fixed $x$. It acts separately at each $x$ and is independent of $\sigma$. All operators are bounded at fixed size and coefficient. The kernels of the full generators are one-dimensional, since the density is bounded above and below by strictly positive constants and a common fixed function is independent of each link in the product space.

For $0<z\le w/2$, put
$$
 R_x(z)=(w+H_{\widehat e}(x)-z)^{-1},\qquad
 K_\sigma(z)=w V_\sigma^* R_x(z)V_\sigma .
$$
The $K_\sigma$ act on the **same** space $L^2(dy)$. The gap of $H_\sigma$ is at least $z$ precisely when $K_\sigma(z)\le I$ in quadratic form on a subspace of codimension at most one. Indeed $H_\sigma-z$ is congruent by an invertible operator to $I-WW^*$ with $W=\sqrt w R_x(z)^{1/2} V_\sigma$. The maximal dimension of a strictly negative subspace is invariant under this congruence. By polar decomposition the spectral subspaces above one of $WW^*$ and $W^*W=K_\sigma(z)$ have the same dimension. Since $z>0$ the ground state contributes one negative direction. This argument also applies to continuous spectrum and permits equality at the threshold.

Write $q=2^{-p}$. We will prove uniformly in the choice of the other priors and the exterior that
$$
                  \|K_\mu(z)-K_\nu(z)\|\le64q.                 \tag{1}
$$
The resolvent derivative gives
$$
 K_\sigma'(z)=wV_\sigma^* R_x(z)^2 V_\sigma
                       \ \ge\ K_\sigma(z)^2/w ,
$$
since $V_\sigma V_\sigma^*$ is a projection. For a fixed unit vector in the good subspace at $z$, its scalar compression $k$ satisfies $k>0$, $k'\ge k^2/w$ and $k(z)\le1$. Integrating the derivative of $1/k$ gives $k(z-\delta)\le1/(1+\delta/w)$ for $0<\delta<z$. For $\delta=256wq$ this is at most $1-64q$ since $q\le1/256$. Thus (1) preserves the inequality on that very subspace after the change of prior, with a loss of at most $256wq$ in the gap. If $\delta\ge z$ the lower bound is automatic.

## 3. Why the quadrature error is local

Integrate with $\nu$ in place of $\mu$ in the formula for $K_\mu$, keeping $D_\mu$ fixed. Denote the result by $\widetilde K_\nu$. Fix a real vector $\zeta$ in the common space. In each angular cell with center $x_0$ write
$$
 d\gamma_0(y)=g(x_0,y)dy,\qquad b(y)=\zeta(y)/\sqrt{D_\mu(y)},\qquad
 M(y)=g(x,y)/g(x_0,y).
$$
Use the straight line in the angles from the center to an arbitrary real point of the cell, parametrized by $\tau$ from zero to one, and then allow complex $|\tau|\le2$. Continue each plaquette reading containing $x$ as a complex linear functional of its four coordinates. The coefficients are a real unit vector, including when the inverse of the link occurs.

The three angular displacements have modulus at most $h$ apiece. Each angular partial of $x$ has Euclidean norm at most two there, from $|\sin a|^2+|\cos a|^2=\cosh(2\operatorname{Im} a)$. Thus $\|x-x_0\|\le6h$ and the six plaquettes give
$$
 |\beta(S(x,y)-S(x_0,y))|\le36\beta h\le 9/64,\qquad
 \epsilon=\|M-1\|_\infty\le e^{9/64}-1<1/4 ,
$$
where $S$ is the plaquette sum. The last estimate follows even by the geometric majorant for the exponential.

### A relative bound for the inverse

Use $L^2(\gamma_0)$ and its complexification, continuing bilinear forms without conjugation. For a remaining link $i$, let $E_i^0$ be conditional expectation under $\gamma_0$ and write $f_i=f-E_i^0 f$, $k_i=k-E_i^0 k$. Define
$$
 \begin{aligned}
 \mathcal B_{i,M}(f,k)
   &=\int\left[M f_i k_i-
       \frac{E_i^0(M f_i)E_i^0(M k_i)}{E_i^0 M}\right]d\gamma_0,\\
 \mathcal A_M(f,k)
   &=(w-z)\int f k M\,d\gamma_0+
                    \sum_{i\ne e}w_i\mathcal B_{i,M}(f,k),\\
 \ell_M(f)&=\int b f M\,d\gamma_0 .
 \end{aligned}
$$
At real points the first form is the conditional variance pairing under $M\,d\gamma_0$. Subtracting a function of the other links has no effect on that pairing. Undoing the multiplication by $\sqrt g$ at fixed $x$ shows that the scalar integrand for $\langle\zeta,K_\mu(z)\zeta\rangle$ is exactly
$$
 w\langle \sqrt g\, b,R_x(z)\sqrt g\, b\rangle_{dy}
                   =w\ell_M(\mathcal A_M^{-1}\ell_M).          \tag{2}
$$

The identity $E_i^0 f_i=0$ and contractivity of conditional expectation give
$$
 |(\mathcal B_{i,M}-\mathcal B_{i,1})(f,k)|
 \le \left(\epsilon+\frac{\epsilon^2}{1-\epsilon}\right)
                   \|f_i\|_{L^2(\gamma_0)}\|k_i\|_{L^2(\gamma_0)} .
$$
The coefficient is at most $1/3$. Give the complexified space the norm $\|f\|_1^2=\mathcal A_1(f,\overline f)$. Cauchy–Schwarz in the sum over links yields
$$
 |(\mathcal A_M-\mathcal A_1)(f,k)|\le\tfrac13\|f\|_1\|k\|_1 .
$$
This avoids a factor equal to the number of remaining links. The reference form is invertible with inverse norm one from the dual energy norm to the energy norm. Its perturbation has an analytic inverse of norm at most $3/2$ by a Neumann series. Analyticity follows from the uniform bound on $M-1$ and the nonvanishing denominators. Also $\|\ell_M\|_{1,*}\le(5/4)\|b\|_{L^2(\gamma_0)}/\sqrt{w-z}$. Hence the right side of (2) is analytic and bounded on the disk by
$$
 \frac{w}{w-z}\,\frac32(5/4)^2\|b\|^2_{L^2(\gamma_0)}
                \le 5\|b\|^2_{L^2(\gamma_0)} .
$$

### Summing the errors

The Taylor polynomial in $\tau$ through degree $p$, evaluated at one, is a polynomial in angular displacements of degree at most $p$. Indeed the same analytic argument holds on the polydisk of angular changes of modulus at most $h$ in each coordinate, so the ray coefficients are homogeneous Taylor terms. Cauchy's estimate on radius two bounds the tail at one by $5q\|b\|^2_{L^2(\gamma_0)}$. The two integrals agree on this polynomial in each cell. The cell masses times the respective $\|b\|^2_{L^2(\gamma_0)}$ sum to at most $(4/3)\|\zeta\|_{L^2(dy)}^2$, since $g(x,y)\ge3g(x_0,y)/4$ there. Therefore
$$
 \|K_\mu-\widetilde K_\nu\|\le (40/3)q\le14q.
$$
It suffices to test real unit vectors because the difference is real self-adjoint. Applying the same Taylor estimate to $g(x,y)$ itself at fixed $y$, bounded by $5g(x_0,y)/4$ on the disk, gives
$$
                |D_\nu/D_\mu-1|\le (10/3)q\le4q .
$$
Thus the multiplication operator $C=\sqrt{D_\mu/D_\nu}$ satisfies $\|C-I\|\le4q$ by the mean value theorem. Since $\|K_\mu\|\le w/(w-z)\le2$, we have $\|\widetilde K_\nu\|<3$. Restoring the denominator gives $K_\nu=C\widetilde K_\nu C$ and
$$
 \|K_\nu-K_\mu\|\le14q+3(4q)(2+4q)\le64q.
$$
This proves (1).

## 4. Restoring the patch

Start from the finite lower bound $2.02/L^2$ and change the active priors one at a time back to Haar. At every step the proposed threshold is at most $w/2$ since $w\ge1/(2L)$. It stays positive, as the total loss is at most
$$
       256q\sum_e w_e\ \le\ 2048L^4 q\ \le\ \frac1{128 L^2}.
$$
Finally round any given exterior to an assignment on the nets. Replacing one exterior link changes the action exponent by at most $6\beta\eta$ using linearity on the unit sphere. The total change is at most $6\beta\eta N_\partial\le1/400$. The unnormalized variance is an infimum of squared distances to constants. Each unnormalized conditional energy is an infimum of squared distances to functions independent of the updated link. Thus both compare within factors $e^{\pm1/400}$ under the two laws. The ratio loses at most a factor $e^{-1/200}$, leaving
$$
 L^2\operatorname{gap}(H_{\rm Haar})\ \ge\
           (2.02-1/128)\frac{199}{200}>2 .
$$

A certificate of the matrix condition could use any rigorous lower bound, for example positivity of the symmetrized generator minus the target times the projection orthogonal to the ground state. This reduction does not require any smoothness of the function tested in the patch inequality. The computational obstacle is controlling all collective modes of the finite spin system uniformly in size and in the frozen boundaries.

The [Lean audit](scripts/CheckWilsonPatchDiscretization.lean) checks 14 scalar results, including the differential inequality and accumulated loss. The relative form estimate, quadrature and operator comparisons are analytic arguments. The [finite checks](scripts/wilson_patch_discretization.py) exercise the constants and compare the negative eigenvalue counts of the full and reduced forms in 96 exact three-variable examples. Of these, 47 met the test threshold and 49 missed it.
