# A quadrant of point words is a core for a quarter-turn

27 December 2026 (New York) · Proof for review · [Energy densities](WILSON_ROTATION_DENSITY.md) · [Use for lattice readings](WILSON_LOCAL_PROJECTION.md)

## 1. Statement and inputs

Take the unselected hierarchy and assumptions in [the rotation argument](WILSON_ROTATION_DENSITY.md#1-result). Use also the **interior** of the unselected time contour. In the [pinned source](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/Boundary/Contour.lean) the relevant properties are Region.together, hol and roots, supplied for the unselected hierarchy via allWorld. For every ordered list of distinct real Euclidean times the kernels are restrictions of holomorphic functions of these times. The real spatial locations are joint continuous parameters. No boundary growth estimate is used below.

Work on the closed span of strict positive-time point words including the empty word in the unselected OS space. Denote their linear span by $\mathcal D$. The subspace is reducing for the positive time contractions and spatial translations since it is invariant under them and their adjoints. Fix a spatial coordinate $x$ and rotate by
$$
           R_\theta(t,x)=(t\cos\theta-x\sin\theta,\,
                                       t\sin\theta+x\cos\theta).
$$
Rotate the labels as well. On $\mathcal D$ let $K$ denote the derivative of the word vector at angle zero. It is symmetric, maps $\mathcal D$ to itself and is well defined on the OS quotient by [the infinitesimal identity](WILSON_ROTATION_DENSITY.md#2-the-infinitesimal-identity-on-the-word-domain).

The closure of $K$ is self-adjoint, also written $K$. If the rotated word $A_\theta$ stays strictly ordered and positive on an interval containing zero, then throughout that interval
$$
                       A_\theta=e^{\theta K} A .                    \tag{1}
$$
The exponential can be unbounded. In particular with $a=\pi/2$ and $\epsilon=\pm1$, the span of words with
$$
             0<t_1<\dots<t_k,\qquad
             0<-\epsilon x_1<\dots<-\epsilon x_k                    \tag{2}
$$
is a **graph core for $e^{\epsilon a K}$**. These words and the vacuum suffice. More generally for $0<\theta\le a$ one may use just the words whose times and rotated times at $\epsilon\theta$ are strictly positive and strictly ordered in the same order. A graph core means that both a vector and its image can be approximated in norm by the same sequence and its images.

## 2. Why open sets of placements are total

First the scalar Schwinger kernel is jointly real analytic in all positions when the times are distinct. Fix a small real neighborhood of one configuration and choose four linearly independent unit directions sufficiently close to the time axis that projection onto each preserves the time ordering throughout the closed neighborhood. For each direction, rotate it to the time axis. The covariance and finite-dimensional label laws allow the fixed new labels to be used in the interior contour. Varying one point along this direction, keeping the other directions and points real, now has a complex disk of continuation of uniform positive radius and with uniform bound on a smaller disk. This follows by joint continuity on a compact subset of the strict tube. Use these four directions as real coordinates at each slot, then shrink the neighborhood to a closed product of intervals. The resulting uniform one-coordinate continuations contain a common Bernstein ellipse of parameter $r>1$ after scaling each interval to $[-1,1]$.

Here is a convenient justification of joint analyticity. Write $d=4k$ for the number of real coordinates for the kernel under consideration. A product Chebyshev coefficient with multi-index $m$ is bounded in absolute value by $C 2^d r^{-\max m_i}$. Indeed integrate first in a variable of largest index and move its circle contour to radius $r$ after the substitution $z=(w+w^{-1})/2$. All remaining variables stay real with integrable Chebyshev weights. Therefore the product expansion converges absolutely on the product of smaller ellipses of any parameter $1<r'<r^{1/d}$. It equals the original continuous function on the real box by uniqueness of the orthogonal expansion. This gives a holomorphic extension locally in all coordinates. Permutation symmetry allows any ordering of the original list.

It follows that an ordered word vector is real analytic in norm. For completeness, the kernel of its two-variable inner product is real analytic near any pair of such placements, since reflection leaves all the combined times distinct. Repeated real difference quotients are Cauchy in the OS norm by taking their scalar products. On a small compact box, Cauchy estimates for the two-variable kernel give
$$
       \|\partial^\alpha A(y)\|^2\le C(\alpha!)^2 R^{-2|\alpha|}.
$$
Taylor's formula on a sufficiently short line segment then gives convergence to the vector. In particular its scalar product with **any** Hilbert vector is real analytic. At a given length and fixed labels the domain of strictly increasing positive times, with unrestricted spatial positions, is connected. Orthogonality on a nonempty open set of placements thus implies orthogonality on the whole domain. Varying the length and labels proves totality, including for (2). This proof only needs the strict-time tube, even though the conclusion includes dependence on real spatial coordinates.

## 3. Self-adjointness and the exponential core

We include domain details so that a formal rotation of an arbitrary vector is unnecessary. A unitary reflecting $x$ to $-x$, with the corresponding label law, takes $\mathcal D$ onto itself and conjugates $K$ to $-K$ there. It is unitary because the reflection commutes with OS time reflection and complex conjugation. Thus the two deficiency spaces of the symmetric operator have the same dimension and a self-adjoint extension $J$ exists. Equivalently, the Cayley isometry from the closure of the range of $K+i$ to that of $K-i$ can be completed to a unitary by this identification of the orthogonal complements. The completed unitary has no fixed vector, since the differences between the two Cayley arguments span $\mathcal D$. Its inverse Cayley transform is such an extension.

On a permitted real angular interval the vector $A_s$ is differentiable and satisfies $A_s'=J A_s$ by the group law and the derivative rule. After applying $\mathbf1_{[-n,n]}(J)$ this is an ordinary bounded linear equation, with solution $e^{sJ}\mathbf1_{[-n,n]}(J)A$. Letting $n$ tend to infinity proves membership of $A$ in the domain of $e^{sJ}$ and (1) for $J$. Strict inequalities at the two endpoints of the path to $s=\epsilon\theta$ guarantee the same strict order throughout, by the nonnegative sine interpolation formula for the two time coordinates along the arc. They even allow an open extension a little past both endpoints. The size of that extension may depend on the word.

Let $\mathcal D_s$ be the indicated restricted span. It is invariant under $K$ since the position derivatives are labels at those same points. It is norm dense by §2. For a word $A$ in this span,
$$
       \int (1+e^{2s\lambda})e^{2\delta|\lambda|}
                              \,d\mu^J_A(\lambda)<\infty            \tag{3}
$$
for some $\delta>0$ by the extended arc. If $D$ in the domain of $e^{sJ}$ is graph orthogonal to $\mathcal D_s$, all moments of
$$
      (1+e^{2s\lambda})\,d\langle D,\Pi^J(\lambda)A\rangle
$$
are zero, by using $K^n A$. The complex measure has a finite exponential moment by spectral Cauchy–Schwarz and (3). Its Fourier transform is holomorphic in a strip and all its derivatives vanish at zero. Thus the measure vanishes by uniqueness, giving $\langle D,A\rangle=0$ by division by the positive weight. Density gives $D=0$. This proves the exponential core assertion. The same proof with weight $1+\lambda^2$ gives a graph core for $J$, since every strict word admits a two-sided small arc. Consequently $J$ is the closure of $K$ and is unique. No assertion of a globally bounded real-angle representation is made.

## 4. The energy inequality on a larger domain

Take the three closures $K_i$ obtained above and $F\in\bigcap_i\operatorname{Dom}K_i$. For the energy distribution of $F$ the [density conclusion and upper estimate](WILSON_ROTATION_DENSITY.md) still hold:
$$
       d\mu_F(E)=\rho_F(E)\,dE\quad (E>0),\qquad
       M\rho_F(M)\le \sum_i\|K_i F\|^2,\quad M>0 .                  \tag{4}
$$
Here $\rho_F$ is locally absolutely continuous. To see this, for each direction separately use approximation by point-word sums in the graph norm of that $K_i$. For compact smooth spectral multipliers $f(E,p)$, both $f$ and $(p_i\partial_E+E\partial_{p_i})f$ are bounded. Hence the commutator identity (3) of the density proof holds for $F$ in that direction. No simultaneous core for the three operators is required.

For clarity, the multiplier used next is $g(E)E p_i/(|p|^2+\eta^2)$, for smooth $g$ compactly supported in $E>0$. A radial momentum cutoff can go to infinity at fixed $\eta>0$ since the multiplier and its boost derivative are bounded and the derivative of the cutoff costs $O(1/R)$ on a momentum annulus of radius $R$. Summing over $i$ gives on the integral side
$$
   \int (g+E g')\,\frac{|p|^2}{D}\,d\nu_F+
   \int g E^2\left(\frac1D+\frac{2\eta^2}{D^2}\right)\,d\nu_F,
                \qquad D=|p|^2+\eta^2 .
$$
Choose $0\le g\le1$ tending to one on $(0,\infty)$ with bounded $Eg'$ tending pointwise to zero, including at zero. The absolute value of the other side is at most
$2(\sum_i\|K_iF\|^2)^{1/2}(\int g E^2/D\,d\nu_F)^{1/2}$.
The latter integral is uniformly bounded by this quadratic comparison and boundedness of the first term. Passing to the limit by dominated convergence in the first term and then using Fatou in the second gives $\int_{E>0} E^2/D\,d\nu_F\le4\sum_i\|K_iF\|^2$. Now let $\eta\downarrow0$. This supplies the integrability at the spatial origin without an a priori energy moment for $F$. Returning to an arbitrary compact $g$ gives exactly the measure identity (5) in [§4 of the density proof](WILSON_ROTATION_DENSITY.md#4-from-a-distributional-derivative-to-a-continuous-density), including its domination argument, and proves (4). This also proves the stronger tail form there on this larger domain.

By polarization and continuity, $\sqrt{\rho_F(M)}$ is a seminorm at **each specified** $M>0$. In particular it is continuous in the three graph norms together. As an elementary useful bound, if $\|e^{\pm r K_i}F\|\le B$ and $\|F\|\le d$, then for $L\ge 1/r$
$$
             \|K_i F\|\le Ld+\sqrt2 L e^{-rL} B .                 \tag{5}
$$
Indeed split at $|\lambda|=L$ and use monotonicity of $\lambda e^{-r\lambda}$ above $L$. This permits a logarithmic cost in $B$ when $d$ is small. The [local projection argument](WILSON_LOCAL_PROJECTION.md) is an application where direct bounds by $B$ would lose the desired limit.

