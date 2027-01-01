# Projected gradients of physical Wilson states without a volume factor

27 December 2026 · Proof for review · [Circle inequality](WILSON_WEIGHTED_CIRCLE_DEGREES.md) · [Physical kernel](WILSON_CUT_ROTATIONS.md) · [Spectral implications](WILSON_SLICE_GRADIENT_SPECTRUM.md)

## 1. Statement

Use the four-dimensional isotropic $SU(2)$ Wilson law of coefficient $b>0$, on a spatial three-torus with periods at least three. Time can be stationary infinite, or periodic of any period at least two. Let $X$ be the spatial links on a particular slice, with marginal $\pi$, and let $\mathcal O$ be **all links outside that slice**, including the adjacent time links. Define
$$
              \mathcal V(f)=\mathbb E\operatorname{Var}(f(X)\mid\mathcal O).
$$
For quaternions $e_1,e_2,e_3$ the three imaginary coordinate units, write $D_{i,a}$ for the derivative under $X_i\mapsto X_i\exp(t e_a)$ at spatial slot $i$. These are orthonormal directions. Use the sum of the component $L^2(\pi)$ norms squared for the gradient norm. Let $\Pi_d$ on vector fields be the componentwise orthogonal projection in this law onto all polynomials of total degree at most $d$ in the real entries of the slice links, restricted to the product of spheres. The span includes arbitrary sums of monomials across the entire volume.

For every smooth reading on this slice,
$$
 \boxed{\displaystyle
   \|\Pi_d\nabla f\|_{L^2(\pi)}^2 \le
       B_d(b)\,\mathcal V(f),\qquad
       B_d(b)=27\big[6b+(d+2\sqrt{12db})^2\big].}                  \tag{1}
$$
In particular if $f$ itself has degree at most $d$ then the **full gradient** satisfies (1). The coefficient is independent of every lattice period. A larger family of projections allows dependence on arbitrarily many retained and previously exposed links, described below.

For stationary time use the [one-tick physical Markov operator](WILSON_CUT_ROTATIONS.md#1-statement) $P$ in the invariant sector. For gauge-invariant $f$,
$$
                       \mathcal V(f)
                 \le\|f\|_{L^2(\pi)}^2-\|P f\|_{L^2(\pi)}^2 .        \tag{2}
$$
Indeed retain only the preceding slice in the conditioning, and use the transfer Markov property. At finite periodic time, (1) also holds with $\mathcal V(f)$ replaced by the squared error of **any** predictor from outside the slice, including the same reading a tick away.

## 2. Choosing the simultaneous moving sets

Partition the spatial links into at most nine classes $I$. First separate the three edge directions. For fixed direction, two parallel spatial slots in one spatial plaquette have origins differing by one step in a transverse coordinate. Color each transverse circle by alternating two colors with a third on the last vertex for odd lengths. Use the sum of the two transverse colors modulo three. Consecutive transverse vertices then differ in color, including at the seams. Thus no spatial plaquette contains two slots of a class. No spacetime plaquette has more than one spatial slot on the chosen slice.

For a class $I$ and fixed $a$ we may move every slot $i\in I$ along the circle $X_i\exp(t_i e_a)$. The unmoved links of the slice and the orbits $X_i\{\exp(t e_a)\}$ form the **retained information** $\mathcal R$. Choose measurable representatives of the orbits. Changes of representatives translate the angles. One may instead disintegrate integrations by independent uniform angle shifts using invariance of Haar.

At fixed $\mathcal R,\mathcal O$ the angles have the independent circle law of [the derivative bound](WILSON_WEIGHTED_CIRCLE_DEGREES.md), with $r=6b$. Each of the six incident faces contributes the real part of a word traversing the slot once, a sinusoid of amplitude at most one. The ordinary Wilson conditional density is the product over those faces. This works also for period two, where the temporal neighbors can be identified but the two incident temporal faces remain distinct. For stationary time this is the local Gibbs specification, equivalently the product of the two adjacent transfer kernels with temporal rotations included.

## 3. Larger projections

For each pair $I,a$ choose an ordered partition of $I$ into batches, allowed to depend on $\mathcal R$. Let $\mathcal A_{I,a}$ be the space of square-integrable vector fields with one scalar coordinate for each $i\in I$, subject to the following restrictions on $u_i$.

* It can use $\mathcal R$ and arbitrary angles from earlier batches. It cannot use the angles of later batches.
* In the current batch its total trigonometric frequency is at most $d$. The coefficients may use the permitted information. It makes no additional use of $\mathcal O$.

This space is defined in the marginal law. In a finite volume the smooth positive slice density is bounded above and below by positive constants, possibly volume dependent. Thus the subspace is closed, as can also be seen by disintegration with Haar and the finite frequency basis. Let $Q_{I,a}$ denote the corresponding projection. With the unprojected derivatives of $f$ in the chosen directions, one has
$$
    \sum_{I,a}\left\|Q_{I,a}(D_{i,a}f)_{i\in I}\right\|_2^2
                                     \le B_d(b)\,\mathcal V(f).       \tag{3}
$$

Indeed for one $I,a$ use the product-circle weighted divergence, with $\phi$ fixed by $\mathcal R,\mathcal O$. By integration by parts at fixed exterior,
$$
 \begin{aligned}
  \left|\sum_{i\in I}\mathbb E_\pi\overline{u_i} D_{i,a} f\right|^2
    &= \left|\mathbb E \overline{\operatorname{div}_w u}\,
                              (f-\mathbb E[f\mid\mathcal O])\right|^2\\
    &\le\mathcal V(f)\,\mathbb E|\operatorname{div}_w u|^2\\
    &\le\mathcal V(f)\,[6b+(d+2\sqrt{12db})^2]\,\mathbb E_\pi |u|^2 .
 \end{aligned}                                                        \tag{4}
$$
The weighted divergence has zero conditional mean given $\mathcal R,\mathcal O$, so the same proof uses the smaller variance given both for this term. The last inequality is [the ordered estimate (7)](WILSON_WEIGHTED_CIRCLE_DEGREES.md#4-divergence-and-dependence-on-earlier-variables). It holds for all the possible neighboring links and uses conditional orthogonality in that particular product law. No independence of the angles in the marginal $\pi$ is required. Taking the supremum over $u$ proves the estimate for that projection. Sum over at most $9\cdot3=27$ choices to obtain (3).

To get (1), take one batch equal to the full class in each instance. For fixed retained values a restriction of a degree-$d$ polynomial in the real link entries has total trigonometric frequency at most $d$, since every entry is a linear combination of $\cos t_i$ and $\sin t_i$ or a retained number. Projecting onto this smaller space can only decrease the norm. Each derivative $D_{i,a}$ preserves total polynomial degree since the vector field is linear in that link's entries. This proves the full-gradient assertion for polynomial $f$.

## 4. Two variants

With singleton batches and $d=0$, the terms on the left of (3) are squared norms of
$$
          \mathbb E_\pi[D_{i,a}f\mid
                         \mathcal R,\text{ angles earlier than } i].
$$
They are bounded in total by $162b\,\mathcal V(f)$. The estimate works for any such ordering within each class. Joint access to all the other angles separately for each output coordinate is not justified by this argument.

For an arbitrary smooth vector field $u$ in the moving scalar directions, without a frequency bound, [the divergence identity (6)](WILSON_WEIGHTED_CIRCLE_DEGREES.md#4-divergence-and-dependence-on-earlier-variables) gives directly
$$
 \left|\sum_{i\in I}\mathbb E_\pi\overline{u_i} D_{i,a} f\right|^2
 \le\mathcal V(f)\left[
         6b\sum_{i\in I}\|u_i\|_2^2+
     \sum_{i,j\in I}\langle D_{j,a}u_i,D_{i,a}u_j\rangle_\pi\right].    \tag{5}
$$
Only pairs of terms with mutual dependence contribute in the double sum. The bracket is nonnegative by the integrated identity and $\phi_i''\ge-6b$. In particular the result for tests of bounded total degree has a version for smooth tests with control only of these reciprocal derivatives.

There is no lower bound on the left of (1) for a general low-energy state in the argument. It is important that the projection is in $\pi$, and applies **after** the derivative. Smallness of this collection of vector tests is not by itself smallness of the scalar projection of $f$ onto polynomials.
