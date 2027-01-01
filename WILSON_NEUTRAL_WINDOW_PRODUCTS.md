# Separated products of local plaquette energies

29 December 2026 · Proof for review · [Overview](WILSON_NEUTRAL_PAIR_WINDOW.md) · [Conditional square](WILSON_NEUTRAL_REPLACEMENT.md) · [Spectral application](WILSON_NEUTRAL_SPECTRAL_WINDOW.md)

## 1. A lattice estimate before taking a limit

Use the periodic $SU(2)$ law with $S=\lfloor b^{1/3}\rfloor$, $g=b^{-1/2}$, and the margins in [the joint estimate](WILSON_SMOOTH_WINDOW_WARD.md#1-the-estimate). Write $X_f=b(1-\operatorname{Re}U_f)$ and $A^\circ=A-\mathbb E A$. For the comparison put independent copies $Z^a$, $1\le a\le3$, of the infinite lattice centered Gaussian field of face covariance $\Pi=d\Delta^{-1}d^*$ on the same lifted box, and $Q_f=\tfrac12\sum_a (Z^a_f)^2$.

For any fixed $k\ge2$ take faces $f_j$ in a box of diameter $\le S/8$, with
$$
                 m=1+\min_{j\ne l}|x(f_j)-x(f_l)|_\infty
$$
at their bases. Choose $C_*$ in the even period bound $C_*S\log(2b)$ large enough. Then
$$
 \boxed{\displaystyle
   \left\|\mathbb E\!\left[\prod_{j=1}^k X_{f_j}^\circ
                         \ \biggm|\ \mathcal E\right]
                      -\mathbb E\prod_{j=1}^k Q_{f_j}^\circ\right\|_p
                   \le C_{k,p} m^{-4k}\,g m^{3/2}.}                \tag{1}
$$
Here $\mathcal E$ can use links outside a sufficiently large common patch of side $C_1 S$ about the box. The bound also holds with trivial $\mathcal E$. All $p$ are fixed finite. An error measured against $m^{-4k}$ is useful for configurations whose separations are comparable. It is an absolute error even if the Gaussian expression vanishes.

If $m$ is bounded by a fixed constant this follows directly from the [joint estimate (3)](WILSON_SMOOTH_WINDOW_WARD.md#1-the-estimate) at $r=1$, with separate supports for the different readings. The raw energy can be replaced by $|F_f|^2/2$ at cost $O_p(g^2)$ by the single-face moments and $X_f-|F_f|^2/2=g^2X_f^2/2$, up to negligible chart exceptions. This includes repeated faces.

## 2. Separate the patches first

For larger $m$ choose $r=\lfloor c m\rfloor$ with $c$ a sufficiently small fixed positive constant. Use the [local replacement (1)–(2)](WILSON_NEUTRAL_REPLACEMENT.md#1-a-centered-estimate) separately about each $f_j$. Choose disjoint cubes with an extra layer of room around their local patches, far enough apart that no plaquette involves links from two of the cube interiors. The cubes lie inside a common larger patch as in (1). Let $\mathcal B$ give all links except the interiors of these cubes.

By factorization of the Wilson density the interior fields are conditionally independent given $\mathcal B$. Their conditional laws depend only on their immediate collars, so the conditional expectation of a reading in one cube is the same as when the entire outside of that cube is given. For the centered energy and the centered local smoothed square at each $j$ both conditional expectations have $L^p$ norms $O_p(r^{-4})$, with difference $O_p(r^{-4}g r^{3/2})$ by the local estimate. Here and below the bounds on norms mean that the constant can depend on $p$. Telescope the product of the conditional means, use Hölder, and then condition on $\mathcal E\subset\mathcal B$. This gives
$$
   \mathbb E\!\left[\prod_j X_{f_j}^\circ\mid\mathcal E\right]
       =\mathbb E\!\left[\prod_j L_{f_j}^\circ\mid\mathcal E\right]
             +O_p(r^{-4k}g r^{3/2}).                               \tag{2}
$$
The local $L_{f_j}$ really are supported on their own cubes. The smallness in (2) uses the conditional means of **all the other factors**. Multiplying a one-face replacement error by the unconditioned energies could lose $r^{4(k-1)}$.

Now compare the $L_{f_j}$ with the same squares in the single larger section. This step is after (2), so no support property on the smaller cubes is needed for the new readings. The [frame comparison (1)](WILSON_CURVATURE_FRAME_COMPARISON.md#1-statement) bounds the change of each $r^2 T_{f_j}$ by $O_p(gr^{3/2})$ after aligning the two sections at its own base. The aligned square is independent of this choice. The scaled vectors are $O_p(1)$ in both frames. Thus the change to each centered square is $O_p(r^{-4}gr^{3/2})$. The other squares themselves have norms $O_p(r^{-4})$, so the total cost is again as in (2).

Apply the joint estimate at scale $r$ to these large-patch readings. The support diameter condition follows by the small choice of $c$. Scaling each square by $r^4$ leaves a polynomial with bounded coefficients in the scaled readings. Its centering constants differ from their Gaussian counterparts by $O(gr^{3/2})$ by the same estimate with trivial exterior. We obtain the corresponding centered Gaussian product with smoothing at each site up to the error in (2).

## 3. Remove the smoothing exactly in the Gaussian expression

For a face $f$ let $e_f$ denote its basis vector and $a_f$ the vector with entries $\phi_r(i-f)$ on its orientation, zero on the other orientations. As an identity on the infinite lattice,
$$
             \Pi(e_f-a_f)=d d^*G_r(\cdot-f)=d\beta_{f,r}.           \tag{3}
$$
Indeed $\Pi\Delta=dd^*$ by the cochain identity, including on these finitely supported tests. The right side is supported within distance $2r+O(1)$ of $f$. For the disjoint stencils at distinct $j,l$ this gives
$$
        \langle a_{f_j},\Pi a_{f_l}\rangle
                    =\langle e_{f_j},\Pi e_{f_l}\rangle .
$$
Subtract the two replacements in order, using self-adjointness for one. In the Gaussian product of centered squares there are no surviving within-square pairs by inclusion-exclusion. Every surviving pair therefore uses only these unchanged entries. This proves (1) exactly at the stated error. For two squares the two cross matchings and the three colors give
$$
                         \operatorname{Cov}(Q_f,Q_h)
                                      =\tfrac32\Pi_{fh}^2.           \tag{4}
$$

## 4. Distinct continuum points

Let $n\to\infty$ with $n=o(b^{1/3})$. At distinct limiting points $x_j=\lim x(f_j)/n$ in four dimensions and fixed orientations, (1) implies that
$$
                      n^{4k}\mathbb E\prod_j X_{f_j}^\circ
$$
tends to the Gaussian pairing formula for the centered half squares with no same-site pairs, with each cross covariance replaced by the corresponding entry of
$$
     P_{\mu\nu,\rho\sigma}(x)=
         \frac{I_{\mu\rho}(x)I_{\nu\sigma}(x)
                    -I_{\mu\sigma}(x)I_{\nu\rho}(x)}{\pi^2 |x|^4},
       \qquad I_{ij}(x)=\delta_{ij}-2x_i x_j/|x|^2.                \tag{5}
$$
The norm here is Euclidean. This convergence is uniform on compact configurations bounded away from collisions and also holds in the conditional sense of (1).

For detail, $n^4\Pi_{fh}$ converges to (5) at nonzero limiting separation $x$. Use the symbol of exterior multiplication by $D=(e^{ik_j}-1)_j$ times its adjoint over $|D|^2$. On a smooth dyadic annulus $|k|\asymp t$ about zero its derivatives of order $j$ are bounded by $C_j t^{-j}$. Integrating by parts in a coordinate with separation comparable to $n$ gives a bound $C_N(nt)^4(1+nt)^{-N}$ for the scaled contribution. The smooth region away from zero has the analogous bound with $t=1$. Hence the tails at both ends after the change $p=n k$ are uniformly small and on compact annuli the symbol tends to the projection onto $p\wedge\mathbb C^4$. Its kernel away from zero is obtained by applying
$$
 -\delta_{\nu\sigma}\partial_\mu\partial_\rho
 +\delta_{\nu\rho}\partial_\mu\partial_\sigma
 +\delta_{\mu\sigma}\partial_\nu\partial_\rho
 -\delta_{\mu\rho}\partial_\nu\partial_\sigma
$$
to $1/(4\pi^2 |x|^2)$. This fundamental solution follows by the flux on a three-sphere, or integrating the Euclidean heat kernel. Differentiation gives (5). The same shell estimate yields $|\Pi_{fh}|\le C(1+|f-h|)^{-4}$.

Formula (5) is only used off the diagonals. In particular no prescription for contact terms in an integrated energy product is deduced by extending this formula through the origin.

