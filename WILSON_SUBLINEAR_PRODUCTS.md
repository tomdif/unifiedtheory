# Centered Wilson energy products below side $\sqrt b$ by a power

29 December 2026 · Proof for review · [Setup](WILSON_SIGNED_PATCH_ROWS.md) · [Conditional action](WILSON_SUBLINEAR_ACTION.md) · [Spectrum](WILSON_SUBLINEAR_SPECTRUM.md)

## 1. Multilinear estimate

Fix $0<\sigma<1/4$, $B=\sqrt b$, $g=1/B$, $\ell=\log(2B)$ and
$$
             c\sqrt B\le S\le C B^{1-\sigma},\qquad x=gS .
$$
Use the Wilson specification and the period convention of [the setup](WILSON_SIGNED_PATCH_ROWS.md#1-setup) with this $S$. For $\Pi=d\Delta^{-1}d^*$ on the infinite lattice let $Q_i=\tfrac12\sum_{\alpha=1}^3 (Z_i^\alpha)^2$ with three independent centered Gaussian lists of covariance $\Pi$. Let $X_i=b(1-\operatorname{Re} U_i)$, using a circle for subtraction of the ordinary mean under the appropriate law. In a box of diameter at most $S/8$ consider a fixed number $k\ge2$ of faces $f_j$ of arbitrary orientations. Let $m$ be one plus the shortest maximum-norm distance between distinct list indices, measuring between their face bases. Allow coincidences. In a periodic rectangle lift the box once. For information $\mathcal E$ supported outside a sufficiently large fixed multiple of the box of side $S$ we obtain
$$
 \boxed{\displaystyle
    \left\|\mathbb E\left[\prod_{j=1}^k X_{f_j}^\circ\mid\mathcal E\right]
                      -\mathbb E\prod_{j=1}^k Q_{f_j}^\circ\right\|_p
       \le C_{p,k}m^{-4k}\left((m/S)^2+x\ell^{C_{p,k}}\right).}      \tag{1}
$$
In particular the covariance at distance $m-1$ is $\tfrac32\Pi_{fh}^2$ up to this error for $k=2$. The power of $\ell$ multiplies **only** $x$.

## 2. Averaged fields

For readings $Y=r^2\sum_i w_i u\cdot F_i$ in one working patch of side comparable to $S$, $1\le r\le S$, $w$ a deterministic test of radius $r$, take a list with room for leading radii comparable to $S$ and sufficiently large for the cutoff Green functions to equal the infinite Green kernel on every tested relative displacement and its bounded neighbors. Take a common fixed root and the exterior margin as above. Let $\widetilde Y$ be the same list with $F$ replaced by $Z$. For every fixed polynomial $P$ we have
$$
   \|\mathbb E[P(Y)\mid\mathcal E]-\mathbb E P(\widetilde Y)\|_p
               \le C_{p,P}\left((r/S)^2+g r\ell\right).             \tag{2}
$$
All the readings have bounded moments by [the smoothed row estimates](WILSON_SMOOTHED_PATCH_BOUNDS.md#1-result-and-curvature-recurrence). The Gaussian list does too since $r^2w$ has bounded Euclidean norm and $\Pi$ is an orthogonal projection.

For clarity, combine [the force approximations](WILSON_COMPARABLE_FORCE.md#1-formula) with these weights. The full residual, including the terminal and the factor $r^2$, is $O_p((r/S)^2)$ by §4 of the smoothing proof. Before multiplication by $r^2$, the combined moving velocity $h=v+g w^{(1)}$ is exactly transverse, $Jh=0$. As in [the averaged velocity argument](WILSON_WIDE_WINDOW_WARD.md#2-contract-before-estimating-the-restoring-transformation), around the test center $z$ write $J_j(e)=(r+|z-e|_\infty)^{-j}$. Then $|v_e|\le C J_3(e)$, $w^{(1)}_e=O_p(J_2(e))$ and $(d w^{(1)})_j=O_p(\ell J_3(j))$. This follows by averaging the absolute coefficient bounds in §4 of the force proof. The restoring parameter satisfies
$$
  \sup_y\|\zeta_y(h)\|_p
     \le C_p g(r^{-2}+g/r)+C g S B^\epsilon\sup_y\|\zeta_y(h)\|_p
$$
by $Jh=0$ and the $K_3$ sum against $J_3+g J_2$. Indeed the $K_3$ sum on every box of side $t$ costs $C t$. Absorption gives $O_p(g/r^2)$ including the root subtraction. In a partner derivative the leading contraction is exactly the $\Pi$ pairing. The error before restoring the two powers $r^2$ is $O_p(g\ell r^{-3}+g^2 r^{-2})$ by the frozen local derivative and $g\zeta$ bracket respectively. Hence the full error is $O_p(g r\ell)$. The conditional adjoint on the first factor of each monomial, Hölder and induction on degree give (2), since all differentiated coordinates are internal.

## 3. Changing to a smaller cube

For a second cube of side comparable to $r$ inside the working cube, reroot both at a common vertex to compare their terminal squared norms. In these roots the change in an averaged vector $r^2\sum_i w_i F_i$ is $O_{p,\ell}(x)$ even if $r/S$ tends to zero. Here are the changes needed in [the comparison of frames](WILSON_PATH_INSERTION.md#1-comparison-of-frames).

* Only the working frame, of side comparable to $S$, uses the comparable force formula and the short adjoint. The smaller frame requires just its log moments and rooted derivative bounds. These have the same $K_j$ bounds as before since the smallness conditions use the upper bound on the side. For smaller cubes see also [the short patch discussion](WILSON_CURVATURE_FRAME_COMPARISON.md#1-statement). The cutoff exponent can be taken sufficiently small for both cubes.
* The relative rotation estimate $O_p(x)$ follows from paths of length $O(r)\le C S$. In the same-transport derivative, the summation against $J'$ uses only the smaller domain, with the bound by $g$ times distance for an endpoint difference unchanged. No inverse power of $r/S$ is incurred.
* In [the two derivative sums](WILSON_VARIABLE_TEST_ROWS.md#1-the-two-derivative-sums) keep $L$ of order $S$, including in the normalization of the smaller restoring parameter in §3 there. The $K_3$ row sums in the smaller cube are at most $C S$. Formula (4) in that proof uses the same bound, and the feedback factor is at most $C g S B^\epsilon$. Thus the normalized velocity restricted and rotated to the smaller cube still has the required derivative bounds. The partner argument on the working section is unchanged.

Apply the comparison with [the estimated row quantities](WILSON_SMOOTHED_PATCH_BOUNDS.md#1-result-and-curvature-recurrence) in the working section to get the assertion. The estimates compare vectors only with a common root, but squared norms are independent of rerooting.

## 4. Separated conditioning

For bounded $m$ use (2) at scale one and $X_f=|F_f|^2/2+g^2 X_f^2/2$. For sufficiently large $m$, take $r=\lfloor c_0 m\rfloor$ for small fixed $c_0$ so that the separate local sections, including their action supports and collars, are disjoint and no plaquette of the law can touch two such interiors. The proof of [the centered replacement](WILSON_SUBLINEAR_ACTION.md#1-statement) allows use of larger cubes to estimate probability norms. The replacement observable itself uses only its own local patch.

Condition on all links outside the union of these interiors. The conditional laws of the interiors factor and depend only on their own collars, by the Wilson specification. Thus the conditional means for each separate interior equal those with the entire exterior of that one interior specified. Choose the interior radii to leave the margins in (2) of the action proof. At $r\ge c\sqrt B$ the replacement of the conditional means of the centered energies by those of the centered terminal half-squares costs $O_{p,\ell}(g r^{-3})$ per mean. At smaller $r$ use [the short formula (2)](WILSON_NEUTRAL_REPLACEMENT.md#1-a-centered-estimate) with relative cost $O(gr+g^2 r^3)=O(gr)$. Each conditional mean has size $O_p(r^{-4})$. Telescope the product of the means and condition down to $\mathcal E$ to replace the original product by the product of the centered terminal half-squares with error $O_{p,\ell}(x m^{-4k})$.

Use §3 on each square separately, followed by Hölder and conditional Jensen. This moves all squares to the common frame at the same order of cost, with no conditioning independence required for that step. Apply (2) there, including with trivial exterior for computing ordinary means. The terminal coefficients are admissible by $|\phi_r|\le C r^{-4}$. The relative error is at most $C((r/S)^2+gr\ell)$. For the Gaussian product the cross pairings of disjoint terminal rows are exactly those of the original faces. This uses $\Pi(e_f-\phi_r(\cdot-f))=d\beta_{f,r}$ with compact support separated from every other row and original face, and self-adjointness. Contractions within one centered square cancel as in [the Gaussian calculation](WILSON_NEUTRAL_WINDOW_PRODUCTS.md#3-remove-the-smoothing-exactly-in-the-gaussian-expression). This proves (1).

In particular any fixed set of distinct continuum points at separations of order $D$, $1\ll D\ll S$, has the Gaussian half-square product limits under the normalization $D^4$ per centered energy, by the same [Fourier limit](WILSON_NEUTRAL_WINDOW_PRODUCTS.md#4-distinct-continuum-points). This statement does not assign products at coincident points.

