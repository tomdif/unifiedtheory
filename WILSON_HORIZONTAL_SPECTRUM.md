# The Wilson Hessian on internal links of a large box

27 December 2026 · Proof for review · [Exact recovery](WILSON_HORIZONTAL_RECOVERY.md) · [Index per volume](WILSON_HORIZONTAL_INDEX.md)

## 1. Spectral statement

Use the homogeneous four-dimensional Wilson $SU(2)$ law. Fix $d=4$ (all links) or $d=3$ (spatial links on a specified time slice). Use the corresponding price Hessian $H_U$ and divergence $B_U$ of [the exact calculation §1](WILSON_SPIN_HESSIAN.md#1-operator-and-constraint). On a cube of $m$ sites per side take fields supported on its internal links and the energy on the entire lattice after zero extension. Assume $b\to\infty$, $m/\sqrt b\to L>0$, and all periods greater than $400m$.

For each fixed finite $\tau\ge1$, the ordered eigenvalues of $bH_{\tau,U}$ converge individually in probability to the corresponding levels of
$$
       -\Delta-(\tau-1)\nabla\operatorname{div}+\mu_\tau
$$
with Dirichlet form domain $H^1_0$ on $(0,L)^d$ and three independent color copies. For $\tau=\infty$ use instead $bH_U$ **restricted** to $B_U f=0$ on the lattice. Write its ordered eigenvalues as $\lambda_{b,k}^\perp$, and $\lambda_k^{\rm S}$ for the levels of the continuum Dirichlet Stokes form $\int|\nabla v|^2$ on $\mathscr V$ with three colors. Use the same measure on both norm and energy. Then for fixed $k$ and each $\epsilon>0$
$$
 \boxed{\displaystyle
    \Pr\{\lambda_k^{\rm S}+\mu_\infty-\epsilon\le\lambda_{b,k}^\perp
                 \le\lambda_{k+3}^{\rm S}+\mu_\infty+\epsilon\}
                                      \longrightarrow1 .}            \tag{1}
$$
The constants are in [the coefficient calculation (1)](WILSON_SPIN_COEFFICIENTS.md#1-result). These are levels of the Hessian as a symmetric form on the indicated subspace. No invariance of that subspace under the uncompressed matrix is needed.

Indeed, pass on arbitrary starting subsequences to deterministic samples satisfying the limits used in [the form argument](WILSON_CORRECTOR_FORM_LIMIT.md). For finite $\tau$, min-max gives the upper bound by recovering a smooth compactly supported test span approximating the first $k$ continuum eigenfunctions. The lower bound follows by extracting strongly convergent subsequences of the first $k$ orthonormal eigenvectors and applying the form inequality to every linear combination. Their energies are bounded above by the upper bound, and the norms and inner products pass to the limit by compactness. For the constrained space the same lower argument uses [the horizontal lower bound (1)](WILSON_HORIZONTAL_RECOVERY.md#1-domain-and-comparison). For the upper bound start with a smooth solenoidal span approximating the first $k+3$ continuum modes and use [exact recovery (2)](WILSON_HORIZONTAL_RECOVERY.md#2-exact-correction-on-a-large-subspace), retaining at least $k$ directions with uniform norm and energy estimates. All uses of continuum min-max follow from compactness of the $H^1_0$ form domains into $L^2$. Almost sure bounds on further subsequences give the probability assertions.

## 2. An explicit negative test survives the three equations

On the unit cube let $\psi(x)=\prod_\ell \sin^2(\pi x_\ell)$. Use
$$
                   v_{ij}=e_i\partial_j\psi-e_j\partial_i\psi,
                   \qquad 1\le i<j\le d ,
$$
where $e_i$ here are spatial units. These have zero trace and zero divergence. Use each with all three color units. They are mutually orthogonal both in norm and Dirichlet pairing, by reflection in a coordinate distinguishing any two different derivatives. More explicitly $\partial_j\psi$ is odd about the center in direction $j$ and even in all others. Reflection preserves both scalar pairings.

For $s(t)=\sin^2\pi t$ on $[0,1]$, the integrals of $s^2,(s')^2,(s'')^2$ are $3/8,\pi^2/2,2\pi^4$. Thus on the span rescaled to $(0,L)^d$ the Dirichlet quotient is
$$
                       \frac{4(d+2)\pi^2}{3L^2}.
$$
By (1), for every fixed $\epsilon>0$ with probability tending to one there are at least $3\binom d2-3$ exactly horizontal directions, as a subspace, on which the quotient of $bH_U$ is at most
$$
                       \mu_\infty+\frac{4(d+2)\pi^2}{3L^2}+\epsilon . \tag{2}
$$
For example $L=32$ makes this strictly below $-2$ for sufficiently small $\epsilon$, in either dimension. In four dimensions use $G_4>9/64$ in (2) of the coefficient calculation. In three dimensions $I_3\ge\int t_1t_2/(12\cdot16)=1/48$ by $w\le12$ and the full denominator at most 16, so $\mu_\infty<-2-20/48$. This proves the assertion even on adding the ambient Ricci contribution of two. The excitation spectrum of the Wilson time transfer is a different object from this Hessian at a sampled configuration.

## 3. Uniform integrability of local eigenvalue counts

For later use let $N_{b,\tau}(E)$ count eigenvalues at most $E$ of the scaled forms above, including the restriction for $\tau=\infty$. For fixed $E$ and $mh$ in a compact subinterval of $(0,\infty)$ the counts have bounded second moments as $b\to\infty$, for the same periods and for $\tau\ge1$. It suffices to prove this for $\tau=1$ by form order and restriction.

Here are the probability details. On the surrounding cube, take the polar frame construction in [the regular gauge proof §§2–3](WILSON_OPTIMAL_GAUGE.md#2-higher-moments-in-the-joining-procedure). Except on a set of probability $O(h^{20})$, all its discrepancies from the coordinate paths and all the corresponding elementary tree-gauge links are below any prescribed small **fixed** tolerance. Indeed use (4) there and the quaternion rectangle bound there with the union estimate $C m^d(hm^{5/8})^{64}\le C h^{20}$. On this event all $u_e$ are close to identity. Put $A=(m^{-d}\sum_e |X_e|^{32})^{1/32}$ on that larger region and set $A=0$ on the exceptional event. By (4) and the polar estimate in that proof, $\mathbb E A^{64}\le C$ by Cauchy over the sites. The contribution of the exceptional set to the second moment of the count is at most $C m^{2d} h^{20}=o(1)$ by the dimension.

On the regular event one has uniformly
$$
      bH_{1,U}(f)\ \ge\ c\|q\|^2-C\|\mathcal X_* |f|\|^2
        \ \ge\ c'\|q\|^2-C'(1+A)^{2/(1-d/32)}\|f\|^2 .              \tag{3}
$$
For the first estimate use the exact formula [of the Hessian (3)](WILSON_SPIN_HESSIAN.md#3-the-second-spin-contribution). The scaled covariant difference differs from $q$ by at most $C\mathcal X_*|f|$ with neighboring shifts allowed. In all estimates of sums absorb fixed shifts of the coefficients in $\mathcal X_*$ by enlarging its finite neighborhood. For the leading spin term use [summation by parts as in the expansion §3](WILSON_SPIN_EXPANSION.md#3-expansion-with-a-relative-error), now just keeping the linear curl in (1) there with error bounded by $C h\mathcal X_*^2$. Terms with one difference cost $C\|q\|\|\mathcal X_* |f|\|$ plus $C\|\mathcal X_* |f|\|^2$. Terms with two differences in the remainder cost at most $C h\|\mathcal X_*\|_\infty$ times the sum of the two squared norms. This factor is small by choosing the fixed tolerance small, so Young's inequality proves the first bound.

For the second use Hölder with exponent 32 and the discrete interpolation
$\|f\|_{32/15}\le C\|f\|^{1-d/32}(\|q\|+\|f\|)^{d/32}$. This follows from the same multilinear interpolation proof as [the expansion (3)](WILSON_SPIN_EXPANSION.md#3-expansion-with-a-relative-error), using the Sobolev exponent $2d/(d-2)$ and then interpolating. Absorb the high derivative term by Young. This proves (3).

The number below $E$ is therefore at most $C_{E,L}(1+A)^{d/(1-d/32)}$ on this event by the ordinary scalar Dirichlet count for the scaled energy $\|q\|^2$. Indeed allow all site lists on the cube, take $3d$ components, and bound the number of positive-integer tuples using $4h^{-2}\sin^2(\pi j/(2(m+1)))\ge c_L j^2$. Squaring the indicated power uses much less than the available 64th moment. This proves the assertion.

In particular at a continuity point of the penalized limit count, convergence in probability upgrades to $L^1$. For the horizontal count the one-sided bounds obtained from (1) also have vanishing expected violations at fixed slack. These statements use only marginal laws on the boxes.
