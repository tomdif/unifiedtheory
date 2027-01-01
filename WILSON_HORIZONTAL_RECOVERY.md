# Exact horizontal recovery at a cost of at most three dimensions

27 December 2026 · Proof for review · [Divergence correction](WILSON_DIVERGENCE_CORRECTOR.md) · [Penalty limit](WILSON_CORRECTOR_FORM_LIMIT.md) · [Box consequences](WILSON_HORIZONTAL_SPECTRUM.md)

## 1. Domain and comparison

Use the sequence of lifted cubes and gauged fields of [the form limit §1](WILSON_CORRECTOR_FORM_LIMIT.md#1-statement). Let
$$
 \mathscr V=\{v\in H^1_0(\Omega;(\mathbb R^3)^d):
                                   \operatorname{div} v=0\},\qquad
       \mathcal H_\infty(v)=\int_\Omega
                   (|\nabla v|^2+\mu_\infty |v|^2)\,dz/L^d .
$$
Here $\mu_\infty$ is [the computed coefficient (1)](WILSON_SPIN_COEFFICIENTS.md#1-result). The closure of smooth compactly supported divergence-free fields in the $H^1$ norm is precisely $\mathscr V$. Indeed extend each such domain element by zero, which preserves zero divergence by its trace. First contract its support slightly towards the center, rescaling all axes by the same factor. Then convolve inside the cube. Both operations preserve zero divergence and converge to the original field in $H^1$.

For any sequence of **exactly horizontal** internal link fields $B_U f=0$ with bounded norms and $bH_U(f)$ bounded above, compactness holds and every $L^2$ limit belongs to $\mathscr V$. Further
$$
                     \liminf bH_U(f)\ge\mathcal H_\infty(v)           \tag{1}
$$
along such a converging sequence. In fact on these fields $H_{\tau,U}=H_U$ for every finite $\tau\ge1$. Use [the lower bound (1)](WILSON_CORRECTOR_FORM_LIMIT.md#1-statement) for all positive integer penalties and let $\tau\to\infty$. The left side is bounded above, forcing zero divergence, and $\mu_\tau\uparrow\mu_\infty$. Compactness uses just $\tau=1$.

## 2. Exact correction on a large subspace

Let $S$ be any fixed $n$-dimensional subspace of smooth compactly supported elements of $\mathscr V$. There are subspaces $S_b\subset S$ of codimension at most three and linear injections $F_b:S_b\to\ker B_U$ on internal links satisfying, uniformly over unit vectors of $S_b$,
$$
 \boxed{\displaystyle
       \|F_b v-v\|_{L^2}\to0,\qquad
                 |bH_U(F_b v)-\mathcal H_\infty(v)|\to0 .}           \tag{2}
$$
The norm comparing the two fields uses the selected cell gauge. The eigenvalue and dimension consequences are gauge invariant.

Take $f_b(v)$ from [the approximately horizontal recovery (4)](WILSON_CORRECTOR_FORM_LIMIT.md#5-recovery-including-an-approximately-horizontal-trial). Choose a common diagonal for a basis and all pair sums. On the unit sphere of $S$ the ordinary energy norms are bounded, the $L^2$ approximation error vanishes uniformly and
$$
        b H_{1,U}(f_b(v))=\mathcal H_\infty(v)+o(1),\qquad
            \|B_b f_b(v)\|_2=o(1),\qquad B_b=h^{-1}B_U .
$$
The estimates on the unit sphere follow by finite-dimensional polarization and linearity.

Use [the uniformly bounded right inverse (1)](WILSON_DIVERGENCE_CORRECTOR.md#1-a-right-inverse-on-the-mean-zero-target) and put
$$
        \widetilde F_b v=f_b(v)-T_b'\Pi_0 B_b f_b(v) .
$$
The correction vanishes in the energy norm, so the $L^2$ and energy conclusions persist on the full sphere. For the latter apply the absolute quadratic bound [of the expansion (4)](WILSON_SPIN_EXPANSION.md#4-uniform-lower-control) and polarization, which gives a bilinear bound by a constant times the two energy norms. Moreover $\Pi_0 B_b\widetilde F_b v=0$ identically. It remains to impose
$$
              m^{-d}\sum_{x\ {\rm in\ cube}} B_b\widetilde F_b v(x)=0 .
$$
Take $S_b$ the kernel of this linear map from $S$ to $\mathbb R^3$. Then $\dim S_b\ge n-3$ and $F_b=\widetilde F_b|_{S_b}$ has **zero** divergence at every vertex. The exterior divergence is zero from support. Hence on this image the energy is the unpenalized Hessian, proving (2). The uniform norm estimate gives injection for sufficiently large $b$.

Only a dimension bound is asserted. The subspace removed can depend on the configuration. In particular (2) alone is insufficient for convergence of a specified lowest eigenvalue on the exactly horizontal space of a fixed continuum cube. For a count per volume the maximum loss is three divided by the continuum volume, tending to zero on large cubes.
