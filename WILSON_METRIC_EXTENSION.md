# Extending the transported metric across rough regions

27 December 2026 · Proof for review · [Regular metric](WILSON_STATIONARY_METRIC_TRANSPORT.md) · [Actual integration step](WILSON_SUCCESSIVE_GRADIENT_COSTS.md)

## 1. Statement

In the notation of [the regular proof](WILSON_STATIONARY_METRIC_TRANSPORT.md), there are real smooth extensions of the metrics to **all** data, with the following properties independent of depth, periods and group field. Continue to denote them by $\mathsf B_s(V)$.

* They are symmetric, gauge and translation covariant, with $\frac12 I\preceq\mathsf B_s(V)\preceq C I$. On $\delta(V)\le d$ for a fixed $d>0$ they are the metrics of that proof.
* They and their inverses $W_s(V)$ are compatible with rectangular repetitions and have bounds for every fixed order $k$,
$$
  \|\partial_{z_1}\cdots\partial_{z_k}\mathsf B_s(V)_{xy}\|
    +\|\partial_{z_1}\cdots\partial_{z_k}W_s(V)_{xy}\|
      \le C_k e^{-\rho_k\operatorname{diam}(x,y,z_1,\ldots,z_k)}.       \tag{1}
$$
Here $x,y$ label link components at terminal vertices, and $z_i$ are derivative links with arbitrary unit Lie algebra directions. Periodic distances are used.
* There are extensions of the one-step stationary maps $Z_j$ and the adjusted derivatives $M_j$ with the corresponding bounds for output links or matrix entries, using distances in upper cells. The defect of the exact identity satisfies
$$
 \begin{aligned}
  H_j(V)&=\tfrac14 M_j(V)^*\mathsf B_j(Z_j(V))M_j(V)
             +\eta D_V^*D_V+C_j[V]^*C_j[V]-\mathsf B_{j+1}(V),\\
  \|(H_j(V))_{xy}\|&\le C e^{-\rho(d(x,y)+R_x)} ,                    \tag{2}
 \end{aligned}
$$
where $R_x$ is distance from $x$ to the nearest face with chord larger than some absolute $d_0>0$, or infinity when there is none. The symbol $d(x,y)$ for distance is separate from the threshold $d$. This $H_j$ is a matrix defect, not a Hamiltonian.

## 2. Folding a finite patch

Work first on the cover of the input lattice. Given a vertex cube of integer radius $m\ge2$ centered at $x$, map each integer line to its interval by reflection at the two endpoints, continuing with period $4m$. On the interval use the identity. Take the coordinate product map and pull back the links by their directed images, using the inverse for reversed orientation. This gives a periodic field $V^{x,m}$ agreeing with $V$ on the cube. Each face maps to a square of the same two axes possibly reflected or rebased. Its chord equals the chord of the corresponding square inside the cube, by conjugation and inversion. Gauge transformations pull back by the same vertex map. In particular, a regular cube always has a periodic regular extension, without a choice of logarithm for long holonomies.

Choose $\xi$ small as in [the local approximation proof](WILSON_STATIONARY_METRIC_TRANSPORT.md#4-local-approximation-with-constants-independent-of-the-depth). Use a smooth function of each face chord squared equal to one up to chord $\xi/4$, zero from chord $\xi/2$, taking values in $[0,1]$. Denote its product over all faces in the cube by $\chi_{x,m}$. These are local, real and gauge invariant. All finite orders of their derivatives have polynomial bounds in $m$ for fixed $\xi$ by counting faces.

## 3. A local series for the correction

In the regular proof write $\mathsf B_s=B_s+E_s$ as in (6). For row $x$ and individual cover column $y$, let
$$
  A_{s,m}(x,y)=
       \mathbf 1_{\{|x-y|_\infty\le m/2\}}\,
                         E_s(V^{x,m})_{xy}
$$
using the **individual** cover entry on the folded data. Set $A_{s,1}=0$. The following is defined wherever $\chi_{x,m}$ can be nonzero, and terms extend by zero outside the regular domain,
$$
          L_s(V)_{xy}=\sum_{m\ge2}\chi_{x,m}
                          (A_{s,m}(x,y)-A_{s,m-1}(x,y)).              \tag{3}
$$
Both folded evaluations use only the regular patch in that term, with room to differentiate beyond the cutoff support. At zero values with the cutoff at its upper threshold the derivatives also match the zero extension. The row and the included column use the original vertex frames, so each term is covariant.

The summand of (3) without its cutoff, on its region of use, has norm
$$
          \le C\xi^{1-\theta} e^{-c m}
              \mathbf 1_{\{|x-y|_\infty\le m/2\}} .                 \tag{4}
$$
For a previously included column compare the two folded fields on the smaller cube, using (8) of the regular proof. For a newly included column use the entry bound there at distance at least $(m-1)/2$, except at $m=2$ where the uniform small bound suffices. The same argument gives $C_{k,\xi}e^{-c_k m}$ after any fixed number of derivatives. More explicitly a complex change in a cube link affects all its reflected copies. The two extensions continue to match on the smaller cube, and for sufficiently small complex changes stay in the common domain. Cauchy in the original variables is therefore valid with a radius independent of the number of copies. Multiply by the cutoff derivatives, absorbing the polynomial by decreasing the exponential rate.

Set on the cover
$$
                 \mathsf B_s=B_s+\tfrac12(L_s+L_s^*).
$$
Here $B_s$ is the all-field baseline (8) in [the flat construction](WILSON_SUCCESSIVE_TANGENT_METRICS.md#4-the-two-local-factorizations). The absolute row and column sums of the correction are bounded by $C'\xi^{1-\theta}$ from (4) and the four-dimensional volume bound. Fix $\xi$ small enough for this to be at most $1/2$. On globally regular fields with threshold $d=\xi/4$, all cutoffs are one and the telescope tends entrywise to $E_s(V)$ by local comparison. The adjoint then gives the same correction.

For a torus repeat the field, apply these formulas, and periodize the columns. The result is symmetric and acts on repeated arrays consistently across all further repetitions. Uniform positivity follows from the same row and column bounds on the correction and the positive baseline factorization, which periodizes by absolute convergence. Each derivative of (3) can involve only links in its defining cube. Summing the resulting exponential bounds gives (1) for $\mathsf B_s$. This includes short periods, since the derivative counts of identified positions in the cube grow at most polynomially. The other baseline terms have the same bounds by path length moments.

## 4. Inverse, maps and localized identities

For the inverse, conjugate $\mathsf B_s$ by multiplication by $\exp(\lambda d(x,x_0))$ for a fixed $x_0$ and either sign of small $\lambda$. The change in operator norm is bounded by $C|\lambda|$ from the exponential row and column estimates. The inverse of the conjugated operator has uniformly bounded norm by the real lower bound. Taking $x_0$ at one endpoint proves exponential entry bounds. Differentiating $W_s\mathsf B_s=I$ and using the product rule now gives (1) for $W_s$. In a product the sum of the joined diameters bounds the diameter of all external marks. A fraction of the exponent pays for summing all intermediate indices. The inverse agrees on repetitions by uniqueness.

For $Z_j$ use the one-step formula $\exp X\,\bar U$ of [the stationary series](WILSON_STATIONARY_WORDS.md#2-one-step-series-with-spare-radius). Replace individual inserted face vectors by the same vectors times a fixed smooth cutoff at small chord so that the insertion norm is well inside the convergence radius. Project the resulting $X$ to the imaginary part if necessary, and take zero $X$ at tree links. These operations preserve the regular formula for sufficiently small curvature. They produce genuine group links and give global derivative bounds by the spare length exponent and insertion radius. Covariance follows from the chosen vertex frames and invariance of the scalar cutoffs. Use the derivative of this extension and $G_{Z_j(V)}T_j[V]$ for $M_j(V)$, as before. The bounds (1) in upper distances follow also for $M_j$ and all products in the first line of (2).

Choose $d_0>0$ so small that the regular identity applies when $\delta(V)\le d_0$, including agreement of both extended metrics and the map. This is possible by single-step curvature decay with a uniform constant. Thus $H_j=0$ on those fields. We record the general argument for extending a local identity to (2). A repeated-field matrix $H$ with (1) and this vanishing property has
$$
        \|H(V)_{xy}\|\le C e^{-\rho'(d(x,y)+R_x)}.                  \tag{5}
$$
If $R_x$ is bounded use the order-zero estimate. Otherwise, repeat onto an arbitrarily large torus with each side also a multiple of $4m$ for $m=\lfloor R_x/10\rfloor$. A cube of radius $m$ centered at the chosen row there is regular at threshold $d_0$ by the definition of $R_x$ and the fixed dimension. The folded field is everywhere regular and its matrix is zero. Move all differing links along shortest arcs, keeping the common patch fixed. The first derivative estimate gives a bound by
$C e^{-c(d(x,y')+m)}$ at each copy $y'$ of the column, using bounded arc length and summing over derivative locations outside the patch. Sum over the copies. Shell counting on the large torus costs a fraction of the exponential and all its copy distances are at least the original distance. Repetition gives (5). The case of a missing bad face is already exact. This proves (2). The proof works also for differences of vector maps written in ambient coordinates. With polynomial constants and inverse-polynomial rates in the hypotheses, the estimates use only polynomial losses.

In particular (2) does not require exponentially rare **global** regularity. It only charges the distance to a local violation. It makes no probability claim about a particular field distribution.
