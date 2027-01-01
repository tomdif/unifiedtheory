# Density of negative and low Wilson Hessian levels on large tori

27 December 2026 · Proof for review · [Box bounds](WILSON_HORIZONTAL_SPECTRUM.md) · [Calculation](WILSON_SPIN_COEFFICIENTS.md) · [Scope](WILSON_HORIZONTAL_GUIDE.md)

## 1. Result on the actual horizontal subspace

Use the homogeneous four-dimensional $SU(2)$ Wilson law of coefficient $b\to\infty$. Assume every period divided by $\sqrt b$ tends to infinity, with no upper size restriction. For $d=4$ use the full price $S_d$ and for $d=3$ just the spatial price on a specified time slice. Write $M$ for the number of sites in those $d$ directions. Use the **entire periodic** space of $d$ color vectors per site. For $\tau\ge1$ count the eigenvalues at most $E$ of the scaled form
$$
          b(H_U+\tau\|B_U\cdot\|^2),
$$
where $H_U$ is the intrinsic Hessian of the price without $b$ and $B_U$ is the actual gauge divergence as in [the definitions](WILSON_SPIN_HESSIAN.md#1-operator-and-constraint). For $\tau=\infty$ count the eigenvalues of $b H_U$ on the exact subspace $B_U f=0$. Eigenvalues include multiplicities. Denote the count by $N_{\tau}(E)$.

With $c_d=|B_1^d|/(2\pi)^d$ and $\mu_\tau$ of [the coefficient calculation](WILSON_SPIN_COEFFICIENTS.md#1-result), for every fixed $\tau\in[1,\infty]$, $E\in\mathbb R$,
$$
    \boxed{\displaystyle
        \frac{b^{d/2}}{M} N_\tau(E)
              \ \xrightarrow{L^1}\
          3c_d\,(d-1+\tau^{-d/2})(E-\mu_\tau)_+^{d/2}.}               \tag{1}
$$
Use $\infty^{-d/2}=0$. The same conclusion holds for the strict counts by continuity in $E$.

For example the number of negative directions in the four-dimensional horizontal form, divided by $M/b^2$, converges in mean absolute error to
$$
               \frac9{32\pi^2}(36G_4-\tfrac32)^2 .                  \tag{2}
$$
Adding the ambient product Ricci term of two changes $3/2$ inside these parentheses to $7/2$, still leaving a positive limit. The negative index here is a dimension for the action Hessian at the sampled fields. The full Bochner identity for the configuration-space generator also contains the derivative cost of the tested vector field as a function of the sample. That cost is absent from (1).

## 2. The continuum counts at large side length

For fixed $L$ let $n_{\tau,L}(E)$ count the continuum Dirichlet levels on $(0,L)^d$ used in [the box theorem §1](WILSON_HORIZONTAL_SPECTRUM.md#1-spectral-statement), including the shift $\mu_\tau$. At infinity use the shifted Stokes levels. We claim
$$
          L^{-d}n_{\tau,L}(E)
              \longrightarrow 3c_d(d-1+\tau^{-d/2})
                                     (E-\mu_\tau)_+^{d/2}.            \tag{3}
$$
For the upper bound extend the cube tests periodically. The zero trace gives periodic $H^1$ fields and preserves divergence. In the periodic form at nonzero frequency $\xi=2\pi n/L$ there are $d-1$ transverse modes at $|\xi|^2$ per color and, for finite $\tau$, a longitudinal one at $\tau|\xi|^2$, before the shift. The bounded number of constant modes has no effect in (3). Count lattice points by Riemann sums. Complexification is allowed since these are real symmetric forms.

Here is a direct lower bound that preserves zero divergence. Put $E'=E-\mu_\tau>0$, fix $0<\sigma<E'$ and $\kappa>0$, and take the normalized periodic span of modes with derivative energy at most $E'-\sigma$ and $|\xi|\ge\kappa$. Use only transverse modes at infinity. We may take the ordinary unnormalized integral for the following estimates. Relative to a periodic orthonormal Fourier basis of this span the trace of the mass in a boundary collar of width $2\sqrt L$ is at most $O(L^{-1/2})$ times the dimension, by the constant norm of each basis vector. Discard the eigenspaces of that mass form with eigenvalues above $L^{-1/4}$. This loses at most an $O(L^{-1/4})$ fraction and leaves every unit vector with $o(1)$ squared mass there.

Take a smooth cutoff $\chi$ vanishing near the boundary, one outside the collar, between zero and one, with derivatives of orders one and two bounded by $C/\sqrt L$ and $C/L$. For finite $\tau$ use $\chi v$ for each retained vector $v$. Its norm is at least $1-o(1)$ and the derivative energy is at most $E'-\sigma+o(1)$ by the product rule. For $\tau=\infty$, represent a transverse vector by
$$
       v_i=\sum_j\partial_j A_{ij},\qquad
       \widehat A_{ij}(\xi)=
          -i(\xi_j\widehat v_i-\xi_i\widehat v_j)/|\xi|^2 .
$$
The tensor is antisymmetric, with $\|A\|_{H^1}\le C_\kappa$ at unit norm. Use $\sum_j\partial_j(\chi A_{ij})$ instead. This is compactly supported with zero divergence and differs from $\chi v_i$ by $O_\kappa(L^{-1/2})$ in $H^1$, including the gradient of the difference. Both maps are injective on the retained span for large $L$. By min-max, the Riemann sum with the two cutoffs gives a lower bound. Send $\sigma,\kappa$ to zero to prove (3). If $E'\le0$, the upper bound alone suffices.

## 3. Lower bound on the sample count

Put $h=b^{-1/2}$ and $m=\lfloor L/h\rfloor$. In each axis partition into intervals of length $m+2$ with the last allowed to absorb a remainder less than $m+2$. Use an inner interval of $m$ sites per interval, always leaving at least one site on either side. Products yield identical boxes with separations sufficient that no plaquette and no divergence square meets two different internal test lists. Consequently on their direct sum the whole energy splits exactly. Horizontal fields extended by zero remain horizontal, including after addition across boxes.

For fixed $\eta>0$, in each regular test box one can retain at least
$$
       \big(n_{\tau,L}(E-\eta)-3\,{\bf1}_{\tau=\infty}\big)_+
$$
levels with probability tending to one, by [the local theorem](WILSON_HORIZONTAL_SPECTRUM.md#1-spectral-statement) at fixed $L$. The expected shortfall from this fixed number tends to zero. No independence is required for the sum of shortfalls. The number of boxes times $h^{-d}/M$ tends to $L^{-d}$ since every period divided by $m$ tends to infinity. This proves the corresponding lower bound with vanishing expected shortfall after scaling. Let $L\to\infty$ and then $\eta\downarrow0$ in (3). The loss of at most three directions per box disappears.

## 4. Upper bound with finite penalty

Fix finite $\tau\ge1$ and $0<\theta<1/4$. Partition each axis into intervals of length $m$ with the last absorbing any remainder. Thicken each interval at both ends by $r=\lfloor\theta m\rfloor$ sites. Use a real partition with sum of squares one, supported on the thickened intervals, with adjacent differences bounded by $C/r$. For instance take a plateau one on each original interval decreasing linearly to zero over $r$ steps and divide the list pointwise by its Euclidean norm, at least one. Take products over axes to obtain $\chi_\alpha(x)$ supported in enlarged boxes and use them for every link starting at $x$.

In unscaled units the Hessian plus penalty matrix has interaction range, row degree and entries bounded by constants depending only on $d,\tau$. This follows directly by differentiating each plaquette or expanding the divergence. In the sum of energies of $\chi_\alpha f$ each matrix entry from $x$ to $y$ acquires factor
$$
       \sum_\alpha \chi_\alpha(x)\chi_\alpha(y)
                     =1-\tfrac12\sum_\alpha(\chi_\alpha(x)-\chi_\alpha(y))^2 .
$$
The correction is $O_\tau(r^{-2})$ on the interaction range, since overlap is bounded. Thus
$$
        \sum_\alpha bH_{\tau,U}(\chi_\alpha f)
                      \le bH_{\tau,U}(f)+C_\tau b r^{-2}\|f\|^2.
$$
The list of localizations is an isometry into the direct sum. Include an extra layer at both ends of each enlarged interval so that all localized link fields are internal. Enclose a box in a cube of side $m+2r+2$ for regular boxes and of side $2m+2r+2$ otherwise, in a short lift. By min-max the full count at $E$ is bounded above by the sum of the counts on these cubes at $E+C_\tau b/r^2$.

At fixed $\theta,\eta>0$, choose $L$ large enough that $C_\tau b/r^2<\eta/2$ eventually. The expected excess of each regular count above $n_{\tau,(1+2\theta)L}(E+\eta)$ tends to zero. Use the convergence of the next ordered local level and [uniform integrability §3](WILSON_HORIZONTAL_SPECTRUM.md#3-uniform-integrability-of-local-eigenvalue-counts). Cubes associated with longer intervals constitute a vanishing fraction, and their counts have bounded expectation at the fixed parameters by the same estimate. Summing and scaling thus gives an upper bound in expected excess of $L^{-d}n_{\tau,(1+2\theta)L}(E+\eta)$ in the limit. Send $L\to\infty$ using (3), and then $\theta,\eta$ to zero. This proves the finite-penalty upper bound.

## 5. Upper bound on the exactly constrained space

Multiplication by the partition functions need not preserve horizontality. Instead for each finite $\tau$ use $N_\infty(E)\le N_\tau(E)$ by restriction of the full form. Take the preceding upper bound for that fixed $\tau$, and let $\tau\to\infty$ using [the formula for $\mu_\tau$](WILSON_SPIN_COEFFICIENTS.md#1-result). This proves the upper bound in expected excess at infinity. Combining with §3 gives (1).

For clarity the sign information survives the horizontal constraint exactly. However neither a negative eigenvalue of a sampled Hessian nor the count of such eigenvalues decides the sign or size of the mass gap. In particular a positive **pointwise** curvature bound on all horizontal fields at typical samples cannot by itself be the justification for a gap here.
