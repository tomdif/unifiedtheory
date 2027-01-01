# A holomorphic operator with the complete rectangular transfer spectrum

27 December 2026 (New York) · Analytic proof for review · [Rectangular extraction A69](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md) · [Regularized determinants GBR1188–91](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md#1-the-short-clock-regularized-determinant) · [Application to mixed derivatives](WILSON_SPATIAL_FISHER.md)

## 1. Statement

Let $D$ be an open disk with real center. Suppose $\Delta(w,z)$ is entire in $w$, jointly holomorphic near $\mathbb C\times\overline D$, and $\Delta(0,z)=1$. Use the following assumptions on its zeros, counting multiplicities.

1. For some fixed $c>0$ all $\lambda=c/w$ from these zeros satisfy $0<|\lambda|\le1$ throughout $\overline D$.
2. On the real diameter these $\lambda$ are real and positive.
3. On a neighborhood of $\overline D$ one has a uniform bound on $\sum|\lambda|^p$ for some finite $p>0$. Local uniform bounds on a cover of the closed disk suffice.

Then on a separable Hilbert space there exists a norm-holomorphic operator function $M(z)$ on $D$ satisfying
$$
 \boxed{\quad \|M(z)\|\le 1,\qquad M(\bar z)=M(z)^*,\qquad
    M(x)\ge0\text{ compact},\qquad
    \operatorname{spec}_{>0} M(x)=\{c/w:\Delta(w,x)=0\} .\quad}    \tag{1}
$$
The last two statements are for real $x$, with the exact multiplicities. An extra kernel at zero is allowed. The construction does not identify the spatial field Hilbert spaces at different sizes. It gives a common operator model for the **spectra**. In particular one may test it on a fixed vector at a real center and use the bounds throughout the complex disk. No isolation radius for an individual eigenvalue appears.

## 2. Multisets and analytic moments

Work first with one copy of each distinct sheet. To handle multiplicities use separate layers $j=1,2,\ldots$, taking a sheet once in layer $j$ if its generic multiplicity is at least $j$. Here and below “generic” concerns analytic germs off the local crossing sets. The following details specify this rule even when there are infinitely many sheets.

Near any parameter, take a large zero-free circle in the $w$ variable and shrink the parameter neighborhood so it stays zero-free. Inside it the zeros are a finite multiset of roots of a monic polynomial with holomorphic coefficients by contour power sums and Newton identities. Over the field of meromorphic germs factor it into square-free, pairwise relatively prime parts classified by multiplicity. Off a discrete exceptional set the roots of these parts are distinct, locally holomorphic and have the indicated multiplicities. The layer rule is intrinsic on overlaps off the exceptional sets. At isolated exceptions the layer power sums and polynomial coefficients extend by removability since the roots stay bounded in this finite circle. Equivalently, keep the multiset limits in each layer. Combining all layers with multiplicity gives back the original polynomial by continuity. There is no choice of cuts for analytic root branches.

Use a countable cover by these local charts with circles exhausting finite $w$, possible by second countability (use a cover with radii above each integer in turn). Outside a countable exceptional set the root values in each layer are distinct. The finite layer constructions give measurable multisets and consistent sums. Choose a fixed $p'>\max(p,2)$ and an integer $k>p'$. For each layer $j$ the functions
$$
                   s_b(z)=\sum_{\lambda\ {\rm in\ layer}\ j}\lambda^b,
                           \qquad b\ge k ,
$$
are continuous on $\overline D$ and holomorphic inside. Indeed a finite cluster is treated as above and the tail with $|\lambda|\le\delta$ is uniformly $O(\delta^{k-p})$ for each fixed $b$. For rigor in holomorphy, the local truncating circles may vary with the parameter. One can prove the assertion by distributions as follows.

On any compact parameter disk inside the domain consider the current of integration of the zero set in layer $j$ in $(z,\lambda)$ coordinates away from $\lambda=0$. Equivalently, locally integrate over the smooth holomorphic sheets with their branch points filled in using the finite polynomial. Choose a smooth radial cutoff $\chi_\delta$ vanishing below $\delta$ and equal to one above $2\delta$, of first derivative at most $C/\delta$. For a smooth test $\psi$ supported in the parameter disk integrate the exterior derivative of
$\chi_\delta(\lambda)\lambda^b\psi(z)\,dz$ over these sheets. The integral vanishes by Stokes. Only the term with the derivative of $\chi_\delta$ can obstruct holomorphy of the sum. We give the estimate including the slopes of the sheets.

Let $K$ be the compact support and use a slightly larger compact set $K'$ with a smooth nonnegative cutoff $\theta$ supported there and equal to one near $K$. Uniformly in small $\delta$,
$$
    \int_K \sum_{\delta\le|\lambda|\le 2\delta}
         |\lambda'(z)|^2\,d^2z
        \le C\delta^{2-p'}                                         \tag{2}
$$
with the exponent chosen above. In fact use the function $u(\lambda)=(|\lambda|-\delta/2)_+^{p'}$. Its Laplacian is nonnegative and at least $c\delta^{p'-2}$ on this annulus. The sum of $u$ on all sheets is bounded on $K'$ by hypothesis. Its distributional Laplacian is at least the sum of the sheet Laplacians off crossings. To see this, near each point take a finite cluster containing all $|\lambda|>\delta/2$ locally. The finite sum is continuous and subharmonic off isolated exceptional points, hence subharmonic across them. The Laplacian can only add a nonnegative measure there. Test against $\theta$ and move the Laplacian onto $\theta$ to prove (2). The identical reasoning works on a single layer.

The integral over $K$ of the number of sheets in the annulus is at most $C\delta^{-p'}$. By Cauchy–Schwarz the cutoff contribution in Stokes is bounded by
$$
        C\delta^{b-1}\,\delta^{1-p'/2}\delta^{-p'/2}
                           = C\delta^{b-p'}\longrightarrow0 .
$$
One may perform Stokes in finitely many charts using a partition of unity on the parameter support, always including every sheet meeting the cutoff. On a chart remove tiny circles around its finitely many exceptional values on the support. The boundary integrals vanish with their lengths because the number of retained sheets is bounded for fixed $\delta$ and the form uses $dz$. This gives the same argument using only ordinary plane integrals. Passing to the limit proves $\bar\partial s_b=0$ in distributions. In the rest of the proof take $k>p'>\max(p,2)$ throughout.

## 3. A shift on the boundary

Map the open upper half of $D$ conformally to the unit disk with coordinate $\zeta$. For example, a real fractional linear map taking the diameter to the positive real ray and the semicircle to the positive imaginary ray, followed by squaring and a Cayley map, does this. It extends homeomorphically to the boundary. Use normalized circle measure in the new coordinate. The diameter corresponds to an open boundary arc apart from its endpoints.

Work in a single layer. For almost every boundary value of $\zeta$, let its fiber consist of the distinct $\lambda$ there with weight $|\lambda|^{2k}$ each. Let $\mathcal K$ be the resulting $L^2$ space over the boundary including the fibers. These are measurable countable sums by the local finite root charts. Let $\mathcal H$ be the closed span in $\mathcal K$ of $\zeta^a\lambda^b$ for integers $a,b\ge0$. It is invariant under multiplication by either coordinate, and $S=M_\zeta$ on it is an isometry.

The isometry is pure, i.e. $\bigcap_{n\ge0} S^n\mathcal H=0$. For $l\ge 2k$ the maps
$$
     f\longmapsto L_l f(\zeta)=\sum_\lambda \lambda^l f(\zeta,\lambda)
$$
are bounded from $\mathcal K$ to scalar boundary $L^2$ by Cauchy–Schwarz and the uniform bound on $\sum|\lambda|^{2l-2k}$. By §2 they take $\mathcal H$ to the Hardy space of functions with only nonnegative Fourier modes. They intertwine $S$ with multiplication by $\zeta$. For any vector in the intersection, all $L_l f$ must vanish, by the Fourier modes. For almost every fiber all these sums vanish simultaneously. The meromorphic function
$$
                    \sum_\lambda\frac{\lambda^{2k} f(\zeta,\lambda)}
                                                   {1-u\lambda}
$$
of $u$ is identically zero by its expansion at zero. Its convergence off the discrete poles follows from absolute summability and $\lambda\to0$ in any infinite list. Taking each residue shows $f=0$, using distinctness on this layer and absence of $\lambda=0$.

Take an orthonormal basis $(e_i)$ of $\mathcal H\ominus S\mathcal H$. The translates $S^n e_i$ for $n\ge0$ form an orthonormal basis of $\mathcal H$ by repeated orthogonal splitting and purity. In fact the $e_i(\zeta,\cdot)$ are an orthonormal basis **in almost every fiber**. The inner products in the fibers have all Fourier coefficients of the constant $\delta_{ij}$ since differences of two nonnegative indices range over the integers. This proves orthonormality. For completeness expand each monomial $\lambda^b$ in the translated basis and pass to a subsequence converging in the fiber norm almost everywhere, then intersect these full-measure sets over $b$. Thus the fiber span contains every polynomial. A fiber vector orthogonal to them is zero by the same meromorphic-residue argument using its conjugate times the positive fiber weights as the numerators. This also proves the claim for finite or empty fibers.

## 4. A contraction in the disk

In the fiber basis form the matrix of multiplication by $\lambda$ on the boundary. Its entries have no negative Fourier modes. Indeed $\lambda e_i\in\mathcal H$ and expansions in the basis just constructed have only nonnegative powers of $\zeta$. Pointwise this is a contraction. The Poisson extension of the entries therefore defines a holomorphic contraction $M_j$ on the parameter half-disk. For instance test first against constant finite coordinate vectors. Their scalar pairings are bounded analytic functions, the bound extending by density. Local Cauchy estimates on these pairings give norm-convergent operator Taylor series. On the diameter arc the matrix is self-adjoint positive compact almost everywhere, with its nonzero eigenvalues exactly the points of the layer.

To see that reflection is valid despite the originally measurable boundary data, pair $M_j$ with a fixed vector in both slots. The imaginary part is a Poisson integral of bounded data vanishing on the open diameter arc. Near each interior point of that arc the integral extends harmonically by reflection, since its remaining boundary data are supported away from the point. The local harmonic conjugate then gives analytic continuation with real boundary values. Polarize these continuations. On the lower half-disk the result is $M_j(\bar z)^*$, hence the same norm bound holds by continuity. Again Cauchy estimates give a norm-holomorphic operator.

Take the orthogonal direct sum over the countable layers. The uniform norm bound and Cauchy estimates make it norm-holomorphic even across the diameter. For almost every real parameter it is positive and compact, because there are only finitely many points of the full multiset above any positive threshold. These properties persist on the entire diameter by norm continuity. The ordered positive spectrum agrees everywhere there with the original multiset. Indeed eigenvalues of compact positive operators, padded by zero, are continuous in operator norm at each fixed rank. The same continuity holds for the ordered reciprocal zeros by the finite contour argument at any positive threshold avoiding a root. Letting the threshold decrease deals with ranks that disappear. This proves (1).

## 5. Why the rectangular determinants meet the assumptions

Use [A69](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#1-rectangles-in-the-mesh-limit) and the [short-clock determinant proof](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md#1-the-short-clock-regularized-determinant). For each $\tau>0$ take $N$ with $N\tau>R$ and $N\ge2$. Use $\Delta=D_{\tau,N}$ and a disk with left endpoint $a>R$. With $A=h(a)$ and $c=e^{-\tau A}$ the real $\lambda$ are exactly
$$
                       e^{\tau(\eta_i(x)-A)} .
$$
The zero-free disk GBR1191 gives $|\lambda|\le1$ throughout the closed parameter disk. The coefficient estimate in the proof of GBR1190 is locally $C^m m^{-\rho m}$ with $\rho>0$ depending on the compact parameter set and the auxiliary clock. It gives finite order in $w$ uniformly on a neighborhood of that disk. For example split the sum at $\lceil(2C(1+|w|))^{1/\rho}\rceil$ and use the geometric tail. Thus $\log_+|\Delta|\le C'(1+|w|)^b$ for some finite $b$. Jensen's formula using $\Delta(0,z)=1$ bounds the number of zeros of modulus at most $T$ by $C''(1+T)^b$ by using the outer radius $2T$. Dyadic summation gives assumption 3 for any $p>b$. All these auxiliary exponents and spaces may vary with $\tau$.

This proves the availability of the lift under the stated rectangular inputs. In the [spatial derivative argument](WILSON_SPATIAL_FISHER.md) the radius and contraction constant are the only bounds retained as $\tau\downarrow0$. No finite bound on the heat trace at time $\tau$ is used.
