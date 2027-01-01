# Comparing Wilson volumes with a mirror and an entropy penalty

29 December 2026 · Proposed proof for review · [Finite chart argument](WILSON_FINITE_CHART_PRESSURE.md) · [Application to angular tests](WILSON_PENALIZED_GRAM_TEST.md)

## 1. Geometry and variational inequality

Use four dimensions with isotropic $SU(2)$ Wilson weight $\exp(-b\sum_f(1-\operatorname{Re}U_f))$ and one link variable per positive orientation based at each site. Write $\mu_\Lambda$ for the probability law on a quotient $\Lambda$ of $\mathbb Z^4$, $V=|\Lambda|$. Allow period bases along the four axes, or along $e_i-e_j,e_i+e_j$ and the two remaining axes, with arbitrary positive integer multiples. Put $M$ equal to the shortest Euclidean basis length. The fundamental cells are half-open orthogonal boxes. Assume $M$ large, and $b\ge1$.

For any competing probability $\nu$ on this quotient write
$$
       d_\Lambda(\nu)=V^{-1}D(\nu\Vert\mu_\Lambda),
       \qquad \overline\nu A=V^{-1}\sum_z \nu(A_z).
$$
Here $D$ is relative entropy, $A_z$ is a translate of a bounded local real function, $\|A\|_\infty\le1$, of radius $1\le R\le M/10$ in Euclidean coordinates including the support of all its links. In the following comparison $\Lambda'$ tends to infinity along any allowed family with minimum period tending to infinity. At fixed input volume, choose any deterministic mask $m_z=0,1$ on $\Lambda'$ with density $\theta=V'^{-1}\sum_z m_z\ge1/4$. For a fixed $\lambda>0$ let $\rho$ on $\Lambda'$ have density proportional to
$$
                    \exp(\lambda\sum_z m_z A_z)
$$
relative to $\mu_{\Lambda'}$. There is an absolute $C$ with
$$
 \boxed{\displaystyle
  \overline\nu A
     \le\liminf_{\Lambda'}
         \frac1\theta\left(\frac1{V'}\sum_z m_z\rho(A_z)
                                -\frac{d_{\Lambda'}(\rho)}{\lambda}\right)
           + C\left(\frac{d_\Lambda(\nu)+b/M}{\lambda}
                                  +\frac{R}{M}\right).}             \tag{1}
$$
In particular the negative relative entropy term is retained in the output. The test may have either sign. Only the test on the **output** family will need to respect a mirror.

To prove (1), use the nonnegativity of relative entropy with respect to $\rho$. For any law $\xi$ on $\Lambda'$ it gives
$$
  \frac1{V'}\sum_z m_z\xi(A_z)-d_{\Lambda'}(\xi)/\lambda
       \le \frac1{V'}\sum_z m_z\rho(A_z)-d_{\Lambda'}(\rho)/\lambda .
$$
Average the input $\nu$ over translations first. This preserves its averaged expectation and decreases its entropy by convexity. Tile the output fundamental region with all full translates of the input period box from its infinite tiling. Put independent copies of the averaged law on the tiles, including the four positive links assigned to each initial site. Put independent Haar variables on the remaining sites. The remainder fraction tends to zero for fixed input shape. At distance at least $R+2$ inside a complete tile the expectation of $A_z$ is exactly $\overline\nu A$. The fraction of all other sites is at most $C R/M+o(1)$ by the orthogonal box geometry, counting lattice points with their unit cubes.

For the entropy cost compare $\mu_{\Lambda'}$ with independent copies of $\mu_\Lambda$ on the same tiles and Haar on the remainder. In the exponents only a fraction $C/M+o(1)$ of face terms change or are absent, since interior faces agree. Hence the pointwise log density ratio of these normalized laws is bounded by $C b V'(1/M+o(1))$. Relative entropy of the trial law with respect to the independent reference is at most $V'd_\Lambda(\nu)$ by additivity. These two bounds and $\theta\ge1/4$ give (1). There is no regularity requirement on the test, and no claim about a limit interchanging $M$ and $b$.

## 2. Output volumes for a local test odd under reflection

Let $n$ be an axis or a difference of two axes. Use height $z\cdot n$. Suppose $A_z$ is even under the corresponding reflection of a centered reading, so that reflection at height $h\in\mathbb Z$ takes $A_z$ into $A_{\theta_h z}$, with $\theta_h$ the spatial reflection. Use a slab width $a$ divisible by four with $a\asymp R$ and $a\ge 16 R+16$. Take output period $2ka\, n/|n|^2$ along the normal and growing periods in the other three perpendicular lattice directions of §1. This quotient has no transverse shift upon passing through a full height period. Place marks only at sites whose heights modulo $a$ are in $[a/4,3a/4]$. The mask has density at least $1/2$ since the height homomorphism onto $\mathbb Z/(2ka)$ is surjective. Each mark lies strictly in one slab. Reflection in any bounding plane permutes the marks.

This tilted law is invariant and reflection positive at each bounding wall. To verify it, cut the torus into two halves there and at the antipodal wall. Reflection maps one half to the other and is pointwise the identity on both walls modulo the full period. For an axial cut, condition on wall links and split wall terms in half. For a diagonal cut the only faces joining both strict halves have opposite corners on one wall. The products $p,q$ on the two length-two paths between the corners are exchanged. Up to constants their weight is $e^{b p\cdot q}$ for unit quaternions, a positive kernel by expanding in tensor powers with nonnegative coefficients. No link joins the two strict halves directly. These facts give a squared norm for the two reflected tests after integration over the shared variables, by the same factorization as [the folding argument](WILSON_PERIODIC_MIRRORS.md#5-folding-in-a-chosen-plane). The new exponential is the product of a positive function on one half and its reflection. The construction works also at the antipodal wall because the period is purely normal.

For any bounded reading $W_z$ supported in the same cube but **odd** under the reflection, and $z$ marked, take the lower bounding wall of its slab. Write $z'$ for the reflected center. Then
$$
       \rho(W_z W_{z'})\le0,\qquad
       \rho(W_z^2)\le\tfrac12\rho\big((W_z-W_{z'})^2\big),
                 \qquad |z-z'|\le C R .                             \tag{2}
$$
The angle test below adds an even penalty to $W_z^2$ in the tilt. This will make a single reflection suffice per polynomial.

## 3. A starting small-cube bound

For a unit four-cell at $z$ let $J_z$ be the sum over orientations of the average of the four parallel face prices $1-\operatorname{Re}U_f$ on this cell. The sum of $J_z$ over the grid counts each price once. Take $A_z=\mathbf1_{b J_z\ge v}$ and in (1) use ordinary axis tori with common dyadic side, all sites marked and $\lambda=1$. This time $z$ denotes the lower corner. The cell weight preserves reflection positivity at all site planes since no cell straddles such a plane and reflection permutes the cells. The tilted law is translation invariant. Successively doubling the one-cell rectangle in each direction by Cauchy–Schwarz with the constant gives
$$
   \log \rho\exp(b J_0/2)
      \le V'^{-1}\log\rho\exp((b/2)\textstyle\sum_z J_z)
      \le 1 + C\log(2b).
$$
The first step is the finite dyadic version of [the doubling proof](WILSON_BULK_COVARIANCE.md#2-moments-the-local-limit-and-a-uniform-lower-comparison). Every doubled rectangle fits because the previous side is at most half a period. For the second step the tilted numerator is at most $e^{V'}$ in Haar units. The denominator is bounded below by restricting each link to a ball of radius $1/\sqrt b$, with cost $O(\log(2b))$ per link and bounded action per face there. Applying (1) and dropping the negative term gives
$$
          \overline\nu A \le C b^C e^{-v/2}
                              + C(d_\Lambda(\nu)+b/M).              \tag{3}
$$
This estimate does not require the input torus to have even sides or to admit any of the chosen cuts.

