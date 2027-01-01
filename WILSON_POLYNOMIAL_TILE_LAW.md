# Empirical moments on every polynomial tile, with power accuracy

27 December 2026 (New York) · Proof for review · [Drift estimate](WILSON_HARMONIC_DRIFT.md) · [Common gauge application](WILSON_STRONG_GAUGE_LAW.md)

## 1. Tests in the conditional section

Use the list of tiles in [the harmonic estimate](WILSON_HARMONIC_DRIFT.md), $s=\lfloor B^{1/100}\rfloor$, $B=\sqrt b$, $A=B^{10^{-9}}$ and $K=\lfloor s^{1/100}\rfloor$. Work first in each tile's own tree gauge. Write $\zeta$ for its scaled imaginary face values and $\xi=d_1^* L_K\zeta$ using the [finite filter](WILSON_LOCAL_TRANSVERSE_GAUGE.md#1-statement). Only entries in the central region $[-s-3K,s+3K]^4$ are needed. Write $\mathcal X$ for the infinite four-dimensional Gaussian potential with transverse covariance $P_{\rm tr}/w$, $\mathcal Z=d_1\mathcal X$, $\mathcal X^{(K)}=d_1^* L_K\mathcal Z$.

In each tile specify a cube $C$ of $s$ sites per side inside $[-s,s]^4$. For a monomial $P$ of degree at most 64 take any components of $\xi,\zeta$ at offsets of maximum norm at most $2K$ from the current site. With overwhelming probability, simultaneously for all these tests and all specified tiles,
$$
 \begin{aligned}
      \max_{[-s-3K,s+3K]^4}(|\xi|+|\zeta|)&\le C_0 A,\\
 \left|s^{-4}\sum_{x\in C} P_x(\xi,\zeta)-
               \mathbb E P_0(\mathcal X^{(K)},\mathcal Z)\right|
                                          &\le C_0 s^{-1/16}.       \tag{1}
 \end{aligned}
$$
Use all internal entries with the indicated bases. The number of possible monomials, even allowing all offsets, is polynomial in $B$. Constants can depend on the degree bound. Products of color components are understood entrywise. This is not a comparison of full-dimensional densities on the large torus.

## 2. Estimates in the affine Gaussian integral

Condition on the exterior of one tile satisfying the conclusion of [the harmonic estimate (1)](WILSON_HARMONIC_DRIFT.md#1-claim-about-the-random-exterior) and the boundary hypothesis of [the density comparison](WILSON_INTERIOR_DENSITY_COMPARISON.md). In the Gaussian calculation replace $\zeta$ by $d_1 y=H+Z^0$. Its mean is bounded by $C A s^{-1/8}$ in $[-2s,2s]^4$ and its centered covariance is $P_F$ per independent color. The filter $d_1^* L_K$ has range at most $K+2$, with absolute row and column sums bounded by $C K$, since powers of the lazy average are positive and preserve constants. Thus the absolute means of the inputs to the polynomial after filtering are at most $C K A s^{-1/8}$.

By [the covariance estimate (3)](WILSON_INTERIOR_DENSITY_COMPARISON.md#4-density-comparison-and-the-curl-covariance), any two entries of the centered Gaussian lists, before or after filtering, have covariance differing by at most $C K^2/s^2$ from their infinite analogues. The latter variances are bounded independently of $K$ since $\mathcal X^{(K)}=(I-(I-\Delta/16)^K)\mathcal X$, with a multiplier bounded by one. Gaussian tails and a polynomial union bound therefore give the first estimate in (1) for these inputs. By Gaussian pairings the expected value of each monomial differs from the one in (1) by at most
$$
                    C(K A s^{-1/8}+K^2/s^2)=o(s^{-1/16}).
$$
This comparison involves only moments of at most 64 variables of bounded means and variances, including all coincidences.

## 3. Fluctuation of the empirical product

Realize the centered input $Z^0$ by projecting standard independent normals $g$ on the faces in each color. For any $q\ge2$ fixed, the empirical polynomial $F(g)$ satisfies
$$
              \|F-\mathbb E F\|_{L^q}
                   \le C_q\||\nabla_g F|\|_{L^q}
                   \le C_q' K s^{-2}.                                \tag{2}
$$
For the first inequality take an independent copy $g'$, integrate the derivative of $F(g\cos t+g'\sin t)$ from zero to $\pi/2$, and use Jensen, Minkowski and independence of the velocity and position at each $t$. The scalar conditional normal moment costs only a constant depending on $q$.

For the second bound differentiate one factor at a time in the product. Each differentiated list as $x$ varies in $C$ has derivative matrix of operator norm at most $C K$, by contraction of the projection and the filter bound, with shifts and restrictions of norm at most one. The coefficients multiplying its rows are $s^{-4}$ times the product of the other factors, with uniformly bounded $q$th norms by Gaussian moments. The $L^q$ norm of their Euclidean norm is at most $C_q s^{-2}$ by the triangle inequality in $L^{q/2}$. Sum over the bounded degree. This proves (2). Use Markov at tolerance $s^{-1/16}$ with arbitrarily high fixed $q$. The failure probability is smaller than any fixed inverse power of $B$, also after the union over all the polynomially many tests.

## 4. Returning to the Wilson law

Apply the conditional upper comparison to the failure events of §§2–3 within the coordinate region $\mathscr D$ for each exterior satisfying the stated conditions. The omitted exteriors and the complement of $\mathscr D$ have overwhelming-probability control under the original law. This is why the factor $1+C B^{-1/2}$ multiplying **conditional failure probabilities**, rather than a fixed additive approximation error of that size, suffices.

On $\mathscr D$ the scaled face discrepancy between the section and its linear curl is at most $C h s^{18}$, so the error in any filtered entry is at most $C K h s^{18}$. On the simultaneous norm event of §2 the error in any of the products is therefore at most
$$
                     C (1+A)^{63} K h s^{18}=o(s^{-1/16}).
$$
This proves (1). The same statements hold in tensor norm for a prescribed list of link or face directions and displacements with all its color components, using the fixed degree bound. In particular a **common** arbitrary rotation of the three colors for the entire tile leaves these tensor error bounds unchanged, since the target Gaussian tensor is rotation invariant.
