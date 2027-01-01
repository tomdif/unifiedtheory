# Short conditional comparisons by a local Gaussian integral

27 December 2026 · Proof for review · [Local variables](WILSON_PATCHED_PRECISION.md) · [Moment bound](WILSON_FACE_LAPLACE_ORDER.md) · [Long distances](WILSON_UNRESTRICTED_EXCHANGE.md) · [Combined statement](WILSON_AVERAGED_STACK.md)

## 1. Comparing nearby observations

Use the exact joint Wilson stack of the [primitive estimates](WILSON_UNRESTRICTED_MARKS.md), with $J\ge1$, $N=2^J$ and $b$ above a sufficiently large polynomial in $N$. Fix any set of pinned free links $F$. Let $D,D'$ be any coupling of the correct data marginals, $D=(V,U_F)$. Let $E_s$ be the event that both data sets agree on all recorded links within distance $s$ in final cells of a set $A$. We show
$$
    \mathbb E\!\left[\mathbf1_{E_s}
        \|(\nu_D)_A-(\nu_{D'})_A\|_{\rm TV}\right]
                         \le C P |A| e^{-s/P},
                         \qquad 0\le s\le100l,                       \tag{1}
$$
where $l=\lceil P_1\log b\rceil$ is as in [the exchange argument](WILSON_UNRESTRICTED_EXCHANGE.md). The conditional measures are on the remaining free links. As usual $P$ is polynomial in $N$ and independent of $b$ and of all four periods. Only the original joint law is used to average errors.

We may take $s$ above a fixed constant exceeding four times all the local stencil and eligibility radii in [the construction of $B$](WILSON_PATCHED_PRECISION.md#2-a-uniformly-positive-reference-matrix). Otherwise increase the prefactor. Take $C_A$ to be all cells within $\lfloor s/2\rfloor$ of $A$ and $I$ all links in $C_A$ left free by $F$. Condition additionally on the entire exterior. Write $X$ for the principal scaled logs about the canonical lift. The candidate untruncated Gaussian on the real coordinates indexed by $I$ has precision $B_I$ and mean
$$
             -B_I^{-1}\left(\sqrt b\,\ell_I+B_{I,I^c}X_{I^c}\right),  \tag{2}
$$
where the complement includes pinned links in the region. Only the interaction layer of the exterior is used. The uniform spectral bound (2) of the matrix construction applies even outside regular neighborhoods. If $I$ is empty use a point mass.

## 2. Averaged Gaussian approximation of a bounded neighborhood

The mean TV between the **actual** conditional law on $X_I$ given all the complementary data and (2) is at most
$$
                         C P |C_A| b^{-1/5}.                          \tag{3}
$$
Here and below constants in exponents are fixed independently of the requested sets. We give details since a Gaussian approximation to an arbitrarily pinned posterior in the supremum norm would be a much stronger assertion.

Call the complementary data suitable if every output face in the needed enlargement has chord at most $P b^{-1/2+1/100}$, and all fixed logs there have $|X_e|\le P b^{1/100}$, with the polynomials chosen in [the primitive estimates (3)](WILSON_UNRESTRICTED_MARKS.md#4-a-local-implication-in-free-coordinates). Failure has probability at most $P|C_A|\exp(-a b^{1/50})$ under their marginal. This event needs to be tested only on the complementary data. In the actual joint sample, failure of $|X_e|\le b^{1/20}$ anywhere in $I$ has the same bound after a polynomial increase of the lower threshold on $b$.

On suitable complementary data all required price terms are eligible and no diagonal correction is used in the region. The gradient at the lift has component size at most $P b^{-1/2+1/100}$ by the local frames of [the energy proof](WILSON_PINNED_ENERGY.md#2-reference-and-local-comparison). By the polynomial row bound on $B_I^{-1}$, the coordinate means in (2) are at most $P b^{1/100}$ and the variances at most $P$. Thus also under the Gaussian the probability of violating $|X_e|\le b^{1/20}$ is at most $P|C_A|\exp(-b^{1/20})$ on increasing the polynomial lower bound on $b$. The row bound follows by the geometric inverse series, equally on a principal submatrix.

On the product of the small log balls, compare the unnormalized density to the Gaussian up to a data-dependent constant. The difference in log weights has absolute value at most $P|C_A| b^{-1/2+3/20}$ from the Taylor error, normalizers and Haar, as in [the density construction](WILSON_PATCHED_PRECISION.md#4-exact-decomposition-of-the-density), now without the change $T$. Thus the TV between the two restricted and normalized laws is at most a constant times that bound. Indeed use $e^{2u}-1$ for a log error $u\le1$, and the trivial bound one otherwise. Add the two probabilities of leaving the product, average over the complementary data and use the trivial bound on unsuitable data. This proves (3). No step divides by the probability of a rare global event.

## 3. The mean shift from the exterior

Given $D,D'$ draw the two extra exteriors from their respective conditional laws. On $E_s$ the lift in $A$, the precision $B_I$, the local source $\ell_I$ and all needed blocks of $B$ coincide. The fixed logs in $C_A$ coincide as well. The two Gaussian marginals on $A$ have the same covariance, with smallest eigenvalue at least $1/P$. Only the terms in (2) from the outside layer can alter the mean.

For an $A$ coordinate the absolute row sum of the map from that layer to the mean is at most $P e^{-s/P}$ by the finite-range inverse series, with a deterministic entry envelope $P\exp(-d/P)$ independent of the data. Indeed the layer is at distance at least $\lfloor s/2\rfloor$ and the summation of shells consumes only a fixed fraction of the rate. The entries of each of the two exterior log arrays have $L^1$ norm at most $P$ in their own marginals by [the simultaneous face bound (3)](WILSON_FACE_LAPLACE_ORDER.md#3-consequences-for-the-actual-stack). No integrability under the law conditioned on $E_s$ is needed. The expected sum of the absolute differences of the mean coordinates in $A$, times $\mathbf1_{E_s}$, is therefore at most $P|A|\exp(-s/P)$.

For a Gaussian with covariance at least $I/P$ a translation by $v$ changes TV by at most $\sqrt P\,|v|$: integrate the density derivative along the segment, bounding the first absolute score moment by its standard deviation. Pushing by the exponential coordinate map to group links does not increase TV. Use this estimate and the two copies of (3). Marginalizing the extra exteriors is allowed by convexity. Finally $|C_A|\le C |A|(1+s)^4$, and $s\le100\lceil P_1\log b\rceil$. Therefore $P|C_A|b^{-1/5}\le P'|A|e^{-s/P'}$ after taking a sufficiently large polynomial $P'$, proving (1).

The first-moment bound on the mean shift is what avoids a prefactor increasing with $b$. A uniform worst-case bound on $X_{I^c}$ would instead cost a factor of order $\sqrt b$.

