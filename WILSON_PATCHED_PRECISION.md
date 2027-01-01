# A local Gaussian change of variables on unrestricted outputs

27 December 2026 · Proof for review · [Primitive marks](WILSON_UNRESTRICTED_MARKS.md) · [Two-copy exchange](WILSON_UNRESTRICTED_EXCHANGE.md) · [Earlier whitening argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/whitening.md)

## 1. What is being transformed

Use [the actually sampled stack](WILSON_UNRESTRICTED_MARKS.md). In addition to $V$, fix the values of **any deterministic subset** $F$ of integrated free group links in the simultaneous section. The data are $D=(V,U_F)$, and $I$ consists of the other free links. The capital $D$ in this note denotes data, distinct from the scalar denominator $D(t)$ of the pin. Use principal scaled logs $X$ from §4 of the marks proof, also for $F$. We will compare full conditional laws given $D$. The constants are uniform in the subset, and the event estimates use the true marginal of $D$.

The aim is to preserve exact densities but turn every substantial interaction between transformed variables into one either attached to a rare event or carrying a uniformly small residual. In particular we need neither a uniform positive lower bound on the true Hessian for rough $V$, nor a small global background. We give the construction because errors on exceptional observations cannot be estimated by discarding an entire large box. The strategy is related to the [conditional comparison with marked histories](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md). Here the positive finite-range Wilson stack permits a direct implementation.

## 2. A uniformly positive reference matrix

For a price $h$ in $H$ let $x_h$ be its assigned cell. All prices and all elementary incidences of the canonical lift have bounded range. Declare a price eligible if every final plaquette based within a fixed radius $R_0$ of $x_h$ has chord at most $\eta$, an inverse polynomial in $N$. Take $R_0$ larger than all the local comparison radii of [the energy proof](WILSON_PINNED_ENERGY.md#2-reference-and-local-comparison), including their stencils and the paths in the local gauge. For eligible terms compute the first two derivatives in **unscaled** left logs at $\bar U$. Set
$$
 \ell=\sum_{h\ {\rm eligible}}\mathrm dh,\qquad
 B=\sum_{h\ {\rm eligible}}\mathrm d^2h+
                    \sum_{x\ {\rm exceptional}}\Pi_x .              \tag{1}
$$
Here $\Pi_x$ is the orthogonal coordinate projection on the links of $x$. A cell is exceptional if the same smallness test fails within $3R_0$ of it. Increase $R_0$ by fixed factors if necessary. All ineligible terms are kept in the final density, with zero Taylor subtraction.

For a sufficiently small inverse-polynomial $\eta$,
$$
                         P^{-1}I\le B\le PI                          \tag{2}
$$
for **every** output. Indeed the comparison (5) in [the local energy argument](WILSON_PINNED_ENERGY.md#3-subtracting-linear-terms-before-summation), taken at $\bar U$ and at infinitesimal displacements, bounds the negative part of any eligible quadratic form on $z$ by $C\eta\sum_{e\in I_h}|z_e|^2$. For a nonexceptional cell all the prices on its comparison lists are eligible and can be evaluated in a common local frame. Squaring the flat link reconstruction, then linearizing, bounds $\|\Pi_x z\|^2$ by a polynomial times the sum of the positive parts of these forms plus $P\eta$ times the local square sum. The missing cells have their own exact diagonal terms. The lists and stencils have polynomial overlap. Summing, paying for the negative parts and absorbing the error gives (2). The upper bound uses the same local derivative estimates. Nothing in (1) uses the integrated variables, and the test decisions are local in $V$.

## 3. A strictly local forward map

Let $B_I$ be the principal submatrix. It has the same spectral interval. Choose $D_0$ a polynomial upper bound on it, and choose a polynomial $P_0$ sufficiently large. With $m=\lceil P_0\log b\rceil$ set
$$
 T=D_0^{-1/2}\sum_{j=0}^m
    \frac{\binom{2j}{j}}{4^j}(I-B_I/D_0)^j,\qquad
                    X_I=T Z .                                       \tag{3}
$$
The eigenvalues of the parenthesis lie in $[0,1-1/P]$. The geometric tail bounds the difference from $B_I^{-1/2}$ by $P(1-1/P)^m$, using coefficients at most one. This proves invertibility and gives, after increasing $P_0$,
$$
   E=T B_I T-I,\qquad
   \|E\|_{\rm row}\le b^{-8},\quad
   \|T\|_{\rm row}+\|T^{-1}\|_{\rm row}\le P ,                        \tag{4}
$$
with row norm the maximum absolute row sum. To see the row statement, a power of index $j$ has range $C(j+1)$ in final cells. The absolute row sum costs at most $P(1+j)^4$ times its operator norm. Sum the powers for $T$, use the range bound for $E$, and use $T^{-1}=(I+E)^{-1}T B_I$ for the inverse. Powers of $\log b$ in the residual are absorbed by taking the operator tail smaller first. We can increase the lower bound $b\ge P$ throughout.

Only the forward map must be strictly local. On the support of the exact conditional, $\|X\|_\infty\le\pi\sqrt b$ and $\|Z\|_\infty\le P\sqrt b$. Thus
$$
                Z=T B_I X_I-EZ                                     \tag{5}
$$
controls any component of $Z$ by values of $X$ within $C(m+1)$, plus an error at most $P b^{-15/2}$. This also holds for arbitrary pins $F$. The graph distances take into account the locality of the coefficients of each power in $V$. All these radii are bounded by $l=\lceil P_1\log b\rceil$ with a suitable polynomial $P_1$.

## 4. Exact decomposition of the density

Use a deterministic product box $|Z_i|\le P\sqrt b$ large enough for (4), and keep the principal-log ball indicators on $X_I$. As a density in $Z$ the original conditional is a data-dependent constant times
$$
            \prod_i e^{-Z_i^2/2-\lambda_i Z_i}\ \prod_a g_a .         \tag{6}
$$
No estimate on the linear coefficients is needed here. In fact
$$
          \lambda=T\big(\sqrt b\,\ell_I+B_{IF}X_F\big)
$$
is local in the data. The constant includes the determinant of $T$, with no locality requirement. The remaining factors are nonnegative functions on balls of radius at most $l$, reading only $Z$ and data there. They can be grouped by the final cell of their anchor into a single factor per cell, increasing $l$ by a fixed multiple. Here is the exact list before grouping.

1. In each eligible $b h$ subtract the constant, linear and quadratic Taylor terms at $\bar U$ in the scaled variables. Retain the exponential of minus the remainder. For ineligible terms retain the original factor. Include the exponential of the **positive** half-squared scaled coordinates for the exceptional diagonals introduced in (1). The subtractions give the linear terms above, the product Gaussians and the residual quadratic.
2. Retain the factors $\exp(-Z_i(EZ)_i/2)$ of the residual. Keep the Haar Jacobians $(\sin(|X_e|/\sqrt b)/(|X_e|/\sqrt b))^2$ and the principal-ball indicators for every $e\in I$.
3. Keep every normalizer $\chi_b(t)$ as in [the energy model](WILSON_PINNED_ENERGY.md#1-model-and-conclusion), divided by its value at the reference. Constants independent of the variables may always be moved outside. For fixed data outside the principal set choose any measurable representative of the logarithms. Configurations with a cut-locus ambiguity have probability zero under the sampled law.

The formulas for prices and means may be evaluated on exponential links even off the principal supports. There is no signed factorization. Define a flagged site by any of the following local tests:
$$
 \begin{array}{ll}
 \text{a failed eligibility or exceptional cell test at its anchor},\\
 |X_e|>b^{1/20}\ \text{on a prescribed link of the cell},\\
 |Z_i|>b^{1/20}\ \text{on a free component of the cell}.
 \end{array}
$$
On any ball of a grouped factor with no such flags the factor satisfies
$$
                          |\log g_a|\le b^{-1/5}.                    \tag{7}
$$
Indeed (4) gives $|X_e|\le P b^{1/20}$ for the required stencils. All means are regular there and the principal indicators are one. Each classical remainder costs at most $P b^{-1/2+3/20}$ by Taylor, the normalizer changes at most $P b^{-1/2+1/20}$ by the regular derivative bound, the Haar log costs at most $P b^{-1+2/20}$ and the residual uses (4). The number of terms assigned to one cell is at most polynomial. Increase the allowed polynomial lower bound on $b$ to obtain (7).

Conversely, in any actual draw **each flag requires a primitive mark within distance $l$**, increasing $P_1$ if necessary. This follows from [unmarked link control (3)](WILSON_UNRESTRICTED_MARKS.md#4-a-local-implication-in-free-coordinates) and (5), since $P b^{1/100}<b^{1/20}$ after increasing the lower bound. This last implication is used on the originally sampled arrays only. For exchange the flags are tested directly in the $Z$ variables and on fixed data.

