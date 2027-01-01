# Exact local terms for a long window in arbitrarily large volume

27 December 2026 (New York) · Proof for review under the sampled-history assumptions · [Window construction](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/cascade.md) · [Local normalization](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/local.md) · [Exchange with the tails kept](WILSON_SPLIT_PREFIX.md)

## 1. What needs to be exact

Take the [actual sampled four-cubes](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md) of side $S_i=P D_i$ at level $i$, with $b_i=B+\xi\log D_i$, $\xi>0$. We use the stated single-law inputs on this family, including the push identities, local action and noise estimates, mark bounds with their period divisibility, and the [normalization](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/normalization.md), [local extension §§2–4](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/local.md#2-local-values-of-a-gaussian-normalization), and [grouped seed](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/cascade.md) conclusions in their stated ranges. No compatibility between the actions at different periods is asserted. In a window $h<j$ take
$$
     b=b_h,\qquad S_h\ge b^{300},\qquad
                      D_j/D_h\le b^K                                  \tag{1}
$$
for fixed $K\ge1$, with $b$ sufficiently large depending on $K$ and the history data. There is **no upper restriction on $P$**. We use $\mathcal L_b$ for constants bounded by fixed powers of $1+\log b$, which may increase from line to line. The neighborhood metric is the maximum metric in the corresponding grid. Read radii include any endpoint conventions for links.

In (P43)–(P46) write $V=U_h$ and $x$ for the grouped seeds, including restoring frames. The probability given $V$ is a density against product seed reference $\omega$ on the sites of the $h$ grid. Its law for the generated links through $U_j$ and the sampled tags is the true conditional law. We will use the following exact expansion at fixed $V$:
$$
 \log\frac{d\mathbb P_V}{d\omega}(x)
    = C(V)+\sum_a(F_a^*+G_a^*)+\log\mathcal G_j(U_j)
                                                   +\sum_\alpha T_\alpha .
                                                                    \tag{2}
$$
Here $\mathcal G_j$ is the positive total gas. The two local terms and the one-site marks are as in (P44)–(P46). In particular they have read radius at most $b^5$, $|F_a^*|\le b^{-5000}$, $|G_a^*|\le b^{C_K}$, and $G_a^*=0$ if no root mark is within $b^5$ of $a$. The clean-site implication for hybrids of two seed arrays is retained. The last terms have deterministic anchor $a_\alpha$, radius $r_\alpha\ge1$ and bounds $d_\alpha\ge\|T_\alpha\|_\infty$ with
$$
       \sup_a \sum_{a_\alpha=a} d_\alpha
                     e^{r_\alpha/\mathcal L_b}\le e^{-b^{4/3}}.       \tag{3}
$$
The assertion is about the seed reads at fixed $V$. A finite-volume error in the total log density would spoil an exchange against an arbitrarily small reading. A bound on the oscillation of this error when changing one seed, as in [the local window](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/local.md#4-local-windows-without-a-total-side-bound), suffices for some changes of variables, but we need exact cancellation for one of them.

## 2. A compact Gaussian correction

The only term that needs a new local expansion is the compact auxiliary normalization. At a single step let $A=S^2$ be the precision in [the proof of (S18)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/local.md#2-local-values-of-a-gaussian-normalization). It has deterministic polylogarithmic range, polylogarithmic row sums and eigenvalues in $[\mathcal L_b^{-1},\mathcal L_b]$. Each row reads only a polylogarithmic ball of the parameters. There are at most $\mathcal L_b$ real coordinates per site. Use the same product of three-balls of radii comparable to $b^2$ as there. Put
$$
      M_t=(1-t)I+tA,\quad
      C(M)=\mathbb E_{M,\mathrm{compact}} ww^\top,\qquad
      J(M)=C(M)-M^{-1}.
$$
The same constants work for $M_t$ and principal restrictions to any set of sites, with all coordinates at those sites retained. The integration by parts proof of (S18) gives
$$
                       |J(M)_{kl}|\le \mathcal L_b e^{-b^3} .       \tag{4}
$$
Indeed the Gaussian restricted to a symmetric convex product has the coordinate tail bound of (P7). Inserting a smooth cutoff at half a ball radius in the identity for $\mathbb E(Mw)_k w_l$ costs $O(b^4\mathcal L_b e^{-b^4/\mathcal L_b})$. The row bound for the inverse follows by the geometric expansion of $I-M/\Lambda$, with $\Lambda$ a polylogarithmic upper spectral bound, using polynomial volume growth for the support of every power. The proof uses no lower bound on the size of a restriction.

Here is a spatial locality bound as well. Suppose $k,l$ are within one matrix range of the origin and $\Lambda_R$ is the ball of radius $R$ there. For $R$ larger than twice the range,
$$
       |J(M)_{kl}-J(M|_{\Lambda_R})_{kl}|
                       \le C b^4\mathcal L_b e^{-R/\mathcal L_b}.    \tag{5}
$$
Throughout this section cuts of a matrix mean deletion of the couplings between the ball and its complement, keeping the original diagonal entries. Both diagonal blocks enjoy the same lower spectral bound $\mu$.

To verify (5), first replace the hard walls by a sum of smooth convex block potentials, one per three-ball, vanishing on the ball, with Lipschitz gradients. Choose them increasing to infinity outside their balls, for example multiples of a smooth convex increasing function of the excess radius, flat for nonpositive arguments and with derivative eventually constant. Couple the two overdamped Langevin equations with identical Brownian noise of coefficient $\sqrt2$ for $M$ and for its two-block truncation $M^0$. Start each marginal in its equilibrium density proportional to
$$
                   \exp(-w^\top M w/2-\textstyle\sum V_{\rm wall}),
$$
using $M^0$ for the second. The drifts are globally Lipschitz at fixed wall strength. Stationarity follows from the divergence form $\pi^{-1}\operatorname{div}(\pi\nabla)$ of each generator, or the forward equation. In the integrated estimate we will take the hard-wall limit at fixed torus, when each coordinate second moment is bounded by $C b^4$.

Write $X,Y$ for the two solutions and $W$ for the diagonal matrix with weights $e^{-\eta d(x,0)}$ on each site $x$. With $\eta>0$ an inverse polylogarithm sufficiently small, row and column bounds give
$$
     \|W M W^{-1}-M\|\le\mu/2.
$$
In fact each nonzero entry changes by at most its absolute value times $e^{\eta\,{\rm range}}-1$. The weighted contribution from the two wall gradients to dissipation is nonnegative by convexity on each three-ball block, as its three weights agree. The Brownian terms cancel in the difference. With $v=\|W(X-Y)\|$, the pathwise inequality, or its regularization at zero, is
$$
         v'\le -(\mu/2)v+\|W(M-M^0)Y\|.
$$
Integrate and take the $L^2$ norm. The last norm in $L^2$ is time independent by stationarity. Its square is bounded by a polylogarithmic constant times
$$
   \left(\sup_i\mathbb E Y_i^2\right)
           \sum_{x:\,d(x,0)\ge R-{\rm range}} e^{-2\eta d(x,0)} .
$$
The sum is at most $\mathcal L_b e^{-R/\mathcal L_b}$ with an enlarged power, independently of the torus size. The difference of the stationary $kl$ second moments is bounded by the $L^2$ norm of $v$ times a constant times the sum of the two local root second moments, since $W$ at both requested coordinates is bounded below. Send the evolution time to infinity, killing the initial term. Then take the wall strengths to infinity by dominated convergence of the marginal moments in finite dimension. This gives the compact part of (5). With no walls the identical estimate, now with second moments bounded by $1/\mu$, proves the full Gaussian part. Thus (5) holds, without any assertion that independently normalized boxes have the same global Gaussian mass.

## 3. Telescoping local normalizers

Take Lebesgue integrals $\mathcal Z,\mathcal Z_\infty$ over the compact and full domains. Direct differentiation gives
$$
   \log\frac{\mathcal Z(A)}{\mathcal Z_\infty(A)}
     -\log\frac{\mathcal Z(I)}{\mathcal Z_\infty(I)}
              =-\tfrac12\int_0^1 \operatorname{Tr}((A-I)J(M_t))\,dt. \tag{6}
$$
Assign each summand of the trace by its row. For its matrix entry start with a ball of radius three times a fixed upper range bound, then telescope over successively larger integer radii to the whole grid. Each entry at a finite radius is computed with a principal restriction. By (4) and (5) each difference is bounded by
$$
                 \mathcal L_b e^{-b^3/3} e^{-R/\mathcal L_b} ,
$$
using the geometric mean of the two estimates. The initial value uses (4). Multiplying by $A-I$, summing the possible column coordinates per row, integrating and adding the halo for the parameter reads gives an exact expansion with the same exponential radius weight after enlarging $\mathcal L_b$ and with per-anchor budget at most $e^{-b^{5/2}}$. The scalar at $I$ in (6) is harmless. The full Gaussian determinant already has the local expansion in [the one-step construction](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/normalization.md#1-one-step-notation-with-an-explicit-scalar).

Use this expansion for the compact corrections kept out of the truncated sums in the local construction. The rest of the tails omitted from (P46) are the terms of $A_i,J_i,\ell_i$ at original read radii $>b^2$, whose weighted per-anchor sums before truncation are bounded by a fixed power of $b$ by (P31)–(P34). Retain those terms with their signs. A term of original radius $r$ acquires at most radius $C(1+r)+\mathcal L_b$ under pullback to the grouped seeds by [the read cones](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/cascade.md#1-inverse-sampling-in-a-common-choice-of-frames). The number of projected original anchors per root site, summed across the window, is at most $b^{4K}\mathcal L_b$. Thus retaining half of each exponential weight, with appropriate enlargement, gives (3) from
$$
            b^{C_K}\big(e^{-b^2/\mathcal L_b}+e^{-b^{5/2}}\big).
$$
The local construction of $F_a^*,G_a^*$ is unchanged. In particular the small single-link differences of $A_i$ needed in its clipping are supplied by (P35) with [the localized gas test](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/local.md#3-locality-of-the-gas-test-in-p35). The determinant correction was already negligible in those differences. This proves (2)–(3) without a total log error. The remaining gas $\mathcal G_j$ still has to be handled by a two-copy prescription.
