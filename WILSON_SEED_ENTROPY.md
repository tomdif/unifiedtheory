# A local relative entropy estimate for the sampled Wilson history

30 December 2026 (New York) · Conditional analytic proof for review · [Earlier seed observations](WILSON_SEED_CONDITIONING.md) · [Fixed resolution](WILSON_FIXED_RESOLUTION_ENTROPY.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. The single-site estimate

Use the actual joint sampling history under the hypotheses of [the seed exchange](WILSON_SEED_CONDITIONING.md#1-the-conditioning-that-can-be-added) and the [arbitrary-volume comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#1-an-exact-local-comparison-of-the-two-copy-weights). In particular assume the exchange estimate (1) of the former for **any deterministic set of earlier seed sites**. The conclusion below is conditional on those estimates. A total variation estimate for a pair of unconditioned regions alone would be insufficient.

In one step let $U=U_i$, $V=U_{i-1}$, $b=b_i$ and let $Z_x$ be the whole group at coarse site $x$ of the transformed real variables $v$, the tree frames and the site and bond tags. Use the [calendar T1](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md#1-the-calendar-and-the-limits) with sufficiently large base and the volume convention above. Here $\mathcal L_b$ denotes a fixed power of $1+\log b$ times a constant, possibly increasing from use to use. Patch sizes, numbers of local coordinates, and the **logarithms** of the sizes of finite tag lists in a patch are bounded by $C b^C$. We require these scheduling bounds, the forward noise bounds and the coordinate properties specified below. Constants are independent of the torus and of the depth above $i$.

For deterministic $F$ with $x\notin F$, let $H=(V,Z_F)$ and $G=(V|_{x[\ell]},Z_{F\cap x[\ell]})$ for the coarse ball of radius $\ell$ including incident coarse edges. Then
$$
 \boxed{\displaystyle
 I(Z_x;H\mid G)
 =\mathbb E\,D_{\rm KL}(\mathcal L(Z_x\mid H)\,\|\,\mathcal L(Z_x\mid G))
 \le C b^C\exp(-c\ell/b^{80}).}                                   \tag{1}
$$
The proof controls the logarithm at a true draw. Lower bounds on every allowed tag mass or on every conditional density in the real coordinates are unnecessary.

## 2. An integrable bound at the edge of the chart

Use the [tree coordinates T5](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md#3-local-tree-coordinates) and the [affine coordinates T13–14](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/whitening.md#2-a-finite-range-change-of-variables) with the polylogarithmic truncation of the arbitrary-volume comparison on every step. At fixed $V$ the nontree links have the form
$$
 Q_e=\exp(z_e/\sqrt{\beta_i})P(V)_e,\qquad
 z=u_J(V)+S_J(V)v,\qquad |z_e|<\pi\sqrt{\beta_i}.
$$
The Jacobian of the affine transformation is constant in $v$, the rows and columns have range $\mathcal L_b$ and polynomially bounded sums of absolute values, and $\|v\|_\infty\le \mathcal L_b\sqrt b$ on the domain. We use the exact domain and density, including $\operatorname{sinc}^2(|z_e|/\sqrt{\beta_i})$ for each row of three coordinates. The tree frames are independent Haar by gauge invariance including at fixed tags. As in T1, $b/2\le\beta_i\le2b$.

Use as reference $\sigma_x$ a uniform box $[-M_b,M_b]^{k_x}$ for $v_x$ with twice the indicated bound and at least unit spare width, independent probability Haar frames and uniform finite tags. Here $k_x\le C b^C$ and $M_b\le C b^C$. Write $p_x$ for the density of $Z_x$ given $V,Z_{-x}$ against $\sigma_x$. We claim
$$
             \mathbb E|\log p_x(Z_x)|^2\le C b^C.                  \tag{2}
$$

**Local changes before conditioning on tags.** The prior density of $U$ changes by a factor at most $\exp(C b^C m)$ when $m$ links are varied. On the finest grid each link meets six plaquettes. On other grids condition on the inputs and all tags of the last forward noise producing $U$. The output links are independent there with densities between $\exp(-C b_{i+1}^C)$ and $\exp(C b_{i+1}^C)$ against Haar. The ratio bound survives mixing and $b_{i+1}\le C b_i$ in the calendar. Use the [forward generative rule](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/history.md#2-how-the-four-observations-can-be-sampled) and the [last noise bound](WILSON_BLOCKED_LOOP_READINGS.md#4-rounding-on-a-marginal-with-a-long-range-action). The same local comparison holds for changes of tree-fixed nontree links with frames held fixed.

Fix $V,v_{-x}$ and vary $v_x$. Only a list $E_x$ of at most $C b^C$ nontree links can change, taken to be the full column support allowed by the range bound. Temporarily omit from the conditioning a list $T$ of tags. Include all tags at $x$, all tags with likelihoods reading those links, and every descendant of these tags. There are just two stages of tags, first sites and then predictors at bonds. Take deterministic patch enlargements for all these lists. Every retained tag mass is unchanged under the variation and does not depend on the omitted values. The masses of the omitted tags sum to one at each input by summing children first. All output noise factors that could change through either the links or the omitted tags lie in a list of at most $C b^C$ entries, each with the two-sided noise bound. Thus after summing the omitted tags the varying part of the density **apart from the chart factors and domain** has ratio at most $\exp(C b^C)$ between any two allowed choices. This does not require continuity of the prediction or a fixed eligibility set. Work on positive conditioning support throughout.

**Space for variation.** At the draw set
$$
 \delta=\min\left(1,\min_{e\in E_x}
                 \{\pi-|z_e|/\sqrt{\beta_i}\}\right),
$$
with value one for an empty list. On the cube of sup radius $\delta/(C b^C)$ about $v_x$ the angular changes are at most $\delta/2$ by the row bounds. This cube is in the reference box, and all affected rows are inside the logarithm domain. Each of their Haar factors is at least $c\delta^2$ throughout the cube and at most one at its center. The unchanged factors and affine determinant cancel. The reference volume of the cube is at least $(\delta/(C b^C))^{k_x}$ after enlarging constants. Integrating to lower bound the conditional normalizer shows that the density $p_*$ of $v_x$ with $T$ omitted satisfies at the draw
$$
                \log_+ p_*(v_x)\le C b^C(1+\log(1/\delta)).        \tag{3}
$$

For the tail of $\delta$ return to **nontree link variables**, with all step tags marginalized. Given $V$, the other nontree links and frames, the density of any one nontree link against probability Haar is at most $\exp(C b^C)$. Indeed repeat the local change comparison with just that link varied and integrate to normalize against Haar. Tags outside the affected list can be summed after the comparison. The cap of angular radius $r\le1$ at the antipode of $P(V)_e$ has Haar measure at most $C r^3$ by the radial $\sin^2$ factor. A union bound gives
$$
 \mathbb P\{\delta<e^{-t}\}\le \min(1,\exp(C b^C-3t)),\qquad t\ge0 .
$$
Integration of $2t$ times this tail, splitting at $C b^C$, bounds the second moment of $\log(1/\delta)$ by a polynomial in $b$. No conditional independence of the rows of $S_J$ is used.

**Restoring tags.** Let $R$ be the conditioning data when $T$ is omitted, and $D$ the omitted tags outside $x$. Restoring $D$ divides by the conditional probability $\mathbb P(D\mid R)$ evaluated at the actual list. The numerator for all the omitted tags given $R,v_x$ is a probability at most one. Passing to uniform reference on the tags at $x$ costs at most their alphabet size $N_x$. The frames contribute density one. Thus
$$
 \log_+ p_x(Z_x)\le\log_+ p_*(v_x)+\log N_x-\log\mathbb P(D\mid R).
$$
For an alphabet of size $M$, the probability that a sampled conditional mass is below $e^{-t}$ is at most $M e^{-t}$ by summing those masses. Its negative logarithm has second moment at most $C(1+\log M)^2$. This applies even to conditional laws with zeros. Finally any density $p$ against a probability measure satisfies $\mathbb P_p\{p<e^{-t}\}\le e^{-t}$. These facts prove (2).

## 3. From total variation to entropy

For any subobservation of $(V,Z_{-x})$ the conditional density is a conditional average of $p_x$. The positive part of the moment in (2) is bounded by conditional Jensen applied to the convex function $r\mapsto r(\log_+ r)^2$ under $\sigma_x$. The negative part has the same universal bound as above. In particular for conditional densities $p,q$ given $H,G$ and $L=\log(p/q)(Z_x)$,
$$
 \mathbb E L^2\le C b^C,\qquad
 \tau=\mathbb E\,{\rm TV}(p,q)
               =\mathbb E(1-e^{-L})_+ .
$$
The draws almost surely have both densities positive. On $0<L<1$ use $L\le 2(1-e^{-L})$, and $\mathbb P(L\ge1)\le2\tau$. By Cauchy–Schwarz,
$$
    I(Z_x;H\mid G)=\mathbb E L
                 \le 2\tau+\sqrt{2\tau\,\mathbb E L^2}.            \tag{4}
$$
The singleton version of the earlier seed exchange gives $\tau\le C\exp(-c\ell/b^{80})$. Decrease $c$ to obtain (1).

## 4. Several regions in the same step

Take disjoint deterministic seed sets $S_j$ at pairwise distance greater than $2\ell+2$. For each $j$ take a list $V_j$ containing the coarse reads in $S_j[\ell]$. A wanted fine record $T_j$ is reconstructed from $Z_{S_j},V_j$ using the exact finite-range formula. Include its entire read set. Then
$$
 \boxed{\displaystyle
 \mathbb E\,D_{\rm KL}\!\left(
   \mathcal L((T_j)_j\mid V)\ \Big\|\ \prod_j\mathcal L(T_j\mid V_j)
            \right)\le C b^C e^{-c\ell/b^{80}}\sum_j |S_j|.}         \tag{5}
$$
Order all the requested sites deterministically. At each site use the conditional given $G$ from §1, with $F$ all its predecessors. Earlier seeds in $G$ can belong only to the same set. Thus these kernels give a product over sets conditional on $V$, each factor reading just $V_j$. The chain rule for relative entropy charges (1) under the **true** earlier law at each site. Apply data processing to the reconstruction with $V$ retained. For any such product of kernels the cost exceeds that for the true local conditionals by the sum of the expected divergences from each true local conditional to its kernel. This follows by subtracting the log likelihoods. It proves (5).

This bound adds over targets even when the total error greatly exceeds one. Its use across arbitrarily many levels is given in [the fixed-resolution comparison](WILSON_FIXED_RESOLUTION_ENTROPY.md). The [finite checks](scripts/wilson_spatial_entropy.py) include highly unequal tag probabilities and zero cells. They check the numerical inequalities, leaving the sampled history hypotheses as analytic inputs.
