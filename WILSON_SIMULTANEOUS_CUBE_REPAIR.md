# Simultaneous fine-field repair in a product of ordinary cubes

28 December 2026 · Conditional argument for review · [Coupled refinement](WILSON_COUPLED_REFINEMENT.md) · [Reversible posterior](WILSON_REVERSIBLE_POSTERIOR_MAP.md) · [Choice of levels](WILSON_REGIONAL_RESAMPLING.md) · [Collar law](WILSON_COLLAR_DECORATION.md)

## 1. Statement and inputs

Use the single-cube hypotheses of [regional resampling](WILSON_REGIONAL_RESAMPLING.md#1-result), including its actual history, normalized representation, mark bounds, local window and posterior estimates and period, schedule and divisibility conditions. The fixed base coefficient there will be denoted $B_{\rm uv}$ here. Use common data, constants and schedules on the copies, with $b_i=B_{\rm uv}+\xi\log D_i$, $D_i$ ticks per physical unit. The hypothesis concerns a periodic cube of physical side $r\ge 64$. Constants below are uniform in the allowed $r$ under the stipulated uniform single-law estimates. This note does **not** establish those inputs.

Let $\nu$ be the product of $j$ independent copies of its fine Wilson probability. Use physical maximum distances on the disjoint union of these tori, infinity between components. Locate outgoing links by their starting sites. Take any finite set of centers with mutual distances at least 2. Write $C(s)$ for their union of radius-$s$ closed cubes. Let $A$ be a deterministic allowed disagreement set. Suppose a subprobability on pairs $(U^\alpha,z^\alpha)$, $\alpha=0,1$, has the two fields equal off $A$, with each branch law at most $e^m \nu\,d\lambda$, where $m\ge1$ and $\lambda$ is a reference probability for an additional record (it may include many uniforms). Dependence between the branches is unrestricted.

For any fixed $0<\epsilon<1/4$ and
$$
                   X\ge X_0+m+j(1+r)^4
$$
we can extend a retained part to new fields $\widehat U^\alpha$ such that
$$
 \begin{aligned}
     \widehat U^\alpha &= U^\alpha &&\text{off } C(0.92),\\
     \widehat U^0&=\widehat U^1 &&\text{on } C(0.60)
                                    \text{ and off } A^{+0.0005},\\
     \mathcal L(\widehat U^\alpha,z^\alpha)&\le
                                  e^{X^{1+\epsilon}}\,\nu\,d\lambda .
 \end{aligned}                                                       \tag{1}
$$
The records $z^\alpha$ are unchanged. The mass lost is at most $e^{-X}$. The extension is by a subprobability kernel on inputs. In particular it can be used on a larger probability space of which these are marginals.

## 2. A common finite sequence of windows

Put $\theta=\epsilon/300$, $k=\lceil10^7/\epsilon\rceil$. Use [the level selection](WILSON_REGIONAL_RESAMPLING.md#2-preparing-a-level-at-which-to-compare-fields) with these exponents, starting at the first $H$ with $D_H\ge X^\theta$ and stopping at the first window endpoint $l$ with $D_l\ge X^3$, or the top $N$. If $H$ is missing or equals $N$, the one-step overshoot gives $D_N\le X^{2\theta}$. Simply copy a common independent donor on $C(3/4)$ and keep the original elsewhere. Both old marginal domination and the reference uniform factor pass through the original-donor product bound. Comparing the donor marginal to the true conditional with the exterior fixed costs at most $\exp(C b_N j r^4 D_N^4)$ by the bare plaquette density. This fits (1), with no discard.

Otherwise the number of windows $q$ is $O(\log X)$,
$$
       D_H\le X^{2\theta},\quad D_l\le X^{3.1},\quad
       c_\theta\log X\le b_h\le C\log X,\quad
       D_{h'}/D_h\le b_h^{k+1}
$$
in the windows $h\to h'$. Hence the total number of sites in **all** cubes, even including the descendants in a window, is at most $e^{C_*b_h}$ with $C_*$ fixed. Every individual side exceeds $b_h^{300}$ and $100d_h$ where $d_h=\lceil b_h^D\rceil$ for the fixed layer exponent of [the exchange](WILSON_LOCAL_EXCHANGE_RULE.md). We take the tolerance in the refinement to be $\tau=10^{-4}$, reducing its stated $1/1000$ if necessary. The same proof uses only that $\tau$ is small compared with $1/8$ and that $\sum_h 1000d_h/D_h<\tau/2$, which holds here.

## 3. Why this costs one tilted bound

Apply [the coupled construction](WILSON_COUPLED_REFINEMENT.md#2-preparing-the-three-sources) from $H$ to $l$ to the disjoint union. We detail the extensions of the single-box estimates.

1. All read radii and pointwise agreement arguments use periodic distance in each component. In place of a containing nonwrapping box we bound by **all** sites. The only uses of that box in the estimates are a count of locations, a bound on the volume of replacement and the region on which to align seeds. Every radius used for local decisions fits in a torus. For global tails count all anchors. There is no seam introduced between different tori.
2. The requested entries in [the alignment](WILSON_WINDOW_SEED_ALIGNMENT.md#4-simultaneous-agreement) can number up to $e^{C_*b_h}$ over the entire collection. Conditional on the original records, the reference hidden laws factor over the cubes. Sum the local log errors before using the bound $e^{-b_h}$. The single-entry errors at the $b_h^2$ buffers are exponentially small in $b_h^2$ divided by a polylogarithm, so this still fits. The two original trajectory bounds cost at most $m+q$ in log separately.
3. In the tilted label bound [(S4)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/splice.md#2-counting-on-a-tilted-pair) the prescribed single-copy mark and cell estimates multiply over independent reference cubes. Choose majority assignments across the **entire list** for each type and apply the marginal domination to that event only once. The paired indicator uniforms are fresh. Thus the factor is $e^M$ for a log budget $M$, not a product of $j$ factors. Connected objects remain in one component. The sums for large groups and large graph components in [the local rule](WILSON_LOCAL_EXCHANGE_RULE.md#2-a-local-graph) use the count $e^{C b_h}$ for their first center including its cube index. All subsequent choices obey the old local counts. This gives the same two discard estimates for the totals $L,J$ over the disjoint union.
4. Use a **single** layer integer for all cubes in each exchange, minimizing the sum of cut counts as there. Averaging applies to their sum. In the [image estimate](WILSON_LOCAL_EXCHANGE_RULE.md#4-density-of-the-retained-image) the log costs on cuts and long groups add. The tail errors sum to less than one since the number of possible anchors, including the cube index, is $e^{C b_h}$ against the superexponential cutoff tails in $b_h$. Record a single symmetric difference of dirty lists with component labels, hence the same inverse count. This proves the fixed-parent image bound with exponent $b_h^{49} M$ for the whole product.

For a passive record, include the respective $z$ variable in $\Gamma_h$ in [the one-branch induction](WILSON_COUPLED_REFINEMENT.md#4-domination-in-the-presence-of-common-choices). Require its $(Z,z)$ marginal to be at most $e^{M_h}$ times the true parent law times $d\lambda$. At the initial replacement the independent donor and the old branch are dominated by the product reference including $d\lambda$. The last forward step gives the same conditional Haar comparison on the replaced parent links. At each window the first exchange uses fresh arrays at the new parents. The next two estimates drop companion restrictions and sum over admitted integers, with all current records held in the majorant until the output is taken. Their fixed-parent bounds integrate against the same passive variable. They do not condition the *actual* original seeds to be fresh given the other branch. The unused kernels in that majorant remain product kernels as in the cited induction. This proves the asserted stronger marginal statement. The discard estimates just integrate out the record.

In particular for input log bound $m$ on grid $l$, use
$$
 \begin{aligned}
  M_H&=X+m+q+1+C b_{H+1} j(1+r)^4 D_H^4,\\
  M_{h'}&=b_h^{200}M_h,\qquad
   \prod_h b_h^{200}\le (C\log X)^{200} X^{620/k}.
 \end{aligned}
$$
The product estimate uses the completed window ratios and allows the last window to be short. Thus $M_l\le X^{1+\epsilon/2}$ for large $X$. The loss is at most $20q e^{-4X}$. On grid $l$ the new fields are unchanged off $C(7/8)$ and agree on $C(5/8)$ and off the $\tau$ enlargement of the grid-$l$ disagreement set. This proves the required statement if $l=N$.

## 4. The two changes of experiment

For $l<N$ use [the two experiments](WILSON_REVERSIBLE_POSTERIOR_MAP.md#1-two-experiments) at physical read radius $\eta_0=10^{-4}$ on each cube, including the complete finest field, the coarse field $Y$ and all uniforms $\omega$. Take the observed cube to contain the full torus. Equivalently use the total site count in the proof of the comparison, summing the same cell errors over the torus with periodic reads. The total variation error on the product is at most
$$
                 \zeta=C j(1+r)^4\exp(-c D_l/b_l^{80}).
$$
Use a common supply of random draws for the two branches in experiment $\mathsf B$ (forward sampling and local disintegration). Each branch separately is realized by its true kernel. Its input domination including $z$ therefore carries over to this full experiment. The $Y,\omega$ records agree off $A^{+\eta_0}$ by locality, with common choices at identical data. By [simultaneous restriction](WILSON_COLLAR_DECORATION.md#3-restricting-two-marginals-simultaneously) lose at most $2e^m\zeta$ and use the marginal bound $e^m$ against experiment $\mathsf A$ times $d\lambda$. On this retained law **the original fine field equals $\Psi_N(Y,\omega)$** on each branch. This use of the full joint comparison avoids assuming pointwise inversion for exceptional records.

Perform §3 on the pair of $Y$ fields with allowed set $A^{+\eta_0}$. Include $(z,\omega)$ in the passive record, with product reference. Replace the uniform entries located in $C(3/4)$ by common fresh independent uniforms, keeping the other entries. This kernel preserves the one-branch product reference. The new uniform arrays agree there and still agree off $A^{+\eta_0}$. Regenerate each fine field by $\Psi_N$. Locality gives the old-field equality off $C(7/8+\eta_0)$, the new agreement on $C(5/8-\eta_0)$ and the inherited agreement off $A^{+(2\eta_0+\tau)}$. These imply (1), also allowing one grid tick of rounding at large $X$.

Finally the one-branch regenerated law with $z$ is at most $e^{M_l}$ times the corresponding $\mathsf A$ marginal times $d\lambda$. Use the reverse total variation comparison and the same restriction to lose at most $2 e^{M_l}\zeta$ and obtain the bound against the true fine product. Since $D_l\ge X^3$ and $b_l=O(\log X)$, the two losses together with $20q e^{-4X}$ are below $e^{-X}$. No operation has changed $z$. Only marginal domination and exact agreement on the retained sublaw are used.

