# Unpinned tests at one fixed resolution

28 December 2026 · Conditional reductions for review · [Polynomial accuracy](WILSON_UNPINNED_HEAT_TEST.md) · [Sampling circuit](WILSON_LOCAL_POSTERIOR_CIRCUIT.md) · [Decision version](WILSON_ALTERNATE_STRIP_EVENTS.md)

## 1. The sparse test

Assume [the two-pair criterion](WILSON_QUARTER_TURN_TEST.md) with the sampled inputs and common auxiliary bare coefficients, including the prescribed uniformity before taking the continuum and large-volume limits. Assume the fixed calendar through level zero and [the posterior estimates with earlier seed variables](WILSON_SEED_CONDITIONING.md) at each step, with their volume bounds. Use admissible $P$ divisible by 16. Let $Y=U_0$ be the actual field at level zero, in units $D_0=1$. In particular the tests below use a fixed number of continuous variables throughout refinement at this $P$.

Write $\ell=\log(2P)$ and take $r=C_0\ell$ with $C_0$ a sufficiently large fixed constant. Choose any integer $q$ divisible by eight with
$$
              6000\ell\le q\le P/(16r).
$$
Read only $q$ disjoint time strips $T_i$ of $Y$, centered at $iP/q$ and of half-width $r$ in physical units, including all spatial locations and links with starting sites there. Write $W=(Y|_{T_i})_{0\le i<q}$. Everything off the strips is **integrated out**, not pinned. A sufficient open inequality on all real $|f(W)|\le1$ is
$$
 \boxed{\displaystyle
       \operatorname{Var}(f)
        \le \frac{q^2}{2^{24}\ell^2}
           \sum_{i=0}^{q-1}\mathbb E\operatorname{Var}
                   (f\mid W_j,\ j\ne i)+P^{-132}.}                 \tag{1}
$$
For example one can take $q=8\lceil 1024\ell\rceil$ and coefficient $4$ in (1). This version asks for $O(P^3\log^2 P)$ coarse links with one complete strip per update. Under the same inputs one can instead use any other **fixed** level of the calendar with a change in $C_0$ and the link count constant.

The conclusion would be a selected physical gap at least $1/(60P)$ for the single sufficiently large $P$ satisfying (1) on the required family. No proof of (1) for the actual law is known here.

## 2. From inputs to fine cuts

Here and below the [whole-torus circuit](WILSON_LOCAL_POSTERIOR_CIRCUIT.md#4-macroscopic-domains) can be taken at level zero with read radius $r/2$, with joint TV error $\delta\le P^{-160}$. To check this at a fixed initial level, take the step lengths of §3 there with $D_0=1$, $d_i=\lfloor c r\sqrt{D_{i-1}}\rfloor$, $c$ small. Each exceeds the required polylogarithmic halos for large $P$ by the calendar ratio bounds. The added physical radii sum to less than $r/2$. At step $i$ the whole-torus cost is bounded by $C(PD_{i-1})^4\exp(-c' rD_{i-1}^{1/4})$ since $b_i^{80}\le C D_{i-1}^{1/4}$. The geometric sum gives the required error by increasing $C_0$. This uses a large read radius and the estimates at every step, without requiring $D_0$ to grow.

Take the $q$ fine cuts at times $\lfloor is/q\rfloor$. The cuts at each quarter are exact. Their joint law can therefore be simulated from $W$ using one independent seed list per strip, at TV error $\delta$, since the relevant arguments lie in the stated strips with slack. Let $\widetilde X$ be this simulated list and $X$ the true one.

Set $C_q=q^2/(2^{24}\ell^2)\ge1$. Inequality (1) holds on the joint input of strips and uniforms with the same coefficient when each update includes its own seed list. Indeed average a reading over all the independent uniforms and decompose it into this average and its residual. The variance and every input update energy split orthogonally because the uniform average commutes with the exterior projections. Apply (1) to the average. For the residual use just the uniform updates at fixed $W$ and the product variance inequality. This argument works also for overlapping update regions covering the uniforms, as in [the prediction comparison](WILSON_BOX_PREDICTION_SANDWICH.md#4-removing-all-the-uniforms-from-a-test).

For the reading $f(\widetilde X)$ every conditional input update energy is at most the energy for the corresponding output coordinate. Indeed the other outputs can all be computed from the other inputs. Taking the optimal squared-loss prediction from that smaller record gives an admissible predictor from the larger record. Each energy and the variance change by at most $4\delta$ on passing to $f(X)$, by expressing each as an infimum of expected losses in $[0,4]$ with predictors clipped to $[-1,1]$. Thus the same inequality holds on $X$ with error
$$
                     P^{-132}+4(1+qC_q)\delta\le P^{-130}.
$$
The true cut marginal has nearest-neighbor factors around the cycle, with the power on an edge equal to its actual tick spacing. Conditional projections for nonneighbors commute. Apply exactly [the heat calculation](WILSON_UNPINNED_HEAT_TEST.md#2-heat-estimates) with $R=2$, the indicated $C_q$, and time distance in cut indices. The two measured sets are now $q/4$ apart. It proves both estimates of [the quarter-turn criterion](WILSON_QUARTER_TURN_TEST.md#1-the-two-tests).

## 3. A whole-field alternative at level zero

Use either of the two grids of [the unpinned heat test](WILSON_UNPINNED_HEAT_TEST.md#1-slabs-or-four-dimensional-cubes), with its $q,w,R,C_q$, now requiring $w\ge16r$. On the **whole** of $Y$ use the same regions with smaller radius $.60w$. If (2) there holds on $Y$ with error $P^{-132}$, it holds on the original fine field at radius $.77w$ with error $P^{-130}$. Indeed assign the independent uniforms to their circuit locations and apply the preceding comparison to the full output, since outside each enlarged region the reading uses no input in the smaller one. The resulting error is at most $P^{-132}+4(1+q^dC_q)\delta$. This proves the same implication without a sparsity restriction on $Y$.

In (1) one can also obtain a sufficient test using the whole-field **sum of single-link updates**. The preceding whole-field comparison with $d=4$ and $q=\lfloor P/(16r)\rfloor$ suffices. Assign each link to a nearest center. Each smaller cube contains at most $C w^4$ assigned links, so the sum of the single-link energies is at most $Cw^4$ times the sum for the smaller cubes, by inclusion of the updated sets. Thus for sufficiently small $c>0$ the whole-field inequality
$$
        \operatorname{Var}(f)
          \le c\frac{P^2}{\ell^8}\sum_e V(\{e\},f)+P^{-132}
$$
is sufficient **instead of** (1) for the gap implication. This argument does not assert that the sparse inequality itself follows. It uses no estimate on the worst long-range conditional dependence of two coarse links.

The [finite rounding proof](WILSON_SLAB_PATCH_DISCRETIZATION.md) applies to the sparse or whole-field variance test, taking the updated union to be the entire tested record. The log density oscillation on cells of diameter $\tau$ per link is bounded by $C b_1 p\tau$ by the last noise score, for $p$ link coordinates. Thus a fixed partition at this $P$ suffices given slack in the error budget. The corresponding label probabilities are still those of the true marginal for each reference and refinement.
