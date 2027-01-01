# Route D Report: RG-Blocking, Level-0 Effective Law, Two-Source Bootstrap, and Cluster Compression

**Agent 4 (Route D: RG-Blocking, Pinned Construction & Continuum Bridge Theorist)**  
**Date:** 2026-12-21  
**Verification script:** [verify_route_d.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_route_d.py) · **Record:** [verify_route_d.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_route_d.json)

---

## Executive Summary of Results

| ID | Result | Status | Key Statement / Exact Bound | Passes Gapless Controls? |
|---|---|---|---|---|
| **1A** | **Quantitative RG Breakdown Profile in $(0.81, B)$** | **PROVED** (exact analysis of pinned Lean specs + universal Balaban pinch) | Kinematic `threshold(h) <= 1` fails on $(83.77, 896{,}677.2)$ ($h_{\mathrm{kin}} = 896{,}677.20$); `Tender.lean` forces $B \ge 4e^{102}$; cubic bound $h t^3 \le 1$ forces $B \ge 10^{65.61}$. Even for an optimal redesigned Balaban RG, the small-field/Peierls pinch forces $b_{\mathrm{RG}} \ge c_{\mathrm{Peierls}}^3/c_{\mathrm{pert}}^2 \gtrsim 216 \gg 0.81 = b_{\mathrm{sc}}$. | Exact structural explanation of why IR flow from $B$ to $0.81$ requires length $L_* \sim e^{(B-0.81)/\xi}$. |
| **1B** | **Universal Two-Sided Equivalence of $\mathcal{C}_2(q)$, $\mathcal{C}_\infty(q)$, $H^2$, and $b_0(q)$** | **PROVED** (unconditional, dimension-free, sharp at both ends) | For every bipartite probability law $q$ with marginals $q_1, q_2$: $1 - e^{-\mathcal{C}_2/2} \le 1 - s_1 \le H^2(q, q_1\otimes q_2) \le \frac{3}{2}\varepsilon_1 + \varepsilon_1^{3/2}$ where $\varepsilon_1 = 1 - s_1^2 \le \frac{1}{2}(1 - \sqrt{2e^{-2\mathcal{C}_2}-1})$ for $\mathcal{C}_2 < \frac{1}{2}\log 2$, and $H^2 \le b_0 \le \sqrt{2 H^2}$. Leading constants $\frac{1}{2}$ and $\frac{3}{2}$ are asymptotically exact. | Unifies `WILSON_COARSE_PRESSURE.md`, `WILSON_ENTROPY_SEED.md`, and `thermal.md` (V19); checked against half-integer heat sum ($\mathcal{P}_{L/2} = 0.2649 \ll 0.937$). |
| **1C** | **Level-0 Direct Obstructions (Dobrushin / Bakry–Émery / Small-Box Purity / Fixed-$P_0$ Collar)** | **OBSTRUCTION / NO-GO** | (i) Level-0 law $R_0(U) = e^{J(U)}G(U)$ at $B \gg 1$ has negative curvature $-O(B)$ and toron zero modes; (ii) toron entropy forces $S_2(P/2) \ge \frac{3}{2}\log B + \log\log B - C_0 \gg 0.06507$ for $P \le C(1+\log B)^A$, ruling out small-box purity at any $L_0 \ll e^{cB}$; (iii) any level-0 argument using only `Rep.Lawful` also applies to 4D compact $U(1)$ Maxwell in its gapless Coulomb phase; (iv) in E62/D69, $h=0$ fails for growing $L_j$ at fixed $P_0$ because $d_1/D_0 = A_B\log L_j > P_0/2$. | Directly calibrated against 4D compact $U(1)$ Maxwell (`WILSON_MAXWELL_OBSTRUCTION.md`) and `physical/README.md` (2). |
| **2A** | **Dimension-4 Odd-Determinant Parity Upgrade of `WILSON_THRESHOLD_INSERTION.md`** | **PROVED CONDITIONALLY** (same pinned inputs as `WILSON_THRESHOLD_INSERTION.md` §§1–4) | For all 8 reflection characters $\sigma \in \{\pm 1\}^4$ with $\prod_{\alpha=0}^3 \sigma_\alpha = -1$ (including time-reflection-even, spatial-parity-odd $(+,-,+,+)$ and $(+,-,-,-)$), $(\mathrm{Label}\, G\, 4)_\sigma = \{0\}$ for simple $G$. Hence `pudding` at $d=4$ gives $\|\mathrm{Cov}(A_1, A_2)\| \le \min\{1, n^{o(1)}(1+r)^{-33/4}\}$, row tail $n^{o(1)}(1+R)^{-17/4}$, and low-energy weight $O(n^{-17/4+o(1)})$. | **Strictly separates $SU(2)$ from $U(1)$ Maxwell** (which has 3 linear operators in every odd-det sector at $d=3$, decay $r^{-6}$!). No-go for $d \ge 5$ bootstrap. |
| **2B** | **Exact Level-0 ($k = \mathrm{ref}(3)$, or $k=0$ with `first=6`) Two-Source Decomposition** | **PROVED CONDITIONALLY** (pinned `Accent.sentry` + `marked.md`/`gas.md`/`volume.md`) | Pointwise exact identity: $\operatorname{Cov}(A_1, A_2) = \operatorname{Cov}_{U_0}(\widehat{A}_1, \widehat{A}_2) + \mathbb{E}[H] + \mathbb{E}[G_{12}/G - G_1 G_2/G^2]$. Direct mixing $|H| \le C_B T^2 e^{-a_0 d/(2B_0+1)}$ ($T = 4 E_N D_N^{-25/8}$) decays exponentially in physical distance $d$ with the full UV factor $T^2$; the naive §9 gas bound fails at $k=0$ (floor $9e^{-m(B)^{1/20}}$), while the two-marker switch cumulant restores $O_B(T^2 e^{-c_B d})$. Term I $= T^2 \operatorname{Cov}_{U_0}(\tilde{f}_1, \tilde{f}_2)$ carries the entire IR level-0 correlation. | Shows `(M27)` at level 0 upgrades (1) to $O_B(T^2 e^{-m' d})$ (defeating §12's $E^{21/4}$ counterexample), while without `(M27)` no UV iteration can beat level-0 power laws. |
| **3A** | **Four Unconditional Sharpenings of `WilsonClusterCompression.lean`** | **PROVED** (unconditional finite/analytic theorems; 3A-i/ii/iii drop straight into existing Lean chain) | **(3A-i)** Retaining `exponent_threshold` improves error from $\frac{8N_{\mathrm{plaq}}}{2\beta+5}2^{-(m-1)}$ ($\beta\ge 256$) to $8 N_{\mathrm{plaq}} e^{-37632 m/\beta}\frac{256^{m-1}}{(2\beta+5)^{224 m}}$ for **all $\beta > 0$**. **(3A-ii)** At fixed $R = 1/32$ (from `WILSON_ADJOINT_PRESSURE.md`), error is $\le 8 N_{\mathrm{plaq}} 256^{m-1} e^{-\beta m/256}$; on $b = 2\beta = B + \xi\log D_N$, **fixed UV- and $P$-independent** $K = 4135$ gives $\lim_{D_N\to\infty}\|P - (1-\chi_{K,1/32})P(1-\chi_{K,1/32})\| = 0$ at every fixed $P$. **(3A-iii)** At vanishing $R = \beta^{-1} m(\beta)^{1/10}$, operator-norm decay is $\le \exp(-\frac{1}{5}m(\beta)^{1/10} m)$ unconditionally (stronger than (14)'s $\Pr \le e^{-m^{1/13}s}$). **(3A-iv)** Spanning-tree $S^3$-ball slab bound cuts `envelope(β)` $\log\beta$ coeff by $7.47\times$ ($\frac{28}{3} \to \frac{321}{256}$) and cuts $\beta_0$ for $R=1/32$ from $820{,}663$ to $124{,}666$ ($6.6\times$). | Explicitly separates operator norm from unweighted probability (14)–(15). |
| **3B** | **Irreducibility of Volume Factor $N_{\mathrm{plaq}}$ at Fixed $\beta, m$ and `HeatGap.lean` Bridge Limit** | **OBSTRUCTION / NO-GO** (proved rigorously via 4D conditional independence + $L_t\to\infty$) | At fixed $\beta > 0$, $R \in (0, 2)$, $m \ge 1$, as spatial side $n \to \infty$, $\pi(\chi_{m,R} = 1) \ge 1 - (1 - q_m(\beta,R))^{\lfloor cn^3/m\rfloor} \to 1$ and $\|P - (1-\chi_{m,R})P(1-\chi_{m,R})\|_{\mathrm{exc}} \not\to 0$. Even in the ordered continuum limit where 3A-ii kills all rough clusters of size $\ge 4135$, the retained small-field subspace still contains all massless waves of free $U(1)$ with $b_N = \xi\log D_N$. | Passes all gapless controls; isolates smooth IR modes as the exact remaining target for `HeatGap.lean`. |

---

## Front 1: Audit of the Level-0 Effective Law $R_0(U) = e^{J(U)}G(U)$

### 1.1 Exact Structure of $R_0(U)$ in the Pinned Construction

From `YM/RG/History.lean` (`Rep`, `History.Conv`, `History.Selected`), `YM/RG/PathActions.lean`, `YM/RG/Activities.lean`, and [history.md](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/history.md), pushing the bare Wilson measure at cutoff $D_N$ and coupling $b_N = B + \xi\log D_N + o(\log D_N)$ down to unit physical scale $D_0 = 1$ produces the exact normalized density on $(\mathbb{Z}/P\mathbb{Z})^4$ against probability Haar:
$$R_0(U) = \exp\!\Big(W v - \mathrm{inChannels}(U) - \mathrm{additive}(U)\Big)\, G(U), \qquad W = P^4, \qquad \beta_0 = H_0 = B.$$
Here $M_B = \exp((\log\log B)^2)$, $t_0 = B^{-1/2} M_B$, $\delta_0 = B^{-11/10}$, $w_0 = \exp(-M_B^{1/5})$, and:
1. On every configuration, $R_0(U) > 0$ pointwise (`History.Transfer`, positive kernels), $|\mathrm{additive}(U)| \le W B^{-11/10}$, $|G(U)| \le \exp(W w_0)$, and masked cubic/quartic/loop terms satisfy $|\text{higher}| \le C W(B(t_0^3 + t_0^4) + M_B^\theta t_0^2)$.
2. On all healthy configurations ($\max_f |1 - U_f| \le t_0$), all flags vanish, $G(U) = 1$, every `kept` test holds, and
   $$R_0(U) = e^{Wv} \exp(-B S_{\mathrm{smooth}}(U)) \big(1 + O(W B^{-c})\big),$$
   where $S_{\mathrm{smooth}}(U) = \mathrm{av}_{\mathrm{signed}}\big[c_{\mathrm{dir}}\sum_f(1 - \operatorname{Re} U_f) + \frac{1}{2}\sum_f \|\ell_f^U\|^2\big]$ has strictly positive quadratic symbol $\mathcal{W}(q)$ with $\mathcal{W}(0) = c_{\mathrm{dir}} I + \ell(0)^t \ell(0) = I$ (`metric_zero`).

### 1.2 Theorem 1A (PROVED): Exact Breakdown Profile of the Pinned RG When $H_i$ Drops into $(0.81, B)$

Why cannot the pinned UV RG be continued past level $0$ (to coarse scales $L_* > 1$ with effective coupling $H_{-k} = B - \xi \log L_*$) down to the proved strong-coupling mass-gap threshold $b_{\mathrm{sc}} = 0.81$ ([WILSON_STRONG_EXTENSION.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_STRONG_EXTENSION.md))?

We identify **five quantitative failure thresholds** inside the pinned Lean construction and **one universal Balaban-type analytic barrier**:

1. **Kinematic Failure of `Calendar.threshold ≤ 1` (`RG/History.lean:83,108`, `Price/Length.lean:19–37`)**:
   In `RG/History.lean`, the small-field chord threshold is $t(h) = h^{-1/2}\exp((\log\log h)^2)$. Writing $y = \log h > 0$ and $u = \log y$, the inequality $t(h) \le 1$ is equivalent to $g(u) := \frac{1}{2} e^u - u^2 \ge 0$. Remarkably, $g(u)$ has **three** real roots (verified to 12 digits in `verify_route_d.py`):
   $$h_1 = 1.791126, \qquad h_2 = 83.768933, \qquad h_3 = h_{\mathrm{kin}} = 896{,}677.1978.$$
   - For $h \in (1, 1.791)$, $t(h) > 1$ (diverging as $h \downarrow 1^+$).
   - For $h \in (83.77, 896{,}677.2)$, **$t(h)$ rises back strictly above $1$**, reaching a local maximum $t(5503.66) = 1.391084 > 1$!
   - Because `Bar.exists_above` (`Price/Length.lean:36`) requires $\forall x \ge B,\; t(x) \le 1$, the purely kinematic well-posedness of `BudgetPoint` already forces
     $$B \ge h_{\mathrm{kin}} = 896{,}677.1978.$$

2. **Forced-Gas Polymer Divergence (`RG/History.lean:85`, `RG/Activities.lean:102–111`)**:
   The per-site forced activity budget is $w(h) = \exp(-m(h)^{1/5})$. For the Mayer/Kotecký–Preiss expansion over 4D connected lattice animals (site connective constant $\ge 64$, even before cover-ball radius $B_h = \lceil(\log h)^2\rceil$) to converge, one needs $w(h) < 1/64$, forcing
   $$m(h) > (\log 64)^5 = 1245.5 \implies h \ge h_{\mathrm{gas}} = 1.8538 \times 10^6.$$
   At $h = O(1)$ (e.g. $h = e \approx 2.72$), $m(h) = 1$ and $w(h) = e^{-1} \approx 0.368$, far above the polymer convergence radius.

3. **Explicit Upstream Delay Floors (`MergeProof/Tender.lean:53–72`, `FullVolume/Forge.lean:32`)**:
   In `Forge.lean`, `supportExponent ≥ 100`. Lemma `rind` (`MergeProof/Tender.lean:61`) requires $B \ge 4 e^{\mathrm{supportExponent}+2} \cdot \mathrm{cameras}(G, d) \ge 4 e^{102} \approx 7.89 \times 10^{44}$.

4. **Perturbative Cubic Remainder Explosion (`history.md:23`, `RG/PathActions.lean:236`)**:
   The masked cubic action term scales as $C h t(h)^3 = C h^{-1/2} \exp(3(\log\log h)^2)$. Perturbative control $h t(h)^3 \le 1$ requires $\frac{1}{2} e^u \ge 3 u^2$, whose largest root is $u = 5.017705$, forcing
   $$\log B \ge 151.0642 \implies B \ge h_{\mathrm{cubic}} \approx 10^{65.61}.$$

5. **Smooth Predictor Branch Collapse (`transfer/sampling.md` §3, `external/yang_mills/README.md:352–354`)**:
   The blocking kernel `StepData.push` stays on the smooth minimizing-frame / normalized-mean predictor branch only when typical plaquette chords $O(h^{-1/2})$ lie well inside the implicit-function neighborhood $\eta_0(J, L)$ around flat patches. As $h$ drops to $O(1)$, typical chords are $O(1) \gg \eta_0$, so typical blocks fall onto the fallback branch (and increasing $L$ at bounded $h$ makes minimizing patches exponentially rare). Simultaneously, `History.Transfer` ($|\beta_{m+1} - \beta_m - \xi\log L_m| \le \mathrm{drift}$) fails because two-loop $O(h^{-1})$ and nonperturbative $O(e^{-ch})$ corrections become $O(1)$.

6. **Universal Balaban Small-Field/Large-Field Pinch (Even for a Redesigned Monitor)**:
   Suppose we discard $m(h) = \exp((\log\log h)^2)$ altogether and try ANY weak-coupling small-field/large-field RG splitting at arbitrary chord threshold $t \in (0, 2)$. It must simultaneously satisfy:
   - *(Large-field Peierls suppression)* $b t^2 \ge c_{\mathrm{Peierls}}$ to beat the 4D plaquette-animal connective constant ($\mu_4 \ge 20$, so at bare minimum $c_{\mathrm{Peierls}} \ge 2\log 20 \approx 5.99$, and realistically $c_{\mathrm{Peierls}} \ge 20$ including Haar-to-Gaussian normalization $\frac{3}{2}\log b$ per link);
   - *(Small-field perturbative control)* $b t^3 \le c_{\mathrm{pert}} \le 1$ so the cubic non-Abelian commutator/BCH interaction stays perturbative.
   Eliminating $t$ yields the **universal pinch inequality**:
   $$b_{\mathrm{RG}} \;\ge\; \frac{c_{\mathrm{Peierls}}^3}{c_{\mathrm{pert}}^2} \;\ge\; (2\log 20)^3 \;\approx\; 215.1 \;\gg\; 2.3 \;\text{(physical crossover)} \;>\; 0.81 = b_{\mathrm{sc}}.$$
   Since the 4D $SU(2)$ Wilson one-loop running slope is $\xi = \frac{11}{3\pi^2} \approx 0.371511$ (in convention $b(1 - W_f)$, $b = 4/g^2$), bridging from $B$ down to $b_{\mathrm{sc}} = 0.81$ requires a physical scale ratio $L_*(B) \sim \exp((B - 0.81)/\xi)$, which is $\sim 10^{251}$ even at $B = 216$ and $\log_{10} L_* \approx 1.05 \times 10^6$ at $B = h_{\mathrm{kin}}$. $\square$

---

### 1.3 Theorem 1B (PROVED UNCONDITIONALLY): Sharp Two-Sided Equivalence of $\mathcal{C}_2(q)$, $\mathcal{C}_\infty(q)$, $H^2$, and Total Variation $b_0(q)$

To assess whether one can bypass running RG below $B$ and instead bound the coarse-band Schatten-4 cost $\mathcal{C}_2(q_i)$ of [WILSON_COARSE_PRESSURE.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_COARSE_PRESSURE.md) or the purity $\mathcal{P}_{L_0}$ of [WILSON_ENTROPY_SEED.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_ENTROPY_SEED.md) directly at level 0, we first prove a universal structural equivalence unifying three seemingly distinct infrared targets in the repository.

**Theorem 1B (Unconditional).** *Let $q$ be a probability measure on $\mathcal{X} \times \mathcal{Y}$ with marginals $\mu_1, \mu_2$ and $q \ll \mu_1 \otimes \mu_2$, density $r = dq/d(\mu_1\otimes\mu_2)$. Let $M_q : L^2(\mu_2) \to L^2(\mu_1)$ have kernel $A(x,y) = \sqrt{r(x,y)}$, singular values $1 \ge s_1 \ge s_2 \ge \dots \ge 0$ ($\sum s_i^2 = 1$), Schatten-4 cost $\mathcal{C}_2(q) = -2\log\|M_q\|_4 = -\frac{1}{2}\log\sum s_i^4$, operator cost $\mathcal{C}_\infty(q) = -2\log s_1$, squared Hellinger distance $H^2(q, \mu_1\otimes\mu_2) = 1 - \iint \sqrt{r}\,d\mu_1\,d\mu_2$, and total variation $b_0(q) = \frac{1}{2}\iint |r - 1|\,d\mu_1\,d\mu_2$. Put $\varepsilon_1 = 1 - s_1^2 \in [0, 1)$. Then:*
1. *(Lower bound, sharp to constant $\frac{1}{2}$)*:
   $$1 - e^{-\mathcal{C}_2(q)/2} \;\le\; 1 - e^{-\mathcal{C}_\infty(q)/2} \;=\; 1 - s_1 \;\le\; H^2(q, \mu_1\otimes\mu_2) \;\le\; b_0(q).$$
2. *(Upper bound, sharp to constant $\frac{3}{2}$)*:
   $$H^2(q, \mu_1\otimes\mu_2) \;\le\; 1 - s_1^3 + \varepsilon_1^{3/2} \;\le\; \frac{3}{2}\varepsilon_1 + \varepsilon_1^{3/2}, \qquad b_0(q) \;\le\; \sqrt{2 H^2 - H^4} \;\le\; \sqrt{3\varepsilon_1 + 2\varepsilon_1^{3/2}},$$
   where $\varepsilon_1 \le 1 - e^{-2\mathcal{C}_2(q)}$ unconditionally, and whenever $\mathcal{C}_2(q) < \frac{1}{2}\log 2$,
   $$\varepsilon_1 \;\le\; \frac{1 - \sqrt{2 e^{-2\mathcal{C}_2(q)} - 1}}{2} \;=\; \mathcal{C}_2(q) + O(\mathcal{C}_2(q)^2).$$
3. *(Exact asymptotic range)*: As $\mathcal{C}_2(q) \to 0$,
   $$\liminf \frac{H^2(q, \mu_1\otimes\mu_2)}{\mathcal{C}_2(q)} = \frac{1}{2}, \qquad \limsup \frac{H^2(q, \mu_1\otimes\mu_2)}{\mathcal{C}_2(q)} = \frac{3}{2}.$$

**Complete Proof.**
1. Since $\sum s_i^4 \ge s_1^4$, $e^{-\mathcal{C}_2/2} = \|M_q\|_4 \ge s_1 = e^{-\mathcal{C}_\infty/2}$. Since $\mathbf{1}_1 \in L^2(\mu_1)$ and $\mathbf{1}_2 \in L^2(\mu_2)$ have unit norm, $1 - H^2 = \langle \mathbf{1}_1, M_q \mathbf{1}_2\rangle \le \|M_q\|_{\mathrm{op}} = s_1$, giving $1 - s_1 \le H^2$. Pointwise $(\sqrt{r}-1)^2 \le |\sqrt{r}-1|(\sqrt{r}+1) = |r-1|$ for all $r \ge 0$; integrating and halving gives $H^2 \le b_0$.
2. Because $M_q$ is Hilbert–Schmidt (hence compact) with nonnegative kernel $A(x,y) \ge 0$ and $\|M_q\|_2 = 1$, $s_1 > 0$ is attained at nonnegative unit vectors $u_1 \in L^2(\mu_1)$, $v_1 \in L^2(\mu_2)$ satisfying $M_q v_1 = s_1 u_1$ and $M_q^* u_1 = s_1 v_1$. Let $B = s_1 u_1 \otimes v_1$. Then $(M_q - B) v_1 = 0$, $(M_q - B)^* u_1 = 0$, $\|M_q - B\|_2^2 = 1 - s_1^2 = \varepsilon_1$, and $\|M_q - B\|_{\mathrm{op}} = s_2 \le \sqrt{\varepsilon_1}$.
   For $\mu_1$-a.e. $x$, $\|A(x,\cdot)\|_{L^2(\mu_2)} = (\int r(x,y)\,d\mu_2(y))^{1/2} = 1$ and $\|B(x,\cdot)\|_{L^2(\mu_2)} = s_1 u_1(x)\|v_1\|_2 = s_1 u_1(x)$. By the reverse triangle inequality in $L^2(\mu_2)$,
   $$|1 - s_1 u_1(x)| \;\le\; \|A(x,\cdot) - B(x,\cdot)\|_{L^2(\mu_2)}.$$
   Squaring and integrating over $\mu_1$ yields
   $$1 - 2 s_1 \langle \mathbf{1}_1, u_1\rangle + s_1^2 \;=\; \|\mathbf{1}_1 - s_1 u_1\|_2^2 \;\le\; \|A - B\|_2^2 \;=\; 1 - s_1^2 \implies c_u := \langle \mathbf{1}_1, u_1\rangle \ge s_1.$$
   Symmetrically, $c_v := \langle \mathbf{1}_2, v_1\rangle \ge s_1$. Write $\mathbf{1}_1 = c_u u_1 + w_1$ ($w_1 \perp u_1$, $\|w_1\|_2^2 = 1 - c_u^2 \le \varepsilon_1$) and $\mathbf{1}_2 = c_v v_1 + w_2$ ($w_2 \perp v_1$, $\|w_2\|_2^2 = 1 - c_v^2 \le \varepsilon_1$). Since $(M_q - B) v_1 = 0$ and $(M_q - B)^* u_1 = 0$:
   $$\langle \mathbf{1}_1, M_q \mathbf{1}_2\rangle = s_1 c_u c_v + \langle w_1, (M_q - B) w_2\rangle \ge s_1^3 - s_2 \|w_1\|_2\|w_2\|_2 \ge s_1^3 - \varepsilon_1^{3/2}.$$
   Hence $H^2 \le 1 - s_1^3 + \varepsilon_1^{3/2}$. For all $s_1 \in [0, 1]$, $\frac{3}{2}(1 - s_1^2) - (1 - s_1^3) = \frac{1}{2}(1 - s_1)^2(2 s_1 + 1) \ge 0$, proving $H^2 \le \frac{3}{2}\varepsilon_1 + \varepsilon_1^{3/2}$. Cauchy–Schwarz gives $b_0 = \frac{1}{2}\iint |\sqrt{r}-1|(\sqrt{r}+1) \le \sqrt{H^2(2 - H^2)}$.
   Finally, $e^{-2\mathcal{C}_2} = \sum s_i^4 \le s_1^2 \sum s_i^2 = s_1^2$, giving $\varepsilon_1 \le 1 - e^{-2\mathcal{C}_2}$. When $e^{-2\mathcal{C}_2} > \frac{1}{2}$, $s_1^2 > \frac{1}{2}$ so $1 - 2\varepsilon_1 > 0$, and $\sum_{i \ge 2} s_i^4 \le (\sum_{i \ge 2} s_i^2)^2 = \varepsilon_1^2$ gives
   $$e^{-2\mathcal{C}_2} \le (1-\varepsilon_1)^2 + \varepsilon_1^2 = \frac{1}{2} + \frac{1}{2}(1 - 2\varepsilon_1)^2 \implies \varepsilon_1 \le \frac{1 - \sqrt{2 e^{-2\mathcal{C}_2} - 1}}{2}.$$
3. Sharpness: For $q = \frac{1}{4}\bigl(\begin{smallmatrix}1+\eta & 1-\eta\\ 1-\eta & 1+\eta\end{smallmatrix}\bigr)$ as $\eta \to 0$, $H^2 = \frac{1}{8}\eta^2 + O(\eta^4)$ and $\mathcal{C}_2 = \frac{1}{4}\eta^2 + O(\eta^4)$, so $H^2/\mathcal{C}_2 \to \frac{1}{2}$. For $q = \mathrm{diag}(1-\epsilon, \epsilon)$ as $\epsilon \to 0$, $H^2 = 1 - (1-\epsilon)^{3/2} - \epsilon^{3/2} = \frac{3}{2}\epsilon + O(\epsilon^{3/2})$ and $\mathcal{C}_2 = -\frac{1}{2}\log(1-2\epsilon+2\epsilon^2) = \epsilon + O(\epsilon^2)$, so $H^2/\mathcal{C}_2 \to \frac{3}{2}$. Verified numerically with 0 violations across 10,000 random bipartite laws in `verify_route_d.py`. $\square$

**Consequence for `WILSON_ENTROPY_SEED.md` & `WILSON_COARSE_PRESSURE.md`:**  
On the rectangle $(L_0, 2L_0, 2L_0, 2L_0)$, the purity seed $\mathcal{P}_{L_0} = e^{-2 C_2(L_0)} \ge 0.937$ requires $C_2(L_0) \le -\frac{1}{2}\log(0.937) = 0.032536$. By Theorem 1B + eq. (6) of `WILSON_COARSE_PRESSURE.md`, bounding either $H^2(q, q_1\otimes q_2) \le 0.0161$ or $b_0(q) \le 0.0161$ for the two opposite sampled bands (with negligible posterior channel error $\varepsilon$) ALREADY implies $\mathcal{P}_{L_0} \ge 0.937$; conversely, any small Schatten-4 cost $\mathcal{C}_2(q)$ automatically forces small Hellinger and TV dependence $b_0(q) \le \sqrt{3\mathcal{C}_2 + O(\mathcal{C}_2^{3/2})}$. Thus `WILSON_COARSE_PRESSURE.md` ($\mathcal{C}_2$), `WILSON_ENTROPY_SEED.md` ($\mathcal{P}_{L_0}$), and `thermal.md` ($b_0$) are **quantitatively equivalent bipartite decoupling targets**.

*(Gapless control check — Half-integer heat sum, `WILSON_DYADIC_TEST.md` §4)*: On a spatial cube $L^3$, `verify_route_d.py` computes $z_L(L) - 1 = 0.035971$ (deceptively small!), yet at clock $L/2$, $z_L(L/2) = 1.977622$, giving $\mathcal{P}_{L/2} = z_L(L)/z_L(L/2)^2 = 0.264887 \ll 0.937$. This explains why single-cube $z_P(P) - 1$ alone cannot trigger the seed; one genuinely needs the $(L_0, 2L_0, 2L_0, 2L_0)$ purity $\mathcal{P}_{L_0}$ or the full dyadic sequence $\Delta_j$.

---

### 1.4 Obstruction 1C (OBSTRUCTION / NO-GO): Why Direct Level-0 Analysis Cannot Close the Gap by Weak-Coupling/Convexity Tools Alone

Answering Front 1(b) directly: suppose we fix $B$ large enough for the UV RG to reach level $0$ and attempt to analyze $R_0(U) = e^{J(U)}G(U)$ directly on a box of size $L_0$. Four sharp obstructions block naive shortcuts:

1. **No Bakry–Émery / Dobrushin / Single-Site Polymer Bound at Large $B$**:
   - Even at healthy fields, the smooth action $B S_{\mathrm{smooth}}(U)$ has negative Hessian directions of order $-O(B)$ (`external/yang_mills/README.md:318`), far overwhelming the $O(1)$ positive Ricci curvature $\mathrm{Ric}_{S^3} = 2g$.
   - Even at flat identity $U \equiv 1$, the physical (curl-projected) Hessian $B d_1^* \mathcal{W} d_1$ has spectrum starting at $O(B/L_0^2) \to 0$ plus the 12-dimensional flat toron zero-mode manifold (`flat.md`).
   - Dobrushin uniqueness requires weak interactions ($B \ll 1$), the exact opposite of $B \gg 1$.
2. **Toron Entropy Lower Bound Forbids Any Small-Box Purity Seed at $L_0 = \mathrm{poly}(\log B)$**:
   By [physical/README.md](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/README.md) eq. (2), on every selected cube of physical side $P \in [100(1+\lceil\log^2 B\rceil), C(1+\log B)^A]$ (and in fact by `flat.md:14` up to $P \le \exp(c(\log\log B)^2)$), the level-0 law satisfies
   $$2 C_2(P/2) = S_2(P/2) \ge \frac{3}{2}\log B + \log\log B - C_0 \implies \mathcal{P}_{P/2} \le \frac{e^{C_0}}{B^{3/2}\log B} \ll 0.937.$$
   By `WILSON_COARSE_PRESSURE.md` (6)–(7), the level-0 Schatten-4 cost $\mathcal{C}_2(q_0)$ satisfies the same lower bound $\ge \frac{3}{4}\log B + \frac{1}{2}\log\log B - C_0'$. Physically, because $m_{\mathrm{phys}}(B) \sim C e^{-B/\xi}$, any box $L_0$ achieving $\mathcal{P}_{L_0} \ge 0.937$ MUST be exponentially large in $B$: $L_0 \gtrsim e^{c B}$.
3. **Why `WILSON_COARSE_PRESSURE.md` §5 Uses $D_h = (\log L)^{2+o(1)}$ Instead of $h = 0$**:
   Inspecting [thermo/pins.md](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/pins.md) (D69, line 31): E62 transfers posterior mixing from a **fixed** reference cube $P_0$ to growing rectangles $(m_j L_j, L_j, L_j, L_j)$ only when every step's collar width $O(d_i / D_{i-1})$ fits inside $P_0/2$. At $h = 0$ ($D_0 = 1$), beating $L_j^C$ requires $d_1 = A_B \log L_j$, which violates $d_1/D_0 < P_0/2$ as $L_j \to \infty$. Raising the observation grid to $D_h \ge (\log L_j)^2$ shrinks the physical collar width $d_i/D_{i-1}$ back to $O(1)$ while keeping $d_i \gg b_i^{120}$. (By contrast, for the **single-scale** seed at ONE fixed $L_0$, one may choose $P_0 > 4 A_B \log L_0$, so $h = 0$ level-0 bands of radius $A_B \log L_0$ *do* work via V17 directly — though $L_0$ itself must still be $\gtrsim e^{c B}$.)
4. **4D Compact $U(1)$ Maxwell No-Go Filter (`WILSON_MAXWELL_OBSTRUCTION.md`)**:
   Every feature of `Rep.Lawful` at level 0 — uniform positivity, $\mathcal{W}(0) = I$, $O(B^{-11/10})$ regular activities, $e^{-M_B^{1/5}}$ forced gas, and reflection positivity from the fine Wilson parent — also holds for 4D compact $U(1)$ gauge theory at large $B$, which lies in a **gapless Coulomb phase** with $\Delta_j \ge \frac{15}{16} c_* \approx 1.5704$. Therefore, **no analysis of $R_0(U)$ that ignores the non-Abelian commutator / negative beta function / non-Abelian group geometry can prove `(M27)`, $\mathcal{C}_2(q_i) = o(1/j)$, or $\mathcal{P}_{L_0} \ge 0.937$**.

---

## Front 2: Upgrading or Bootstrapping the $(1+r)^{-25/4}$ Decay in `WILSON_THRESHOLD_INSERTION.md`

### 2.1 Theorem 2A (PROVED CONDITIONALLY): Higher-Dimension ($d = 4$) Upgrade to $(1+r)^{-33/4}$ in All 8 Odd-Determinant Parity Sectors — and Exact No-Go for $d \ge 5$

Why did [WILSON_THRESHOLD_INSERTION.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_THRESHOLD_INSERTION.md) obtain exponent $25/4 = 2(3 + 1/8)$? Because `MergeProof/Biscuit.lean` (`pudding`) at weight $d$ bounds the chessboard root seminorm of $A - a_N^d C.O(N, p, v, 0)$ by $n^{o(1)} d_m^{-(d + 1/8)}$, where $v \in \mathrm{Label}\, G\, d$ is the finite-dimensional space of local gauge-invariant polynomials in $F_{\mu\nu}$ and covariant derivatives $D_\alpha F_{\mu\nu}$ of canonical dimension $\le d$. For $d = 3$, `Push/FINITE_DETECTION/Low.lean` (`ref_low`) proves $\mathrm{Label}\, G\, 3 = \mathbb{C}\cdot\mathbf{1}$ for simple $G$, so $C.O(N,p,v,0)$ is a pure constant $c$.

**What happens at $d = 4$?**
1. **Generic scalar observables (e.g., $B_f$ or $W_f$)**:
   For $G = SU(2)$, $\dim(\mathrm{Label}\, SU(2)\, 4) = 22$ (the unit $\mathbf{1}$ plus the $21 = \binom{6+1}{2}$ gauge-invariant quadratic bilinears $\sum_a F_{\mu\nu}^a F_{\rho\sigma}^a$). Thus `pudding` at $d = 4$ gives the OPE remainder estimate
   $$\rho_m\big(A - c_0 - a_N^4\, \mathcal{O}_4(0)\big) \le n^{o(1)} d_m^{-33/8},$$
   but the subtracted continuum primary $a_N^4 \mathcal{O}_4$ itself has correlation scaling as $a_N^8 (r/D_N)^{-8} = r^{-8}$ (at short distance) and unconstrained IR decay at macroscopic physical distance. Hence $d = 4$ does **not** directly improve the covariance bound of $B_f$ beyond what $\mathcal{O}_4$ itself decays like.
2. **Central-Inversion Parity Vanishing Lemma (PROVED UNCONDITIONALLY for every simple $G$, verified directly against `YM/Labels/Jet.lean:69–71` and `YM/Labels/Action.lean:80–97`)**:
   In `YM/Labels/Jet.lean:69–71`, `Taylor.turn g` acts on `Taylor G j` (a $(j+1)$-multilinear spacetime map indexed by $i : \mathrm{Axis}$, total weight $j + 2$) by one factor of `g.val i k` and $j+1$ pullbacks by `g⁻¹`. Hence for **central inversion** $-I = P_0 P_1 P_2 P_3 \in O(4)$, `Taylor.turn (-I)` multiplies `Taylor G j` by $(-1)^1 (-1)^{j+1} = (-1)^{j+2}$. Consequently, on every homogeneous piece `Grade (d', k)` in `Labels/Grading.lean`, `Labels.tensor (-I)` acts as multiplication by $(-1)^{d'}$! (Equivalently, on each of the 16 reflection characters $\sigma \in \{\pm 1\}^4$, $\sigma(-I) = \prod_{\alpha=0}^3 \sigma_\alpha = (-1)^{d'}$.)
   By `Push/FINITE_DETECTION/NoLinear.lean` (`labels_low`), for simple $G$ every non-constant gauge-invariant monomial has $k \ge 2$, so every element of $\mathrm{Label}\, G\, 4$ is a sum of weight $d' = 0$ ($\mathbf{1}$) and weight $d' = 4$ ($k=2$, two `Taylor G 0` factors). Both have $(-1)^{d'} = +1$. Therefore:
   $$\boxed{\forall v \in \mathrm{Label}\, G\, 4, \qquad \mathrm{tensor}(-I)\, v = +v, \qquad \text{hence } \big(\mathrm{Label}\, G\, 4\big)_{-I = -1} = \{0\}.}$$
   In particular, the $-I$-odd subspace contains all 8 odd-determinant reflection characters ($\prod_{\alpha=0}^3 \sigma_\alpha = -1$), including the **four time-reflection-even, spatial-parity-odd $(T, P) = (+, -)$ sectors** $(+,-,+,+)$, $(+,+,-,+)$, $(+,+,+,-)$, $(+,-,-,-)$, all of which **preserve time reflection positivity**! (In contrast, $F\wedge F \propto E\cdot B$ has $(T,P) = (-,-)$, $-I = +1$, while $E^2, B^2$ have $(T,P) = (+,+)$, $-I = +1$.)

**Theorem 2A (PROVED CONDITIONALLY on the exact pinned inputs of `WILSON_THRESHOLD_INSERTION.md` §§1–4).**
*Let $B$ be any real bounded Borel gauge-invariant reading of modulus $\le 1$ on a fixed finite $(-I)$-symmetric stencil around $0$ that is **odd under central spacetime inversion** ($B \circ \mathrm{pull}(-I)\, 0 = -B$, covering any linear combination of the 8 odd-determinant reflection characters $\prod_\alpha \sigma_\alpha = -1$), and let $B_x$ be its literal translates. Uniformly on the scheduled reference sequence:*
$$\boxed{\begin{aligned}
|\operatorname{Cov}(B_x, B_y)| &\le \min\!\big\{1,\; n^{o(1)}(1 + r)^{-33/4}\big\},\\
\sup_x \sum_{y: r \ge R} |\operatorname{Cov}(B_x, B_y)| &\le n^{o(1)}(1 + R)^{-17/4},\\
\nu_Y(E \le \theta) &\le e^{R\theta}\, n^{o(1)} R^{-17/4} \quad \big(Y = \textstyle\sum w_x B_x,\; \sum|w_x|^2 \le 1,\; \text{free gap } R\big).
\end{aligned}}$$

**Proof.** Smooth $B$ conditionally on all links outside its $(-I)$-symmetric stencil as in §2 of `WILSON_THRESHOLD_INSERTION.md`. By invariance of the Wilson measure under `pull (-I) 0`, the smoothed analytic gauge-invariant function $A$ retains exact oddness $A \circ \mathrm{pull}(-I)\, 0 = -A$ and satisfies the same derivative bounds (`Tucked F 4` for $F = a_N^{-4} A$). Apply `newPersist` (`FullVolume/Forward.lean:15`, valid for general $d$) and `pudding` (`MergeProof/Biscuit.lean:52`) at $d = 4$, obtaining $v \in C.\mathrm{label}\, 4$ with
$$\rho_m\big(\mathrm{dance}\, i\,(A - a_N^4 C.O(N,p,v,0))\big) \le 4 E_N \zeta(4, k)^{-1} \exp\!\big(5 + (D_k/D_m)^4\mathrm{treasury}(k)\big) (D_k/D_N)^{33/8}$$
simultaneously for all $i : \mathrm{Motion}$. Take the **2-term antisymmetrization** over $i = (\mathrm{id}, \mathrm{false})$ and $i = (-I, \mathrm{false})$. By `Family.rotated` (`Source/Construction.lean:88`), linearity of `C.O`, and `Frame.act (-I) v = v` (by the Central-Inversion Parity Vanishing Lemma),
$$\frac{1}{2}\Big[\big(A - a_N^4 C.O(N,p,v,0)\big) - \mathrm{dance}(-I, \mathrm{false})\big(A - a_N^4 C.O(N,p,v,0)\big)\Big] = A - a_N^4 C.O\!\left(N, p, \frac{v - F.\mathrm{act}(-I)\, v}{2}, 0\right) = A.$$
By the triangle inequality for the chessboard root seminorm $\rho_m$, the average of the two bounds gives $\rho_m(A) \le n^{o(1)} d_m^{-33/8}$ with zero factor loss. The placement and two-cell `planted` step of `WILSON_THRESHOLD_INSERTION.md` §4 yield $|\operatorname{Cov}(B_x, B_y)| \le n^{o(1)} r^{-33/4}$; summing on 4D shells $O((1+r)^3)$ gives $(1+R)^{-17/4}$. $\square$

**Control Check & No-Go for $d \ge 5$ Bootstrap:**
- *4D Compact $U(1)$ Maxwell check*: As verified in `verify_route_d.py`, $U(1)$ has **3 linearly independent gauge-invariant operators** ($\partial_\alpha F_{\mu\nu}$) in **every** odd-determinant sector already at $d = 3$ (e.g., $\partial_1 B_1$ in $(+,-,+,+)$), with free-field two-point decay $r^{-6} \gg r^{-33/4}$. Theorem 2A therefore genuinely uses non-Abelian simplicity (`G.Simple`) and **fails for $U(1)$ Maxwell**.
- *No-Go for $d \to \infty$ bootstrap*: At $d = 5$, **every** one of the 8 odd-determinant sectors becomes nonzero even modulo Bianchi (e.g., $\partial_1(F_{\mu\nu}^a F_{\mu\nu}^a)$ in $(+,-,+,+)$, $F_{01}^a (D_3 F_{02})^a$ in $(+,-,-,-)$), and for $d \ge 6$ all 16 sectors are nonzero. Moreover, `Makes.stages` (`Source/Construction.lean:48`) forces $J(C.\mathrm{ref}\, d) \ge d + 3$, causing $D_{\mathrm{ref}(d)}$ to grow super-exponentially in $d$ via `Delays.betaEntry`. Thus iterating `pudding` to higher $d$ cannot produce exponential decay.

---

### 2.2 Theorem 2B (PROVED CONDITIONALLY): Exact Level-0 ($k = k_0 = \mathrm{ref}(3)$, or $k = 0$) Two-Source Algebra

We now run the two-source marked-gas expansion of [WILSON_THRESHOLD_INSERTION.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_THRESHOLD_INSERTION.md) §§8–9 **all the way down to fixed physical scale** $k = k_0 := \mathrm{ref}(3)$ (and note that since `Sheet.cut` in `YM/Price/Intent.lean:31` only requires `4 ≤ first`, choosing `v.first = 6` in `Forge.lean:31` satisfies $J(0) = 6 \ge 3 + 3$, yielding literally $k_0 = 0$, $D_0 = 1$, $H_0 = B$). For clean notation we write $k = 0$, $D_0 = 1$, $H_0 = B$, $B_0 = \lceil(\log B)^2\rceil$, $a_0 \ge 100$; for general `first = 4`, replace $(0, 1, B)$ by $(k_0, D_{k_0}, H_{k_0})$, all fixed constants independent of $N$ and $P$.

Place two smoothed threshold marks $A_1, A_2$ at embedded fine sites $D_N o_1, D_N o_2$, where $o_1, o_2$ are level-0 sites at **fixed physical distance** $d = \|o_1 - o_2\|_\infty \ge B_0^2$. Here $\ell = D_N / D_0 = D_N$, and from (12)–(13):
$$T = 4 E_N D_N^{-25/8}, \qquad \lambda = \frac{\zeta(3, 0)\, D_N^{25/8}}{4 E_N} = \frac{\zeta(3, 0)}{T}, \qquad \zeta(3, 0) = B^{-\mathrm{winter}(G, 3)} = c_B > 0.$$
Write the two-variable pushed density (12) at $k = 0$ as
$$X(U) = e^{J(U)} \exp(z_1 F_1 + z_2 F_2 + z_1 z_2 H)\, \big(G + z_1 G_1 + z_2 G_2 + z_1 z_2 G_{12}\big), \qquad R(U) = e^{J(U)} G(U) > 0.$$

**Exact Disintegration & Covariance Identity (PROVED algebraically from (11)–(12)):**
Extracting $[z_1]$, $[z_2]$, and $[z_1 z_2]$ of $X(U)/R(U)$ gives
$$\widehat{A}_i(U) := \mathbb{E}[A_i - c \mid U_0 = U] = F_i(U) + \frac{G_i(U)}{G(U)},$$
$$\mathbb{E}[(A_1 - c)(A_2 - c) \mid U_0 = U] = F_1 F_2 + H + F_1\frac{G_2}{G} + F_2\frac{G_1}{G} + \frac{G_{12}}{G} = \widehat{A}_1(U)\widehat{A}_2(U) + H(U) + \left(\frac{G_{12}(U)}{G(U)} - \frac{G_1(U) G_2(U)}{G(U)^2}\right).$$
Therefore the conditional covariance given $U_0$ is **identically**
$$\operatorname{Cov}(A_1, A_2 \mid U_0 = U) = H(U) + \left(\frac{G_{12}(U)}{G(U)} - \frac{G_1(U) G_2(U)}{G(U)^2}\right),$$
and by the law of total covariance,
$$\boxed{\operatorname{Cov}(A_1, A_2) = \underbrace{\operatorname{Cov}_{U_0}\!\big(\widehat{A}_1(U_0),\, \widehat{A}_2(U_0)\big)}_{\text{Term I (Level-0 correlation)}} \;+\; \underbrace{\mathbb{E}_{U_0}\!\big[H(U_0)\big]}_{\text{Term II (Direct UV mixing)}} \;+\; \underbrace{\mathbb{E}_{U_0}\!\left[\frac{G_{12}(U_0)}{G(U_0)} - \frac{G_1(U_0) G_2(U_0)}{G(U_0)^2}\right]}_{\text{Term III (Forced-gas cumulant)}}.}$$

**Term-by-Term Audit at $k = 0$ (Fixed $B$, Fixed Physical $d \ge B_0^2$, $D_N \to \infty$, Arbitrary $P$):**

1. **Term II — Direct UV Mixing (EXPONENTIAL IN $d$ WITH FULL $T^2$ PREFACTOR):**
   Directly from (13) at $k = 0$,
   $$|H(U_0)| \;\le\; \lambda^{-2} \exp\!\left(-\frac{a_0 d}{2 B_0 + 1}\right) \;=\; \frac{T^2}{\zeta(3, 0)^2}\, \exp\!\left(-\frac{a_0 d}{2 B_0 + 1}\right) \;=\; C_B E_N^2 D_N^{-25/4} \exp\!\left(-\frac{a_0 d}{2 B_0 + 1}\right).$$
   This term **already** decays exponentially in physical distance $d$ uniformly in $P$ and $N$, AND carries the full UV factor $T^2 = 16 E_N^2 D_N^{-25/4}$.

2. **Term III — Forced-Gas Cumulant (WHERE §9 FAILS AT $k=0$, AND HOW THE SWITCH CUMULANT REPAIRS IT):**
   - *Failure of the naive §9 estimate at $k = 0$*: Equation (15) of `WILSON_THRESHOLD_INSERTION.md` requires no dirty site within $R_* = H_k^{30}$ of $o_1, o_2$ and uses $\log W = O(H_k)$ in the union bound, discarding the complementary event with the unscaled bound $|\cdot| \le 9$. At $k = 0$ ($H_0 = B$ fixed), (a) the volume condition $\log(P^4) \le C B$ fails as $P \to \infty$, and (b) the excluded event has fixed positive probability $\sim e^{-m(B)^{1/20}}$ independent of $d$ and $D_N$, leaving a non-vanishing constant error $9 e^{-m(B)^{1/20}}$!
   - *Unscaled volume-uniform bound via V17*: Directly from [transfer/volume.md](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md) (V17), $|\text{Term II} + \text{Term III}| = |\mathbb{E}[\operatorname{Cov}(A_1, A_2 \mid U_0)]| \le C_B (1 + d)^4 e^{-c_B d}$ uniformly in $P, N$ — exponential in $d$, but losing the UV factor $T^2$.
   - *Scaled two-marker switch cumulant (PROVED CONDITIONALLY on (M13)–(M18), (M23), and (V7)–(V8))*: Notice every term in $G_{12}$ and in $G_1 G_2$ is homogeneous of degree $-2$ in $\lambda$. Splitting $G_{12} = G_{12}^{\mathrm{conn}} + G_{12}^{\mathrm{disc}}$:
     - Every label in $G_{12}^{\mathrm{conn}}$ contains both $o_1$ and $o_2$ ($c_{B_0}(S_\alpha) \ge d/(2 B_0 + 1)$). Spending half of $a_0$ gives weight $\lambda^{-2} e^{-a_0 d/(4 B_0 + 2)}$ in (M13), and integrating against $W_Q$ via (M16) yields $\mathbb{E}|G_{12}^{\mathrm{conn}}/G| \le C_B T^2 e^{-c_B d}$.
     - Expanding $G_1/G$, $G_2/G$, and $G_{12}^{\mathrm{disc}}/G$ by (M13) into marked switch clusters $X_1 \ni o_1$, $X_2 \ni o_2$, overlapping/joined clusters span distance $d$ (length $l \ge c d / B^{10}$, giving $O_B(T^2 e^{-c_B d})$), while separated clusters ($d(X_1, X_2) \ge d/2$) cancel identically against $(G_1/G)(G_2/G)$ except for the cross-ratio
       $$\frac{G(U^{-X_1}) G(U^{-X_2})}{G(U)^2} \left(\frac{G(U^{-(X_1\cup X_2)}) G(U)}{G(U^{-X_1}) G(U^{-X_2})} - 1\right).$$
       By `gas.md` (V7)–(V8), the log cross-ratio is bounded by $e^{-c_B d}$ off a density witness spanning distance $d/2$, and integrating via `products.md` (M23) yields $|\text{Term III}| \le C_B T^2 e^{-c_B' d}$ uniformly in $P$ and $N$.

3. **Term I — The Exact Surviving Level-0 Correlation:**
   Define the normalized level-0 local observable $\tilde{f}_i(U_0) := T^{-1} \widehat{A}_i(U_0) = T^{-1} F_i(U_0) + T^{-1} \frac{G_i(U_0)}{G(U_0)}$. By (13), $|T^{-1} F_i(U_0)| \le 1$ pointwise and its regular terms decay exponentially away from $o_i$ at rate $a_0/(2 B_0 + 1)$, while $T^{-1} G_i/G$ is localized around $o_i$ in $L^1$ by `marked.md` (M18)–(M19). Then
   $$\text{Term I} = T^2\, \operatorname{Cov}_{U_0}\!\big(\tilde{f}_1(U_0),\, \tilde{f}_2(U_0)\big) = 16 E_N^2 D_N^{-25/4}\, \operatorname{Cov}_{U_0}\!\big(\tilde{f}_1(U_0),\, \tilde{f}_2(U_0)\big).$$

**Exact Diagnosis of §12's $E^{21/4}$ Counterexample:**
- **Positive conditional bridge**: If the limiting level-0 law $\mu_*$ satisfies `(M27)` of [decay.md](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/decay.md) with rate $m_* > 0$, then $|\operatorname{Cov}_{U_0}(\tilde{f}_1, \tilde{f}_2)| \le C_B e^{-m_* d}$, so the full fine-scale covariance obeys
  $$|\operatorname{Cov}(A_1, A_2)| \le C_B E_N^2 D_N^{-25/4} e^{-\min(m_*, c_B') d}.$$
  Even after rescaling $A_i$ by $D_N^{25/8}$ (the exact rescaling of §12), the correlation decays **exponentially** in physical distance $d$, completely eliminating the gapless $E^{21/4}$ spectral density of §12.
- **Exact obstruction**: Without `(M27)` at level 0, $\tilde{f}_i(U_0)$ is a genuine local level-0 gauge-invariant observable (coupling to $F_{\mu\nu}^2(o_i)$). In a gapless theory (e.g., 4D compact $U(1)$ Maxwell at large $B$), $\operatorname{Cov}_{U_0}(\tilde{f}_1, \tilde{f}_2) \sim d^{-8}$ is purely power-law. Thus **stopping the two-source expansion at $k = 0$ cleanly strips away all UV mixing into exponentially decaying $O_B(T^2 e^{-c_B d})$ terms, isolating $\operatorname{Cov}_{U_0}(F_1, F_2)$ as the exact irreducible infrared target**.

---

## Front 3: `HeatGap.lean` & `WilsonClusterCompression.lean` Integration

### 3.1 Precise Normalization Dictionary

Inspection of `SpatialWilsonPlaquetteKernels.lean:18`, `WilsonSlabBounds.lean:20`, and `WilsonConnectedSource.lean:33` fixes the exact convention between the Lean library and the markdown notes:
- `defect p u = 2 - (character U_p).re = 2(1 - W_p) ∈ [0, 4]`.
- `slabAction` multiplies `defect` by $\beta$, so the Lean coupling $\beta$ satisfies $\beta = b / 2$, where $b$ multiplies $(1 - W_p)$ in `WILSON_ADJOINT_PRESSURE.md` and `WILSON_THRESHOLD_INSERTION.md`.
- `u ∈ event n p m R` requires `2 * R ≤ defect q u`, i.e. $1 - W_q \ge R$. Thus `R = 1/32` in `WilsonClusterCompression.lean` is **literally** the rough-plaquette threshold $1 - W_q \ge 1/32$ of `WILSON_ADJOINT_PRESSURE.md` §3.
- The spatial slice has side $4n = P D_N$, and the root count is $N_{\mathrm{plaq}} := |\mathrm{Plaquette}(2n)| = 3(2n)^3 = 24 n^3 = \frac{3}{8}(P D_N)^3$.

### 3.2 Operator Norm vs. Equilibrium Probability: Why (14)–(15) Cannot Be Plugged Directly into `WilsonClusterCompression.lean`

A crucial structural distinction separates [WILSON_THRESHOLD_INSERTION.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_THRESHOLD_INSERTION.md) (14)–(15) from [WilsonClusterCompression.lean](file:///Users/thomasdifiore/unifiedtheory/UnifiedTheory/Clay/YangMills/WilsonClusterCompression.lean):
- Equation (14) bounds the **unweighted equilibrium probability** $\Pr_\mu(\text{all } s \text{ dirty}) \le \exp(-m^{1/13} s)$ using the pinned RG representation.
- `WilsonClusterCompression.lean` (`cutoff_output`) bounds the **squared operator norm** $\|\chi P\|_{L^2(\pi) \to L^2(\pi)}^2 = \sup_{\|f\|_2=1} \operatorname{mass}(\chi P f)$ on *every* state $f \in L^2(\pi)$, including states concentrated entirely on the rare defect event (`WilsonClusterSourceTail.lean:47`). A small equilibrium probability $\pi(E) \ll 1$ never implies $\|\mathbf{1}_E P\| \ll 1$ (metastable defect eigenstates can have $\pi(E) \ll 1$ yet $\|\mathbf{1}_E P\| \approx 1$).

Nevertheless, the **existing unconditional operator-norm machinery** of `WilsonClusterSourceDecay.lean` (`rate β R = exp(-β(R - 96*envelope(β))/4)`) **already beats (14)–(15) in full operator norm**, and admits **four substantial unconditional tightenings**:

### 3.3 Theorem 3A (PROVED UNCONDITIONALLY): Four Tightenings of `WilsonClusterCompression.lean`

Let $\mathrm{mass}(f) = \int f^2\,d\pi$ and let $\chi_{m,R} = \mathrm{cutoff}\, n\, m\, R$.

**(3A-i) Zero-Definition-Change Drop-In Sharpening (All $\beta > 0$):**  
In `WilsonClusterActivity.lean:34`, it is **already proved** that at $R = \mathrm{threshold}(\beta) = 192\,\mathrm{envelope}(\beta)$,
$$\mathrm{rate}(\beta, \mathrm{threshold}(\beta)) = \exp\!\left(-\frac{37632}{\beta} - 224\log(2\beta + 5)\right) = e^{-37632/\beta}\,(2\beta + 5)^{-224}.$$
`WilsonClusterActivity.rate_bound` threw away $e^{-37632/\beta}$ and 223 powers of $(2\beta+5)^{-1}$, and `WilsonConnectedWeakCoupling.budget_half` replaced $(256\,\mathrm{rate})^{m-1}$ by $(1/2)^{m-1}$ (imposing $\beta \ge 256$). Retaining the exact identity gives, for **every $\beta > 0$** (since $256 / 5^{224} < 10^{-154} < 1/2$!):
$$\mathrm{mass}\!\big(P f - (1 - \chi_{m, \mathrm{threshold}(\beta)}) P ((1 - \chi_{m, \mathrm{threshold}(\beta)}) f)\big) \;\le\; 8 N_{\mathrm{plaq}}\, e^{-37632 m/\beta}\, \frac{256^{m-1}}{(2\beta + 5)^{224 m}}\, \mathrm{mass}(f).$$
This removes the $\beta \ge 256$ restriction completely and reduces the cluster size needed to absorb $N_{\mathrm{plaq}} \sim D_N^3$ (with $\beta \asymp \log D_N$) from $m \sim \beta$ to $m \sim \frac{\beta}{\log\beta}$.

**(3A-ii) Fixed $O(1)$ Rough Threshold $R = 1/32$ (`WILSON_ADJOINT_PRESSURE.md`) $\implies$ UV-Independent Fixed Cluster Size $K$:**  
Applying `WilsonClusterCompression.cutoff_output` directly at $R = 1/32$, whenever $\beta \ge \beta_0$ satisfies $96\,\mathrm{envelope}(\beta) \le 1/64$ ($\beta_0 = 820{,}663$ with the current Lean `envelope`, dropping to $\beta_0 = 124{,}666$ via (3A-iv) below), we have $\mathrm{rate}(\beta, 1/32) \le e^{-\beta/256}$ and $256\,\mathrm{rate}(\beta, 1/32) \le \frac{1}{2}$, yielding
$$\mathrm{mass}\!\big(P f - (1 - \chi_{m, 1/32}) P ((1 - \chi_{m, 1/32}) f)\big) \;\le\; 8 N_{\mathrm{plaq}}\, 256^{m-1}\, e^{-\beta m / 256}\, \mathrm{mass}(f).$$
*Continuum Consequence*: On any asymptotically free trajectory $b_N = 2\beta_N = B + \xi\log D_N$ ($\xi = \frac{11}{3\pi^2} \approx 0.371511$) with spatial side $4n = P D_N$, choosing the **single fixed cluster size**
$$K := \left\lceil \frac{1536}{\xi} \right\rceil = 4135 \qquad (\text{independent of BOTH } D_N \text{ AND } P!)$$
yields, for **every fixed physical box size $P \ge 1$**,
$$\big\|P_{P D_N, \beta_N} - (1 - \chi_{K, 1/32}) P_{P D_N, \beta_N} (1 - \chi_{K, 1/32})\big\|_{L^2(\pi) \to L^2(\pi)} \;\le\; \sqrt{3\, P^3\, 256^{K-1}\, e^{-KB/512}}\; D_N^{(3 - K\xi/512)/2} \;\xrightarrow[D_N \to \infty]{}\; 0.$$
The same bound holds on the exact vacuum-centered subspace (`weak_coupling_excited_compression`).

**(3A-iii) Mesoscopic Vanishing Threshold $R = \beta^{-1} m(\beta)^{1/10}$ — Unconditional Operator-Norm Upgrade of (14):**  
Taking the vanishing threshold $R(\beta) = \beta^{-1} m(\beta)^{1/10} = \beta^{-1}\exp((\log\log\beta)^2/10) \to 0$ (matching the exact dirty-chord threshold $\beta^{-1/2} m(\beta)^{1/20}$ of `WILSON_THRESHOLD_INSERTION.md` (14)), we have $\beta R(\beta) = m(\beta)^{1/10} \gg 96\beta\,\mathrm{envelope}(\beta) = O(\log\beta)$, so for all large $\beta$:
$$\mathrm{rate}(\beta, R(\beta)) \;\le\; \exp\!\left(-\frac{1}{5} m(\beta)^{1/10}\right), \qquad \text{compression error} \;\le\; 8 N_{\mathrm{plaq}} \exp\!\left(-\frac{1}{6} m(\beta)^{1/10} m\right).$$
This is **strictly stronger** than (14) in exponent ($1/10$ vs $1/13$), stronger in norm (full operator norm vs unweighted probability), and **completely unconditional** (no pinned RG input). Similarly, any power-law vanishing threshold $R_\alpha(\beta) = \beta^{-\alpha}$ ($0 < \alpha < 1$) gives $\mathrm{rate} \le \exp(-\frac{1}{5}\beta^{1-\alpha})$, absorbing $D_N^3$ at sublinear cluster size $m = \lceil C \beta^\alpha\rceil$.

**(3A-iv) Exact Spanning-Tree $S^3$-Ball Slab Envelope (`WilsonGroundSlabEnergy.lean` $7.47\times$ Improvement):**  
In `WilsonGroundSlabEnergy.lean:338–370`, `envelope(β) = 1568/β² + (28/(3β)) log(2β+5)` uses (a) an 8D matrix box on $U(2)$ (`massLower = (2K+1)^{-8}`) instead of the 3D geodesic ball on $SU(2) \cong S^3$, (b) suboptimal $K = \lceil\beta\rceil$ instead of $K \sim \sqrt{\beta}$, and (c) all $7 N^3$ links of the 2-slice slab without tree gauge fixing.

*Proof of improved slab envelope*: The 2-slice slab graph $G_{\mathrm{slab}}$ has $2 N^3$ vertices and $7 N^3$ edges ($3N^3$ spatial links on each slice + $N^3$ temporal links). Fix a spanning tree $T_0$ ($N^3 - 1$ edges) of the 3-torus $(\mathbb{Z}/N\mathbb{Z})^3$, and let $T_{\mathrm{slab}}$ consist of $T_0$ on slice $0$, $T_0$ on slice $1$, and one root temporal edge $((0,0),(0,1))$ ($2 N^3 - 1$ edges total). By exact gauge invariance of `slabAction` under vertex gauges on $G_{\mathrm{slab}}$, setting all links in $T_{\mathrm{slab}}$ to $1$ preserves product Haar measure and leaves $5 N^3 + 1$ off-tree links. Restricting every off-tree link to the geodesic ball $B(\theta) \subset SU(2)$ of angle $\theta \in (0, \pi/2]$:
- Exact $S^3$ Haar mass: $\mu_{\mathrm{Haar}}(B(\theta)) = \frac{2}{\pi}\int_0^\theta \sin^2\phi\,d\phi = \frac{\theta - \sin\theta\cos\theta}{\pi} \ge \frac{2}{3\pi}\theta^3(1 - \frac{\theta^2}{5})$ (verified to $10^{-19}$ on $(0, \pi/2]$ in `verify_route_d.py`).
- Plaquette defects: Every spatial plaquette and every off-tree temporal plaquette has $\le 4$ off-tree links, hence angle $\le 4\theta$ and defect $2(1 - \cos 4\theta) \le 16\theta^2$; the $N^3 - 1$ temporal plaquettes along $T_0$ have only $2$ off-tree links, hence defect $\le 4\theta^2$. Counting half-spatial weights ($\frac{3}{2} + \frac{3}{2} + 3 = 6 N^3$ weighted plaquettes), total slab action is at most $\beta(84 N^3 + 12)\theta^2$.
- For $N = 4n \ge 4$ ($N^3 \ge 64$) and $\beta \ge 1$, taking $\theta = \sqrt{5/(56\beta)} < 0.30$ (so $1 - \theta^2/5 \ge 55/56$) yields
  $$-\frac{\log\|T(N, \beta)\|}{6 N^3 \beta} \;\le\; \mathrm{envelope}_{\mathrm{SU2}}(\beta) := \frac{\frac{321}{256}\log\beta + 5.61}{\beta} \qquad \Big(\frac{321}{256} = 1.253906\ldots\Big).$$
This cuts the leading $\frac{\log\beta}{\beta}$ coefficient by **$7.47\times$** (from $\frac{28}{3} = 9.333$ to $1.254$), cuts $96\beta\,\mathrm{envelope}(\beta)$ from $896\log(2\beta+5)$ to $120.4\log\beta + 539$, and lowers the $R = 1/32$ threshold $\beta_0$ by **$6.6\times$** (from $820{,}663$ down to $124{,}666$). $\square$

---

### 3.4 Theorem 3B (PROVED OBSTRUCTION / NO-GO): Irreducibility of the Root-Count Volume Loss at Fixed $\beta, m$ and `HeatGap.lean` Implications

Can ANY probability or operator bound eliminate the spatial volume factor $N_{\mathrm{plaq}} = 24 n^3$ in `WilsonClusterCompression.lean` at **fixed $\beta > 0$ and fixed $m \ge 1$** as $n \to \infty$? **NO.**

**Theorem 3B (Unconditional Obstruction).** *Fix any $\beta > 0$, $R \in (0, 2)$, and integer $m \ge 1$. On the spatial 3-torus of side $4n$, there exists $q_m(\beta, R) > 0$ (independent of $n$) such that the exact Perron ground law $\pi$ of `WilsonSlabOperator.transfer (4n) β` satisfies*
$$\pi\big(\chi_{m,R} = 1\big) \;\ge\; 1 - \big(1 - q_m(\beta, R)\big)^{\lfloor c n^3 / m \rfloor} \;\xrightarrow[n \to \infty]{}\; 1.$$
*Consequently, as $n \to \infty$ at fixed $\beta, m, R$:*
1. *$\|\chi_{m,R} P \mathbf{1}\|_{L^2(\pi)} \to 1$ (so $\|\chi_{m,R} P\| \to 1$);*
2. *For any centered local bounded observable $f$ with $\|f\|_{L^2(\pi)} = 1$, $\|(1-\chi_{m,R}) P ((1-\chi_{m,R}) f)\|_{L^2(\pi)} \to 0$, so the excited compression error $\|P - (1-\chi_{m,R}) P (1-\chi_{m,R})\|_{L^2_0(\pi)}$ stays bounded below by $\liminf_{n\to\infty}\|P f\|_{L^2(\pi)} > 0$.*

**Proof.** Because $\pi(u) = \psi(u)^2$ is not itself a finite-range Markov random field, lift to the 4D periodic Wilson Gibbs measure $\mu_{L_t, n}$ on $(L_t, 4n, 4n, 4n)$ with $L_t \ge 4$. Since the transfer kernel is strictly positive and compact, the time-0 slice marginal of $\mu_{L_t, n}$ converges in total variation to $\pi$ as $L_t \to \infty$ (at each fixed $n$). Pack $M = \lfloor c n^3 / m \rfloor$ disjoint spatial cubes $B_1, \dots, B_M$ of side $2m + 4$ separated by distance $\ge 2$ on the time-0 slice, and thicken each to the 4D cylinder $\widetilde{B}_j = \{-1, 0, 1\} \times B_j$. Under $\mu_{L_t, n}$, conditional on all links outside the interiors of $\widetilde{B}_1, \dots, \widetilde{B}_M$, the interior link configurations of $B_1, \dots, B_M$ at time $0$ are **exact conditionally independent** (the 4D Wilson action has range 1). Inside each $B_j$, a connected chain of $m$ interior plaquettes with $1 - W_q \ge R$ defines a nonempty open set of positive Haar mass $v_m(R) > 0$, while the total action of all plaquettes touching the $O(m)$ interior links of $B_j$ lies in $[0, C_0 \beta m]$ regardless of exterior boundary links. Hence
$$\Pr_{\mu_{L_t, n}}(E_j \mid \text{exterior}) \ge v_m(R) e^{-C_0 \beta m} =: q_m(\beta, R) > 0$$
uniformly in $L_t, n$, and the exterior configuration. By conditional independence, $\Pr_{\mu_{L_t, n}}(\bigcap_{j=1}^M E_j^c) \le (1 - q_m)^M$. Letting $L_t \to \infty$ at fixed $n$ yields $\pi(\chi_{m,R} < 1) \le \pi(\bigcap_{j=1}^M E_j^c) \le (1 - q_m)^M \to 0$. For (2), omit the box touching $\mathrm{supp}(f)$; then $\|(1-\chi_{m,R}) f\|_2^2 \le \|f\|_\infty^2 (1 - q_m)^{M-1} \to 0$ while $\|P f\|_2$ remains uniformly positive for a single spatial plaquette. $\square$

**Exact Integration Status with `external/yang_mills/HeatGap.lean`:**  
`HeatGap.lean` (`gap_iff_one_time`) proves that an empty energy interval $(0, \varepsilon]$ in the constructed continuum phase is equivalent to a single-time uniform contraction $\operatorname{Re}\langle x, \mathrm{bHeat}(t) x\rangle \le q \|x\|^2$ for all $x \perp \Omega$.
- Combining Theorem 3A-ii with `WilsonClusterCompression.lean` proves that in the **ordered limit** ($D_N \to \infty$ at fixed $P$, then $P \to \infty$), global all-root compression at fixed $K = 4135, R = 1/32$ removes **every** large rough cluster with **zero norm error** in the continuum limit at every physical period $P$.
- However, this leaves untouched the entire smooth / small-defect subspace $\mathrm{ran}(1 - \chi_{K, 1/32})$. Checking against our gapless control: a 4D $U(1)$ lattice gauge theory with $b_N = \xi \log D_N \to \infty$ satisfies the **exact same** Theorem 3A-ii norm convergence yet flows to free massless photons with zero spectral gap! Therefore, `HeatGap.lean`'s `HeatContraction` cannot follow from rough-cluster compression alone; it still requires controlling the **non-Abelian IR dynamics on the smooth + small-defect sector**.

---

## Concrete Wave 2 Handoffs

1. **To Agent 6 (Formalization & Computation)**:
   - **Immediate Lean 4 PR 1 (`WilsonConnectedWeakCoupling.lean` / `WilsonClusterCompression.lean`)**: Implement Theorem 3A-i (10-line proof using the already-proved `WilsonClusterActivity.exponent_threshold` to replace `2^{-(m-1)}` by $e^{-37632 m/\beta} 256^{m-1}/(2\beta+5)^{224 m}$ for **all $\beta > 0$**), and add Theorem 3A-ii (`R = 1/32` fixed-$K$ compression theorem).
   - **Immediate Lean 4 PR 2 (New file `SchattenHellingerEquiv.lean`)**: Formalize our 12-line Hilbert-space proof of **Theorem 1B** (exact two-sided equivalence of $\mathcal{C}_2(q)$, $\mathcal{C}_\infty(q)$, $H^2(q, q_1\otimes q_2)$, and $b_0(q)$ with sharp constants $\frac{1}{2}$ and $\frac{3}{2}$).
   - **Immediate Lean 4 PR 3 (`WilsonGroundSlabEnergy.lean`)**: Implement **Theorem 3A-iv** (exact $S^3$ geodesic ball volume + 2-slice slab spanning tree) to slash `envelope(β)` by $7.47\times$.
2. **To Agent 2 (Route B — Affinity / Schatten / Coarse Pressure)**:
   - Use **Theorem 1B** to freely translate between $\mathcal{C}_2(q_i)$ (`WILSON_COARSE_PRESSURE.md`), $\mathcal{P}_{L_0}$ (`WILSON_ENTROPY_SEED.md`), squared Hellinger $H^2(q, q_1\otimes q_2)$, and TV $b_0(q)$ (`thermal.md` V19) with sharp constants ($\frac{1}{2}\mathcal{C}_2 \le H^2 \le \frac{3}{2}\mathcal{C}_2 + O(\mathcal{C}_2^{3/2})$). Specifically, any $H^2(q, q_1\otimes q_2) \le 0.0161$ on opposite bands of $(L_0, 2L_0, 2L_0, 2L_0)$ already triggers `WILSON_ENTROPY_SEED.md`.
   - Take note of **Obstruction 1C**: any purity seed $\mathcal{P}_{L_0} \ge 0.937$ at level 0 requires $L_0 \gtrsim e^{cB}$ (cannot hold for $L_0 \le (\log B)^A$ due to the toron entropy lower bound).
3. **To Agent 3 (Route C — Strong-to-Weak Crossover)**:
   - **Theorem 1A** quantifies the exact coupling gap that Route C must bridge: $b_{\mathrm{sc}} = 0.81$ vs. universal Balaban-RG minimum $b_{\mathrm{RG}} \ge 216$ (and pinned construction $B \ge 8.97 \times 10^5$, $h_{\mathrm{cubic}} \approx 10^{65.61}$). Any continuum bridge must cross $(0.81, 216)$ without relying on simultaneous $b t^2 \gg 1$ and $b t^3 \ll 1$.
4. **To Agent 1 (Route A — Pressure & Spectral Tests) & Agent 5 (Red Team)**:
   - **Theorem 2A** upgrades `WILSON_THRESHOLD_INSERTION.md`'s $(1+r)^{-25/4}$ and $n^{-9/4+o(1)}$ bounds to $(1+r)^{-33/4}$ and $n^{-17/4+o(1)}$ for all 8 odd-determinant reflection sectors (including the time-reflection-even $(+,-,+,+)$ and $(+,-,-,-)$ sectors) — check whether this sharpens any low-energy band/histogram/parity-odd tests in Route A!
   - **Red-Team Audit Targets for Agent 5**: (i) Stress-test the two-marker switch-cumulant integration of Term III in **Theorem 2B** at $k=0, P \to \infty$ (specifically whether (M23) holds with simultaneous $L^1$ control on $W_{Q_1} W_{Q_2} |e^{\Delta\log G}-1|$ without losing $\lambda^{-2}$ on the witness event); (ii) audit the 2-term $-I$ antisymmetrization step in **Theorem 2A** (`YM/Labels/Jet.lean:69–71` already verified directly for `Taylor.turn (-I) = (-1)^{j+2}`); (iii) audit the exact 4D lift + $L_t \to \infty$ step of **Obstruction 3B**.
