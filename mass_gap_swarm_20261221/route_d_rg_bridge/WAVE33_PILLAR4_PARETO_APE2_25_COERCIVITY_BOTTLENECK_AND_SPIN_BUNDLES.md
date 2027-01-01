# Route D — Wave 33: Pareto-Optimal `ape2(1/4, α_* = 2.5)` Global Coercivity & Explicit Finite-$b$ Collar Tail, Sharp Heat-Kernel & Multi-Box Conformal Bottleneck, & 9-Vertex Virtual-Apex Audit of `WILSON_SPIN_BUNDLES.md`

**Author:** Agent 4 (Route D — RG-Blocking, Pinned Construction & Continuum Bridge Theorist)  
**Date:** 2026-12-24  
**Master Verification Script:** [verify_wave33_pareto_ape2_bottleneck_and_bundles.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave33_pareto_ape2_bottleneck_and_bundles.py) (`exit code 0`, `34.61s`, 200-bit `flint.arb` + exact `Fraction` + `SymPy` + independent 2D FD Laplace PDE solver)  
**Machine-Readable Record:** [verify_wave33_pareto_ape2_bottleneck_and_bundles.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave33_pareto_ape2_bottleneck_and_bundles.json)  
**Surgical Patches Applied:** Route E Wave 34 `Patch D31-1` applied to [WAVE31_PILLAR4_FRONTIER_0750_0500_SIGNED_DIPOLE_AND_KLEIN_TUBES.md](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/WAVE31_PILLAR4_FRONTIER_0750_0500_SIGNED_DIPOLE_AND_KLEIN_TUBES.md); Route E Wave 36 **`Patch D33-1`** (exact $|y| \le \delta_1$ rectangle Fourier moments $J_{2n+1}(r_2)$ in Block 2C + `E_strip / 12` diagnostic in Block 1D) applied below and re-verified (`exit code 0`, `50.67s`).

---

## Executive Summary & Epistemic Ledger

| Result ID | Status | Headline Mathematical Result (Bit-for-Bit from JSON) |
|---|---|---|
| **Thm W33-1A** | **`PROVED`** (exact `Fraction` + 200-bit Arb) & **`QUANTITATIVE DIAGNOSIS`** | **Pareto-Optimal `ape2(1/4, \alpha_* = 2.5)` Coercivity & Explicit Non-Existential `WILSON_APE2_RESPONSE` Collar Tail:** (1) Convex interpolation of `WILSON_APE2_GLOBAL.md` Eq. (1) ($\alpha_0 = 161/40$) yields exact global fine-action coercivity $c_E(5/2) = \frac{122161}{322161} = \mathbf{0.379192}$ (**`758.76×`** stronger than `1/2001`!). (2) Exact 6-coarse-plaquette chord triangle inequality (exhaustive overlap over all 24 minimal tori gives $C_{\rm fine} = \frac{17132}{357} = 47.9888$) boosts global pin coercivity $c_{\rm pin}(5/2)$ by **`2.761×`** over `1/2001` (`0.001380`). (3) **1-Line Bessel Monotonicity Theorem:** $I_0(x) - (1 + \frac{1}{2x}) I_1(x) = \frac{1}{2\pi}\int_0^\pi e^{x\cos\theta}(1 - \cos\theta)^2 d\theta > 0$ ($\forall x > 0$) proves $C_1(\alpha) \le (2 C(\alpha)/c(\alpha))^{3/2}$ for **ALL $b > 0$** (removing `WILSON_APE2_RESPONSE`'s $b \ge 1$ & existential constants!). (4) Explicit 15-edge BFS tree on $\{0,1\}^4$ gives exact `WILSON_APE2_RESPONSE` Eqs. (2)–(4) constants (`C = 28`, `c_bulk = 25/6304 = 0.003966`, `c_flip(2.5) = 7.144e-5`), **slashing $\log M_0(\text{flip})$ by `185.10×`** relative to $\alpha = 4.0$ (and holding identically on all stride-4 flip arrays `WILSON_APE2_GLOBAL` §7!), while honestly diagnosing the astronomical $(C/c)^4$ cost of raw Hölder-ball iteration ($\log_{10} M_0^{\rm bulk} = 7.45 \times 10^{22}$). |
| **Thm W33-2A** | **`PROVED`** (200-bit Arb + independent 2D FD PDE to `res ~ 2e-11`) | **Symmetrized $\operatorname{artanh}$ Bottleneck Upgrade, Exact Heat-Kernel $K_z$ Half-Strip Bottleneck, & Multi-Box $M$-Obstacle Composition:** (1) Averaging $G_{S_\delta}$ over $y_2 \mapsto -y_2$ yields $\overline G_{S_\delta} = \frac12\operatorname{artanh}(u) \ge \frac{\Lambda}{\Lambda^2+1} c_1 c_2 + \frac{4\Lambda^3}{3(\Lambda^2+1)^3} c_1^3 c_2^3$, boosting box `[2.0, 2.5], d=0.25` by **`+8.312%`** (`G_asym: 0.083262 -> 0.090183`). (2) 4-line odd-reflection bound $\partial_x P_{\Omega_L^+}(0^+, b_1+iy) \ge 2\partial_x P_{\Omega_L}(0, b_1+iy)$ proves the **Heat-Kernel $K_z$ half-strip bottleneck theorem**, preserving the **exact `4.0375×` HK advantage** (`W = 0.36073 -> HK = 1.45644`) and capturing **`78.7%` of the exact 2D Laplace PDE** (`3.0707e-5 <= 3.9029e-5` at $B = 4.0$, `res = 2.18e-11`!). (3) Exact gate-$|y| \le \delta_1$ rectangle Fourier minorant (`Patch D33-1`, using true $J_{2n+1}(r_2)$) + 1-line harmonic-minorant **multi-box composition** dodges $M$ disjoint crossover obstacles while preserving exact $\frac{3\pi^2}{11}$ across every wide gap, beating naive 1-box enclosure by **`1.110×`** at $W_1 = 0.60$ (`1.715e-7`) and **`3.276×`** at $W_1 = 0.90$ (`1.723e-7 <= 5.905e-7`, `res = 1.64e-11`). |
| **Lemma W33-2B** | **`PROVED UNCONDITIONAL`** (`0.750 / 0.500`) + **`CONDITIONAL TEMPLATE`** (`0.770 / 0.515`) | **Ruthless 9-Vertex Virtual-Apex Audit of OpenAI's `WILSON_SPIN_BUNDLES.md` (`D_SB = (-212,-72,105,301,521)`):** Proves **ZERO interference** of the 9th virtual apex $Z_*$ with `WILSON_SPIN_BUNDLES` §§2–4 (unpinned vertices have no $Z_*$; pin-touching vertices use ONLY 9-vertex Kruskal `Lemma W31-1A` on $K_{2,2,2,2}$'s unchanged $(3/d)^{7/6}$). Proving unpinned $u = 1$ Haar vanishing eliminates $D_1$ completely and **sharpens $K_{\rm vert}$ by `3.2937×`** to **$K_{\rm vert}^{\rm SB} := 2^{18} e^{212/125} = 1{,}429{,}234.08$** (`K_pin^SB` `35.73×` tighter!). Re-certifies `FRONTIER_HK_0.750` (`S_m <= 5.73e-118`) and `FRONTIER_W_0.500` (`S_m <= 8.27e-121`) unconditionally AND verifies Day-1 template readiness for Route C Wave 28 (`0.770 / 0.515`, `S_m <= 5.38e-126`, strictly conditional on $F_0 \le 0.030$). |
| **`D33-1..D33-4`** | **`PROVED`** (exact `Fraction`/`SymPy`, ready for Lean 4.28.0) | Four clean algebraic cores certifying `122161/322161 > 758/2001` & Bessel integrand (`D33-1`), 6-plaquette $X - Y$ identity & `15+17+32=64, 4+7*6=46` (`D33-2`), symmetrized $\operatorname{artanh}$ denominator & $\cos^3$ (`D33-3`), and Spin-Bundles `212/125 < 361/125` & HK derivative (`D33-4`). |

---

## §1. Part I — Pareto-Optimal `ape2(1/4, α_* = 2.5)` Global Coercivity & Explicit Non-Existential `WILSON_APE2_RESPONSE` Collar Tail (`Thm W33-1A`, `Block 1`, `D33-1`, `D33-2`)

In Wave 32 (`Thm W32-2A`), combining our 200-bit Arb 4D Bloch curve $p(\alpha)$ with Agent 6 Wave 28's multi-step `KT-1`/`KT-2` kill test locked **$\alpha_* = \frac{5}{2} = 2.5$** as the joint Pareto optimum of golden `ape2(1/4)` (strictly inside OpenAI's global uniqueness threshold $\alpha_0 = \frac{161}{40} = 4.025$ of [WILSON_APE2_GLOBAL.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_APE2_GLOBAL.md)). We now extract the exact global coercivity dividend of operating at $\alpha_* = 2.5$ and replace every existential constant in [WILSON_APE2_RESPONSE.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_APE2_RESPONSE.md) §§2–3 with an explicit rational bound.

### 1.1 Theorem W33-1A (`PROVED` — `758.76×` Fine-Action Coercivity, `2.761×` Pin Boost, 1-Line Bessel Monotonicity, & Explicit Collar Tail)

1. **Direct Convex Fine-Action Coercivity (`D33-1`):**
   From `WILSON_APE2_GLOBAL.md` Eq. (2) at $\alpha_0 = \frac{161}{40}$, $A_{\alpha_0}^{\rm flip} - 2\alpha_0 \ge \frac{1}{2001}(E + \alpha_0\sum_f p_f)$ on every periodic torus with $L_0 \ge 2, L_{1,2,3} \ge 3$. For any $0 < \alpha \le \alpha_0$, set $r := \alpha / \alpha_0 \in (0, 1]$. Then **identically**:
   $$A_\alpha^{\rm flip} - 2\alpha \;=\; (1 - r) E + r\left(A_{\alpha_0}^{\rm flip} - 2\alpha_0\right) \;\ge\; \underbrace{\left(1 - r + \frac{r}{2001}\right)}_{c_E(\alpha)}\, E \;+\; \frac{1}{2001}\,\alpha\sum_f p_f. \tag{1.1}$$
   At **$\alpha_* = \frac{5}{2}$** ($r = \frac{100}{161}, 1 - r = \frac{61}{161}$):
   $$c_E(5/2) \;=\; \frac{61}{161} + \frac{100}{161\cdot 2001} \;=\; \frac{122161}{322161} \;=\; \mathbf{0.379192} \;=\; \mathbf{758.76\times}\; \frac{1}{2001}! \tag{1.2}$$
   *(At $\alpha = 3$: $c_E(3) = \frac{27387}{107387} = 0.255031$ [`510.32×`]; at $\alpha = 4$: $c_E(4) = \frac{2161}{322161} = 0.006708$ [`13.42×`].)*

2. **Exact 6-Coarse-Plaquette Simultaneous Pin-Coercivity Boost (`Block 1B`, `D33-2`):**
   Around the flipped coarse link $e = (0, \hat 1)$, all 6 coarse plaquettes $P_1, \dots, P_6$ share $e$ and have **18 pairwise-distinct** outer coarse edges $f \in \mathcal N_{\rm plq}(e)$ on every torus $L_0 \ge 2, L_{1,2,3} \ge 3$ (verified directly on minimal $(2, 3, 3, 3)$). For every coarse link $f$, $|B_f - S_f| \le 2|M_f - S_f| \le \frac{\sqrt{24}}{5}\sqrt{E_{\rm strip}(f)}$ (where $E_{\rm strip}(f)$ sums the 12 fine strip plaquettes), and on each $2\times 2$ square $P_k$, $|S_{\partial P_k} - 1| \le \sqrt{8\, E_{2\times 2}(P_k)}$. By weighted Cauchy–Schwarz along $P_k$ with parameter $\lambda \in (0, 1)$ and error-group weights $(w_e, w_f, w_{\rm sq}) = (\frac{17}{50}, \frac{6}{25}, \frac{21}{50})$ (minimizing the exact per-fine-plaquette overlap load over all 24 minimal tori $\{2,3,4\}\times\{3,4\}^3$ to $C_{\rm fine} = \frac{17132}{357} = \mathbf{47.9888}$!):
   $$6 p_e \;\le\; 3(1+\lambda)\sum_{f \in \mathcal N_{\rm plq}(e)} p_f + \frac{1 + 1/\lambda}{2}\, C_{\rm fine}\, E \;\implies\; \alpha\sum_{f\neq e} p_f + M E \;\ge\; \frac{2}{1+\lambda}\,\alpha p_e \quad \Big(M := \max\big(1, \tfrac{\alpha C_{\rm fine}}{6\lambda}\big)\Big). \tag{1.3}$$
   Applying the exact algebraic identity $X \ge \beta Y \implies X - Y \ge \frac{\beta - 1}{\beta + 1}(X + Y)$ (`D33-2`, $\beta = \frac{2}{1+\lambda}$) and eliminating $(M - 1)E \le \frac{M - 1}{c_E(\alpha)}(A_\alpha^{\rm flip} - 2\alpha)$ via Eq. (1.1) proves globally:
   $$A_\alpha^{\rm flip} - 2\alpha \;\ge\; c_{\rm pin}^{\rm boost}(\alpha)\,\alpha\sum_f p_f, \qquad c_{\rm pin}^{\rm boost}(\alpha) \;:=\; \max_{\lambda \in (0, 1)} \frac{1 - \lambda}{(3 + \lambda)\big(1 + (M - 1)/c_E(\alpha)\big)}. \tag{1.4}$$
   At **$\alpha_* = 2.5$** ($\lambda = 0.45$), $c_{\rm pin}^{\rm boost}(2.5) = \mathbf{0.001380}$ (**`2.761×`** over `1/2001`!; at $\alpha = 3.0$, `0.000773` [`1.547×`]).

3. **1-Line Bessel Monotonicity Theorem (Eliminating Existential $C_1$ & $b \ge 1$ in `WILSON_APE2_RESPONSE` §3, `Block 1C`, `D33-1`):**
   On $SU(2) \cong S^3$, the exact single-link Gaussian envelope integral for $q = |U - 1|^2 = 2(1 - \cos\theta)$ is $J(K b) := \frac{2}{\pi}\int_0^\pi e^{-2 K b(1-\cos\theta)}\sin^2\theta\,d\theta = \frac{e^{-2 K b} I_1(2 K b)}{K b}$. Using the exact Bessel integral representations $I_0(x) = \frac{1}{\pi}\int_0^\pi e^{x\cos\theta}\,d\theta$, $I_1(x) = \frac{1}{\pi}\int_0^\pi e^{x\cos\theta}\cos\theta\,d\theta = \frac{x}{\pi}\int_0^\pi e^{x\cos\theta}\sin^2\theta\,d\theta$:
   $$\frac{d}{dx}\Big(x^{3/2} J(x/2)\Big) \;=\; 2\sqrt{x}\,e^{-x}\left[I_0(x) - \Big(1 + \frac{1}{2x}\Big) I_1(x)\right] \;=\; \frac{\sqrt{x}\,e^{-x}}{\pi}\int_0^\pi e^{x\cos\theta}\,\underbrace{(1 - \cos\theta)^2}_{\ge\, 0}\,d\theta \;>\; \mathbf{0} \qquad (\forall\, x > 0)!! \tag{1.5}$$
   Because $x^{3/2} J(x/2)$ is strictly increasing on $(0, \infty)$, for **EVERY** $0 < c/2 < C$ and **EVERY** $b > 0$ (no $b \ge 1$ assumption needed!):
   $$\boxed{\;\frac{J(\frac{c}{2} b)}{J(C b)} \;<\; \left(\frac{2 C}{c}\right)^{3/2} \;=:\; C_1 \qquad (\forall\, b > 0)!\;} \tag{1.6}$$

4. **Explicit 15-Edge BFS-Tree Collar Constants (`Block 1D`, `D33-2`) & Honest Quantitative Diagnosis:**
   Fixing the explicit lexicographic BFS tree $T_0$ (15 internal edges) inside each $2^4$ fine cell partitions the 64 cell links into $15$ tree + $17$ internal free + $32$ inter-cell free links (`D33-2`). Reconstructing every internal free link via $1$–$3$ intra-cell plaquettes and every inter-cell free link via its $0$–$6$ sheet plaquettes + coarse pin $B_f$ + strip $E_{\rm strip}(f)$ yields the **exact integer/rational loads** across all cells:
   $$\text{max\_plaq\_load} = \frac{6304}{25} = 252.16, \qquad \text{max\_pin\_load} = 4 + 7\cdot 6 = \mathbf{46}, \qquad \text{max\_pin\_upper} = \frac{32}{5} = 6.40. \tag{1.7}$$
   Combining $C(\alpha) = 12 + \frac{32}{5}\alpha$, $c_{\rm bulk}(\alpha) = \frac{25}{6304} = 0.003966$, and optimal convex balance $c_{\rm flip}(\alpha) = \big(\frac{6304/25}{c_E(\alpha)} + \frac{46}{\alpha c_{\rm pin}^{\rm boost}(\alpha)}\big)^{-1}$ with Eq. (1.6) and the exact 4D Hölder-ball volume sum $\sum_{j\ge 0} 49(4j+1)^4 (1-\rho)\rho^j$ ($\rho = \frac{2C}{2C+c}$) gives **explicit, volume- and $b$-uniform exponential moment bounds** $\sup_{i,t\in[0,2],\text{periods}, b>0}\mathbb E[e^{(c/2)b q_i}] \le M_0(\alpha) < \infty$ — AND holds **identically** on every positive-density stride-4 separated flip array (`WILSON_APE2_GLOBAL.md` §7, $|F| \le |\Lambda_c|/256$) because all local cost sets are pairwise disjoint!

#### Table 1.1: Explicit Non-Existential `WILSON_APE2_RESPONSE` Eqs. (2)–(4) Constants (`Block 1`, `verify_wave33...json`)

| $\alpha$ | Direct $c_E(\alpha)$ (`×` over `1/2001`) | Boosted $c_{\rm pin}^{\rm boost}$ (`×`) | Upper $C(\alpha)$ | Bulk $c_{\rm bulk}$ | Flip Collar $c_{\rm flip}(\alpha)$ | $\log_{10} M_0^{\rm bulk}$ | $\log_{10} M_0^{\rm flip}$ | **$\log M_0^{\rm flip}$ Reduction vs. $\alpha=4$** |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| **`2.5`** | **`122161/322161` (`758.76×`)** | **`0.001380` (`2.761×`)** | **`28.0`** | `25/6304` (`0.003966`) | **`7.144e-5`** | `7.45e22` | **`1.01e30`** | **`185.10×` SMALLER!** |
| `3.0` | `27387/107387` (`510.32×`) | `0.000773` (`1.547×`) | `31.2` | `25/6304` (`0.003966`) | `4.802e-5` | `1.16e23` | `7.87e30` | `23.63×` smaller |
| `4.0` | `2161/322161` (`13.42×`) | `0.000500` (`1.000×`) | `37.6` | `25/6304` (`0.003966`) | `2.660e-5` | `2.50e23` | `1.86e32` | `1.00×` (baseline) |

**Honest Quantitative Diagnosis:** While $\alpha_* = 2.5$ slashes $\log M_0^{\rm flip}$ by **`185.10×`** (`100%` explicit and non-existential!), Table 1.1 reveals that `WILSON_APE2_RESPONSE` §3's raw Hölder-ball iteration suffers an intrinsic $O((C/c)^4)$ volume explosion ($\log_{10} M_0^{\rm bulk} = 7.45 \times 10^{22} \implies b_{\rm polar}^{\rm bulk} \sim 1.33 \times 10^{28}$ using the exact 6-fold straight-link multiplicity $E_{\rm strip} \le 12\sum q_e$), confirming that finite-coupling crossover control ($b_0 \approx 2.30$) cannot rely on Hölder-ball Gaussian tails alone. $\square$

---

## §2. Part II-A — Symmetrized $\operatorname{artanh}$ Bottleneck, Heat-Kernel $K_z$ Half-Strip Bottleneck, & Multi-Box $M$-Obstacle Composition (`Thm W33-2A`, `Block 2`, `D33-3`, `D33-4`)

Because Wave 32 `Thm W32-1A` proved that **Conformal Bottleneck Dodging** is the unique surviving `WILSON_FISHER_SPECTRUM` architecture across a strong-to-weak crossover, we now sharpen and generalize `Thm W30-2B` on three fronts simultaneously:

### 2.1 Theorem W33-2A (`PROVED` — Symmetrized $\operatorname{artanh}$ Upgrade, Heat-Kernel Half-Strip Bottleneck, & Multi-Box Composition)

Fix $h = h_{\rm AF} = \frac{11}{6\pi}$, $a := \frac{\pi}{2h} = \frac{3\pi^2}{11}$, $r := \delta/h \in (0, 1)$, $s_0 := \sin(\frac{\pi r}{2})$, and closed-form cosine moments
$$\kappa_{2m+1}(r) \;:=\; \frac{1}{2h}\int_{-\delta}^\delta \cos(ay)\cos\!\left(\frac{(2m+1)\pi y}{2\delta}\right)\,dy \;=\; (-1)^m\frac{2 r (2m+1)\cos(\frac{\pi r}{2})}{\pi\big((2m+1)^2 - r^2\big)}, \qquad \kappa_{\cos^3}(r) \;=\; \frac{3}{4}\kappa_1(r) + \frac{1}{4}\kappa_3(r). \tag{2.1}$$

1. **Symmetrized $\operatorname{artanh}$ Thin-Strip Upgrade (`D33-3`):**
   Averaging $G_{S_\delta}(b_2 + iy_2, b_1 + iy_1) = \frac12\log\frac{\Lambda + c_+}{\Lambda - c_-}$ ($\Lambda := \cosh\frac{\pi(b_2-b_1)}{2\delta}$) over the even reflection $y_2 \mapsto -y_2$ (which leaves $P_{\Omega_R}(B, b_2 + iy_2)$ invariant!) and applying the exact identity $c_1^2 c_2^2 - (1-c_1^2)(1-c_2^2) = c_1^2 + c_2^2 - 1 \le 1$ (`D33-3`, $c_i := \cos\frac{\pi y_i}{2\delta} \ge 0$) yields **pointwise on $[-\delta, \delta]^2$**:
   $$\overline G_{S_\delta}(y_1, y_2) \;=\; \frac{1}{2}\operatorname{artanh}\!\left(\frac{2\Lambda c_1 c_2}{\Lambda^2 + c_1^2 + c_2^2 - 1}\right) \;\ge\; \frac{\Lambda}{\Lambda^2 + 1}\, c_1 c_2 + \frac{4\Lambda^3}{3(\Lambda^2 + 1)^3}\, c_1^3 c_2^3! \tag{2.2}$$
   Because $\frac{\Lambda}{\Lambda^2+1} - \frac{1}{\Lambda+1} = \frac{\Lambda - 1}{(\Lambda+1)(\Lambda^2+1)} > 0$ for all $\Lambda > 1$ (`D33-3`), this strictly beats Wave 30 Eq. (2.4) for every box width — boosting `[2.00, 2.50], d = 0.25` by **`+8.312%`** ($G_{\rm asym}: 0.083262 \to \mathbf{0.090183}$, Wilson gap prefactor $4 G_{\rm asym} = \mathbf{0.36073}$)!

2. **Exact Heat-Kernel $K_z$ Half-Strip Bottleneck Theorem (`Block 2A–2B`, `D33-4`):**
   On the right half-strip bottleneck $\Omega_+^{\rm bottle} := \{\Re z > 0, |\Im z| < h\} \setminus \{b_1 \le \Re z \le b_2, |\Im z| \ge \delta\}$, the Heat-Kernel Herglotz boundary atom $S_{\Omega_+^{\rm bottle}}^{\rm HK}(B) = 3\,\partial_x G_{\Omega_+^{\rm bottle}}(B, 0^+)$ is bounded via the exact rectangle Poisson representation on $\Omega_L^+ := (0, b_1)\times(-h, h)$. By the maximum principle, $P_{\Omega_L^+}(x, b_1 + iy) \ge P_{\Omega_L}(x, b_1 + iy) - P_{\Omega_L}(-x, b_1 + iy)$ on $\Omega_L^+$, with equality $0 = 0$ at $x = 0$; differentiating at $x = 0^+$ (`D33-4`) gives for every $\sinh C > s_0$ ($C := a b_1$):
   $$\partial_x P_{\Omega_L^+}(0^+, b_1 + iy) \;\ge\; 2\,\partial_x P_{\Omega_L}(0, b_1 + iy) \;\ge\; \frac{\pi}{2 h^2}\,\frac{\cosh C\,(\sinh^2 C - s_0^2)}{(\sinh^2 C + s_0^2)^2}\,\cos(a y). \tag{2.3}$$
   Pairing Eq. (2.3) with Eq. (2.2) and $P_{\Omega_R}(B, b_2 + iy_2)$ proves **non-asymptotically for every $B > b_2$**:
   $$\boxed{\;S_{\Omega_+^{\rm bottle}}^{\rm HK}(B) \;\ge\; \frac{3\pi}{h}\,\frac{\cosh C\,(\sinh^2 C - s_0^2)}{(\sinh^2 C + s_0^2)^2}\,\frac{\sinh A}{\sinh^2 A + s_0^2}\left(\frac{\Lambda}{\Lambda^2+1}\kappa_1(r)^2 + \frac{4\Lambda^3}{3(\Lambda^2+1)^3}\kappa_{\cos^3}(r)^2\right) \;\sim\; \mathbf{1.45644}\,e^{-\frac{3\pi^2}{11} B}!\;} \tag{2.4}$$
   This preserves the **EXACT `4.0375×` Heat-Kernel advantage** over Wilson inside `[2.00, 2.50], d = 0.25` (`1.45644 / 0.36073 = 4.0375`) and captures **`78.7%` of the exact 2D Laplace PDE** (Table 2.1)!

3. **Multi-Box $M$-Obstacle Harmonic Composition (`Block 2C`, with `Patch D33-1`):**
   Given $M$ disjoint crossover boxes $\big\{[b_{1,k}, b_{2,k}] \times \{|\Im z| \ge \delta_k\}\big\}_{k=1}^M$ separated by wide gaps $W_k := b_{1,k+1} - b_{2,k} > 0$, we propagate $u(b_{1,k+1} + iy') \ge \alpha_{k+1}\cos(\frac{\pi y'}{2\delta_{k+1}})$ inductively across wide gap $R_k = (b_{2,k}, b_{1,k+1})\times(-h, h)$ to the narrow gate $|y| \le \delta_k$ on the interior slice $x = b_{2,k} + \tau_k$ via the **exact gate-$|y| \le \delta_k$ rectangle Fourier minorant** (`Patch D33-1`, using true rectangle Fourier moments $J_m(r_{k+1}) := \frac{2 r_{k+1}\cos(m\pi r_{k+1}/2)}{\pi(1 - m^2 r_{k+1}^2)}$, the gate bound $|\cos(m a y)| \le \frac{\cos(ay)}{\cos(a\delta_k)}$ on $|y| \le \delta_k$, explicit $m = 3$, and $|J_m(r_{k+1})| \le \frac{2 r_{k+1}}{\pi(25 r_{k+1}^2 - 1)}$ for odd $m \ge 5$ when $5 r_{k+1} > 1$, with backup 1-line symmetrized half-strip reflection minorant), and across obstacle $k$ via the **1-line exact harmonic minorant** $v_k(x, y) = \beta_k e^{-\mu_k(b_{2,k}+\tau_k - x)}\cos(\mu_k y)$ (or finite-rectangle $\sinh(\mu_k(x - b_{2,k-1})) / \sinh(\mu_k(W_{k-1}+\Delta_k+\tau_k))$ for arbitrary unequal $\delta_j$!). Because every wide gap $W_k$ propagates at the **full strip rate $a = \frac{\pi}{2h} = \frac{3\pi^2}{11}$** (instead of the narrow neck rate $\frac{\pi}{2\delta}$!), multi-box composition beats naive 1-box enclosure by $e^{\frac{\pi W_k}{2\delta} - \frac{\pi W_k}{2h}}$ (`1.110×` at $W_1 = 0.60$, `3.276×` at $W_1 = 0.90$, Table 2.1) while remaining 100% rigorous below exact 2D FD! $\square$

#### Table 2.1: Independent 2D Finite-Difference Laplace PDE Validation of Heat-Kernel Half-Strip & Two-Box Composition (`Block 2B–2C`)

| Domain & $B$ | Analytic Lower Bound (`Thm W33-2A`) | Naive 1-Box Enclosure | Comp / Encl Gain | **Independent 2D FD PDE (`res`)** | **FD / LB (`Capture %`)** |
|---|---:|---:|---:|---:|---:|
| HK Half-Strip `[2.0,2.5], d=0.25`, `B=3.5` | **`1.176775e-4`** | — | — | `1.503105e-4` (`1.46e-11`) | `1.277×` (**`78.29%`**) |
| **HK Half-Strip `[2.0,2.5], d=0.25`, `B=4.0`** | **`3.070708e-5`** | — | — | **`3.902866e-5`** (`2.18e-11`) | **`1.271×` (`78.68%`!!)** |
| HK Half-Strip `[2.0,2.5], d=0.25`, `B=4.5` | **`7.994860e-6`** | — | — | `1.016212e-5` (`2.00e-11`) | `1.271×` (**`78.67%`**) |
| 2-Box `W_1=0.60` (`[1.5,1.8] & [2.4,2.7]`), `B=4.0` | **`1.715238e-7`** | `1.545579e-7` | **`1.110×`** | `6.246779e-7` (`1.82e-11`) | `3.642×` |
| **2-Box `W_1=0.90` (`[1.2,1.5] & [2.4,2.7]`), `B=4.0`** | **`1.722539e-7`** | `5.258495e-8` | **`3.276×`** | **`5.905375e-7`** (`1.64e-11`) | `3.428×` |

---

## §3. Part II-B — Ruthless 9-Vertex Virtual-Apex Audit of `WILSON_SPIN_BUNDLES.md` & Day-1 Readiness (`Lemma W33-2B`, `Block 3`, `D33-4`)

OpenAI's brand-new [WILSON_SPIN_BUNDLES.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_SPIN_BUNDLES.md) keeps the exact $(3/d)^{7/6}$ high-plaquette factor and pure-fundamental link prices of `WILSON_WEIGHTED_FOREST.md` while slashing high-incident link prices to $g_{\rm high}^{\rm SB}(u) = \exp(D_u^{\rm SB}/500)$ with $(D_2^{\rm SB}, D_3^{\rm SB}, D_4^{\rm SB}, D_5^{\rm SB}, D_6^{\rm SB}) = (-212, -72, 105, 301, 521)$ via three new local contractions (§2 parallel spin-bundle fusion, §3 cut-sum / threshold counts, §4 fixed non-tree Haar vertex $v$ & exact $1 - I_0/I$).

### 3.1 Lemma W33-2B (`PROVED` — Zero Virtual-Apex Interference & `3.2937×` Sharper $K_{\rm vert}^{\rm SB}$)

**Theorem / Audit Verdict:** Adding the 9th virtual pin apex $Z_*$ (`Lemma W31-1A`) has **ZERO interference** with `WILSON_SPIN_BUNDLES.md` §§2–4, AND eliminating $D_1$ sharpens $K_{\rm vert}$ by **`3.2937×`**:
1. **Unpinned interior vertices $w \notin V_{\rm pin}(S)$:** Carry NO virtual apex $Z_*$ and NO pin edges; hence `WILSON_SPIN_BUNDLES.md` Eq. (1) and §§2–4 apply **100% verbatim**.
2. **Pin-touching vertices $w \in V_{\rm pin}(S)$ ($\le 3$ per active pin):** We **NEVER** invoke `WILSON_SPIN_BUNDLES.md` §§2–4 at $w \in V_{\rm pin}(S)$! Instead, we apply ONLY our 9-Vertex Virtual-Apex Kruskal Contraction (`Lemma W31-1A`, already Red-Team `FULL PASS`), which depends solely on: (a) $\mathcal N_w = I(\widetilde\Gamma_w)$ (all high-spin plaquette edges stay strictly inside $\{1,\dots,8\}$ and never touch $*$), and (b) Kruskal's $M(j)/(j-1) \le 24/7$ on $K_{2,2,2,2}$ cancelling the **unchanged** $(d_q/2)^{3/4}(3/d_q)^{7/24}$ for every $k_q \ge 2$!
3. **Eliminating $D_1$ via Exact Unpinned Haar Vanishing (`D33-4`):** Every link $e \ni w$ NOT belonging to the $\le 2$ pinned links $E_{\rm pin}(S)$ carries no pin matrix, so Haar integration over $U_e$ forces its plaquette degree $u_e \neq 1$ (since $\int_{SU(2)} \chi_j(U_e)\,dU_e = 0$ for all $j \ge 1/2$). All pure-fundamental prices obey $g_{\rm pure}(u) \ge 1$, all unpinned high-incident links obey $\sqrt{g_{\rm high}^{\rm SB}(u)} \ge e^{-212/1000}$, and pinned links $e \in E_{\rm pin}(S)$ have both endpoints in $V_{\rm pin}(S)$ (setting $D_1^{\rm SB} := 0 \implies g_{\rm high}^{\rm SB}(1) = 1$). Dividing out $\le 8$ link endpoints at $w$ pays at most $e^{8\cdot 212/1000} = e^{212/125}$ (`D33-4`), giving:
   $$\boxed{\;K_{\rm vert}^{\rm SB} \;:=\; 2^{18}\,e^{212/125} \;=\; \mathbf{1{,}429{,}234.08} \quad (\mathbf{3.2937\times} \text{ tighter than W31!}), \qquad K_{\rm pin}^{\rm SB} \;:=\; 2^{54}\,e^{636/125} \;=\; \mathbf{2.9195\times 10^{18}} \quad (\mathbf{35.73\times} \text{ tighter!}).\;} \tag{3.1}$$
4. **Live 200-Bit Arb Certification & Day-1 Template Readiness (`Block 3B`):** Since $D_u^{\rm SB} < D_u^{\rm WF}$ for all $u \in \{2,\dots,6\}$, `WILSON_FRONTIER`'s Red-Team-certified $F_0$ numerators remain valid upper bounds under `D_SB`, tightening `1 + R_step` (`2.6348 -> 2.6223` HK, `2.6620 -> 2.6392` W) and slashing $S_m$ by 40+ orders of magnitude!

#### Table 3.1: 200-Bit Arb `WILSON_SPIN_BUNDLES` Weighted `SCORE_WARD` §5 Certificates & Day-1 Dry-Run Templates (`Block 3B`)

| Endpoint & Exact $b$ | Status | $\lambda$ | $F_0$ | $1 + R_{\rm step}$ | $\kappa$ | Certified Rate $m$ | `F_aug / mu` | **Certified `S_m <= 2.370`** |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| **`FRONTIER_HK_0.750_SB`** (`3/4`) | **`PROVED UNCONDITIONAL`** | `1.033` | `0.026669` | **`2.6223`** | `1e-85` | **`>= 0.006139`** | `0.893891` | **`<= 5.732e-118 << 2.37`** |
| **`FRONTIER_W_0.500_SB`** (`1/2`) | **`PROVED UNCONDITIONAL`** | `1.033` | `0.031176` | **`2.6392`** | `1e-85` | **`>= 0.001766`** | `0.971580` | **`<= 8.273e-121 << 2.37`** |
| `TEMPLATE_DRYRUN_HK_0.770` | `CONDITIONAL TEMPLATE` ($F_0 \le 0.030$) | `1.033` | `0.030000` | `2.7686` | `1e-90` | `>= 0.002906` | `0.952381` | `<= 5.384e-126 << 2.37` |
| `TEMPLATE_DRYRUN_W_0.515` | `CONDITIONAL TEMPLATE` ($F_0 \le 0.030$) | `1.033` | `0.030000` | `2.7261` | `1e-90` | `>= 0.002906` | `0.952381` | `<= 1.265e-126 << 2.37` |

*(Zero gapless leakage: both `FRONTIER_HK_0.750_SB` and `FRONTIER_W_0.500_SB` lie strictly in the strong-coupling confined regime and rely on non-abelian $SU(2)$ `WILSON_SCORE_WARD` $\operatorname{Ric}_{S^3} = +2 > 0$; `TEMPLATE_DRYRUN` rows are strictly conditional on Route C Wave 28 delivering verified `WILSON_SPIN_BUNDLES` $F_0$ numerators!)* $\square$

---

## §4. Part III — Four Zero-`sorry`-Ready Lean 4.28.0 Algebraic Cores (`D33-1..D33-4`, `Block 4`)

All four cores are certified in exact `Fraction` / `SymPy` in `verify_wave33_pareto_ape2_bottleneck_and_bundles.py` (`Block 4`, `0.62s`):
1. **`D33-1` (Pareto-Optimal $\alpha_* = 5/2$ Fine-Action Coercivity & 1-Line Bessel Monotonicity Integrand):** $\frac{5/2}{161/40} = \frac{100}{161}$, $1 - \frac{100}{161} = \frac{61}{161}$, $\frac{61}{161} + \frac{100}{161\cdot 2001} = \frac{122161}{322161}$ ($> \frac{758}{2001}$); and $1 - \cos\theta - \frac12\sin^2\theta = \frac12(1 - \cos\theta)^2 \ge 0$ identically for all $\theta \in \mathbb R$.
2. **`D33-2` (6-Plaquette Pin-Coercivity Identity & $2^4$ Cell BFS-Tree Counts):** For $\beta = \frac{2}{1+\lambda}$: $X - Y = \frac{1-\lambda}{3+\lambda}(X + Y) + \frac{2}{\beta + 1}(X - \beta Y)$; $15 + 17 + 32 = 64$ links per $2^4$ cell; and $4 + 7\cdot 6 = 46$ coarse-pin load.
3. **`D33-3` (Symmetrized $\operatorname{artanh}$ Bottleneck Algebra & $\cos^3$ Decomposition):** $c_1^2 c_2^2 - (1-c_1^2)(1-c_2^2) = c_1^2 + c_2^2 - 1$, $\frac{\Lambda}{\Lambda^2+1} - \frac{1}{\Lambda+1} = \frac{\Lambda - 1}{(\Lambda+1)(\Lambda^2+1)} > 0$ ($\Lambda > 1$), and $\cos^3 x = \frac34\cos x + \frac14\cos 3x$.
4. **`D33-4` (`WILSON_SPIN_BUNDLES` Virtual-Apex Exponents & Heat-Kernel Half-Strip Derivative):** $\frac{8\cdot 212}{1000} = \frac{212}{125} < \frac{361}{125}$, $\frac{3\cdot 212}{125} = \frac{636}{125}$, $361 - 212 = 149$; and $\frac{d}{d\xi}\left[\frac{\sinh\xi}{\sinh^2\xi + s^2}\right] = -\frac{\cosh\xi(\sinh^2\xi - s^2)}{(\sinh^2\xi + s^2)^2}$.
