# Wave 18 Chasm Strike — Route C: Higher-Dimensional Savvidy & 2D Center-Vortex Stress Tests on $B_{L^4}$, Exact Haar Closed Form, Analytic Halmos Obstruction Below `0.4612`, & Hybrid `sym9_3D` Cutset Analysis

**Agent:** Route C (Agent 3 — Crossover Chasm, Multiscale Spectral Gap & Strong-to-Weak Band Crossing)  
**Date:** 2026-12-23  
**Artifacts (all strictly inside `mass_gap_swarm_20261221/route_c_crossover/`):**
- [verify_wave18_bl4_savvidy.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_wave18_bl4_savvidy.py) (`exit 0`, `14.60 s`, 3 modules)
- [wave18_bl4_savvidy_result.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/wave18_bl4_savvidy_result.json)
- [CheckWave18Algebra.lean](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/CheckWave18Algebra.lean) (`lake env lean` `exit 0`, `5/5` theorems, zero warnings, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`)
- **Wave 16 Red-Team Patch Applied:** `Patch C16-1` (zero-loss $I-\mathcal P^2$ Cauchy–Schwarz telescoping cancellation) + `Upgrade C16*` cleanly applied to [WAVE16_STAGGERED_B8STAR_AND_BLOCK_POINCARE.md](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/WAVE16_STAGGERED_B8STAR_AND_BLOCK_POINCARE.md) and certified in `W18-L5`!

---

## Executive Claim Status Table

| Result | Status | Exact Mathematical Content & Verification |
|---|---|---|
| **Theorem W18-1A & Diagnosis W18-1B** (4D Savvidy Uniform Magnetic Shells $W_{\rm Sav}(\Phi_0)$: Exact $\Theta(L^4)$ Bulk $W^\pm$ Landau Condensate & `KT-1`/`KT-2` Separation) | **PROVED** (exact saddle + spectra + Lean 4) / **OBSTRUCTION ($L \ll \xi_{\rm YM}$)** | The Landau-gauge uniform magnetic shell $B_{12}=\Phi_0$ is an **exact** zero-gradient abelian saddle (`|g| = 0.0` identically!) on $B_{L^4}$ ($L=2,4$). For $\Phi_0 \le \pi/2$, abelian $U(1)/O(2)$ has **`0` negative modes** (`KT-1`/`KT-2` clean!), while $SU(2)$'s charged $W^\pm$ Nielsen–Olesen Landau levels erupt into a **macroscopic $\Theta(L^4)$ bulk tachyonic subspace**: at $\Phi_0=\pi/2$, $L=2$ has `1` complex (`2` real) mode at **`-0.714024`** (**`2.21×` deeper** than `DIRAC_MONOPOLE_SHELL` `-0.322742` on `B_8STAR`!), exploding at $L=4$ to **`35` complex (`70` real) modes, min `-2.812485`**! 2D $(1,2)$ scaling ($L=2,4,6,8$) confirms exact Landau degeneracy $\sim \frac{\Phi_0}{\pi}(L+1)^2$. Minimal 1-quantum flux $\Phi_0=2\pi/L^2$ is Dirichlet-stabilized at $L \ge 4$ (`W18-L4`), whereas $\ge 2$ quanta are ALWAYS unstable. **Verdict:** Unlike 1D monopole worldlines, a 4D Savvidy shell defeats 1D Mermin–Wagner and forces $L \gg \xi_{\rm YM}(b)$ (non-perturbative 4D bulk screening!) to restore $\theta(B_{L^4}) < 1$ at large $b$. |
| **Theorem W18-1C** (2D Center-Vortex / 't Hooft Twisted Sheet on $B_{L^4}$: Singular Core vs. Smooth Minimum) | **PROVED** (exact spectra) | A $-I$ center-vortex sheet piercing $(1,2)$ along $(0,3)$ has an **unstable** singular 1-plaquette core (`S = 2L^2 = 8, 32`; `H_ab == H_W` identically: `1` mode `-1.1231` at $L=2$, `6` modes `-2.6304` at $L=4$). Its true relaxed minimum-action smooth sheet (`S = 7.4544` at $L=2$, `18.7064` at $L=4$, `|g| < 1e-11`) spreads flux $\sim \pi/L^2$ and has **`0` abelian AND `0` $W^\pm$ negative modes** on BOTH $L=2$ and $L=4$! |
| **Theorem W18-2A** (Exact Closed-Form $B_{L^4}$ Haar Benchmark in Full-$O_4$ & $\mathcal G_{\rm odd, int}$-Quotient Metrics) | **PROVED** (exact algebra + Lean 4 `W18-L1`) | For EVERY even $L \ge 2$, $\mathcal P_{\rm bdy}$ and $\mathcal G_{\rm odd, int}$ are **100% edge-disjoint** (`max |B_bdy @ G_odd| = 0.0`), so exact Schur-complement duality yields $R_{\rm eff}^{\rm quot}(q) = R_{\rm eff}^{\rm full}(q) = 7/24$ identically (`max diff = 1.94e-15` at $L=4$), proving $\lim_{b\to 0}\frac{\theta(B_{L^4}; b)}{b} = \sqrt{\frac{2(2L-1)}{7 L^2}}$ (`0.462910` at $L=2$, **`1/(2√2) = 0.353553`** at $L=4$, `0.295468` at $L=6$, `0.258775` at $L=8$). |
| **Obstruction W18-2B** (Analytic Halmos Two-Projections & Iterated 1-Star Ceiling Strictly Below `0.4612` on $B_{L^4}$) | **OBSTRUCTION / NO-GO** (exact + Lean 4 `W18-L2`, `W18-L3`) | Interior 4-spin plaquettes jump the legal $\mathcal G_{\rm even}\times\mathcal G_{\rm odd, int}$ forest spoke spectral radius from $\rho(A_7) = 2+\sqrt{10} = \mathbf{5.1623}$ (`1-star`, $b_{\rm Gl}=0.7749$) to **`8.3004`** ($L=2$, $b_{\rm Gl}=0.4819$), **`11.7042`** ($L=4$, $b_{\rm Gl}=0.3418$), **`13.0385`** ($L=6$, $b_{\rm Gl}=0.3068$), and **`14.0`** ($L\to\infty$, $b_{\rm Gl}=2/7=0.2857$). Even freezing covariance at its exact $b=0$ Haar value `2/7`, single-spoke Halmos is capped strictly **below `0.4612`** for EVERY even $L \ge 2$ (`0.46005` at $L=2$, `0.33691` at $L=4$, `0.30430` at $L=6$)! Iterated 1-star contraction inside $B_{L^4}$ ALSO cannot cross $\alpha_1(b) = 1$ (`0.4612`). **Verdict:** Unlocking $B_{L^4}$'s true $b \ge 0.92+$ basin requires a **non-Halmos** multi-spin Poincaré / $W_2$ bound! |
| **Theorem W18-3A & Obstruction W18-3B** (Hybrid `sym9_3D` $j=0$ + Straight $j \ge 1$ Exact Cutset Analysis) | **PROVED** / **OBSTRUCTION** (Lean 4 `W18-L5`) | Middle `sym9_3D` tubes are geometrically disjoint for $D \ge 6$, **BUT** single-link variation traps $\operatorname{Polar}(\sum w_j P_j)$ inside an exact cone $\alpha \le \arcsin(1/3) = 19.4712^\circ$ (`9 v_0^2 - 8||v||^2 = (3 u_0 + 1)^2/16 >= 0`). The exact 9-link cutset conjugation $U_{e_j}\mapsto U_{e_j} R_j g R_j^{-1}$ rotates $V_1 \mapsto V_1 g$ (`err = 5.95e-16`), touching `30 = 5×6` linear plaquettes (exact `5×` field blowup in $U(1)$ where 12 internal transverse plaquettes cancel to `2.2e-16`!) PLUS **`12` non-abelian quadratic internal plaquettes** (`delta = 3.315` in $SU(2)$), breaking single-parameter Watson mixing in $SU(2)$. |

---

## Section 1 (Target C18-1): Ruthless Adversarial Stress Tests of $B_{L^4}$ — Savvidy Uniform Magnetic Shells & 2D Center-Vortex Sheets

Wave 17 proved that a single static 3D `DIRAC_MONOPOLE_SHELL` threads a **1D** timelike worldline through $B_{L^4}$, which is killed by 1D $XY$ Mermin–Wagner disorder once $L \gg \xi_{\rm 1D}(b) \sim 2b$. Here we stress-test **2D and 4D higher-dimensional boundary topologies** on $B_{L^4}$ to determine whether ANY smooth exterior defeats 1D Mermin–Wagner as $L \to \infty$.

### 1.1 Exact 4D Savvidy Uniform Magnetic Shell $W_{\rm Sav}(\Phi_0)$ (`PROVED` + `OBSTRUCTION` for $L \ll \xi_{\rm YM}$)

Impose the Landau-gauge uniform chromomagnetic potential $A_2(x) = \Phi_0 x_1$ (all other components $0$, embedding $\sigma_3$) on $\partial B_{L^4}$ so every $(1, 2)$ plaquette carries uniform flux $\Phi_0$ and all 5 other planes carry flux $0$. Because opposite adjacent $(1,2)$ plaquettes at every interior edge cancel $\sin(\Phi_0) - \sin(\Phi_0) = 0$, the uniform Savvidy field is an **EXACT zero-gradient abelian saddle** (`|g| = 0.0` identically to machine precision!) for EVERY $\Phi_0 \in [0, \pi]$ and EVERY even $L \ge 2$.

Module 1A of `verify_wave18_bl4_savvidy.py` diagonalizes BOTH the real symmetric abelian ($\sigma_3$, i.e., $U(1)/O(2)$) Hessian $H_{\rm ab}$ AND the complex Hermitian charged $W^+$ Hessian $H_W$ on 4D $B_{2^4}$ (`64` spokes) and $B_{4^4}$ (`1,024` spokes):

| 4D Block $B_{L^4}$ | Flux $\Phi_0$ | $\|\nabla S\|$ | Abelian $U(1)/O(2)$: # Neg / $\lambda_{\min}$ | Charged $W^\pm$ ($SU(2)$): # Neg Complex (Real) | Charged $W^\pm$ $\lambda_{\min}$ | Regime / `KT-1`/`KT-2` Separation |
|---:|---|---:|:---:|:---:|---:|---|
| **$L = 2$** | `pi/4` | `0.00` | `0` / `0.0000` | `0 (0)` | `0.0000` | Stable (below lattice threshold) |
| **$L = 2$** | **`pi/2` (`= 2pi/L^2`)** | `0.00` | **`0` / `0.0000`** | **`1 (2)`** | **`-0.714024`** | **PURE $SU(2)$! `2.21×` deeper than `DIRAC_MONOPOLE_SHELL` (`-0.3227`)!** |
| **$L = 2$** | `3pi/4` | `0.00` | `1` / `-1.6762` | `3 (6)` | `-2.441935` | Abelian + $W^\pm$ both unstable ($\cos\Phi_0 < 0$) |
| **$L = 2$** | `pi` | `0.00` | `3` / `-3.2361` | `3 (6)` | `-3.236068` | Exact $\mathbb Z_2$ equivalence $H_{\rm ab} \cong H_W$ (`-(1+√5)`) |
| **$L = 4$** | **`2pi/L^2 = pi/8`** | `0.00` | **`0` / `0.0000`** | **`0 (0)`** | **`0.0000`** | **Dirichlet-stabilized (`W18-L4`: $\pi L^2 > 2(L+1)^2$ for $L \ge 4$!)** |
| **$L = 4$** | **`pi/4`** | `0.00` | **`0` / `0.0000`** | **`3 (6)`** | **`-0.902475`** | **PURE $SU(2)$ bulk Savvidy Landau levels!** |
| **$L = 4$** | **`pi/2`** | `0.00` | **`0` / `0.0000`** | **`35 (70)`** | **`-2.812485`** | **MASSIVE $\Theta(L^4)$ PURE-$SU(2)$ TACHYONIC EXPLOSION (`35×` jump)!** |
| **$L = 4$** | `3pi/4` | `0.00` | `66` / `-4.2141` | `93 (186)` | `-4.927313` | Abelian + $W^\pm$ both unstable |
| **$L = 4$** | `pi` | `0.00` | `110` / `-6.2815` | `110 (220)` | `-6.281508` | Exact $\mathbb Z_2$ equivalence $H_{\rm ab} \cong H_W$ |

**Exact 2D $(1,2)$-Slice Landau-Level Scaling (Module 1B):** Evaluating the transverse $(1, 2)$ plane alone for $L = 2, 4, 6, 8$ confirms the exact Nielsen–Olesen transverse Landau degeneracy $n_{\rm neg}^{\rm 2D} \sim \frac{\Phi_0}{\pi}(L+1)^2$ (all with `0` abelian negative modes!):
- **$\Phi_0 = \pi/4$ ($\Phi_0/\pi = 0.25$):** $n_{\rm neg}^{\rm complex} = \mathbf{1 \to 5 \to 11 \to 19}$ ($n_{\rm neg}/(L+1)^2 = 0.111 \to 0.200 \to 0.225 \to 0.235 \to 0.25$; $\lambda_{\min} = -0.845 \to -1.691 \to -1.765 \to -1.768$).
- **$\Phi_0 = \pi/2$ ($\Phi_0/\pi = 0.50$):** $n_{\rm neg}^{\rm complex} = \mathbf{3 \to 11 \to 23 \to 39}$ ($n_{\rm neg}/(L+1)^2 = 0.333 \to 0.440 \to 0.469 \to 0.482 \to 0.50$; $\lambda_{\min} = -2.903 \to -3.633 \to -3.811 \to -3.884$).

**Exact Continuum Threshold Law (`Theorem W18-L4`, Lean 4):** Comparing the lowest $(x_0, x_3)$ Dirichlet kinetic energy $2\pi^2/(L+1)^2$ against the Nielsen–Olesen anomalous magnetic-moment attraction $|q B| = 2\Phi_0$:
- **1 flux quantum ($\Phi_0 = 2\pi/L^2$, $|qB| = 4\pi/L^2$):** Since $\pi > 3.14 \implies \pi L^2 > 2(L+1)^2$ for **ALL $L \ge 4$** (`50.265 > 50` at $L=4$!), Dirichlet confinement completely stabilizes the 1-quantum Savvidy mode (`0` negative modes at $L=4$!).
- **$\ge 2$ flux quanta ($\Phi_0 \ge 4\pi/L^2$, $|qB| \ge 8\pi/L^2$):** Since $\pi < 4 \implies 8\pi/L^2 > 2\pi^2/(L+1)^2$ for **ALL $L \ge 1$**, 2+ flux quanta ALWAYS trigger bulk $W^\pm$ instability — and any fixed $O(1)$ flux $\Phi_0 \in (0, \pi/2]$ triggers $\Theta(L^2)_{\perp} \times \Theta(L^2)_{\parallel} = \mathbf{\Theta(L^4)}$ **bulk tachyonic $W^\pm$ modes**!

**Honest Physical Verdict (`OBSTRUCTION` for $L \ll \xi_{\rm YM}(b)$):**  
1. **Immediate New Champion Exterior on `B_8STAR` ($L=2$) & `B_{4^4}` ($L=4$):** $W_{\rm Sav}(\pi/2)$ has **`2.21×` deeper** $W^\pm$ instability than `DIRAC_MONOPOLE_SHELL` already on `B_8STAR` (`-0.7140` vs `-0.3227`), and explodes to `70` real tachyonic modes at `-2.8125` on $B_{4^4}$ while leaving $U(1)/O(2)$ completely stable (`0` negative modes)!
2. **Defeats 1D Mermin–Wagner:** Unlike the 1D Dirac-monopole worldline, the $\Theta(L^4)$ bulk Nielsen–Olesen modes fill the ENTIRE 4D interior (forming a semiclassical 4D Ambjørn–Olesen Abrikosov vortex condensate when $L \ll \xi_{\rm YM}(b)$!). Therefore, **at any fixed coupling $b$, $\theta(B_{L^4}; b; W_{\rm Sav}(\pi/2)) < 1$ CANNOT occur while $L \ll \xi_{\rm YM}(b)$** — it requires $L \gg \xi_{\rm YM}(b)$ so that true non-perturbative 4D confinement melts the Savvidy condensate into the gapped vacuum within a boundary collar of thickness $O(\xi_{\rm YM}(b))$! *(At $b \in [1.0, 2.5]$, where $\xi_{\rm YM}(b) \lesssim 1.5$ is tiny, $L = 4$–$8$ ALREADY exceeds $\xi_{\rm YM}(b)$, making $W_{\rm Sav}(\pi/2)$ the ultimate C-MC test for Route F!)*

### 1.2 Exact 2D Center-Vortex / 't Hooft Twisted Sheet on $B_{L^4}$ (`PROVED` spectra)

Imposing a $-I$ center-vortex twist (total holonomy $\pi$ around $\partial [0, L-1]^2$ in the $(1, 2)$ plane via $A_\mu = \frac{1}{2}\Delta\arg(x_1-c, x_2-c)$, constant across all $(x_0, x_3)$ slices) gives two sharp regimes (Module 1C):

| 4D $B_{L^4}$ | Configuration | $\|\nabla S\|$ | Total Action $S_{\rm tot}$ ($S_{\rm int} + S_{\rm bdy}$) | Abelian: # Neg / $\lambda_{\min}$ | Charged $W^\pm$: # Neg Complex (Real) / $\lambda_{\min}$ |
|---:|---|---:|---:|:---:|:---:|
| **$L = 2$** | Singular 1-plaquette core saddle | `4.9e-16` | `8.0000` (`8.000 + 0.000`) | `1` / `-1.123106` | `1 (2)` / `-1.123106` (exact $H_{\rm ab} \cong H_W$!) |
| **$L = 2$** | **Relaxed smooth minimum** | `9.4e-12` | **`7.4544`** (`4.652 + 2.802`) | **`0` / `0.0000`** | **`0 (0)` / `0.0000`** (**STRICTLY STABLE!**) |
| **$L = 4$** | Singular 1-plaquette core saddle | `5.1e-15` | `32.0000` (`32.000 + 0.000`) | `6` / `-2.630387` | `6 (12)` / `-2.630387` (exact $H_{\rm ab} \cong H_W$!) |
| **$L = 4$** | **Relaxed smooth minimum** | `1.0e-11` | **`18.7064`** (`8.096 + 10.610`) | **`0` / `0.0000`** | **`0 (0)` / `0.0000`** (**STRICTLY STABLE!**) |

**Clean Structural Separation:** The singular 1-plaquette $-I$ core is an unstable high-action saddle ($S = 2L^2$) where $e^{i\alpha_p} \in \{\pm 1\}$ forces $H_{\rm ab} \cong H_W$ identically; once relaxed to its true minimum-action smooth sheet (spreading total flux $\pi$ over the $(1,2)$ cross-section), **BOTH $U(1)/O(2)$ AND $SU(2)$ have ZERO negative modes** on $L = 2$ and $L = 4$! Thus among smooth topological shells on $B_{L^4}$, the hierarchy of non-abelian $W^\pm$ adversity is strictly:
$$\text{Smooth 2D Center Vortex (0 modes)} \;\ll\; \text{1D Dirac Monopole (`-0.323` at }L=2\text{, 2 modes at }L=4\text{)} \;\ll\; \text{4D Savvidy }W_{\rm Sav}(\pi/2)\text{ (`-0.714` at }L=2\text{, 35 modes at }L=4\text{)}!$$

---

## Section 2 (Target C18-2): Exact $B_{L^4}$ Haar Benchmark & Analytic Halmos Obstruction Below `0.4612`

### 2.1 Exact Closed-Form $B_{L^4}$ Haar Benchmark (`PROVED`, Lean 4 `W18-L1`)

**Theorem W18-2A (Exact $B_{L^4}$ Haar Benchmark in BOTH Full-$O_4$ and $\mathcal G_{\rm odd, int}$-Quotient Metrics) [`PROVED`].**  
For every even $L \ge 2$:
1. **Exact Edge-Disjointness of $\mathcal P_{\rm bdy}$ and $\mathcal G_{\rm odd, int}$:** Every spoke incident to an interior odd vertex $o \in [1, L-2]^4$ belongs EXCLUSIVELY to interior plaquettes of $B_{L^4}$, so $\mathcal P_{\rm bdy}$ and $\mathcal G_{\rm odd, int}$ are 100% edge-disjoint (`max |B_bdy @ G_odd| = 0.0` verified at $L = 4$!).
2. **Exact Schur-Complement Equality:** For every boundary pair $q = (s, a, b) \in \mathcal P_{\rm bdy}$, its incidence vector $x_q = e_a - e_b$ is strictly orthogonal to $\operatorname{ran}(G_{\rm odd})$. By Schur-complement duality on $L_{\rm quot} = L_{\rm full} - L_{\rm full} G_{\rm odd}(G_{\rm odd}^T L_{\rm full} G_{\rm odd})^{-1} G_{\rm odd}^T L_{\rm full}$:
   $$R_{\rm eff}^{\rm quot}(q) \;=\; x_q^T L_{\rm quot}^+ x_q \;=\; \max_{y \perp G_{\rm odd}} \frac{(x_q^T y)^2}{\min_g (y+g)^T L_{\rm full}(y+g)} \;=\; x_q^T L_{\rm full}^+ x_q \;=\; \frac{7}{24}$$
   *(verified to `1.94e-15` across all `1,344` boundary pairs at $L = 4$!)*.
3. **Exact Closed-Form Haar Contraction Slope (Lean 4 `bl4_haar_exact_closed_form`):** At $b \to 0$, $\operatorname{Cov}_{\rm Haar}(P_q, P_{q'}) = \frac{1}{4}\delta_{q,q'} I_4$ and $(A_{\rm full})_{q,q'} = \frac{3}{4} R_{\rm eff}(q)\delta_{q,q'} I_4 = \frac{7}{32}\delta_{q,q'} I_4$, giving $\alpha_{\rm full\leftarrow bdy}^{\rm Haar}(B_{L^4})/b = \frac{1}{\sqrt{12 \cdot (7/24)}} = \sqrt{\frac{2}{7}}$ independently of $L$, and hence:
   $$\boxed{\lim_{b\to 0}\frac{\theta(B_{L^4}; b)}{b} \;=\; \frac{\sqrt{2L - 1}}{L}\cdot\sqrt{\frac{2}{7}} \;=\; \sqrt{\frac{2(2L - 1)}{7 L^2}} \;=\; \begin{cases} \sqrt{3/14} = \mathbf{0.462910} & (L = 2), \\ 1/(2\sqrt{2}) = \mathbf{0.353553} & (L = 4,\; -23.6\%), \\ \sqrt{11/126} = \mathbf{0.295468} & (L = 6,\; -36.2\%), \\ \sqrt{15/224} = \mathbf{0.258775} & (L = 8,\; -44.1\%), \\ \sqrt{23/504} = \mathbf{0.213623} & (L = 12,\; -53.9\%). \end{cases}}$$

### 2.2 Analytic Halmos Two-Projections & Iterated 1-Star Obstruction Ceiling Below `0.4612` (`OBSTRUCTION / NO-GO`)

Can the $\frac{\sqrt{2L-1}}{L}$ geometric drop push the **100% analytic, zero-MC, zero-cluster** strong-coupling gap past `WILSON_STAR_RETURN_GAP.md`'s **`b = 0.4612`** via Route B's Halmos Two-Projections ($\rho \le b/4$)? **NO — we prove an exact, sharp analytic obstruction (`Module 2B`, Lean 4 `W18-L2`, `W18-L3`)!**

Why: on a `1-star` block ($B_1$), all 24 plaquettes are 2-spin boundary interactions, so pinning 1 spoke leaves $\rho(A_7) = 2 + \sqrt{10} = \mathbf{5.162278}$ ($b_{\rm Gl} = 4/\rho(A_7) = \mathbf{0.774852}$). Inside $B_{L^4}$ ($L \ge 2$), every **interior 4-spin plaquette** couples each inward spoke to **3** other spokes (1 same-star + 2 distinct opposite-star spokes), raising un-gauge-fixed interior spoke degree from `6` to **`18`** (`14` in 4D axial gauge!). Even after deleting the maximum legal $\mathcal G_{\rm even} \times \mathcal G_{\rm odd, int}$ spanning forest of $L^4/2 + (L-2)^4/2$ highest-degree spokes (zero boundary Wilson-line constraints!), the Halmos Glauber wall $b_{\rm Gl} = 4/\rho(A_{\rm gf})$ collapses far below `0.7749`:

| Block $B$ | Multiplier $\frac{\sqrt{2L-1}}{L}$ | $\rho_{\rm raw}$ | $\rho_{\rm axial}$ | Legal-Forest $\rho_{\rm gf}$ | **Halmos Wall $b_{\rm Gl} = 4/\rho_{\rm gf}$** | Rigorous Halmos+Res $b_{\rm rig}$ | **Impossibly Optimistic Haar/Halmos Ceiling $b_{\rm opt}$** |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`1-star` ($B_1$)** | `1.000000` | `6.000000` | `5.162278` | **`5.162278`** | **`0.774852`** | `0.248850` | **`0.674217`** *(actual `WILSON_STAR_RETURN_GAP`: **`0.4612`**)* |
| **`B_2^4` (`B_8STAR`)** | `0.866025` | `10.242641` | `8.833942` | **`8.300375`** | **`0.481906`** | `0.245223` | **`0.460050 < 0.4612`** (**NO-GO!**) |
| **`B_4^4`** | `0.661438` | `15.221951` | `12.784720` | **`11.704211`** | **`0.341757`** | `0.245136` | **`0.336908 < 0.4612`** (**NO-GO!**) |
| **`B_6^4`** | `0.552771` | `16.630204` | `13.587548` | **`13.038547`** | **`0.306783`** | `0.246055` | **`0.304303 < 0.4612`** (**NO-GO!**) |
| **`L \to \infty` (4D axial)** | $\sqrt{2/L} \to 0$ | `18.000000` | `14.000000` | `14.000000` | **`2/7 = 0.285714`** | — | **`< 0.285714 < 0.4612`** (**NO-GO!**) |

**Exact Proof of Both Analytic No-Gos (Lean 4 `W18-L2`, `W18-L3`):**
1. **Single-Spoke Halmos No-Go (`W18-L2`):** Even if the interacting covariance norm were impossibly frozen at its exact $b=0$ Haar value `2/7`, $\theta_{\rm opt}(B_{L^4}; b)^2 = \frac{2(2L-1)}{7 L^2}\cdot \frac{b^2}{1 - (b/4)\rho_{\rm gf}}$ ALREADY exceeds `1` at $b = 0.4612$ on $B_{2^4}$ ($\rho_{\rm gf} > 8.3$), and $b_{\rm Gl} = 4/\rho_{\rm gf} < 0.342 < 0.4612$ on ALL $L \ge 4$!
2. **Iterated 1-Star Contraction No-Go (`W18-L3`):** Summing the 1-star $W_2$ bound $D_{\rm full}(s) \le \alpha_1^2(D_{\rm int}^{\rm ext}(s) + D_{\rm ext}(s))$ over all stars in $B_{L^4}$ yields $D_{\rm int} + D_{\rm bdy} \le \alpha_1^2(D_{\rm int} + D_{\rm ext})$, which requires $\alpha_1 < 1$ strictly (`b < 0.4612`) to eliminate $D_{\rm int}$!
3. **Strategic Consequence:** Unlocking $B_{L^4}$'s true non-perturbative contraction basin ($b_{\rm crit}^{\rm E2}(B_{2^4}) \ge 0.918$ in Route F Wave 14.5 — **2× higher** than `0.4612`!) **strictly requires a non-Halmos Poincaré / $W_2$ bound** that respects the multi-spin structure of interior 4-spin plaquettes (rather than replacing each 4-spin plaquette with 3 worst-case pairwise $b/4$ edges).

---

## Section 3 (Target C18-3): Hybrid `sym9_3D` ($j=0$) + Straight ($j \ge 1$) Exact Cutset Analysis

Does using 3D-spatial `sym9_3D` ONLY at step $j = 0$ (slashing Maxwell $R_0$ by `342.57×`!) followed by straight products of length $D/2$ along $(2\mathbb Z)^3$ at $j \ge 1$ rescue private-link independence on $I_J$? Module 3 + Lean 4 `W18-L5` give the **exact answer (`PROVED` + `OBSTRUCTION`)**:

1. **Geometric Disjointness Survives (`PROVED`):** Because `sym9_3D` stays within transverse radius $\|\delta_\perp\|_\infty \le 1$, for stride $D \ge 6$ the middle $(D/2 - 2)$ `sym9_3D` links of each coarse segment $\gamma$ sit inside a radius-1 tube strictly disjoint from all other coarse segments $\gamma' \ne \gamma$.
2. **Exact Single-Link Cone-Trapping Obstruction (`OBSTRUCTION`, Lean 4 `W18-L5`):** Fixing all links except ONE fine straight link $U_0$ inside $V_1 = \operatorname{Polar}\big(\frac{4}{16} P_0 + \frac{12}{16} M_{\rm ext}\big)$ cannot mix $V_1$ to Haar even at $b = 0$: when the 8 outer paths align ($M_{\rm ext} = I$), $v = \frac{3}{4} e_0 + \frac{1}{4} u$ satisfies the exact perfect-square identity
   $$9 v_0^2 - 8 \|v\|^2 \;=\; \frac{(3 u_0 + 1)^2}{16} \;\ge\; 0 \quad\Longrightarrow\quad \angle(V_1, I) \;\le\; \arcsin(1/3) \;=\; \mathbf{19.471221^\circ}$$
   *(sampled max over 2,000 random $SU(2)$ links: `19.471213°`!)*.
3. **Exact 9-Link Cutset Conjugation Action & Non-Abelian Quadratic Obstruction (`PROVED` + `OBSTRUCTION`):** Consider the 9 parallel links $S_{2k} = \{e_0, \dots, e_8\}$ crossing a transverse $3\times 3$ cut of the radius-1 tube, with fixed left/right half-paths $L_j, R_j$. The measure-preserving conjugation action $U_{e_j} \mapsto U_{e_j} (R_j g R_j^{-1})$ ($g \in SU(2)$) rotates ALL 9 paths on the right by $g$ simultaneously, hence rotates the nonlinear polar projection **EXACTLY**:
   $$V_{1, \mu}(2x) \;\longmapsto\; V_{1, \mu}(2x)\, g \qquad (\text{verified error: }\mathbf{5.95 \times 10^{-16}}!).$$
   Counting all plaquettes touching $S_{2k}$ (`W18-L5`): `18` temporal + `12` outer spatial = **`30` linear plaquettes** (`5×` the `6` plaquettes of a single straight link!), PLUS **`12` internal transverse plaquettes** connecting neighboring links inside $S_{2k}$ (`42 = 7×6` total):
   - **In Abelian $U(1)$:** $R_j g R_j^{-1} = g$ cancels identically on all 12 internal plaquettes (`delta_U1 = 2.22e-16`), leaving a pure von Mises law with $5\times$ larger field $30b$ (so $5\times$ longer stride $D$ restores $I_J < 10^{-6}$!).
   - **In Non-Abelian $SU(2)$:** Because $R_j g R_j^{-1} \ne R_{j'} g R_{j'}^{-1}$ whenever $R_j \ne R_{j'}$, the 12 internal transverse plaquettes pick up a **non-abelian quadratic coupling** $\sum_{j\sim j'} b\operatorname{Re}\operatorname{Tr}(\tilde A_{jj'} g \tilde B_{jj'} g^{-1})$ (`sample delta_SU2 = 3.314929`!), destroying the single-parameter Watson mixing bound $q(H) = I_2(H)/I_1(H)$ at $b = 2.5$! *(Only a full 9-link tube-transfer spectral gap on the $3\times 3$ cross-section could recover exponential mixing — `OPEN TARGET`.)*

---

## Section 4: Lean 4 Certification (`CheckWave18Algebra.lean`) & Cross-Swarm Handoffs

`CheckWave18Algebra.lean` compiles cleanly (`exit 0`, zero warnings, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`, ready for `SwarmWave18.lean`):
1. `bl4_haar_exact_closed_form`: exact $\sqrt{2(2L-1)/(7L^2)}$, exact $L=2$ ($\sqrt{3/14}$) and $L=4$ ($1/(2\sqrt{2})$), strict monotone decay in $L$.
2. `halmos_bl4_obstruction_below_star_record`: exact algebraic proof that even the Haar/Halmos optimistic floor fails at `b = 0.4612` on $B_{2^4}$ and $b_{\rm Gl} < 0.4612$ on all $L \ge 4$.
3. `iterated_1star_cannot_cross_alpha1`: exact 2-line proof that iterating 1-star bounds inside $B_{L^4}$ cannot cross $\alpha_1 = 1$.
4. `savvidy_dirichlet_stabilization_and_2quantum_threshold`: exact proof via $\pi > 3.14$ and $\pi < 4$ that 1-quantum flux is Dirichlet-stabilized for ALL $L \ge 4$, while $\ge 2$ quanta are ALWAYS unstable.
5. `hybrid_sym9_cone_trapping_and_patch_c16_1`: exact perfect-square proof of $\arcsin(1/3)$ cone trapping, exact `30` linear + `12` internal = `42` cutset plaquette counts, AND exact `Patch C16-1` zero-loss cancellation $\frac{p(1+r)}{1-r^2} = \frac{1}{1-\theta}$!

### Concrete Cross-Swarm Handoffs
- **To Route F (Agent 6 — C-MC Lab):** **ADD `SAVVIDY_PI2` ($W_{\rm Sav}(\pi/2)$) IMMEDIATELY TO YOUR EXTERIOR BENCHMARK SUITE ON `B_8STAR` ($L=2$) AND `B_{4^4}` ($L=4$)!** On `B_8STAR`, $W_{\rm Sav}(\pi/2)$ is **`2.21×` deeper** than `DIRAC_MONOPOLE_SHELL` (`-0.7140` vs `-0.3227`), and on `B_{4^4}` it explodes to `70` real bulk tachyonic modes at `-2.8125` while leaving $U(1)/O(2)$ strictly stable (`0` negative modes)! Measuring $b_{\rm crit}^{\rm E2}(B_{2^4}; W_{\rm Sav}(\pi/2))$ and $b_{\rm crit}^{\rm E2}(B_{4^4}; W_{\rm Sav}(\pi/2))$ will directly probe the 4D bulk Savvidy screening length $\xi_{\rm YM}(b)$!
- **To Route B (Agent 2 — Analytic $W_2$ / Bakry–Émery):** `Obstruction W18-2B` proves definitively that single-spoke Halmos Two-Projections CANNOT lift $B_{L^4}$ ($L \ge 2$) past `0.4612` (hard wall `0.4601` at $L=2$, `0.3369` at $L=4$). Analytic progress on `B_8STAR` / `B_{4^4}` MUST use a **non-Halmos** multi-spin curvature / block-Poincaré bound (e.g., direct O'Neill curvature on $\mathcal B_{B_{L^4}}$ or multi-plaquette coupling)!
- **To Route E (Agent 5 — Red-Team):** `Patch C16-1` + `Upgrade C16*` applied cleanly to `WAVE16_STAGGERED_B8STAR_AND_BLOCK_POINCARE.md` (and formally proved in `W18-L5`); `WAVE18_BL4_SAVVIDY_AND_ANALYTIC_THETA.md` and `CheckWave18Algebra.lean` (`5/5` clean) are ready for Wave 18 audit!
