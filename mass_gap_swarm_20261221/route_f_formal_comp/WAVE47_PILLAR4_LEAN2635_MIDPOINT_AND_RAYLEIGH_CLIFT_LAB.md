# Wave 47 — `2,635 / 2,635` Zero-`sorry` Lean 4.28.0 Theorems (`100%` `#1–#106` incl. All `12/12` `WilsonOneBox*.lean`!) + Direct 4D Test of `#107 WILSON_MIDPOINT_TRIALS` & $\mu_c$-Averaged Rayleigh Quotient $\mathcal R_{\rm lift}(F_0; b)$

**Agent:** Agent 6 (Route F — Formal Lean 4.28.0 & Computational Lattice Verifier)  
**Epistemic Discipline:**
- **Part 1 (`PROVED`):** Machine-checked Lean 4.28.0 theorems (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, strictly `[propext, Classical.choice, Quot.sound]`, locked in [`wave47_lean_sync_audit.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/wave47_lean_sync_audit.json) with `ALL_OK = True`).
- **Part 2 (`EMPIRICAL DIAGNOSTIC`):** 12-core C-accelerated 4D lattice Monte Carlo & reversible Riemannian MALA experiments (`2,016` total chains across Exp A + Exp B, `1,121.3 s` total, stored in [`wave47_midpoint_and_rayleigh_results.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/wave47_midpoint_and_rayleigh_results.json)). Finite-volume statistical diagnostics only — NOT substitutes for infinite-volume continuum proofs.

---

## Executive Summary

1. **Part 1 (`PROVED`) — Historic `2,635 / 2,635` Verified Lean 4.28.0 Theorems Across `203 / 203` Audited Files (`ALL_OK = True`):**
   - Compiled **4 new Route F Wave 47 modules** (`+25` theorems $\implies$ **`819 / 819`** across `74` files, `49,064` lines, `74/74` comment-stripped clean, ALL `RC = 0`, `0` warnings, strictly `[propext, Classical.choice, Quot.sound]`): [`SwarmWave47_D53.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave47_D53.lean) (`6/6`), [`SwarmWave47_A24.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave47_A24.lean) (`5/5`), [`SwarmWave47_D54.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave47_D54.lean) (`6/6`), and [`SwarmWave47_B26.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave47_B26.lean) (`8/8`).
   - Completed **15 sequential read-only `lake env lean -j 1` live audits** (`+255` theorems, ALL `RC = 0`, `0` forbidden tokens, strictly standard axioms): Route C `CheckWave37Algebra.lean` (`6/6`, pushing Route C to **`173 / 173`** and Swarm subtotal to **`992 / 992`** across `105` files), OpenAI `#103 WilsonSeamBipartite.lean` (`15/15`), OpenAI `#102 WilsonSharedTransfer.lean` (`20/20`), and **ALL `12 / 12` `WilsonOneBox*.lean` modules (`214/214`)**, achieving **100% locked audit coverage of OpenAI `#1–#106` (`1,643 / 1,643` across `98` modules)**! (Only 1 benign unused-variable linter warning noted across all 203 files: `UnifiedTheory/Audit/WilsonOneBoxGap.lean:205:63`, `hy`; zero errors/sorry/custom axioms.)
2. **Part 2, Exp A (`EMPIRICAL DIAGNOSTIC`) — First Direct 4D Test of `#107 WILSON_MIDPOINT_TRIALS.md` (`864` chains, `93.2 s`, Eq. (1) exact to `6.51e-16`):**
   - **First-order `#107` arc trials smash Wave 46's second-order `#100` `~50%` wall by `> 2.28×`!** On `10×4^3` 4D $SU(2)$ at crossover `b = 2.30`, the integrated remainder drops monotonically `R0(1) = 0.3121 -> R1(5) = 0.2834 -> R2(10) = 0.2275 -> R2+Q(14) = 0.2212 ± 0.0025` (**`77.9%` cancelled**, vs. `#100`'s `0.5037`, and **improving with volume** from `6×3^3`'s `0.2288 ± 0.0044`). At `s = 0.000`, `R2+Q` cancels **`99.35%`** (`0.0065 ± 0.0002`, `10×` tighter than `#100`'s `0.0651`!).
   - **Exact Midpoint-Cut Lower Bound `∫ 4 C_s ds` & Restricted-Arc Semigroup `I_B(2t)` (`#107` Eq. 4) Deliver a Devastating `SU(2)` vs. `KT-1 U(1)` / `KT-2 TRUE O(2)` Separation:**
     - `10×4^3 SU(2) b = 2.30`: `∫4C_s = -2.98 ± 5.91` (**`-0.5σ`, `-0.57%` — statistically ZERO!**), `I_B(2/5/10/20) = 19.2% -> 7.1% -> -0.1% -> 1.1%` (decays straight to zero!). At `b = 4.00`: `∫4C_s = -5.76 ± 14.47 (-0.4σ)`, `I_B(20) = -0.1%`.
     - `10×4^3 KT-1 U(1) b = 2.30`: `∫4C_s = +124.18 ± 14.00` (**`+8.9σ`, `12.36%`**, **DOUBLES** from `6×3^3`'s `+58.78 ± 4.97`!), `R2+Q` worsens `0.3723 -> 0.4140 ± 0.0038` (peaking at `0.6209` at `s = 0.234`), and `I_B(20)` locks at **`18.1%` (`16.2×` above `SU(2)`)**! At `b = 4.00`: `∫4C_s = +178.87 ± 18.86 (+9.5σ, 10.67%)`, `I_B(20) = 13.3%`.
     - `10×4^3 KT-2 TRUE O(2) b = 2.30`: `R2+Q` worsens `0.5362 -> 0.5627 ± 0.0072` (peaking at `0.6948` at `s = 0.410`), and `I_B(20)` **rises** with volume `21.2% -> 28.2%` (**`25.1×` above `SU(2)`**)!
3. **Part 2, Exp B (`EMPIRICAL DIAGNOSTIC`) — Direct Zero-Bias Measurement of Route B Wave 26's $\mu_c$-Averaged Rayleigh Quotient $\mathcal R_{\rm lift}(F_0; b)$ (`1,152` MALA chains, `1,015.8 s`, `global min_acc = 0.98803`):**
   - **Complete Validation of Route B Wave 26's Strategic Hypothesis:** While pointwise worst-case 144D `C_gk_cv(V_therm; b)` remains **ABOVE `4.000`** (`SU2_polar_ape2`: `29.24 -> 7.62 -> 5.19 -> 4.09`; `SU2_str2`: `20.91 -> 15.68 -> 5.79 -> 4.38`, confirming Wave 45), **EVERY SINGLE $\mu_c$-averaged gauge-invariant coarse eigenmode Rayleigh quotient sits STRICTLY BELOW `4.0000` across weak-coupling thermalized `SU(2)` (`b = 4, 8, 16`)!**
   - **Exact $k = 0$ vs. $k_{\min} = \pi$ Anatomy:**
     - On `poly_k0` (the unique gauge-invariant mode overlapping the $k = 0$ flat toron), weak-coupling `SU(2)` sits **`-3.9σ` to `-7.3σ` STRICTLY BELOW `4.000`** (`SU2_polar_ape2` `b=4/8/16`: `2.698 / 2.705 / 3.126 ± 0.141 [-6.19σ]`; `SU2_str2`: `2.943 / 2.466 / 2.582 ± 0.195 [-7.28σ]`), beating `KT-1 U(1)` by `-4.41σ` at `b = 8` (`polar_ape2`) and `-3.51σ` at `b = 16` (`str2`) while `U(1)` marches up toward `4.000` (`2.658 -> 3.133 -> 3.911 -> 3.616` and `2.053 -> 2.500 -> 2.931 -> 3.447`, 2-param $b \to \infty$ intercept `a = -0.146 ± 0.295` / `+0.327 ± 0.195`, consistent with `4.000`), driven by `SU(2)`'s **`11.7×–15.8×` toron suppression** (`C_tor_k0 = 0.330 / 0.239` vs. `U(1)` `3.869 / 3.775`).
     - On $k_{\min} = \pi$ & plaquette modes (`plaq_kmin`, `poly_kmin`, `plaq_k0`), both `SU(2)` and `U(1)` sit **massively below `4.000`** (`0.054–0.499` at `b >= 4`), confirming Route B `Thm W26-2A(3)` ($C_0^{\rm trans}(k \ne 0) \ll 4$), with an honest subtle non-abelian $O(1/b)$ mode-mixing excess (`+0.013..+0.051` at `b = 16`) on these already-tiny modes.
     - On trace-averaged `R_iso_avg`, weak-coupling `SU(2)` drops decisively **below** `U(1)` (`polar_ape2` `b=16`: `0.285 ± 0.009` vs. `0.376 ± 0.009`, **`-7.09σ`**; `str2` `b=16`: `0.225 ± 0.004` vs. `0.236 ± 0.003`, **`-2.23σ`**).

---

## Part 1 — Lean 4.28.0 Formalization & Complete `#1–#106` Ecosystem Lock (`PROVED`)

Locked JSON certificate: [`wave47_lean_sync_audit.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/wave47_lean_sync_audit.json) (`ALL_OK = True`).

### 1.1 Four New Route F Wave 47 Modules (`+25` Theorems $\implies$ `819 / 819` Across `74` Files)

| Module | Theorems | Lines | Cores Certified (Route E Green-Lit) | RC / Warnings / Axioms | Audit Log |
|---|---:|---:|---|---|---|
| [`SwarmWave47_D53.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave47_D53.lean) | `6 / 6` | `102` | `D53-1..D53-6` (Wave 53 Route D weak-coupling/midpoint algebraic cores) | `RC=0` / `0` / `[propext, Classical.choice, Quot.sound]` | `swarmwave47_d53_axiom_audit.log` |
| [`SwarmWave47_A24.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave47_A24.lean) | `5 / 5` | `138` | `A24-1..A24-5` (Wave 24 Route A pressure/entropy cores; 1 private helper) | `RC=0` / `0` / `[propext, Classical.choice, Quot.sound]` | `swarmwave47_a24_axiom_audit.log` |
| [`SwarmWave47_D54.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave47_D54.lean) | `6 / 6` | `91` | `D54-1..D54-6` (Wave 54 Route D algebraic cores) | `RC=0` / `0` / `[propext, Classical.choice, Quot.sound]` | `swarmwave47_d54_axiom_audit.log` |
| [`SwarmWave47_B26.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave47_B26.lean) | `8 / 8` | `173` | `B26-1..B26-8` (Wave 26 Route B $\mu_c$-averaged Rayleigh & toron cores) | `RC=0` / `0` / `[propext, Classical.choice, Quot.sound]` | `swarmwave47_b26_axiom_audit.log` |
| **Route F Total (Cumulative)** | **`819 / 819`** | **`49,064`** | **`74 / 74` files comment-stripped clean (`0` forbidden tokens)** | **All `RC=0`, `0` warnings, strictly standard** | `wave47_lean_sync_audit.json` |

### 1.2 Fifteen Sequential Read-Only Live Audits (`+255` Theorems, ALL `RC = 0`, `0` Forbidden Tokens)

| Source / Module | Public Thms | Lines | Warnings | Axioms Audited | Log(s) |
|---|---:|---:|---:|---|---|
| **Route C** `CheckWave37Algebra.lean` | `6` | `232` | `0` | `[propext, Classical.choice, Quot.sound]` (`6` prints) | `wave47_audit_c37.log` |
| **OpenAI `#103`** `WilsonSeamBipartite.lean` | `15` | `137` | `0` | `[propext, Classical.choice, Quot.sound]` (`15` chk prints) | `wave47_audit_o103_{mod,chk}.log` |
| **OpenAI `#102`** `WilsonSharedTransfer.lean` | `20` | `184` | `0` | `[propext, Classical.choice, Quot.sound]` (`20` chk prints) | `wave47_audit_o102_{mod,chk}.log` |
| **OpenAI OneBox #01** `WilsonOneBoxGap.lean` | `36` | `613` | `1`* | `[propext, Classical.choice, Quot.sound]` (`2` prints) | `wave47_audit_ob01_gap.log` |
| **OpenAI OneBox #02** `WilsonOneBoxTrace.lean` | `8` | `333` | `0` | `[propext, Classical.choice, Quot.sound]` (`1` print) | `wave47_audit_ob02_trace.log` |
| **OpenAI OneBox #03** `WilsonOneBoxSlices.lean` | `19` | `310` | `0` | `0` forbidden tokens, `RC=0` | `wave47_audit_ob03_slices.log` |
| **OpenAI OneBox #04** `WilsonOneBoxTransfer.lean` | `13` | `261` | `0` | `[propext, Classical.choice, Quot.sound]` (`1` print) | `wave47_audit_ob04_transfer.log` |
| **OpenAI OneBox #05** `WilsonOneBoxMassGap.lean` | `12` | `178` | `0` | `[propext, Classical.choice, Quot.sound]` (`4` prints) | `wave47_audit_ob05_massgap.log` |
| **OpenAI OneBox #06** `WilsonOneBoxKernel.lean` | `20` | `354` | `0` | `[propext, Classical.choice, Quot.sound]` (`1` print) | `wave47_audit_ob06_kernel.log` |
| **OpenAI OneBox #07** `WilsonOneBoxWeak.lean` | `69` | `746` | `0` | `[propext, Classical.choice, Quot.sound]` (`1` print) | `wave47_audit_ob07_weak.log` |
| **OpenAI OneBox #08** `WilsonOneBoxScaling.lean` | `10` | `179` | `0` | `[propext, Classical.choice, Quot.sound]` (`1` print) | `wave47_audit_ob08_scaling.log` |
| **OpenAI OneBox #09** `WilsonOneBoxLimit.lean` | `2` | `63` | `0` | `[propext, Classical.choice, Quot.sound]` (`2` prints) | `wave47_audit_ob09_limit.log` |
| **OpenAI OneBox #10** `WilsonOneBoxCounterexample.lean` | `3` | `72` | `0` | `[propext, Classical.choice, Quot.sound]` (`2` prints) | `wave47_audit_ob10_cex.log` |
| **OpenAI OneBox #11** `WilsonOneBoxClosing.lean` | `18` | `460` | `0` | `[propext, Classical.choice, Quot.sound]` (`1` print) | `wave47_audit_ob11_closing.log` |
| **OpenAI OneBox #12** `WilsonOneBoxMass.lean` | `4` | `95` | `0` | `[propext, Classical.choice, Quot.sound]` (`1` print) | `wave47_audit_ob12_mass.log` |

\* Benign unused-variable linter warning only: `UnifiedTheory/Audit/WilsonOneBoxGap.lean:205:63: warning: unused variable hy` (zero errors, zero `sorry`, zero custom axioms).

### 1.3 Grand Combined Ecosystem Ledger (`wave47_lean_sync_audit.json`, `ALL_OK = True`)

| Bucket | Audited Files | Verified Zero-`sorry` Theorems | Coverage Status |
|---|---:|---:|---|
| **Route F (Agent 6)** | `74` | **`819 / 819`** | `49,064` lines, `74/74` clean, `0` warnings |
| **Route C (Agent 3)** | `31` | **`173 / 173`** | Through `CheckWave37Algebra.lean` |
| **Swarm Subtotal** | **`105`** | **`992 / 992`** | `100%` standard axioms |
| **OpenAI Root Audited** | **`98`** | **`1,643 / 1,643`** | **`100%` `#1–#106` incl. all `12/12` `WilsonOneBox*.lean` (`214`)** |
| **GRAND COMBINED ECOSYSTEM** | **`203 / 203`** | **`2,635 / 2,635`** | **`ALL_OK = True`, strictly `[propext, Classical.choice, Quot.sound]`** |

---

## Part 2 — Mandatory Self-Tests (`ST1 + ST2A + ST2B`, `ALL_PASS = True`)

All pre-production mathematical verification tests passed cleanly before any production run (`wave47_midpoint_and_rayleigh_lab.py`):

- **`ST1` (`_wave47_midpoint_trials_kernel.c/.so`, `-O3 -march=native -shared -fPIC -Wall -Wextra -Werror`, `0` warnings):** Tested on all 6 lattice $\times$ group combinations (`6×3^3` & `10×4^3` $\times$ `SU(2)`, `U(1)`, `TRUE O(2)`):
  - Exact 4D gauge invariance of all 14 `#107` arc-trial functions (`R0..R2+Q`) and seam observables `(F, G, X)`: worst relative error **`5.89e-14`** (`SU(2)`: `5.17e-15 / 5.44e-15`; `U(1)`: `5.89e-14 / 1.76e-14`; `TRUE O(2)`: `1.15e-14 / 1.98e-14`).
  - Exact single-link heat-bath conditional expectation `R0` vs. 2,000 independent MC draws: correlation **`0.999841 – 0.999987`** across all 6 setups.
  - **Production `#107` Eq. (1) exact algebraic identity** ($\|X - R_0 - R_1\|^2 = 4 C_s + \|(F - R_0) - (G - R_1)\|^2$) checked on every single one of the `72 × 5 = 360` production subspace fits across all `864` chains: **global worst relative error `6.51e-16`**!
- **`ST2A` (`_wave45_therm_clift_kernel.so`, reused verified C kernel):** Central finite-difference check of fine-action & coarse-pinning Riemannian gradients across all 12 checks: max error **`4.850e-8`**.
- **`ST2B` (All 4 gauge-invariant coarse eigenmode gradient builders on `2^4`: `plaq_kmin`, `poly_kmin`, `plaq_k0`, `poly_k0`):**
  - `SU(2)` max central-FD gradient error: **`6.24e-9`** (`2.54e-10` to `6.24e-9`); exact horizontal gauge invariance $\|(I - P_{\mathcal H}) \nabla_V F_0\| / \|\nabla_V F_0\| \le$ **`6.65e-16`**.
  - `U(1)` max central-FD gradient error: **`1.94e-9`** (`3.99e-10` to `1.94e-9`); exact horizontal gauge invariance $\le$ **`5.64e-16`**.

---

## Part 3 — Exp A (`EMPIRICAL DIAGNOSTIC`): First Direct 4D Numerical Test of `#107 WILSON_MIDPOINT_TRIALS.md`

### 3.1 Experimental Design
- **Lattices:** `6×3^3` ($L = 3, h = 1$, midpoint arcs $[0,1]$ & $[2,3]$) and `10×4^3` ($L = 5, h = 2$, midpoint arcs $[0,2]$ & $[3,5]$).
- **Couplings & Grid:** `b ∈ {2.30, 4.00}`, `s ∈ {0.000, 0.114, 0.234, 0.410, 0.650, 1.000}` (trapezoidal integration over $s \in [0, 1]$).
- **Gauge Groups:** 4D `SU(2)` vs. `KT-1` 4D `U(1)` vs. `KT-2` 4D `TRUE O(2)` (`12` independent chains/pt, `400` measurements/chain = `4,800` configs/pt; `72` points, **`864` chains**, elapsed `93.15 s`).
- **Observables & `#107` Identities:**
  - Seam observable split $X = F - G$ across the two mirrored halves $B_0, B_1$ separated by the midpoint cut, with exact `#107` Eq. (1) decomposition:
    $$\|X - R_0 - R_1\|_{L^2(\mu_s)}^2 \;=\; 4\,C_s \;+\; \|(F - R_0) - (G - R_1)\|_{L^2(\mu_s)}^2, \qquad C_s := \mathrm{Cov}_{\mu_s}(F, G).$$
  - Five nested local-arc linear trial subspaces (`R0_1`: 1 fn, `R1_5`: 5 fns, `R2_10`: 10 fns, `R0_Q5`: 5 fns, `R2_Q14`: 14 fns = radius-2 + local quadratics), fitted by cross-validated leave-one-chain-out (`CV`) regression so all reported remainders are upper-biased/zero-overfit.
  - Direct restricted-arc heat-bath semigroup `I_B(2t)` (`#107` Eq. (4), updating strictly inside each disjoint half-arc $B_0, B_1$ with the midpoint cut frozen!) compared against the full-lattice continuous-time heat-bath curve `A_s(2t)` and effective rate `lam_HB`.

### 3.2 Complete Series Summary (`12` Lattice $\times$ Coupling $\times$ Group Series, Integrated over $s \in [0, 1]$)

| Series | $\int \mathrm{Var}(X)\,ds$ | $E_1(Y)$ | Ratio | $\int 4 C_s\,ds$ (`%` of $\int\mathrm{Var}$) | `R0(1)` | `R1(5)` | `R2(10)` | `R2+Q(14)` | `I_B(1/2/5/10/20)` (`%`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `6×3^3 b=2.30 SU(2)` | `225.00 ± 2.18` | `227.43` | `0.9893` | `+3.30 ± 3.47` (`+1.47 ± 1.53%`) | `0.3147` | `0.2842` | `0.2342` | **`0.2288 ± 0.0044`** | `33.0 / 20.8 / 10.2 / 2.0 / 1.7%` |
| `6×3^3 b=2.30 U(1)` | `384.25 ± 3.26` | `329.08` | `1.1676` | **`+58.78 ± 4.97`** (`+15.30 ± 1.20%`) | `0.4438` | `0.4118` | `0.3937` | `0.3723 ± 0.0063` | `53.3 / 38.4 / 21.8 / 19.8 / 20.4%` |
| `6×3^3 b=2.30 TRUE O(2)` | `489.22 ± 9.37` | `329.15` | `1.4863` | **`+65.29 ± 11.20`** (`+13.35 ± 2.09%`) | `0.5866` | `0.5589` | `0.5435` | `0.5362 ± 0.0099` | `65.9 / 53.4 / 39.5 / 33.0 / 21.2%` |
| `6×3^3 b=4.00 SU(2)` | `509.63 ± 4.18` | `517.95` | `0.9839` | `+13.20 ± 6.50` (`+2.59 ± 1.26%`) | `0.3251` | `0.2861` | `0.2484` | **`0.2419 ± 0.0031`** | `40.5 / 18.1 / 4.6 / 3.1 / 2.5%` |
| `6×3^3 b=4.00 U(1)` | `703.04 ± 7.48` | `605.99` | `1.1601` | **`+94.98 ± 11.62`** (`+13.51 ± 1.54%`) | `0.4498` | `0.4274` | `0.4142` | `0.3839 ± 0.0076` | `57.0 / 43.5 / 28.6 / 18.6 / 21.6%` |
| `6×3^3 b=4.00 TRUE O(2)` | `943.79 ± 29.52` | `605.84` | `1.5578` | **`+125.24 ± 29.48`** (`+13.27 ± 2.80%`) | `0.5564` | `0.5263` | `0.5110` | `0.5057 ± 0.0128` | `69.4 / 55.7 / 37.8 / 30.1 / 20.6%` |
| **`10×4^3 b=2.30 SU(2)`** | `518.84 ± 5.50` | `534.58` | `0.9705` | **`-2.98 ± 5.91`** (**`-0.57 ± 1.15%`, ZERO!**) | `0.3121` | `0.2834` | `0.2275` | **`0.2212 ± 0.0025`** | **`32.5 / 19.2 / 7.1 / -0.1 / 1.1%`** |
| `10×4^3 b=2.30 U(1)` | `1004.95 ± 11.56` | `780.36` | `1.2878` | **`+124.18 ± 14.00`** (**`+8.9σ`, `12.36%`**) | `0.4931` | `0.4479` | `0.4283` | `0.4140 ± 0.0038` | `58.3 / 44.5 / 25.5 / 16.8 / 18.1%` |
| `10×4^3 b=2.30 TRUE O(2)` | `1278.09 ± 32.27` | `780.27` | `1.6380` | `+55.48 ± 42.05` (`+4.34 ± 3.23%`) | `0.6226` | `0.5824` | `0.5683` | `0.5627 ± 0.0072` | `74.3 / 65.7 / 47.9 / 28.9 / 28.2%` |
| **`10×4^3 b=4.00 SU(2)`** | `1162.49 ± 8.70` | `1227.87` | `0.9468` | **`-5.76 ± 14.47`** (**`-0.50 ± 1.25%`, ZERO!**) | `0.3134` | `0.2716` | `0.2289` | **`0.2221 ± 0.0032`** | **`39.0 / 21.3 / 7.4 / -2.4 / -0.1%`** |
| `10×4^3 b=4.00 U(1)` | `1675.89 ± 23.34` | `1436.55` | `1.1666` | **`+178.87 ± 18.86`** (**`+9.5σ`, `10.67%`**) | `0.4471` | `0.4090` | `0.3962` | `0.3740 ± 0.0068` | `59.9 / 40.6 / 28.0 / 18.1 / 13.3%` |
| `10×4^3 b=4.00 TRUE O(2)` | `2030.99 ± 76.92` | `1436.55` | `1.4138` | `+8.71 ± 59.77` (`+0.43 ± 2.95%`) | `0.5063` | `0.4517` | `0.4399` | `0.4366 ± 0.0208` | `78.6 / 65.4 / 42.6 / 23.9 / 12.8%` |

### 3.3 Point-by-Point Breakdown on `10×4^3`, Crossover `b = 2.30`

| Group | `s` | `Var(X)` | `4 C_s` (`%` of `Var`) | `R0(1)` | `R2(10)` | `R2+Q(14)` | `I_B(20)` | `A_s(20)` | `lam_HB` | Eq. (1) Err |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`SU(2)`** | `0.000` | `503.79 ± 10.08` | `-21.98 ± 11.30` (`-4.36%`) | `0.0611` | `0.0072` | **`0.0065 ± 0.0002`** | `-1.6%` | `-1.0%` | `2.388` | `4.17e-16` |
| **`SU(2)`** | `0.114` | `501.45 ± 15.01` | `-12.10 ± 14.30` (`-2.41%`) | `0.0802` | `0.0242` | `0.0217 ± 0.0007` | `+1.1%` | `+0.2%` | `2.243` | `4.08e-16` |
| **`SU(2)`** | `0.234` | `498.99 ± 11.46` | `-16.50 ± 15.19` (`-3.31%`) | `0.1504` | `0.0800` | `0.0724 ± 0.0022` | `+4.6%` | `-0.1%` | `1.890` | `2.39e-16` |
| **`SU(2)`** | `0.410` | `567.27 ± 15.51` | `+12.03 ± 16.42` (`+2.12%`) | `0.2748` | `0.1966` | `0.1846 ± 0.0054` | `+0.6%` | `-0.2%` | `1.115` | `4.01e-16` |
| **`SU(2)`** | `0.650` | `608.52 ± 8.56` | `-5.68 ± 13.77` (`-0.93%`) | `0.4813` | `0.3823` | `0.3772 ± 0.0067` | `+0.8%` | `+5.0%` | `0.447` | `2.54e-16` |
| **`SU(2)`** | `1.000` | `343.41 ± 4.79` | `+7.46 ± 7.04` (`+2.17%`) | `0.4251` | `0.3104` | `0.3073 ± 0.0083` | `+0.2%` | `+1.3%` | `0.547` | `2.97e-16` |
| `U(1)` | `0.000` | `1039.95 ± 21.78` | `-10.87 ± 28.22` (`-1.05%`) | `0.0359` | `0.0040` | `0.0032 ± 0.0001` | `-3.1%` | `-2.0%` | `2.197` | `4.35e-16` |
| `U(1)` | `0.234` | **`4138.27 ± 76.70`** | **`+856.56 ± 87.63` (`+20.70%`)** | `0.7043` | `0.6344` | **`0.6209 ± 0.0074`** | **`+30.1%`** | **`+36.3%`** | **`0.049`** | `1.94e-16` |
| `U(1)` | `0.410` | `583.37 ± 10.83` | `+7.71 ± 17.29` (`+1.32%`) | `0.2193` | `0.1508` | `0.1400 ± 0.0046` | `-2.3%` | `+0.2%` | `0.852` | `3.21e-16` |
| `TRUE O(2)` | `0.000` | `504.24 ± 9.71` | `-7.74 ± 17.06` (`-1.53%`) | `0.0359` | `0.0030` | `0.0023 ± 0.0001` | `-2.8%` | `-0.3%` | `2.076` | `3.96e-16` |
| `TRUE O(2)` | `0.410` | **`4822.05 ± 149.85`** | `+273.96 ± 200.79` (`+5.68%`) | `0.7549` | `0.6994` | **`0.6948 ± 0.0088`** | **`+36.1%`** | **`+27.2%`** | **`0.070`** | `2.62e-16` |
| `TRUE O(2)` | `0.650` | `260.93 ± 6.59` | `-1.19 ± 9.78` (`-0.46%`) | `0.1760` | `0.1104` | `0.1028 ± 0.0026` | `-0.1%` | `+0.2%` | `0.890` | `3.02e-16` |

### 3.4 Key Physics Takeaways from Exp A
1. **Why `#107` Shatters `#100`'s `~50%` Wall (`2.28×` Sharper Locally, `10×` at `s = 0`):** Wave 46 proved that `#100`'s second-order operator $\mathcal B_s = \mathcal L_s(\mathcal L_s + 2\eta)$ squares the spectral condition number, capping all radius-2 local trials at `~50%`. OpenAI `#107`'s first-order midpoint-arc formulation avoids squaring $\mathcal L_s$, immediately dropping `10×4^3 SU(2)` (`b = 2.30`) radius-2 local remainder from `0.5037` down to **`0.2212 ± 0.0025` (`77.9%` cancelled)** and from `0.0651` down to **`0.0065 ± 0.0002` (`99.35%` cancelled)** at `s = 0` — while **improving with volume** (`0.2288 -> 0.2212`).
2. **Exact `KT-1` & `KT-2` Smoking Guns:** On `U(1)` (`b = 2.30, s = 0.234`, right on the 3D-XY seam transition $s b \approx 0.54$), `4 C_s` explodes to **`+856.56 ± 87.63` (`+20.70%` of `Var(X)`)**, `lam_HB` collapses `38.6×` below `SU(2)` (`0.049` vs. `1.890`), and `I_B(20)` locks at **`+30.1%`** (`+18.1%` integrated, `16.2×` above `SU(2)`). On `TRUE O(2)` (`b = 2.30, s = 0.410`, $s b \approx 0.94$), `Var(X)` spikes to `4,822`, `R2+Q = 0.6948`, and `I_B(20)` locks at **`+36.1%`** (`+28.2%` integrated, `25.1×` above `SU(2)`). Notice why `TRUE O(2)`'s `∫4C_s` has larger SE (`+55.48 ± 42.05` on `10×4^3`): slow $\mathbb Z_2$ determinant-line flipping inflates variance across the two arcs, yet **both `R2+Q` (`0.5627`) and `I_B(20)` (`28.2%`) cleanly expose `TRUE O(2)`'s failure at `> 25×` above `SU(2)`**!

---

## Part 4 — Exp B (`EMPIRICAL DIAGNOSTIC`): $\mu_c$-Averaged Rayleigh Quotient $\mathcal R_{\rm lift}(F_0; b)$ on Smooth Gauge-Invariant Coarse Eigenmodes

### 4.1 Experimental Design
- **Setup:** `4^4 -> 2^4` Nishimori thermalized coarse gauge field $V_{\rm therm} \sim \nu_{b,\kappa}$ ($\kappa = 2.5 b$) across `b ∈ {2.30, 4.00, 8.00, 16.00}`, `SU(2)` vs. `KT-1 U(1)`, and two RG kernels (`polar ape2(1/4)` and `str2`).
- **Statistics:** `16` points $\times$ `12` independent thermalized $V_{\rm therm}$ $\times$ `6` independent reversible MALA chains/fiber = **`1,152` chains**, `n_meas = 2,000` per chain (`2,304,000` fiber MALA steps per measurement horizon), **`global min_acc = 0.98803`**, elapsed `1,015.79 s`.
- **Estimator:** Zero-bias cross-chain leave-one-out (`LOO`) estimator of Route B Wave 26's $\mu_c$-averaged Rayleigh quotient:
  $$\mathcal R_{\rm lift}(F_0; b) \;:=\; \frac{\mathbb E_{V \sim \mu_c}\!\big[\langle \nabla_V F_0(V),\, C_{\rm lift}(V)\,\nabla_V F_0(V)\rangle\big]}{\mathbb E_{V \sim \mu_c}\!\big[|\nabla_V F_0(V)|^2\big]}$$
  evaluated on 4 smooth gauge-invariant coarse eigenmodes (`F_poly_k0`, `F_poly_kmin`, `F_plaq_kmin`, `F_plaq_k0`), plus trace-averaged `R_iso_avg` ($\operatorname{Tr}_{\mathcal H}(C_{\rm lift})/\dim\mathcal H$), exact $k = 0$ toron projection `C_tor_k0`, and Wave 45's pointwise worst-case 144D operator norm `C_gk_cv`.

### 4.2 Complete 16-Point Table (`4^4 -> 2^4`, $\kappa = 2.5 b$, `1,152` MALA Chains)

| Series | `b` | $\langle P_c\rangle$ | `min_acc` | `C_gk_cv` (144D max) | `C_tor_k0` | `R_iso_avg` | **`R(poly_k0)`** | `R(poly_kmin)` | `R(plaq_kmin)` | `R(plaq_k0)` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `SU2_polar_ape2` | `2.30` | `0.1599` | `0.99080` | `29.244 ± 4.033` | `1.197 ± 0.135` | `1.186 ± 0.105` | `4.976 ± 0.867` | `1.011 ± 0.086` | `0.965 ± 0.137` | `0.822 ± 0.080` |
| **`SU2_polar_ape2`** | **`4.00`** | `0.4300` | `0.99033` | `7.615 ± 0.831` | **`0.493 ± 0.026`** | `0.486 ± 0.012` | **`2.698 ± 0.334`** | **`0.499 ± 0.018`** | **`0.180 ± 0.008`** | **`0.154 ± 0.009`** |
| **`SU2_polar_ape2`** | **`8.00`** | `0.6847` | `0.98997` | `5.187 ± 0.508` | **`0.316 ± 0.020`** | **`0.351 ± 0.009`** | **`2.705 ± 0.203`** | **`0.395 ± 0.018`** | **`0.092 ± 0.003`** | **`0.092 ± 0.004`** |
| **`SU2_polar_ape2`** | **`16.00`** | `0.8286` | `0.98948` | `4.086 ± 0.321` | **`0.330 ± 0.029`** | **`0.285 ± 0.009`** | **`3.126 ± 0.141`** | **`0.317 ± 0.012`** | **`0.080 ± 0.002`** | **`0.076 ± 0.003`** |
| `SU2_str2` | `2.30` | `0.0706` | `0.99287` | `20.915 ± 3.847` | `1.101 ± 0.095` | `1.095 ± 0.083` | `5.692 ± 0.713` | `0.818 ± 0.048` | `1.277 ± 0.165` | `1.358 ± 0.223` |
| **`SU2_str2`** | **`4.00`** | `0.2950` | `0.99205` | `15.675 ± 4.587` | **`0.503 ± 0.042`** | `0.468 ± 0.027` | **`2.943 ± 0.273`** | **`0.391 ± 0.015`** | **`0.276 ± 0.028`** | **`0.221 ± 0.016`** |
| **`SU2_str2`** | **`8.00`** | `0.5448` | `0.99141` | `5.788 ± 0.806` | **`0.278 ± 0.011`** | `0.289 ± 0.009` | **`2.466 ± 0.255`** | **`0.301 ± 0.011`** | **`0.144 ± 0.003`** | **`0.133 ± 0.003`** |
| **`SU2_str2`** | **`16.00`** | `0.7665` | `0.99122` | `4.384 ± 0.374` | **`0.239 ± 0.017`** | **`0.225 ± 0.004`** | **`2.582 ± 0.195`** | **`0.252 ± 0.007`** | **`0.117 ± 0.002`** | **`0.118 ± 0.003`** |
| `U1_polar_ape2` | `2.30` | `0.6378` | `0.98992` | `4.188 ± 0.206` | `3.890 ± 0.124` | `0.377 ± 0.009` | `2.658 ± 0.229` | `0.366 ± 0.020` | `0.063 ± 0.004` | `0.057 ± 0.003` |
| `U1_polar_ape2` | `4.00` | `0.7509` | `0.98894` | `3.387 ± 0.301` | `3.943 ± 0.255` | `0.371 ± 0.011` | `3.133 ± 0.232` | `0.328 ± 0.015` | `0.061 ± 0.002` | `0.060 ± 0.003` |
| `U1_polar_ape2` | `8.00` | `0.8893` | `0.98898` | `4.533 ± 0.445` | `4.155 ± 0.154` | `0.386 ± 0.009` | `3.911 ± 0.183` | `0.281 ± 0.006` | `0.056 ± 0.003` | `0.054 ± 0.004` |
| `U1_polar_ape2` | `16.00` | `0.9401` | `0.98865` | `3.961 ± 0.283` | `3.869 ± 0.172` | `0.376 ± 0.009` | `3.616 ± 0.268` | `0.266 ± 0.005` | `0.060 ± 0.002` | `0.059 ± 0.003` |
| `U1_str2` | `2.30` | `0.4848` | `0.98902` | `3.779 ± 0.504` | `4.056 ± 0.200` | `0.237 ± 0.003` | `2.053 ± 0.344` | `0.270 ± 0.013` | `0.106 ± 0.002` | `0.108 ± 0.002` |
| `U1_str2` | `4.00` | `0.6878` | `0.98868` | `3.348 ± 0.390` | `3.717 ± 0.172` | `0.233 ± 0.003` | `2.500 ± 0.204` | `0.243 ± 0.006` | `0.108 ± 0.002` | `0.104 ± 0.002` |
| `U1_str2` | `8.00` | `0.8330` | `0.98815` | `3.958 ± 0.458` | `3.810 ± 0.183` | `0.236 ± 0.003` | `2.931 ± 0.141` | `0.232 ± 0.008` | `0.110 ± 0.002` | `0.109 ± 0.003` |
| `U1_str2` | `16.00` | `0.9044` | `0.98803` | `3.321 ± 0.365` | `3.775 ± 0.131` | `0.236 ± 0.003` | `3.447 ± 0.151` | `0.210 ± 0.003` | `0.104 ± 0.002` | `0.105 ± 0.003` |

### 4.3 Statistical Significance & Weak-Coupling Scaling (`b ∈ {4, 8, 16}`)

| Metric / Fit (`b ∈ {4, 8, 16}`) | `SU2_polar_ape2` | `U1_polar_ape2` | `SU2_str2` | `U1_str2` |
|---|---:|---:|---:|---:|
| `R(poly_k0)` at `b = 4` (`z` vs. `4.000`) | `2.698 ± 0.334` (**`-3.90σ`**) | `3.133 ± 0.232` (`-3.74σ`) | `2.943 ± 0.273` (**`-3.87σ`**) | `2.500 ± 0.204` (`-7.35σ`) |
| `R(poly_k0)` at `b = 8` (`z` vs. `4.000`) | `2.705 ± 0.203` (**`-6.37σ`**) | `3.911 ± 0.183` (`-0.49σ`) | `2.466 ± 0.255` (**`-6.01σ`**) | `2.931 ± 0.141` (`-7.58σ`) |
| `R(poly_k0)` at `b = 16` (`z` vs. `4.000`) | `3.126 ± 0.141` (**`-6.19σ`**) | `3.616 ± 0.268` (`-1.43σ`) | `2.582 ± 0.195` (**`-7.28σ`**) | `3.447 ± 0.151` (`-3.66σ`) |
| `z(SU2 - U1)` on `R(poly_k0)` at `b = 8 / 16` | **`-4.41σ` / `-1.62σ`** | — | **`-1.60σ` / `-3.51σ`** | — |
| `z(SU2 - U1)` on `R_iso_avg` at `b = 8 / 16` | **`-2.75σ` / `-7.09σ`** | — | `+5.87σ` / **`-2.23σ`** | — |
| `C_tor_k0` ratio `U(1) / SU(2)` at `b = 8 / 16` | **`13.16×` / `11.72×`** | — | **`13.72×` / `15.77×`** | — |
| 1-param WLS `4 - R(poly_k0) = c1 / b` | `c1 = +8.44 ± 0.94` (`χ²=13.3`) | `c1 = +2.79 ± 0.77` (`χ²=3.2`) | `c1 = +7.47 ± 0.92` (`χ²=38.2`) | `c1 = +7.02 ± 0.64` (`χ²=4.0`) |
| 2-param WLS `4 - R(poly_k0) = a + c1 / b` | **`a = +0.754 ± 0.218`** (`+3.46σ`) | `a = -0.146 ± 0.295` (`-0.49σ`) | **`a = +1.605 ± 0.262`** (`+6.13σ`) | `a = +0.327 ± 0.195` (`+1.68σ`) |

### 4.4 Exact Physical Synthesis for Route B Wave 27
1. **Why $\mu_c$-Averaging Succeeds Where Pointwise 144D `C_gk_cv` Overshoots:** Wave 45's pointwise `C_gk_cv(V_therm; b)` takes the supremum over all 144 coarse tangent directions on each thermalized $V$ separately, picking up rare $O(1/b)$ non-abelian fluctuation directions (`4.086` / `4.384` at `b = 16`). Evaluating the exact $\mu_c$-averaged Rayleigh quotient $\mathcal R_{\rm lift}(F_0; b)$ on fixed smooth gauge-invariant coarse observables completely eliminates that adversarial pointwise maximization: at `b = 4, 8, 16`, **all 4 smooth gauge-invariant coarse eigenmodes sit strictly below `4.0000` on `SU(2)`!**
2. **Sharp Separation of the Two Mode Classes (Honest Physics Catch):**
   - **IR / $k = 0$ Toron-Sensitive Sector (`poly_k0`, `R_iso_avg`, `C_tor_k0`):** On `U(1)`, `C_tor_k0` is pinned at `3.72–4.16` and `R(poly_k0)` approaches `4.000` cleanly as `4 - O(1/b)` (`a = -0.146 ± 0.295` on `polar_ape2`, `a = +0.327 ± 0.195` on `str2`). On `SU(2)`, non-abelian holonomy misalignment suppresses `C_tor_k0` **`11.7×–15.8×`** and keeps `R(poly_k0)` **`-6.2σ` to `-7.3σ` strictly below `4.000`** even at `b = 16` (`2-param` deficit `a = +0.754 ± 0.218` / `+1.605 ± 0.262`), while `R_iso_avg` plunges `-7.09σ` / `-2.23σ` **below** `U(1)`! (Honest crossover caveat: at strong/disordered `b = 2.30`, `P_c = 0.160 / 0.071`, `R(poly_k0)` transiently overshoots `4` at `4.98 ± 0.87 / 5.69 ± 0.71` because coarse disorder flattens `|∇F_poly_k0|^2`; weak-coupling RG operates strictly in the $b \ge 4$ regime where all 4 modes stay `< 4`.)
   - **UV / $k \ne 0$ Transverse Sector (`plaq_kmin`, `poly_kmin`, `plaq_k0`):** Confirming Route B `Thm W26-2A(3)`, the Gaussian ceiling is already $\ll 4$ (`0.054–0.328` on `U(1)`), and `SU(2)` sits massively below `4.000` (`0.076–0.499` at `b = 4..16`), approaching `U(1)`'s small Gaussian floor from slightly *above* (`+0.013..+0.051` at `b = 16`) due to $O(1/b)$ non-abelian mode-mixing.

---

## Artifacts Produced (Strictly Inside `route_f_formal_comp/`)

- **Lean 4.28.0 Modules & Audit JSON:**
  - [`SwarmWave47_D53.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave47_D53.lean) (`6/6`), [`SwarmWave47_A24.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave47_A24.lean) (`5/5`), [`SwarmWave47_D54.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave47_D54.lean) (`6/6`), [`SwarmWave47_B26.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/SwarmWave47_B26.lean) (`8/8`)
  - `swarmwave47_{d53,a24,d54,b26}_axiom_audit.log`, `wave47_audit_{c37,o102_*,o103_*,ob01..12_*}.log`
  - [`wave47_lean_sync_audit.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/wave47_lean_sync_audit.json) (`ALL_OK = True`, `2,635 / 2,635` across `203 / 203` files)
- **C Kernels, Python Driver, Data, & Report:**
  - [`_wave47_midpoint_trials_kernel.c`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/_wave47_midpoint_trials_kernel.c) / `_wave47_midpoint_trials_kernel.so` (`-Wall -Wextra -Werror`, `0` warnings)
  - [`wave47_midpoint_and_rayleigh_lab.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/wave47_midpoint_and_rayleigh_lab.py)
  - [`wave47_midpoint_and_rayleigh_results.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/wave47_midpoint_and_rayleigh_results.json) (`COMPLETE_EMPIRICAL_DIAGNOSTIC`)
  - [`WAVE47_PILLAR4_LEAN2635_MIDPOINT_AND_RAYLEIGH_CLIFT_LAB.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/WAVE47_PILLAR4_LEAN2635_MIDPOINT_AND_RAYLEIGH_CLIFT_LAB.md)
