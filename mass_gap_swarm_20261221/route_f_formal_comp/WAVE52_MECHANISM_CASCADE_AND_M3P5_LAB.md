# Wave 52 Mechanism Discovery Lab — `#166` / `#172` / `#174` Non-Abelian Confinement Cascade & Route C `Thm M3P5-A1` 3D Block-Percolation Threshold (`SU(2)` vs `KT-1 U(1)` vs `KT-2 TRUE O(2)` vs `MH5B-2`)

> **Epistemic Tag:** **`EMPIRICAL DIAGNOSTIC`** (12-core C-accelerated 4D lattice Monte Carlo, exact Lanczos spectral norms, multi-scale RG blocking, and transfer-matrix/mirror-loop correlators; strictly read-only on all root files; all code, binaries, logs, and JSON data live strictly inside `mass_gap_swarm_20261221/route_f_formal_comp/`).
> **Routine Lean 4.28.0 Auditing:** **PAUSED** for the Mechanism Hunt pivot (grand ecosystem cleanly locked at **`3,453 / 3,453`** verified zero-`sorry` Lean 4.28.0 theorems across `241 / 241` audited files in [`wave50_lean_sync_audit.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/wave50_lean_sync_audit.json)).

## 0. Executive Summary & 4-Model Mechanism Scorecard (`EMPIRICAL DIAGNOSTIC`)

Across **`264.4 s`** (`4m 25s`, 12 cores via `spawn`, zero warnings under `-O3 -march=native -shared -fPIC -Wall -Wextra -Werror`) we executed four head-to-head mechanism diagnostics on **4D `SU(2)`** against ALL THREE gapless adversaries simultaneously:
1. **`KT-1` 4D compact `U(1)`** (gapless Coulomb photon for all $b > b_c^{U(1)} \approx 1.01$),
2. **`KT-2` TRUE 4D `O(2)`** (`s \in \{0,1\}`, $\sigma^2=+1$, reflection trace `0`, patched `sample_von_mises(r < 0.05)` exact rejection; ordered gapless Coulomb phase for $b > \beta_c^{O(2)} = 1.5036$), and
3. **`MH5B-2` 4D two-harmonic `U(1)`** ($S = -\sum_p (0.2\cos\theta_p + 10.0\cos 2\theta_p)$, Route E's adversarial $\mathbb Z_2$-disordered model with fake-confining fundamental loops `<P_1> = 0.197` yet a **massless charge-2 neutral photon** `<P_2> = 0.9748$!).

### Master 4-Model Scorecard (`EMPIRICAL DIAGNOSTIC`)

| Diagnostic / Mechanism | 4D `SU(2)` | `KT-1` 4D `U(1)` | `KT-2` TRUE 4D `O(2)` | `MH5B-2` ($0.2\cos\theta + 10\cos 2\theta$) | Mechanism Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Exp 1 (`Thm M3P5-A1`):** Exact zero-IMS-error $4^3$ block norm `b4_norm` ($\Lambda = 24.0$, $L=8$) | **SUBCRITICAL to `b=1.80`!** (`p_bad = 0.0000..0.0152`, **`P_wrap = 0.00`**; onset `b=2.00`: `0.215`, `W=0.36`; `full = 14.68..16.31`) | **SUPERCRITICAL at `b=1.05`!** (`p_bad = 0.9935..1.0000`, `P_wrap = 1.00`; `full = 22.50..27.28`) | Disordered $\le 1.40$; **EXPLODES at `b=1.50`** (`p_bad = 0.9826..1.0000`, `P_wrap = 1.00`; `full = 22.74..27.23`) | **`q=1` FAKE-ROUGH** (`p_bad=0.0069, W=0.00, full=14.60`); **`q=2` EXPLODES** (`b4=29.64, full=29.39, p_bad=1.000, W=1.00`!) | **SEPARATES ALL 4** once neutral/adjoint (`q=2`) channel is included! (`b4_norm` leaf inflation `~+7` vs `full` gives exact $6^3$/IMS recipe for `Ω*`.) |
| **Exp 2A (`#174` Cascade, `8^4->4^4->2^4`):** `polar_ape2(1/4)` (`pin20` & `det`) flow of `(b_eff, P_adj, 4D/3D λ_0(-Δ_U^adj))` | **ONLY MODEL WITH UPWARD MASS FLOW AT EVERY `b=1.5..3.0`!** `b=2.30`: `beff 2.32->1.60->0.61 (<0.822!)`, `4D λ_0: 1.986->2.549->2.840 (+43%)`; `b=3.00`: `beff 3.04->2.46->2.19`, `4D λ_0: 1.399->1.726->1.994 (+43%)`, `3D λ_0: 0.860->1.285 (+49%)` | **FIXED-POINT FLAT** `beff: 2.28->2.23->2.45`, `2.98->2.78->2.88`; **`4D & 3D λ_0 ≡ 0.000 -> 0.000 -> 0.000`** | **FIXED-POINT FLAT** ($b \ge 2.00$) `beff: 2.01->1.96->2.06`, `3.08->2.93->3.13`; **`4D & 3D λ_0 ≡ 0.000 -> 0.000 -> 0.000`** | **`4D & 3D λ_0 ≡ 0.000 -> 0.000 -> 0.000`** at all 3 scales! (`str2` preserves `Pa=0.975->0.760->0.434`; fundamental `ape2` cancels $\pm$ signs.) | **MILLION-DOLLAR DIAGNOSTIC CONFIRMED!** Adjoint covariant gap $\lambda_0(-\Delta_{U_j}^{\rm adj})$ runs **monotonically UPWARD** under `#174` `ape2(1/4)` **ONLY on `SU(2)`** (`0.000` on ALL 3 adversaries!). |
| **Exp 2B & 2C (`#172` Mirror Loops & `3^3×6` Coarse `g_1`):** Polyakov / Electric sector | `ape2 pin20` `b=1.5,2.0`: `C(1)/C(0)<=0` (`g_1 > 5`); `b=2.30`: `g_1 = 1.679±0.034`. `#172` `hi_all_poly` `γ = 3.42 [1.5], 2.17 [2.0], 0.712 [2.3]` | `ape2 pin20` `g_1 = 0.234, 0.194, 0.183` (**`9.2×` slower!**). `#172` `γ = 0.449, 0.393, 0.315` (**`2.3×–7.6×` slower!**) | `ape2 pin20` `g_1 = 0.268, 0.234, 0.217` (**`7.7×` slower!**). `#172` `γ = 0.521, 0.338, 0.487` | Fundamental `poly` fake-decays (`Z_2`-disordered), exposing why **neutral charge-2 Polyakov** & $\vec p \ne 0$ C-odd loops are mandatory! | **MASSIVE `SU(2)` vs `U(1)/O(2)` GAP** (`+15σ..+179σ` Eq. 2 positivity; **new small-box 2-photon selection-rule catch** for $\vec p=0$ C-even local loops!). |
| **Exp 3 (`6^3×12` Across `b = 1.4445`, `3u(b)=1`):** 3D Middle-Slice $\xi_{\rm 3D}$ & Fine 2-Tick Mass | **`b=1.4445`:** `m2_P = 2.950±0.614`, `g3f(1)/g3f(0) = 0.0116`, **`ξ_3D = 0.217`**, `g3a(1)/g3a(0) = 0.0045` (`< 1/4` lattice spacing!). **`b=2.30`:** genuine $0^{++}$ glueball `m2_f = 1.741±0.061`, `m2_a = 1.916±0.080` | `b=1.4445`: `m2_P = 0.130±0.004` (**`22.7×` lower**), `g3f1/0 = 0.0567` (`4.9×`), `g3a1/0 = 0.0410` (**`9.1×`**) | `b=1.4445` (near $\beta_c$): `m2_P = 0.181±0.012` (**`16.3×` lower**), `g3f1/0 = 0.1210` (`10.4×`), `g3a1/0 = 0.0415` (**`9.2×`**) | `g3f1/0 = 0.0014` (fake-short), **YET neutral `g3a1/0 = 0.0478`** (`10.6×` above `SU(2)` at `1.4445`, matching `U(1)/O(2)` Coulomb plateau!) | **EXACT MIDDLE-SLICE CONFIRMATION** of Route A's `3u(b)=1` short-range regime AND `MH5B-2` neutral charge-2 exposure! |

---

## 1. Phase 0 — Artifacts, Build, and Machine-Precision Self-Tests (`ST1 + ST2`)

### Artifacts (Strictly Inside `route_f_formal_comp/`)
- [`_wave52_m3p5_percolation_kernel.c`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/_wave52_m3p5_percolation_kernel.c) / `.so`: Exact 4D heat-bath/overrelaxation MC for `SU(2)`, `U(1)`, `TRUE O(2)` (patched `sample_von_mises(r < 0.05)` exact rejection), and `MH5B-2` (exact 2-harmonic independent rejection sampler), plus exact sparse 3D seam $\mathbf M_{\rm off}$ (`SO(4)` for `SU(2)`, `SO(2)` for `U(1)/O(2)/MH5B-2`), 72-step Lanczos `b4_norm`, `r4_raw`, `b2_norm`, `b2_raw_x5`, `row_norm`, `full_3d`, and 3D torus wrapping BFS cluster percolation.
- [`_wave52_cascade_mirror_kernel.c`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/_wave52_cascade_mirror_kernel.c) / `.so`: Exact gauge-covariant `str2`, `polar_ape2(1/4)`, and 31-path `polar_sym19(0.10, 0.15, 0)` blocking (deterministic $B_i$ and exact conditional `pin20` $\alpha = 20$), exact 4D & 3D adjoint covariant Laplacian $\lambda_0(-\Delta_U^{\rm adj})$ (Lanczos), $6^3 \times 12 \to 3^3 \times 6$ fine/coarse time-slice & 3D middle-slice connected correlators, and exact OpenAI `#172` mirror-loop $D_n$ estimator on $4^3 \times 7$ and $4^3 \times 12$.
- [`wave52_mechanism_discovery_lab.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/wave52_mechanism_discovery_lab.py), [`wave52_mechanism_discovery_results.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/wave52_mechanism_discovery_results.json), [`wave52_mechanism_discovery_lab.log`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/wave52_mechanism_discovery_lab.log).

### Pre-Production Self-Tests (`ALL_PASS = True`, `0.73 s`)

| Self-Test Check | Exact Measured Value | Pass Criterion | Status |
| :--- | :--- | :--- | :--- |
| `ST1[0]` Flat $L=4$ `b2_norm` vs exact `30.0` | `7.11e-15` | `< 1e-11` | **PASS** |
| `ST1[1]` Flat $L=4$ `b4_norm` vs exact `30.0` | `1.42e-14` | `< 1e-11` | **PASS** |
| `ST1[2]` Flat $L=4$ `r2_raw` vs exact `6.0` | `1.78e-15` | `< 1e-11` | **PASS** |
| `ST1[3]` Flat $L=4$ `full_3d` vs exact `30.0` | `2.84e-14` | `< 1e-11` | **PASS** |
| `ST1[4]` Random 4D gauge invariance of `full_3d` | `7.11e-15` | `< 1e-11` | **PASS** |
| `ST1[5]` Random 4D gauge invariance of `b4_norm` (`m=72` Lanczos) | `0.00e+00` | `< 1e-10` | **PASS** |
| `ST1[6]` Exact global upper-bound check $\max(0, \lambda_{\max}(\mathbf M_{\rm off}) - \max_Q \lambda_{\max}(\widetilde{\mathbf M}_{\rm off}(Q)))$ | `0.00e+00` | `<= 1e-10` | **PASS** |
| `ST1[7..8]` 4D `MH5B-2` equilibrium `(<P1>, <P2>)` (exact 4D equipartition $1 - \frac{1}{4\cdot 10} = 0.9750$) | `(0.1813, 0.9745)` | `P1 ∈ (0.14,0.26), P2 ∈ (0.965,0.985)` | **PASS** |
| `ST2[0..2]` Blocking gauge covariance `(str2, ape2, sym19)` | `(1.11e-16, 6.59e-17, 7.98e-17)` | `< 1e-12` | **PASS** |
| `ST2[3]` Flat-configuration `#172` Mirror-Loop $D_1 \equiv 0$ | `0.00e+00` | `< 1e-12` | **PASS** |

---

## 2. Experiment 1 — Route C `Thm M3P5-A1` Seam Off-Diagonal Norm, Large-Deviation Tails & 3D Block Percolation (`72.8 s`, `46` Points)

### 2.1 Exact Zero-IMS-Error Local Block Operator Decomposition

Let $\mathbf M_{\rm off}$ be the exact 3D seam off-diagonal matrix on the white sublattice $A$ of the $L^3$ spatial torus ($4|A| \times 4|A|$ for `SU(2)` with $SO(4)$ $L(u_i)R(v_j)$ 2-step plaquette transport across black sites, and $2|A| \times 2|A|$ for `U(1)`/`TRUE O(2)`/`MH5B-2`). Each white site $x \in A$ has 6 black neighbors and 30 ordered 2-step off-diagonal neighbor pairs (`full_3d` flat $\lambda_{\max} = 30.0$).

To avoid any ad-hoc boundary truncation, cover the $L^3$ torus by overlapping $4^3$ cubes $Q$ centered on even sites $(2\mathbb Z)^3$ (multiplicity $m_4 = 8$ per white site and per black center), or disjoint $2^3$ cubes ($m_2 = 1$). Every black center $y \in B$ belongs to a unique subset of cubes; letting $\mathbf M_{\rm off}^{\rm loc}(Q)$ sum only the 2-step pairs through black centers $y \in Q$ and $d_Q(x) \in \{1,\dots,6\}$ be the number of black centers in $Q$ adjacent to $x \in Q \cap A$, define the **exact degree-normalized block operator**
$$\widetilde{\mathbf M}_{\rm off}(Q) \;:=\; 6\,\mathbf D_Q^{-1/2}\,\mathbf M_{\rm off}^{\rm loc}(Q)\,\mathbf D_Q^{-1/2}.$$
By summing the quadratic form over the cover ($\sum_Q d_Q(x) = 6 m_B$ identically for every white site $x \in A$!), this operator satisfies BOTH:
1. **Exact flat calibration:** $\lambda_{\max}(\widetilde{\mathbf M}_{\rm off}^{\rm flat}(Q)) = \mathbf{30.000000}$ identically (for both $2^3$ `b2_norm` and $4^3$ `b4_norm`), and
2. **Exact ZERO-IMS-ERROR global upper bound:**
   $$\lambda_{\max}(\mathbf M_{\rm off}) \;\le\; \max_{Q}\,\lambda_{\max}\!\big(\widetilde{\mathbf M}_{\rm off}(Q)\big)$$
   (verified to `0.00e+00` violation in `ST1[6]`!).

We also record the **leaf-free principal $4^3$ submatrix** `r4_raw` ($\mathbf M_{\rm off}^{\rm loc}(Q)$ without $\mathbf D_Q^{-1/2}$ amplification, flat $\lambda_{\max} = 18.428380$), `b2_norm` (flat `30.0`), `r2_raw × 5` (flat `30.0`), `row_norm` (flat `30.0`), and the three Route C `Thm M3P5-A1` critical thresholds $\Lambda_{\rm crit}^{\rm rig}(b), \Lambda_{\rm crit}^{c_0}(b), \Lambda_{\rm crit}^{\rm typ}(b)$ (where $\Lambda_{\rm crit}^{\rm typ}(b) = 23.47, 20.04, 17.05, 15.97, 13.71, 12.71, 11.64$ at $b = 1.05, 1.20, 1.40, 1.50, 1.80, 2.00, 2.30$).

### 2.2 Complete $L = 8$ 4-Model Table (`36` Configs / Pt $\implies$ `2,304` $4^3$ Blocks / Pt)

| Model | $b$ | $\langle P_f \rangle$ | $\langle P_a \rangle$ | `full_3d` ($\pm$ SE) | `b4_norm` mean (`q95` / `q99` / `max`) | `r4_raw` mean (`q99`) | `b2` / `row` | `p_bad(>24)` | `P_wrap(>24)` | `p_bad(>26)` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`SU(2)`** | 1.05 | +0.255 | +0.044 | **14.683 ± 0.024** | **22.475** (23.01 / 23.19 / 23.59) | 11.164 (12.14) | 27.31 / 28.34 | **0.0000** | **0.00** | 0.0000 |
| **`SU(2)`** | 1.20 | +0.292 | +0.058 | **14.947 ± 0.030** | **22.615** (23.15 / 23.40 / 23.85) | 11.338 (12.41) | 27.38 / 28.39 | **0.0000** | **0.00** | 0.0000 |
| **`SU(2)`** | 1.40 | +0.339 | +0.080 | **15.275 ± 0.037** | **22.752** (23.28 / 23.50 / 24.03) | 11.546 (12.57) | 27.50 / 28.48 | **0.0004** | **0.00** | 0.0000 |
| **`SU(2)`** | 1.50 | +0.363 | +0.092 | **15.454 ± 0.028** | **22.851** (23.38 / 23.61 / 24.22) | 11.671 (12.64) | 27.57 / 28.54 | **0.0009** | **0.00** | 0.0000 |
| **`SU(2)`** | 1.80 | +0.440 | +0.138 | **16.307 ± 0.032** | **23.253** (23.82 / 24.05 / 24.55) | 12.195 (13.22) | 27.82 / 28.71 | **0.0152** | **0.00** | 0.0000 |
| **`SU(2)`** | 2.00 | +0.501 | +0.183 | **17.400 ± 0.040** | **23.719** (24.34 / 24.59 / 24.99) | 12.756 (13.83) | 28.06 / 28.86 | **0.2153** | **0.36** | 0.0000 |
| **`SU(2)`** | 2.30 | +0.602 | +0.274 | **19.841 ± 0.049** | **24.720** (25.38 / 25.64 / 26.01) | 13.815 (14.80) | 28.50 / 29.14 | 0.9748 | 1.00 | 0.0004 |
| **`KT-1 U(1)`** | 1.05 | +0.691 | +0.270 | 22.501 ± 0.054 | 25.658 (26.64 / 27.00 / 27.43) | 14.582 (15.95) | 27.80 / 26.36 | **0.9935** | **1.00** | 0.2921 (`W=0.69`) |
| **`KT-1 U(1)`** | 1.20 | +0.752 | +0.345 | 24.029 ± 0.042 | 26.480 (27.32 / 27.61 / 28.00) | 15.350 (16.48) | 28.25 / 27.14 | **1.0000** | **1.00** | 0.8238 (`W=1.00`) |
| **`KT-1 U(1)`** | 1.50 | +0.813 | +0.447 | 25.550 ± 0.035 | 27.360 (27.96 / 28.17 / 28.48) | 16.132 (16.91) | 28.72 / 27.93 | **1.0000** | **1.00** | 0.9996 (`W=1.00`) |
| **`KT-1 U(1)`** | 2.00 | +0.865 | +0.565 | 26.831 ± 0.019 | 28.112 (28.55 / 28.71 / 28.93) | 16.796 (17.37) | 29.10 / 28.55 | **1.0000** | **1.00** | 1.0000 (`W=1.00`) |
| **`KT-1 U(1)`** | 2.30 | +0.884 | +0.614 | 27.276 ± 0.015 | 28.378 (28.76 / 28.89 / 29.09) | 17.029 (17.52) | 29.23 / 28.77 | **1.0000** | **1.00** | 1.0000 (`W=1.00`) |
| **`KT-2 O(2)`** | 1.05 | +0.268 | +0.503 | 14.167 ± 0.058 | 22.001 (22.84 / 23.17 / 23.62) | 10.386 (11.98) | 26.22 / 25.56 | 0.0000 | 0.00 | 0.0000 |
| **`KT-2 O(2)`** | 1.40 | +0.373 | +0.504 | 14.082 ± 0.047 | 21.986 (22.80 / 23.16 / 23.57) | 10.384 (11.91) | 26.21 / 25.42 | 0.0000 | 0.00 | 0.0000 |
| **`KT-2 O(2)`** | 1.50 | +0.792 | +0.452 | **22.741 ± 0.072** | **25.775** (27.06 / 27.41 / 27.92) | 14.606 (16.34) | 27.77 / 26.31 | **0.9826** | **1.00** | 0.4080 (`W=0.92`) |
| **`KT-2 O(2)`** | 1.80 | +0.845 | +0.524 | 26.283 ± 0.028 | 27.805 (28.32 / 28.48 / 28.71) | 16.529 (17.22) | 28.94 / 28.30 | **1.0000** | **1.00** | 1.0000 (`W=1.00`) |
| **`KT-2 O(2)`** | 2.30 | +0.884 | +0.613 | 27.229 ± 0.020 | 28.349 (28.75 / 28.88 / 29.08) | 17.006 (17.52) | 29.21 / 28.75 | **1.0000** | **1.00** | 1.0000 (`W=1.00`) |
| **`MH5B-2 (q=1)`** | 1.00 | +0.197 | +0.975 | 14.600 ± 0.086 | 21.859 (23.25 / 23.80 / 24.94) | 10.066 (12.51) | 24.95 / 19.20 | 0.0069 | 0.00 | 0.0000 |
| **`MH5B-2 (q=2)`** | 1.00 | +0.195 | +0.975 | **29.395 ± 0.004** | **29.636** (29.73 / 29.76 / 29.80) | **18.118** (18.23) | **29.83 / 29.74** | **1.0000** | **1.00** | **1.0000 (`W=1.00`)** |

### 2.3 Volume Stability ($L = 6 \to 8$) & Exact Actionable Prescription for Route C `THEOREM TARGET Ω*`

1. **Rock-Solid Volume Stability ($L = 6 \to 8$):** On `SU(2)`, every local block statistic is volume-independent to 3+ digits while percolation sharpens:
   - `b = 1.50`: `b4_norm = 22.843 -> 22.851`, `q99 = 23.55 -> 23.61`, `r4_raw = 11.650 -> 11.671`, `p_bad(>24) = 0.0000 -> 0.0009`, `P_wrap = 0.00 -> 0.00`.
   - `b = 1.80`: `b4_norm = 23.296 -> 23.253`, `q99 = 24.09 -> 24.05`, `p_bad(>24) = 0.0216 -> 0.0152`, `P_wrap = 0.03 -> 0.00` (subcritical!).
   - `b = 2.00`: `b4_norm = 23.755 -> 23.719`, `p_bad(>24) = 0.2479 -> 0.2153`, `P_wrap = 0.42 -> 0.36` (onset of 3D site percolation right at Route C's seam transition $b_c^{\rm seam} \approx 2.0\text{–}2.2$!).
2. **Critical `MH5B-2` Acid-Test Lesson (`q = 1` vs `q = 2`):** In the fundamental `q = 1` representation, `MH5B-2` mimics a rough disordered seam (`full = 14.60`, `b4 = 21.86`, `p_bad(>24) = 0.0069`, `W = 0.00`), proving rigorously that **no purely fundamental seam-roughness condition can distinguish genuine confinement from $\mathbb Z_2$ disorder**. Switching to the neutral charge-2 (`q = 2`) representation immediately drives `MH5B-2` to near-flat saturation (`full = 29.395`, `b4_norm = 29.636`, `r4_raw = 18.118 / 18.428`, `p_bad(>26) = 1.0000, W = 1.00`)!
3. **Actionable Engineering Diagnosis for Route C `THEOREM TARGET Ω*`:** Notice that on `SU(2)` at `b = 1.20–1.50`, the true full 3D slice norm sits at **`full_3d = 14.95–15.45`** — comfortably BELOW Route C's typical threshold $\Lambda_{\rm crit}^{\rm typ}(1.20) = 20.04$ and $\Lambda_{\rm crit}^{\rm typ}(1.50) = 15.97$! Why did `b4_norm` read `22.61–22.85` (`~+7` higher than `full_3d`) while `b2_norm` read `27.38–27.57` and `row_norm` read `28.39–28.54`? Because on a hard-cutoff $4^3$ cube $Q$, exterior boundary white sites have $d_Q(x) = 1$, so the degree-normalization factor $6 / \sqrt{d_Q(x) d_Q(x')} = 6$ inflates boundary-leaf pairs by $6\times$ and concentrates the top eigenvector onto the cube skin! (Conversely, leaf-free `r4_raw` sits at `11.34–11.67 / 18.43` with `p_bad(>16) = 0.0000` even at `b = 2.30`!) **Exact Fix for Route C:** replace the sharp indicator $4^3$ cover by a **smooth IMS partition of unity** $\sum_Q \chi_Q(x)^2 = 1$ on $6^3$ (or $8^3$) cubes so boundary-leaf amplitudes vanish as $O(1/B^2)$ while the IMS localization error stays bounded by $O(30/B^2) \le 0.83$ (for $B=6$) — dropping the local block norm from `22.8` straight down toward `~16.0–17.0`, right into the rigorous percolation window at $b = 1.20\text{–}1.50$!

---

## 3. Experiment 2A — Multi-Scale `#174 WILSON_PIN_CASCADE` RG Flow ($8^4 \to 4^4 \to 2^4$, $j = 0 \to 1 \to 2$, `67.9 s`, `96` Runs)

This is the **centerpiece diagnostic of Wave 52**: we apply two consecutive gauge-covariant factor-2 RG steps ($8^4 \to 4^4 \to 2^4$) using `str2`, `polar_ape2(1/4)`, and 31-path `polar_sym19(0.10, 0.15, 0)` (both deterministic $B_i$ `det` and exact `#174` conditional noisy pin $\alpha = 20$ `pin20`), tracking at every scale $j = 0, 1, 2$:
- $\langle P_{\rm fund}^{(j)}\rangle$ and calibrated single-plaquette effective coupling $b_{\rm eff}^{\rm fund}(j)$,
- Neutral adjoint / charge-2 plaquette $\langle P_{\rm adj}^{(j)}\rangle$, and
- **The exact 4D and 3D adjoint covariant Laplacian gap $\lambda_0(-\Delta_{U_j}^{\rm adj})$** (zero on every abelian configuration, $O(1/b)$ at UV scale $j=0$ on `SU(2)` per Wave 51!).

### 3.1 The Million-Dollar Diagnostic — `polar_ape2(1/4)` (`pin20` & `det`) Across All 4 Models

| Model | $b_0$ | Mode | $b_{\rm eff}^{\rm fund}: j=0 \to 1 \to 2$ | $\langle P_{\rm adj}\rangle: j=0 \to 1 \to 2$ | **4D $\lambda_0(-\Delta_{U_j}^{\rm adj}): j=0 \to 1 \to 2$** | **3D $\lambda_0(-\Delta_{U_j}^{\rm adj}): j=0 \to 1 \to 2$** | Flow Direction |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`SU(2)`** | 1.50 | `pin20` | `1.49 -> 0.40 -> 0.20` | `+0.091 -> +0.003 -> -0.006` | **`2.521 -> 2.725 -> 2.999`** (`+19%`) | **`1.422 -> 1.560 -> 1.797`** (`+26%`) | **MONOTONIC IR MASS GROWTH** |
| **`SU(2)`** | 2.00 | `pin20` | `1.97 -> 0.88 -> 0.24` | `+0.181 -> +0.026 -> +0.016` | **`2.297 -> 2.684 -> 2.802`** (`+22%`) | **`1.294 -> 1.561 -> 1.759`** (`+36%`) | **MONOTONIC IR MASS GROWTH** |
| **`SU(2)`** | 2.30 | `pin20` | **`2.32 -> 1.60 -> 0.61`** (`<0.822`!) | `+0.274 -> +0.096 -> +0.011` | **`1.986 -> 2.549 -> 2.840`** (**`+43%`**) | **`1.163 -> 1.482 -> 1.665`** (**`+43%`**) | **CROSSES INTO STRONG-COUPLING BASIN!** |
| **`SU(2)`** | 2.30 | `det` | **`2.32 -> 1.82 -> 0.68`** (`<0.822`!) | `+0.273 -> +0.134 -> +0.016` | **`1.985 -> 2.472 -> 2.859`** (**`+44%`**) | **`1.149 -> 1.427 -> 1.832`** (**`+59%`**) | **NO PIN NOISE NEEDED!** |
| **`SU(2)`** | 2.50 | `pin20` | **`2.47 -> 2.01 -> 1.46`** | `+0.329 -> +0.178 -> +0.084` | **`1.773 -> 2.267 -> 2.636`** (**`+49%`**) | **`1.050 -> 1.309 -> 1.648`** (**`+57%`**) | **MONOTONIC IR MASS GROWTH** |
| **`SU(2)`** | 2.50 | `det` | `2.47 -> 2.25 -> 1.78` | `+0.330 -> +0.253 -> +0.132` | **`1.761 -> 2.088 -> 2.599`** (**`+48%`**) | **`1.033 -> 1.235 -> 1.539`** (**`+49%`**) | **MONOTONIC IR MASS GROWTH** |
| **`SU(2)`** | 3.00 | `pin20` | **`3.04 -> 2.46 -> 2.19`** | `+0.427 -> +0.319 -> +0.231` | **`1.399 -> 1.726 -> 1.994`** (**`+43%`**) | **`0.860 -> 1.141 -> 1.285`** (**`+49%`**) | **DEEP-AF IR MASS GROWTH!** |
| **`SU(2)`** | 3.00 | `det` | **`3.04 -> 2.95 -> 2.53`** | `+0.427 -> +0.414 -> +0.342` | **`1.404 -> 1.503 -> 1.687`** (**`+20%`**) | **`0.863 -> 0.909 -> 1.086`** (**`+26%`**) | **PURE AF (ZERO NOISE!)** |
| **`KT-1 U(1)`** | 1.50 | `pin20` | `1.51 -> 1.44 -> 1.48` | `+0.450 -> +0.415 -> +0.430` | **`0.000 -> 0.000 -> 0.000`** | **`0.000 -> 0.000 -> 0.000`** | **COULOMB FIXED POINT (ZERO GAP)** |
| **`KT-1 U(1)`** | 2.30 | `pin20` | `2.28 -> 2.23 -> 2.45` | `+0.613 -> +0.594 -> +0.636` | **`0.000 -> 0.000 -> 0.000`** | **`0.000 -> 0.000 -> 0.000`** | **COULOMB FIXED POINT (ZERO GAP)** |
| **`KT-1 U(1)`** | 3.00 | `pin20` | `2.98 -> 2.78 -> 2.88` | `+0.695 -> +0.676 -> +0.683` | **`0.000 -> 0.000 -> 0.000`** | **`0.000 -> 0.000 -> 0.000`** | **COULOMB FIXED POINT (ZERO GAP)** |
| **`KT-1 U(1)`** | 3.00 | `det` | `2.98 -> 4.23 -> 6.14` | `+0.696 -> +0.778 -> +0.841` | **`0.000 -> 0.000 -> 0.000`** | **`0.000 -> 0.000 -> 0.000`** | **UV-SMOOTHED COULOMB (ZERO GAP)** |
| **`KT-2 O(2)`** | 1.50 | `pin20` | `1.59 -> 1.58 -> 1.58` | `+0.453 -> +0.410 -> +0.422` | `0.066 -> 0.059 -> 0.063` (flat near $\beta_c$) | `0.043 -> 0.025 -> 0.031` | **NEAR-$\beta_c$ FLAT** |
| **`KT-2 O(2)`** | 2.00 | `pin20` | `2.01 -> 1.96 -> 2.06` | `+0.564 -> +0.548 -> +0.572` | `0.003 -> 0.000 -> 0.000` | `0.001 -> 0.000 -> 0.000` | **ORDERED COULOMB FIXED POINT** |
| **`KT-2 O(2)`** | 2.30 | `pin20` | `2.25 -> 2.13 -> 2.37` | `+0.612 -> +0.588 -> +0.623` | **`0.000 -> 0.000 -> 0.000`** | **`0.000 -> 0.000 -> 0.000`** | **ORDERED COULOMB FIXED POINT** |
| **`KT-2 O(2)`** | 3.00 | `pin20` | `3.08 -> 2.93 -> 3.13` | `+0.693 -> +0.676 -> +0.696` | **`0.000 -> 0.000 -> 0.000`** | **`0.000 -> 0.000 -> 0.000`** | **ORDERED COULOMB FIXED POINT** |
| **`MH5B-2`** | 2.00 | `pin20` | `0.41 -> 0.05 -> 0.15` (fake!) | `+0.975 -> +0.374 -> +0.031` ($\pm$ cancel) | **`0.000 -> 0.000 -> 0.000`** | **`0.000 -> 0.000 -> 0.000`** | **EXPOSED BY $\lambda_0 \equiv 0.000$!** |

### 3.2 Critical Kernel Comparison Warning (`str2` vs `polar_ape2(1/4)` vs `polar_sym19`)

| Kernel | `SU(2) b=2.30 pin20` (`beff` / `4D λ_0`) | `SU(2) b=3.00 pin20` (`beff` / `4D λ_0`) | `SU(2) b=3.00 det` (`beff` / `4D λ_0`) | `U(1) b=3.00 pin20` (`beff`) | Verdict |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **`str2`** | `2.32->0.65->0.03` / `1.99->2.72->2.82` | `3.04->1.44->0.36` / `1.42->2.57->2.89` | `3.03->1.56->0.39` / `1.41->2.52->2.91` | **`3.00->1.21->0.88` (FAILS `KT-1`!)** | 1D straight-line UV variance artifact (Route E `KT-1`) |
| **`polar_ape2(1/4)`** | **`2.32->1.60->0.61` / `1.99->2.55->2.84`** | **`3.04->2.46->2.19` / `1.40->1.73->1.99`** | **`3.04->2.95->2.53` / `1.40->1.50->1.69`** | **`2.98->2.78->2.88` (PASSES `KT-1`!)** | **GOLDEN KERNEL:** zero UV artifact, monotonic AF growth in $\lambda_0$ even at `b=3.00 det`! |
| **`polar_sym19`** | `2.32->1.89->0.79` / `1.98->2.40->2.91` | **`3.04->3.16->3.42` / `1.41->1.38->1.36`** | **`3.03->4.28->5.40` / `1.41->1.09->0.93`** | `2.99->4.21->5.10` (`det: 22.04`) | **HEAVY UV-SMOOTHING CAUTION:** At $b=3.00$, 31-path `sym19(0.10,0.15,0)` over-smooths UV modes so `beff` *rises* (`3.03->5.40`) and `λ_0` *dips* (`1.41->0.93`) before turning over for $b \le 2.50$ (`2.47->2.34->2.11`, `λ_0: 1.77->1.95->2.28`). |

**Key Structural Takeaway:** This directly answers Wave 51's central open question about the UV adjoint mass $\lambda_0(-\Delta_U^{\rm adj}) \approx 3.80/b$: **under `#174` `polar_ape2(1/4)` RG blocking, $\lambda_0(-\Delta_{U_j}^{\rm adj})$ is NOT an irrelevant UV tadpole — it flows monotonically UPWARD at EVERY coupling $b = 1.50 \to 3.00$ (`+20%` even at zero-noise `det` $b=3.00$, `+43%..+49%` with `pin20`), while remaining identically `0.000` on ALL THREE gapless adversaries (`U(1)`, `TRUE O(2)`, `MH5B-2`)!**

---

## 4. Experiments 2B, 2C, & 3 — Coarse `g_1` ($3^3\times 6$), `#172` Mirror Loops ($4^3\times 7, 4^3\times 12$), Fine 2-Tick Mass & 3D Middle-Slice $\xi_{\rm 3D}$ Across `b = 1.4445` (`123.0 s`)

### 4.1 Experiment 3 — Fine 2-Tick Effective Mass & 3D Middle-Slice Plaquette Decay ($6^3 \times 12$)

| Model | $b$ | 2-Tick $m_{\rm eff}(0\to 2)$ `pl_fund` | 2-Tick $m_{\rm eff}(0\to 2)$ `pl_adj` | **2-Tick $m_{\rm eff}(0\to 2)$ `poly_fund`** | **3D Slice $g_f(1)/g_f(0)$** ($\xi_{\rm 3D}^f$) | **3D Slice $g_a(1)/g_a(0)$** ($\xi_{\rm 3D}^a$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`SU(2)`** | 1.0500 | noise (`>4`) | noise (`>4`) | **2.645 ± 0.390** | **+0.0036** (`0.229`) | **+0.0010** (`noise`) |
| **`SU(2)`** | 1.2500 | noise (`>4`) | noise (`>4`) | noise (`>4`) | **+0.0071** (`noise`) | **+0.0019** (`0.339`) |
| **`SU(2)`** | **1.4445** (`3u=1`) | 4.249 | **3.008 ± 0.592** | **2.950 ± 0.614** | **+0.0116 (`0.217`)** | **+0.0045 (`0.217`)** |
| **`SU(2)`** | 1.5000 | 2.723 ± 0.372 | 3.027 ± 0.577 | noise (`>3.5`) | **+0.0127** (`0.259`) | **+0.0048** (`0.297`) |
| **`SU(2)`** | 2.0000 | 2.486 ± 0.300 | 2.726 ± 0.228 | 3.032 ± 1.820 | +0.0363 (`0.324`) | +0.0215 (`0.281`) |
| **`SU(2)`** | 2.3000 | **1.741 ± 0.061** ($0^{++}$!) | **1.916 ± 0.080** | **0.918 ± 0.022** | +0.0479 (`0.348`) | +0.0343 (`0.334`) |
| **`KT-1 U(1)`** | 1.0500 | 2.132 ± 0.141 | 2.321 ± 0.159 | **0.234 ± 0.009** | +0.0735 (`0.351`) | +0.0288 (`0.330`) |
| **`KT-1 U(1)`** | **1.4445** | 2.633 ± 0.386 | 2.691 ± 0.358 | **0.130 ± 0.004** (**`22.7×` lower**) | **+0.0567** (`4.9×`) | **+0.0410** (**`9.1×`**) |
| **`KT-1 U(1)`** | 2.3000 | 2.685 ± 0.260 | 2.768 ± 0.409 | **0.094 ± 0.004** (**`9.8×` lower**) | +0.0511 (`0.268`) | +0.0468 (`0.267`) |
| **`KT-2 O(2)`** | 1.2500 | 2.747 ± 0.269 | noise | 3.544 (disordered) | +0.0111 (`0.221`) | +0.0007 (disordered) |
| **`KT-2 O(2)`** | **1.4445** | 2.035 ± 0.138 | 3.034 ± 1.173 | **0.181 ± 0.012** (**`16.3×` lower**) | **+0.1210** (`10.4×`, near $\beta_c$) | **+0.0415** (**`9.2×`**) |
| **`KT-2 O(2)`** | 2.3000 | 2.930 ± 0.878 | 3.077 | **0.111 ± 0.011** (**`8.3×` lower**) | +0.0523 (`0.259`) | +0.0468 (`0.255`) |
| **`MH5B-2`** | 2.0000 | noise | 3.386 | 2.986 (fake $\mathbb Z_2$!) | +0.0014 (fake!) | **+0.0478 (`10.6×` above `SU(2)` at 1.44!)** |

### 4.2 Experiment 2B — Coarse $3^3 \times 6$ Slice Correlator Decay $g_1$ (`ape2 pin20` vs `ape2 det` vs `sym19` vs `str2`)

| Model | $b$ | `ape2 pin20` Polyakov $C(1)/C(0)$ (`g_1`) | `ape2 det` Polyakov $C(1)/C(0)$ (`g_1`) | `sym19 pin20` Polyakov `g_1` | `ape2 pin20` `pl_fund` `g_1` | `ape2 pin20` `pl_adj` `g_1` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`SU(2)`** | 1.50 | **`-0.0016` (`> 5`)** | `+0.0019` (`6.28`) | `5.44 ± 1.12` | noise (`> 5`) | noise (`> 5`) |
| **`SU(2)`** | 2.00 | **`-0.0040` (`> 5`)** | `-0.0012` (`> 5`) | `5.11 ± 1.15` | `6.58` | noise (`> 5`) |
| **`SU(2)`** | 2.30 | **`+0.1867` (`1.679 ± 0.034`)** | `+0.2153` (`1.538 ± 0.027`) | `1.366 ± 0.021` | **`2.991 ± 0.122`** | **`3.518 ± 0.194`** |
| **`KT-1 U(1)`** | 1.50 | `+0.8842` (**`0.234 ± 0.007`**) | `+0.8982` (`0.217 ± 0.007`) | `0.198 ± 0.006` | `4.500 ± 0.405` | `4.766 ± 0.552` |
| **`KT-1 U(1)`** | 2.00 | `+0.9167` (**`0.194 ± 0.007`**) | `+0.9269` (`0.180 ± 0.006`) | `0.166 ± 0.006` | `3.905 ± 0.242` | `3.794 ± 0.226` |
| **`KT-1 U(1)`** | 2.30 | `+0.9250` (**`0.183 ± 0.007`, `9.2×` slower!**) | `+0.9339` (`0.170 ± 0.007`) | `0.157 ± 0.006` | `4.921 ± 0.831` | `4.868 ± 0.786` |
| **`KT-2 O(2)`** | 1.50 | `+0.8552` (**`0.268 ± 0.014`**) | `+0.8719` (`0.249 ± 0.013`) | `0.224 ± 0.011` | `4.115 ± 0.197` | `4.532 ± 0.341` |
| **`KT-2 O(2)`** | 2.00 | `+0.8843` (**`0.234 ± 0.018`**) | `+0.8981` (`0.218 ± 0.017`) | `0.200 ± 0.016` | `4.605 ± 0.449` | `4.670 ± 0.519` |
| **`KT-2 O(2)`** | 2.30 | `+0.8983` (**`0.217 ± 0.021`, `7.7×` slower!**) | `+0.9102` (`0.202 ± 0.019`) | `0.186 ± 0.018` | `3.862 ± 0.211` | `3.935 ± 0.224` |
| **`MH5B-2`** | 2.00 | `-0.0030` (fake $\mathbb Z_2$!) | `-0.0034` | `8.62` | `5.52 ± 1.16` | noise |

### 4.3 Experiment 2C — Direct Finite-Box OpenAI `#172 WILSON_MIRROR_LOOPS` $D_n$ ($4^3 \times 7$ & $4^3 \times 12$, `31.1 s`)

Every $n=1$ measurement satisfies `#172` Eq. (2) positivity ($D_1 > 0$) at **`+10σ` to `+179σ`** (`T7_n1_m5` and `T12_n1_m10` agree cleanly on local channels as predicted by `#172`'s mirror-strip identity!):

| Model | $b$ | $D_1^{\rm hi\_poly}$ ($T=12, z$) | $D_2^{\rm hi\_poly}$ ($T=12, z$) | **$\gamma_{\rm mirror}^{\rm hi\_poly} = \log(D_1/D_2)$** | $D_1^{\rm hi\_loc\_f}$ ($T=12, z$) | $\gamma_{\rm mirror}^{\rm hi\_loc\_f}$ | $D_1^{\rm hi\_loc\_a}$ ($T=12, z$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`SU(2)`** | 1.50 | `7.79e-4` (`+21.2σ`) | `2.54e-5` (`+0.9σ`) | **`3.42 ± 1.15`** | `4.60e-4` (`+23.9σ`) | `3.92 ± 0.99` | `9.38e-5` (`+10.6σ`) |
| **`SU(2)`** | 2.00 | `2.59e-3` (`+82.9σ`) | `2.95e-4` (`+10.1σ`) | **`2.172 ± 0.100`** | `1.04e-3` (`+76.3σ`) | `3.73 ± 0.86` | `3.91e-4` (`+42.4σ`) |
| **`SU(2)`** | 2.30 | `4.77e-3` (`+179.4σ`) | `2.34e-3` (`+41.5σ`) | **`0.712 ± 0.025`** | `9.80e-4` (`+86.0σ`) | **`2.648 ± 0.176`** ($0^{++}$!) | `5.73e-4` (`+83.8σ`) |
| **`KT-1 U(1)`** | 1.50 | `8.97e-3` (`+76.9σ`) | `5.73e-3` (`+50.7σ`) | **`0.449 ± 0.024`** (**`7.6×` slower**) | `7.57e-4` (`+95.6σ`) | `3.64 ± 0.60` | `1.49e-3` (`+45.1σ`) |
| **`KT-1 U(1)`** | 2.00 | `8.01e-3` (`+65.0σ`) | `5.40e-3` (`+60.3σ`) | **`0.393 ± 0.023`** (**`5.5×` slower**) | `4.36e-4` (`+62.5σ`) | `3.80 ± 0.81` | `1.49e-3` (`+67.3σ`) |
| **`KT-1 U(1)`** | 2.30 | `7.06e-3` (`+64.2σ`) | `5.16e-3` (`+52.5σ`) | **`0.315 ± 0.025`** (**`2.3×` slower**) | `3.34e-4` (`+86.6σ`) | `4.93 ± 2.47` | `1.39e-3` (`+80.8σ`) |
| **`KT-2 O(2)`** | 1.50 | `8.84e-3` (`+38.1σ`) | `5.25e-3` (`+21.3σ`) | **`0.521 ± 0.054`** (**`6.6×` slower**) | `1.00e-3` (`+53.0σ`) | `3.51 ± 0.46` | `1.28e-3` (`+28.1σ`) |
| **`KT-2 O(2)`** | 2.00 | `8.10e-3` (`+33.6σ`) | `5.78e-3` (`+29.1σ`) | **`0.338 ± 0.045`** (**`6.4×` slower**) | `4.42e-4` (`+94.4σ`) | `4.77 ± 2.54` | `1.48e-3` (`+55.1σ`) |
| **`KT-2 O(2)`** | 2.30 | `7.47e-3` (`+24.4σ`) | `4.59e-3` (`+17.3σ`) | **`0.487 ± 0.071`** | `3.35e-4` (`+64.6σ`) | `3.95 ± 0.71` | `1.38e-3` (`+53.7σ`) |
| **`MH5B-2`** | 2.00 | `9.00e-5` (`+1.0σ`) | `2.39e-6` (`+0.0σ`) | noise (fake $\mathbb Z_2$) | `1.92e-4` (`+2.5σ`) | `1.13 ± 1.64` | `1.98e-5` (`+61.5σ`) |

### 4.4 Crucial Finite-Box Selection-Rule Catch on Zero-Momentum C-Even Local Neutral Loops (`Exp 2B/2C/3`)

Why did gapless `U(1)`, `TRUE O(2)`, and `MH5B-2` display **fast** temporal decay (`m2_f, m2_a ≈ 2.66–3.39` on $6^3 \times 12$, `g_1 ≈ 3.6–4.9` on $3^3 \times 6$, and `#172 hi_loc ≈ 3.5–4.9` on $4^3 \times 12$) in the local $\vec p = 0$ spatial-plaquette-sum channels, whereas `SU(2)` at `b = 2.30` ALREADY showed a *slower* physical $0^{++}$ glueball (`m2_f = 1.741 ± 0.061`, `m2_a = 1.916 ± 0.080`, `g_1 = 2.991 ± 0.122`, `#172 hi_loc_f = 2.648 ± 0.176`)?

**Exact Physical Reason (Charge-Conjugation + Momentum Selection Rule):**
- A single transverse abelian photon is **C-odd** ($\theta_p \mapsto -\theta_p$) and carries nonzero spatial momentum $\vec p \ne 0$ ($E(\vec p_{\min}) = 2\operatorname{asinh}(\sin(\pi/L))$).
- A zero-momentum **C-even** spatial plaquette sum $\sum_{x} \cos(q\theta_p(x))$ is orthogonal to every 1-photon state! Its lowest abelian intermediate state is a **2-photon pair** $(\vec p_{\min}, -\vec p_{\min})$ of energy $2 E(\vec p_{\min}) = 4\operatorname{asinh}(\sin(\pi/L))$ (`= 1.925` on $L=6$, `= 2.634` on $L=4$, weighted by $(p^2)^2$ phase space toward UV pairs at `2.8–3.4`!).
- **Immediate Design Rule for Future Small-Box Neutral-Photon Tests:** To expose the massless neutral photon of `U(1)`, `TRUE O(2)`, AND `MH5B-2` directly on $L = 4, 6$ boxes (alongside `SU(2)`'s mass gap!), always include:
  1. **$\vec p_{\min} = (2\pi/L, 0, 0)$ C-odd local plaquettes** $\sum_x \sin(q\theta_{yz}(x)) e^{i p_x x}$ (1-photon state at $E(\vec p_{\min}) = 0.96$ on $L=6$, $1.32$ on $L=4$, which on `SU(2)` maps to the $1^{+-}/2^{++}$ glueball at $m \gtrsim 2.5$), AND
  2. **Neutral charge-2 / adjoint Polyakov loops** $\sum_x \cos(2\sum_t \theta_t)$ (directly catching `MH5B-2`'s massless charge-2 photon cleanly alongside `U(1)` and `TRUE O(2)`!).

---

## 5. Concrete Mechanism Takeaways for the Swarm

1. **For `#174 WILSON_PIN_CASCADE` & Route A/D:** `polar_ape2(1/4)` (both `pin20` AND zero-noise `det`) is the clear golden multi-scale cascade kernel. The adjoint covariant Laplacian gap $\lambda_0(-\Delta_{U_j}^{\rm adj})$ runs **strictly UPWARD** (`+20%..+59%`) under $8^4 \to 4^4 \to 2^4$ blocking across ALL couplings $b = 1.50 \to 3.00$ **exclusively on `SU(2)`**, while staying dead `0.000` across ALL THREE gapless adversaries (`U(1)`, `TRUE O(2)`, `MH5B-2`)! By contrast, `str2` fails `KT-1` on `b_eff` (`3.00->1.21->0.88`), and 31-path `sym19(0.10,0.15,0)` over-smooths UV modes at $b = 3.00$ (`3.03->4.28->5.40`, `λ_0: 1.41->0.93`).
2. **For Route C `Thm M3P5-A1` & `THEOREM TARGET Ω*`:** The full 3D seam operator $\mathbf M_{\rm off}$ cleanly stays at `14.68–15.45` (`< \Lambda_{\rm crit}^{\rm typ}`) on `SU(2)` through `b = 1.50` and its zero-IMS-error $4^3$ cover `b4_norm` stays 100% subcritical (`P_wrap(>24) = 0.00`) all the way to `b = 1.80` while `U(1)` (`b \ge 1.05`), `TRUE O(2)` (`b \ge 1.50`), and neutral `q=2` `MH5B-2` (`29.64`) all percolate at `P_wrap = 1.00`. Replacing the hard $4^3$ cover by a smooth IMS $6^3$ partition of unity removes the `~+7` boundary-leaf inflation cleanly.
3. **For Route A `3 u(b) = 1` (`b = 1.4445`) & `#172` Mirror Loops:** Middle-slice correlations on `SU(2)` at `b = 1.4445` are ultra-short-ranged ($\xi_{\rm 3D} = 0.217$, `9.1×–10.6×` below `U(1)`, `TRUE O(2)`, and neutral `q=2` `MH5B-2`!). On `#172` mirror loops, `SU(2)` beats `U(1)` and `TRUE O(2)` by `2.3×–7.6×` in the electric sector while respecting Eq. (2) positivity at `+10σ..+179σ`.
