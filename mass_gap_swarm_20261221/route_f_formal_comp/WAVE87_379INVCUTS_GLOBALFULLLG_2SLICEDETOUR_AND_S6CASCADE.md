# Wave 87 — Direct 4D Benchmarks of OpenAI `#378–#379` Invariant Alternating Cuts, Global Periodic `8^4 -> 4^4` `SYM79_ISO4D` Fiber Hessian (`Riem` vs. Balaban `fullLG Exp`), `#374` Open 2-Slice Slabs & `8+8` Factorized Subsets, and High-Precision `S_6 (kp = 20.0)` Cascade + `#346` Bridge

- **Agent:** Route F — Agent 6 (12-Core C-Accelerated Computational Lattice Verifier)
- **Date:** 2026-12-27
- **Strict Epistemic Labeling:**
  - **Phase 0 (`ST1–ST5`):** **`DETERMINISTIC BENCHMARK`** / exact combinatorial census & locality check (`5 / 5 PASS` in `6.17 s`).
  - **EXP 1, EXP 2, EXP 3, EXP 4:** **`EMPIRICAL DIAGNOSTIC`** (4D Monte Carlo / Krylov-Lanczos diagnostic; ZERO `#218` Rayleigh lower-bound claims; ZERO claims of proving lower bounds on $\sup_f \Gamma(f)$ or the continuum mass gap).
  - **Lean 4.28.0 Status:** Routine disk Lean locking remains **PAUSED** at **`3,453 / 3,453`** verified zero-`sorry` theorems across **`241 / 241`** audited files (`wave50_lean_sync_audit.json`).
- **Artifacts (strictly inside `route_f_formal_comp/`, zero external writes):**
  - C kernel: [`_wave87_kernel.c`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/_wave87_kernel.c) $\to$ `_wave87_kernel.so` (`743,168` bytes, compiled `-O3 -march=native -shared -fPIC -Wall -Wextra -Werror`, **`0` warnings**).
  - Drivers: [`wave87_phase0_exp1_379_exp3_slab.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/wave87_phase0_exp1_379_exp3_slab.py) (`144.5 s`), [`wave87_exp2_globalhess_exp4_s6cascade.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/wave87_exp2_globalhess_exp4_s6cascade.py) (`1,468.0 s`, with `OPENBLAS/VECLIB/OMP_NUM_THREADS=1` preventing 12-worker macOS BLAS oversubscription).
  - Structured results: [`wave87_results.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/wave87_results.json) (**`GLOBAL ALL_PASS = True`**, `EXP1/2/3/4_COMPLETE = True`).

---

## Executive Summary (Four Headline Mechanism Breakthroughs)

1. **EXP 1 — Direct 4D Knockout of OpenAI `#378–#379` (`WILSON_CUT_MULTIPLICITY` & `WILSON_INVARIANT_CUTS`, `P = 6, 8, 12`, `129.89 s`, `EMPIRICAL DIAGNOSTIC`):**
   - **Confined `SU(2)` (`b = 1.50, 2.00`):** `# {j : sigma_j > (0.30/0.50/0.70/0.85)} = 0 / 0 / 0 / 0` across **ALL THREE volumes $P = 6, 8, 12$** (`b1_I_cv = 0.0560–0.1376`, `sig_poly = 0.0221–0.0832`).
   - **Massive Volume Collapse at Crossover `SU(2) b = 2.50` ($P = 6 \to 8 \to 12$):** `b1_I_cv` plunges **`4.28×`** (`0.5132 -> 0.4326 -> 0.1200`), dropping a further **`-31.2%`** to **`0.0826`** under `#378 §5` `1%` rare-event TV trimming (`0.0656` at `5%`), while `sig_poly` plunges `0.9030 -> 0.8374 -> 0.3221` and `#noninv > (0.30/0.50/0.70/0.85)` collapses **`3/3/3/3 -> 3/3/3/0 -> 3/0/0/0`** (**ZERO modes `> 0.50` at $P = 12$!**). Even weak-coupling `SU(2) b = 3.00` drops monotonically `b1_I_cv = 0.7711 -> 0.6683 -> 0.6008` (`sig_poly: 0.9583 -> 0.8510`).
   - **Exploding Gapless Control Multiplicities (`KT-1 U(1)` & `KT-2 TRUE O(2)`):** On `U(1) b = 2.50`, `b1_I_cv` **climbs** `0.9579 -> 0.9723 -> 0.9776` (`100.0%` immune to `1%` & `5%` TV trimming: `0.9779 / 0.9777`!), `sinU1` climbs `0.6737 -> 0.7644 -> 0.8750`, and `#noninv > (0.30/0.50/0.70/0.85)` **explodes `15/9/3/3 (P=6) -> 27/27/9/3 (P=8) -> 45/27/27/9 (P=12)`** (`27` modes `> 0.70` and `9` modes `> 0.85` at $P = 12$ vs. `0` above `0.50` on `SU(2)`!). `TRUE O(2)` stays Coulomb-locked at `b1_I_cv = 0.848–0.968` (untouched by TV trimming) with `#noninv > 0.30 = 9 -> 9 -> 15` (`b = 3.00`).

2. **EXP 2 — Global Periodic `8^4 -> 4^4` (`dim = 49,152`) `SYM79_ISO4D` Fiber Hessian: Balaban `fullLG Exp` Unlocks `100.0%` Global RAW Convexity at `#307`'s `b_0 = 5.60` (`1,369.94 s`, `EMPIRICAL DIAGNOSTIC`):**
   - **Decisive Adjudication of Wave 86 EXP 4 (`2^4` Dirichlet Blocks) & Wave 186 `Obstruction E186-1`:**
     - **Honest Catch at `b_0 = 4.39`:** On global periodic `8^4 -> 4^4`, `b_0 = 4.39` is **NOT** convex RAW (`Riem_xi8`: `0/12`, `min = -0.804`, `p50 = -0.520`, `n_neg >= 9.83`; `BE +2/b_0`: `4/12`, `min = -0.348`, `n_neg = 1.58`; `Exp_fullLG_xi8` RAW: `0/12`, `min = -0.605`, `p50 = -0.207`, `n_neg = 6.42`). Thus Wave 86 EXP 4's `864/864 = 100%` (`+1.19 / +1.38 b_0`) on `2^4` Dirichlet blocks carried a `~+1.5 b_0` Dirichlet boundary-clamping gap, confirming why `b_0 = 4.39` requires 1-step UV smoothing (Wave 79 EXP 1) or starting at `b_0 >= 5.60`. Moreover, at `b_0 = 4.39`, raising `kp` (`12.015 -> 20.0`) amplifies large-angle defects (`Riem_xi8 min: -0.804 -> -1.519`, `BE pc: 4/12 -> 1/12`).
     - **BREAKTHROUGH AT `#307`'s RIGOROUS `b_0 = 5.60`:**
       - At `SU2_kp12` (`N = 24`, `1,179,648` fine DOFs): `Riem_xi8` RAW is `22/24` (`min = -0.091`, `p50 = +0.253`, `n_neg = 0.12`), **`Riem BE (+2/b_0)` is `24/24 = 100.0%` across ALL THREE `xi_gf ∈ {4, 8, 16}` (`min = +0.156 / +0.266 / +0.316 b_0`, `0.00` neg modes)**, **AND Balaban's covariant `fullLG` exponential-coordinate chart (`Exp_fullLG`) IS `24 / 24 = 100.0%` GLOBALLY CONVEX EVEN RAW (ZERO RICCI SHIFT!) AT BOTH `xi_gf = 4` (`min = +0.188, p50 = +0.340 b_0`) AND `xi_gf = 8` (`min = +0.204, p10 = +0.349, p50 = +0.461 b_0`, `0.00` NEGATIVE MODES!!)** — lifting the global worst-case RAW floor by **`+0.389 b_0` (`xi=4`) and `+0.295 b_0` (`xi=8`)**!
       - At `SU2_kp20` (`N = 12`): at `b_0 = 5.60`, **EVEN `Riem` becomes `12/12 = 100.0%` GLOBALLY CONVEX RAW at ALL THREE `xi_gf = 4, 8, 16`** (`min = +0.012 / +0.047 / +0.062 b_0`, `BE min = +0.369 / +0.404 / +0.419 b_0`, `0.00` neg modes!), alongside `Exp_fullLG` `12/12 = 100.0%` RAW (`min = +0.190 / +0.209 b_0`, `p50 = +0.344 / +0.446 b_0`)!
     - **Deep Weak Coupling (`b_0 = 8.00, 12.0`):** **`48 / 48 = 100.0%` RAW** across every chart & `xi_gf` (`Exp_fullLG_xi8` RAW `min = +1.012 / +0.988 b_0` at `b_0 = 8.00`, `+1.386 / +1.396 b_0` at `b_0 = 12.0`), while `KT-1 U(1)` stays locked near the flat floor (`96/96 = 100%`, `min(xi8) = +1.839 -> +1.950`, `Exp == Riem` exact).

3. **EXP 3 — `#374` Exact Combinatorial Census, `8+8`-Factorized 16-Link Subset, & Open 2-Slice Slabs (`7.93 s`, `EMPIRICAL DIAGNOSTIC` — Direct Input for Agents 1 & 3):**
   - **Exact Combinatorial Census (`ST3`, `DETERMINISTIC BENCHMARK`):** The `4` cross-side faces of Wave 86's 24-link set are literally the 4 normal translates $p_0 \pm \hat e_2, p_0 \pm \hat e_3$: `{(0,0,0,1;0,1), (0,0,0,L-1;0,1), (0,0,1,0;0,1), (0,0,L-1,0;0,1)}`. Hence every zero-cross-face subset has $\le 8$ detours (`12` links), while pairing opposite sides `{0,1} <- {+2,-2}` and `{2,3} <- {+3,-3}` yields an **exact `8+8`-factorized 16-link `(3,3,3,3)` subset (`16` links, `16` multi-link faces, `0` cross-pair faces!)**.
   - **3A (`6^4` Cube):** Exact `8+8`-factorized 16-link `(3,3,3,3)` cuts $|M|^4$ **`35.3%` below `#374` `(2,2,2,2)` at `b = 1.02`** (`0.04099 -> 0.02650`, $\mathbb E_*|PH|^2 = 1.969 = 1.60×$ higher!) and **`22.1%` at `1.455`** (`0.12901 -> 0.10047`). Maximal zero-cross-face asymmetric 12-link `(5,1,1,1)` cuts $\prod |M_i|$ **`21.6%` below `#374` at `1.02`** (`0.03005 -> 0.02357`) and **`10.8%` at `1.455`** (`0.11019 -> 0.09835`).
   - **3B (Open 2-Slice Slabs `2×6^3` & `2×8^3`, `< 1.5%` volume dependence):**
     - Temporal deleted face (`5,5,4,4` detours): all-available detours crush $|M|^4$ **`7.30×–7.41×` below zero-cross-face `(2,2,1,1)` at `b = 1.02`** (`0.03677 -> 0.00505` on `2×8^3`, **`11.35×` below 0-detour `0.05734`**, coupled `0.00471`, $\mathbb E_*|PH|^2$ `3.45×`: `0.925 -> 3.189`), and **`2.80×–2.88×` at `1.455`** (`0.11661 -> 0.04165`, coupled `0.03666`).
     - Spatial boundary deleted face (`4,4,4,4` detours): all-available detours crush $|M|^4$ **`7.31×–7.39×` below zero-cross-face `(2,2,2,1)` at `b = 1.02`** (`0.02494 -> 0.00341` on `2×8^3`, **`14.25×` below 0-detour `0.04858`**, coupled `0.00320`, $\mathbb E_*|PH|^2$ `2.54×`: `1.125 -> 2.860`), and **`2.92×–2.94×` at `1.455`** (`0.08676 -> 0.02975`, coupled `0.02592`).

4. **EXP 4 — High-Precision `576`-Snapshot `S_6 (kp = 20.0)` Multi-Step Cascade & `#346` `k = 2` Bridge (`97.8 s`, `EMPIRICAL DIAGNOSTIC`):**
   - **4A (`16^4 -> 8^4 (V_1) -> 4^4 (V_2)` at `kp = 20.0 * b_0`):** Zero-overshoot `S_6` drives `SU(2)` strictly downward **`4.39 -> 3.372(51) -> 3.076(179)`** and **`5.60 -> 4.670(35) -> 4.200(212)`**, while `U(1)` stays flat/high (`3.702(58) -> 4.021(436)` and `5.088(101) -> 5.205(416)`). Pure non-Abelian AF shifts match 1-loop `+0.2575` (`V_1`) & `+0.5150` (`V_2`) within `0.91σ–1.50σ`: `b_0 = 4.39`: `+0.3296(769) / +0.9443(4718)`; `b_0 = 5.60`: `+0.4177(1069) / +1.0045(4669)`.
   - **4B (`#346` `k = 2` Bridge on `12×6^3, ell = 2` at `S_6`-Matched Couplings):** Across `V_1 -> V_2` from `b_0 = 4.39`, `SU(2)` `PolySp rho` **drops** `+0.3238(263) [+6.7σ < 0.50] -> +0.2912(148) [+14.1σ < 0.50]`, while `U(1)` **climbs** `+0.4501(110) -> +0.4748(111)` (`-9.9σ` opposite-direction divergence!). At `b_0 = 5.60 V_2`, `SU(2)` (`4.200`) already sits at `+0.3038(192)` (`+10.2σ < 0.50`), and marching down to `2.40 -> 1.90 -> 1.455` collapses `PolySp rho` to `+0.2193(154) [+18.2σ] -> -0.0117(120) [+42.8σ] -> +0.0112(130) [+37.7σ]`.

---

## Section 0 — Phase 0 Ironclad Self-Tests (`5 / 5 PASS` in `6.17 s`, `0` Compiler Warnings)

| Test | Epistemic Tag | Key Quantitative Audits | Verdict |
|---|---|---|---|
| **ST1** (`#378/#379` Square Law & CCA Zero-Bias) | `DETERMINISTIC BENCHMARK` | `320 / 320` exact Eq. (1)–(2) checks (`0 / 0` violations); white-noise `K = 14` CCA `full = 0.2010` vs. split-half `CV = 0.0517` (`3.89×` overfit suppression). | **PASS** |
| **ST2** (`4^4 -> 2^4` Global `SYM79_ISO4D` Fiber Hessian Matvec, `Riem` & `Exp`) | `DETERMINISTIC BENCHMARK` | `SU(2)`: `sym_Riem = 4.23e-15`, `sym_Exp = 9.15e-14`, `exp_2nd_fd_rel = 1.67e-7`, `covariant_fullLG_E_err = 1.36e-12`, exact gauge-inv `gi_lmin_diff = 5.01e-12` (`lmin = 0.339145`). `U(1)`: `sym_Riem = 6.61e-14`, `sym_Exp = 2.34e-15`, `exp_2nd_fd_rel = 9.45e-8`, `covariant_fullLG_E_err = 2.84e-14`, `gi_lmin_diff = 4.32e-12` (`lmin = 1.721765`), exact `H_Riem == H_Exp` to `5.19e-12`. | **PASS** |
| **ST3** (`#374` Subset Census & Open 2-Slice Slab Staple) | `DETERMINISTIC BENCHMARK` | `L = 6` exact `4` cross-side faces in 24-link set: `{(0,0,0,1;0,1), (0,0,0,5;0,1), (0,0,1,0;0,1), (0,0,5,0;0,1)}`; 16-link `(3,3,3,3)` = `16` links, `16` multi-link faces, **`0` cross-pair faces**; 12-link `(5,1,1,1)` = `12` links, `8` faces, **`0` cross-side faces**; open 2-slice slab staple vs. action err `= 8.41e-13` (temporal del) & `1.23e-12` (spatial del). | **PASS** |
| **ST4** (EXP 1 Slice Features 4D Gauge Invariance) | `DETERMINISTIC BENCHMARK` | Random 4D local gauge transformation across `SU(2)`, `U(1)`, and mixed-parity `TRUE O(2)`: **`max_gauge_err = 8.88e-16`**. | **PASS** |
| **ST5** (`#346` Bridge Locality & Haar `b = 0`) | `EXACT LOCALITY + HAAR CHECK` | Exterior links untouched (`ext_diff = 0.0`); Haar `b = 0` Polyakov correlation `= -0.12437`. | **PASS** |

---

## Section 1 — EXP 1: OpenAI `#378–#379` Invariant Alternating Cuts on Periodic $P^4$ (`129.89 s`, `EMPIRICAL DIAGNOSTIC`)

We sample $1,080$ equilibrated configurations (`12` independent chains) on periodic $P^4$ ($P \in \{6, 8, 12\}$; $M = P/2 \in \{3, 4, 6\}$ alternating even/odd hyperplane cuts) for `SU(2)`, `KT-1 U(1)`, and `KT-2 TRUE O(2)` across $b \in \{1.50, 2.00, 2.50, 3.00\}$. On each slice we compute the 14-feature $\mathcal I$-invariant basis (center/charge-conjugation/spatial-translation invariant plaquette, rectangle, chair, and $|W_{\rm poly}|^2$ observables, evaluated via split-half cross-validated CCA `b1_I_cv` and full-sample `b1_I_full`) alongside non-invariant character sectors (Polyakov loops $W_{\rm poly}$, $p_s \ne 0$ spatial-momentum modes, and `U(1)` $C$-odd $\sin\theta_p$ modes), `#378 §5` rare-event TV trimming (`1%`, `5%`), and the `#378` slow-mode count $\#\{j : \sigma_j > s\}$ for $s \in \{0.30, 0.50, 0.70, 0.85\}$.

### Table 1A — Volume Scaling $P = 6 \to 8 \to 12$ at Crossover $b = 2.50$ and Confined / Weak Couplings

| Group | $b$ | $P$ | $b_1^{\rm CV}(\mathcal I)$ | $b_1^{\rm trim\,1\%} / b_1^{\rm trim\,5\%}$ | $\sigma_{\max}^{\rm poly}$ | $\sigma_{\max}^{\sin U(1)}$ | $\#_{\rm noninv} > (.30 / .50 / .70 / .85)$ | $\#_{\mathcal I}^{\rm CV} > (.30 / .50)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`SU(2)`** | `1.50` | `6 / 8 / 12` | `0.0560 / 0.0758 / 0.0617` | `0.0656 / 0.0370 / 0.0600` (`1%`) | `0.0248 / 0.0243 / 0.0292` | `—` | **`0/0/0/0` $\to$ `0/0/0/0` $\to$ `0/0/0/0`** | `0/0` all $P$ |
| **`SU(2)`** | `2.00` | `6 / 8 / 12` | `0.1162 / 0.1376 / 0.1005` | `0.0778 / 0.1129 / 0.0992` (`1%`) | `0.0832 / 0.0221 / 0.0273` | `—` | **`0/0/0/0` $\to$ `0/0/0/0` $\to$ `0/0/0/0`** | `0/0` all $P$ |
| **`SU(2)`** | **`2.50`** | **`6`** | **`0.5132`** | `0.5199 / 0.5294` | `0.9030` | `—` | `3 / 3 / 3 / 3` | `1 / 1` |
| **`SU(2)`** | **`2.50`** | **`8`** | **`0.4326`** | `0.4296 / 0.4453` | `0.8374` | `—` | `3 / 3 / 3 / 0` | `1 / 0` |
| **`SU(2)`** | **`2.50`** | **`12`** | **`0.1200`** (`4.28×` drop!) | **`0.0826 / 0.0656`** (`-31%`!) | **`0.3221`** | `—` | **`3 / 0 / 0 / 0`** (**`0 > 0.50`!**) | **`0 / 0`** |
| **`SU(2)`** | `3.00` | `6 / 8 / 12` | `0.7711 / 0.6683 / 0.6008` | `0.7698 / 0.6673 / 0.5978` (`1%`) | `0.9583 / 0.9597 / 0.8510` | `—` | `9/3/3/3` (monotonic drop in $b_1, \sigma$) | `1 / 1` |
| `KT-1 U(1)` | `1.50` | `6 / 8 / 12` | `0.8948 / 0.9146 / 0.9037` | `0.8951 / 0.9145 / 0.9042` (`1%`) | `0.9780 / 0.9850 / 0.9758` | `0.6222 / 0.7270 / 0.8240` | `27/9/3/3 -> 27/21/9/3 -> 39/27/15/3` | `1/1 -> 2/1` |
| `KT-1 U(1)` | **`2.50`** | **`6`** | `0.9579` | `0.9593 / 0.9599` | `0.9910` | `0.6737` | `15 / 9 / 3 / 3` | `2 / 1` |
| `KT-1 U(1)` | **`2.50`** | **`8`** | `0.9723` | `0.9722 / 0.9719` | `0.9931` | `0.7644` | `27 / 27 / 9 / 3` | `2 / 1` |
| `KT-1 U(1)` | **`2.50`** | **`12`** | **`0.9776`** (climbing!) | **`0.9779 / 0.9777`** (`0%` trim!) | **`0.9917`** | **`0.8750`** | **`45 / 27 / 27 / 9`** (**EXPLODING!**) | `2 / 2` |
| `KT-1 U(1)` | `3.00` | `6 / 8 / 12` | `0.9751 / 0.975+ / 0.9771` | `0.9750 / ... / 0.9771` (`1%`) | `0.9922 / ... / 0.9922` | `0.6251 / ... / 0.8780` | `27/9/3/3 -> ... -> 45/27/27/9` | `3 / 2` (`P=12`) |
| `KT-2 O(2)` | `1.50` | `6 / 8 / 12` | `0.9029 / 0.8696 / 0.8239` | `0.9040 / 0.8680 / 0.8224` (`1%`) | `0.9737 / 0.9747 / 0.9344` | `—` | `9/3/3/3 -> 9/9/3/3 -> 9/9/3/3` | `1 / 1` |
| `KT-2 O(2)` | **`2.50`** | `6 / 8 / 12` | `0.9448 / 0.9653 / 0.8480` | `0.9440 / 0.9659 / 0.8472` (`1%`) | `0.9708 / 0.9859 / 0.9135` | `—` | `9/3/3/3 -> 9/9/3/3 -> 9/9/3/3` | `1 / 1` (`P=12`) |
| `KT-2 O(2)` | `3.00` | `6 / 8 / 12` | `0.9678 / ... / 0.8544` | `0.9677 / ... / 0.8518` (`1%`) | `0.9845 / ... / 0.8584` | `—` | `9/3/3/3 -> ... -> 15/9/3/3` | `1 / 1` (`P=12`) |

### Key Physical & Technical Findings (EXP 1)
- **Decisive Volume Separation of `#378–#379`:** On `SU(2) b = 2.50`, increasing the torus size from $P = 6 \to 12$ collapses the invariant cut singular value $b_1^{\rm CV}(\mathcal I)$ by **`4.28×`** (`0.5132 -> 0.1200`) and eliminates **every single** non-invariant mode above `0.50` (`3/3/3/3 -> 3/0/0/0`). On `KT-1 U(1) b = 2.50`, the exact same volume scaling drives $b_1^{\rm CV}(\mathcal I) \to 0.9776$ and triples the slow-mode multiplicity (`15/9/3/3 -> 45/27/27/9`, with `27` modes above `0.70` and `9` above `0.85`, led by the linear $C$-odd photon $\sin\theta_p$ climbing `0.674 -> 0.764 -> 0.875`).
- **`#378 §5` Rare-Event TV Trimming Signature:** Trimming the top `1%` / `5%` extreme slice-norm events reduces `SU(2) b = 2.50 (P=12)` `b1_I_cv` by **`-31.2%` / `-45.3%`** (`0.1200 -> 0.0826 -> 0.0656`), confirming that the residual `P = 12` correlation at `b = 2.50` is dominated by rare Polyakov fluctuations. On `U(1)` and `TRUE O(2)`, `1%` and `5%` trimming move `b1_I_cv` by **`< 0.3%`** — bulk Coulomb photons are 100% immune to rare-event trimming.
- **Exact Scope Note on `#379` Eq. (1):** On small boxes (`P = 6, 8`) at `SU(2) b = 2.50, 3.00`, `sig_max(poly) / sqrt(b1_I_full) = 1.079–1.209` solely because a finite 14-feature centered CCA basis yields a strict lower bound $b_1^{\rm finite}(\mathcal I) \le b_1(\mathcal I)$ (and `#379` Eq. (1) holds for the full $L^2(\mathcal I)$ supremum including the $b_0 = 1$ mean mode of $|W_{\rm poly}|^2$). Once `P = 12` decouples $W_{\rm poly}$ at `b = 2.50`, even the 14-feature lower bound clears Eq. (1) cleanly (`ratio = 0.579`).

---

## Section 2 — EXP 2: Global Periodic `8^4 -> 4^4` (`dim = 49,152`) `SYM79_ISO4D` Fiber Hessian — `Riem` vs. Balaban `fullLG Exp` (`1,369.94 s`, `EMPIRICAL DIAGNOSTIC`)

To directly close Wave 86 EXP 4's local-Dirichlet-vs-global-periodic question and test Wave 186 `Obstruction E186-1`, we compute exact global periodic `8^4 -> 4^4` (`dim_SU2 = 49,152`, `dim_U1 = 16,384`) conditional fiber Hessian spectra for `SYM79_ISO4D + REGPOLAR(0.05)` after covariant coarse-first `fullLG` gauge fixing (`max_covariant_fullLG_E_err <= 4.9e-11` across all `204` sampled fibers!). On each fiber we evaluate **both** the gauge-invariant Riemannian Levi-Civita Hessian (`Riem`, `xi_gf ∈ {4, 8, 16}`, RAW and Bakry–Émery `+2/b_0`) **and** Balaban's covariant exponential-coordinate chart Hessian (`Exp_fullLG`, `xi_gf ∈ {4, 8}`, pure action Hessian RAW with ZERO Ricci shift), plus exact negative-mode counts `n_neg` (`k = 10` Lanczos whenever $\lambda_{\min} \le 0$).

### Table 2A — Complete Global Periodic `8^4 -> 4^4` Fiber Hessian Spectrum (`b_0 ∈ {4.39, 5.60, 8.00, 12.0}`)

| Config | $b_0$ | $N$ | `Riem xi=4` RAW `min/p50 (pc)` | `Riem xi=8` RAW `min/p10/p50 (pc, n_neg)` | `Riem xi=8` **BE** `min/p50 (pc, n_neg)` | `Riem xi=16` **BE** `min (pc)` | **`Exp_fullLG xi=4`** RAW `min/p50 (pc)` | **`Exp_fullLG xi=8`** RAW `min/p10/p50 (pc, n_neg)` |
|---|---:|---:|---|---|---|---|---|---|
| `SU2_kp12` | `4.39` | `12` | `-0.939/-0.599 (0/12)` | `-0.804/-0.658/-0.520 (0/12, 9.83[c10])` | `-0.348/-0.065 (4/12, 1.58)` | `-0.283 (5/12)` | `-0.612/-0.281 (0/12)` | `-0.605/-0.416/-0.207 (0/12, 6.42[c2])` |
| **`SU2_kp12`** | **`5.60`** | **`24`** | `-0.201/+0.175 (20/24)` | `-0.091/+0.047/+0.253 (22/24, 0.12[c0])` | **`+0.266/+0.610 (24/24, 0.00)`** | **`+0.316 (24/24)`** | **`+0.188/+0.340 (24/24)`** | **`+0.204/+0.349/+0.461 (24/24, 0.00)`** |
| **`SU2_kp12`** | **`8.00`** | **`12`** | `+0.626/+0.656 (12/12)` | **`+0.850/+0.891/+0.924 (12/12, 0.00)`** | **`+1.100/+1.174 (12/12, 0.00)`** | **`+1.116 (12/12)`** | **`+0.717/+0.745 (12/12)`** | **`+1.012/+1.014/+1.022 (12/12, 0.00)`** |
| **`SU2_kp12`** | **`12.0`** | **`12`** | `+0.985/+1.000 (12/12)` | **`+1.317/+1.317/+1.322 (12/12, 0.00)`** | **`+1.483/+1.489 (12/12, 0.00)`** | **`+1.489 (12/12)`** | **`+1.041/+1.057 (12/12)`** | **`+1.386/+1.386/+1.390 (12/12, 0.00)`** |
| `SU2_kp20` | `4.39` | `12` | `-1.556/-0.715 (0/12)` | `-1.519/-0.957/-0.681 (0/12, 9.92[c11])` | `-1.063/-0.226 (1/12, 3.42)` | `-1.045 (1/12)` | `-1.408/-0.460 (0/12)` | `-1.378/-0.625/-0.423 (0/12, 9.67[c10])` |
| **`SU2_kp20`** | **`5.60`** | **`12`** | **`+0.012/+0.149 (12/12)`** | **`+0.047/+0.073/+0.264 (12/12, 0.00)`** | **`+0.404/+0.621 (12/12, 0.00)`** | **`+0.419 (12/12)`** | **`+0.190/+0.344 (12/12)`** | **`+0.209/+0.267/+0.446 (12/12, 0.00)`** |
| **`SU2_kp20`** | **`8.00`** | **`12`** | `+0.657/+0.672 (12/12)` | **`+0.900/+0.927/+0.972 (12/12, 0.00)`** | **`+1.150/+1.222 (12/12, 0.00)`** | **`+1.170 (12/12)`** | **`+0.757/+0.776 (12/12)`** | **`+0.988/+1.043/+1.082 (12/12, 0.00)`** |
| **`SU2_kp20`** | **`12.0`** | **`12`** | `+1.001/+1.029 (12/12)` | **`+1.326/+1.338/+1.350 (12/12, 0.00)`** | **`+1.492/+1.517 (12/12, 0.00)`** | **`+1.501 (12/12)`** | **`+1.064/+1.091 (12/12)`** | **`+1.396/+1.405/+1.420 (12/12, 0.00)`** |
| `U1_kp12` | `4.39` | `24` | `+1.722/+1.722 (24/24)` | `+1.839/+1.842/+1.852 (24/24, 0.00)` | `+1.839/+1.852 (24/24, 0.00)` | `+1.839 (24/24)` | `+1.722/+1.722 (24/24)` | `+1.839/+1.842/+1.852 (24/24, 0.00)` |
| `U1_kp12` | `5.60` | `24` | `+1.722/+1.722 (24/24)` | `+1.882/+1.889/+1.892 (24/24, 0.00)` | `+1.882/+1.892 (24/24, 0.00)` | `+1.882 (24/24)` | `+1.722/+1.722 (24/24)` | `+1.882/+1.889/+1.892 (24/24, 0.00)` |
| `U1_kp12` | `8.00` | `24` | `+1.722/+1.722 (24/24)` | `+1.923/+1.925/+1.928 (24/24, 0.00)` | `+1.923/+1.928 (24/24, 0.00)` | `+1.923 (24/24)` | `+1.722/+1.722 (24/24)` | `+1.923/+1.925/+1.928 (24/24, 0.00)` |
| `U1_kp12` | `12.0` | `24` | `+1.722/+1.722 (24/24)` | `+1.950/+1.952/+1.954 (24/24, 0.00)` | `+1.950/+1.954 (24/24, 0.00)` | `+1.950 (24/24)` | `+1.722/+1.722 (24/24)` | `+1.950/+1.952/+1.954 (24/24, 0.00)` |

### Three Strategic Takeaways for Route B (`MH2M/N/P`) & Route E (`Obstruction E186-1`)
1. **Honest Reconciliation of Wave 86 EXP 4 (`2^4` Dirichlet Blocks) vs. Global Periodic `8^4`:** At `b_0 = 4.39`, Wave 86 EXP 4's local `2^4` Dirichlet blocks (`864/864 = 100%`, `min = +1.19 / +1.38 b_0`) benefit from a `~+1.5 b_0` Dirichlet boundary-clamping floor; on the global periodic `8^4 -> 4^4` torus, localized multi-block modes pull `b_0 = 4.39` negative (`0/12` RAW, `4/12` BE at `kp12`, `n_neg = 1.58` BE / `>= 9.83` RAW). This directly confirms why Step-1 global convexity starts at `#307`'s `b_0 = 5.60` (while `b_0 = 4.39` achieves `100%` BE convexity at Step 2 after one `SYM79_ISO4D` UV smoothing step, per Wave 79 EXP 1).
2. **Chart-Geometry Breakthrough (`Exp_fullLG` vs. `Riem`):** At `#307`'s **`b_0 = 5.60`** (`SU2_kp12`, `N = 24`), switching from the Riemannian Levi-Civita chart to Balaban's covariant `fullLG` exponential-coordinate chart (`Exp_fullLG`) **eliminates `100%` of RAW negative modes without any Ricci shift** (`24/24 = 100.0%` RAW at BOTH `xi = 4` [`min = +0.188 b_0`] AND `xi = 8` [`min = +0.204, p50 = +0.461 b_0`], lifting worst-case $\lambda_{\min}$ by **`+0.389 / +0.295 b_0`**!). Moreover, the flat-Lebesgue Haar-measure Jacobian $-\log J_{\rm exp}(v) = -2\log(\sin|v|/|v|) = +\frac{1}{3}|v|^2 + O(|v|^4)$ adds a strictly positive $+\frac{2}{3 b_0} I$ convex shift on top of the RAW `Exp_fullLG` action Hessian!
3. **Two-Regime `kp` Sensitivity (`kp = 12.015` vs. `kp = 20.0`):** Below the defect-suppression threshold (`b_0 = 4.39`), tightening `kp` (`12.015 -> 20.0`) worsens rare large-angle defects (`Riem_xi8 min: -0.804 -> -1.519`, `BE pc: 4/12 -> 1/12`). Above the threshold (`b_0 >= 5.60`), tightening `kp` **strictly improves** global convexity, pushing EVEN `Riem_xi4/8/16` to **`12/12 = 100.0%` RAW** already at `b_0 = 5.60` (`+0.012 / +0.047 / +0.062 b_0`, `BE min = +0.369 / +0.404 / +0.419 b_0`)!

---

## Section 3 — EXP 3: `#374` Exact Combinatorial Census, `8+8` Factorized 16-Link Subset, & Open 2-Slice Slabs (`7.93 s`, `EMPIRICAL DIAGNOSTIC`)

### Table 3A — `6^4` Cube Deleted-Face Subsets: `#374 (2,2,2,2)` vs. Zero-Cross-Face `12`-Link `(5,1,1,1)` vs. Exact `8+8`-Factorized `16`-Link `(3,3,3,3)`

| $b$ | `#374 (2,2,2,2)` `prodM` | `#374 (2,2,2,2)` `|M|^4` | `12`-Link `(5,1,1,1)` `prodM` (`ratio`) | `12`-Link Side-0 `|M_0|^4` | **`16`-Link `(8+8)` `|M|^4` (`ratio`)** | `16`-Link `E_*|PH|^2` | `16`-Link `E_16[tau]` | `16`-Link `pair_norm` / `cs_ub` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`1.020`** | `0.03005(46)` | `0.04099(61)` | **`0.02357(69)` (`0.784×`)** | `0.00680(21)` | **`0.02650(38)` (`0.647×`, `-35.3%`)** | **`1.969(6)`** | `+0.00050(82)` | `0.04952 / 0.05466` |
| `1.250` | `0.06481(143)` | `0.08084(134)` | `0.05546(96)` (`0.856×`) | `0.02328(99)` | **`0.05749(108)` (`0.711×`, `-28.9%`)** | `2.693(7)` | `+0.00074(107)` | `0.10122 / 0.10990` |
| **`1.455`** | `0.11019(209)` | `0.12901(167)` | **`0.09835(166)` (`0.893×`)** | `0.05116(168)` | **`0.10047(148)` (`0.779×`, `-22.1%`)** | **`3.301(13)`** | `+0.00648(275)` | `0.17671 / 0.18953` |
| `1.600` | `0.14702(250)` | `0.16628(238)` | `0.13865(279)` (`0.943×`) | `0.08307(248)` | `0.13490(212)` (`0.811×`, `-18.9%`) | `3.683(17)` | `+0.00533(235)` | `0.24340 / 0.25713` |
| `2.000` | `0.28810(260)` | `0.30086(205)` | `0.27945(329)` (`0.970×`) | `0.21994(437)` | `0.27127(222)` (`0.902×`, `-9.8%`) | `4.354(20)` | `+0.03755(632)` | `0.52492 / 0.53507` |

*(Honest bound-form note: on the exact `8+8` factorized 16-link subset, single-side $|M|^4$ drops `-35.3%` at `1.02` and `-22.1%` at `1.455`, whereas the naive 2-link Frobenius Cauchy–Schwarz bound `cs_ub = 0.05466` sits slightly above `0.04099` because $\|A\|_F\|B\|_F/2$ scales as $O(u^2)$ on the 2-link pair rather than $O(u^4)$ per side; exact factorized expectation `E_16[tau]` is `0.00050(82)` at `1.02` and `0.00648(275)` at `1.455`!)*

### Table 3B — Open 2-Slice Slabs (`2×6^3` & `2×8^3`, Open Temporal Boundaries $t \in \{0, 1\}$)

| Slab | Deleted Face | $b$ | `direct_del_tr` | `0-detour |M|^4` | `Zero-Cross-Face |M|^4` (`E_*|PH|^2`) | **All-Avail Single-Side `|M|^4` (`E_*|PH|^2`)** | **Coupled All `|M|^4`** | `All / ZCF` | `All / 0-det` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `2×6^3` | Temporal `(5,5,4,4)` | **`1.020`** | `-0.0174(294)` | `0.06030` | `0.03802(45)` (`0.924`) | **`0.00513(11)` (`3.193`)** | **`0.00481(13)`** | **`0.135×` (`7.41×`)** | **`0.085×` (`11.8×`)** |
| `2×6^3` | Temporal `(5,5,4,4)` | **`1.455`** | `+0.0056(141)` | `0.15494` | `0.11539(110)` (`1.523`) | **`0.04005(103)` (`5.601`)** | **`0.03535(72)`** | **`0.347×` (`2.88×`)** | **`0.259×` (`3.87×`)** |
| `2×6^3` | Spatial `(4,4,4,4)` | **`1.020`** | `+0.0095(158)` | `0.05031` | `0.02527(48)` (`1.127`) | **`0.00342(12)` (`2.873`)** | **`0.00327(9)`** | **`0.135×` (`7.39×`)** | **`0.068×` (`14.7×`)** |
| `2×6^3` | Spatial `(4,4,4,4)` | **`1.455`** | `+0.0376(148)` | `0.13170` | `0.08317(114)` (`1.923`) | **`0.02827(50)` (`5.159`)** | **`0.02516(42)`** | **`0.340×` (`2.94×`)** | **`0.215×` (`4.66×`)** |
| `2×8^3` | Temporal `(5,5,4,4)` | **`1.020`** | `-0.0204(285)` | `0.05734` | `0.03677(86)` (`0.925`) | **`0.00505(16)` (`3.189`)** | **`0.00471(8)`** | **`0.137×` (`7.30×`)** | **`0.088×` (`11.4×`)** |
| `2×8^3` | Temporal `(5,5,4,4)` | `1.250` | `+0.0105(290)` | `0.10543` | `0.07230(95)` (`1.256`) | `0.01785(49)` (`4.493`) | `0.01574(35)` | `0.247×` (`4.05×`) | `0.169×` (`5.91×`) |
| `2×8^3` | Temporal `(5,5,4,4)` | **`1.455`** | `+0.0412(218)` | `0.15544` | `0.11661(175)` (`1.517`) | **`0.04165(54)` (`5.559`)** | **`0.03666(38)`** | **`0.357×` (`2.80×`)** | **`0.268×` (`3.73×`)** |
| `2×8^3` | Temporal `(5,5,4,4)` | `1.600` | `-0.0086(292)` | `0.19621` | `0.15283(194)` (`1.690`) | `0.06462(117)` (`6.311`) | `0.05782(108)` | `0.423×` (`2.37×`) | `0.329×` (`3.04×`) |
| `2×8^3` | Temporal `(5,5,4,4)` | `2.000` | `+0.0998(285)` | `0.30485` | `0.26363(312)` (`2.078`) | `0.16621(299)` (`7.806`) | `0.15301(328)` | `0.630×` (`1.59×`) | `0.545×` (`1.83×`) |
| `2×8^3` | Spatial `(4,4,4,4)` | **`1.020`** | `-0.0112(275)` | `0.04858` | `0.02494(46)` (`1.125`) | **`0.00341(9)` (`2.860`)** | **`0.00320(6)`** | **`0.137×` (`7.31×`)** | **`0.070×` (`14.3×`)** |
| `2×8^3` | Spatial `(4,4,4,4)` | `1.250` | `+0.0518(282)` | `0.08980` | `0.05138(119)` (`1.552`) | `0.01192(24)` (`4.048`) | `0.01105(34)` | `0.232×` (`4.31×`) | `0.133×` (`7.53×`) |
| `2×8^3` | Spatial `(4,4,4,4)` | **`1.455`** | `-0.0062(271)` | `0.13480` | `0.08676(102)` (`1.915`) | **`0.02975(48)` (`5.145`)** | **`0.02592(38)`** | **`0.343×` (`2.92×`)** | **`0.221×` (`4.53×`)** |
| `2×8^3` | Spatial `(4,4,4,4)` | `1.600` | `-0.0002(283)` | `0.16718` | `0.11511(208)` (`2.163`) | `0.04734(79)` (`5.852`) | `0.04221(63)` | `0.411×` (`2.43×`) | `0.283×` (`3.53×`) |
| `2×8^3` | Spatial `(4,4,4,4)` | `2.000` | `+0.0715(282)` | `0.27387` | `0.21463(235)` (`2.722`) | `0.13137(165)` (`7.501`) | `0.12088(156)` | `0.612×` (`1.63×`) | `0.480×` (`2.08×`) |

- **Immediate Significance for Agents 1 & 3 (Open 2-Slice Slabs):** Despite open temporal boundaries removing one normal direction from each spatial link, `#374` works **even more tightly** on open 2-slice slabs (`2×6^3` vs. `2×8^3` agree to `< 1.5%`): on spatial boundary faces (`4,4,4,4` detours), all-available detours drive $|M|^4$ down to **`0.00341`** at `b = 1.02` (`14.3×` below 0-detour!) and **`0.02975`** at `b = 1.455` (coupled `0.02592` — still `1.6×` BELOW 0-detour at `b = 1.02`!), and on temporal faces (`5,5,4,4`), `0.00505` at `1.02` (`11.4×` below 0-detour) and `0.04165` at `1.455` (coupled `0.03666`)! Notice also the internal temporal-vs-spatial split on `temporal_5544` (`s01/s23 = 0.00689/0.00321` at `1.02`, `0.05405/0.02926` at `1.455`): the two spatial boundary links (each missing 1 staple at the open boundary!) are ALREADY `1.8×–2.1×` more disordered than the two interior temporal links!

---

## Section 4 — EXP 4: High-Precision `576`-Snapshot `S_6 (kp = 20.0)` Multi-Step Cascade & `#346` `k = 2` Bridge (`97.8 s`, `EMPIRICAL DIAGNOSTIC`)

### Table 4A — Exact `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` `SYM79_ISO4D + REGPOLAR(0.05)` (`kp = 20.0 * b_0`, `576` Snapshots/Point)

| $b_0$ | Group | Level | $\langle P_{1\times 1}\rangle$ | $S_3$ $b_{\rm IR}$ (`rat`) | $S_4$ $b_{\rm IR}$ (`rat`) | **$S_6$ $b_{\rm IR}$ (`rat`)** | `cond(G_6)` | **`NA(U1 - SU2)` on $S_6$** |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| `4.39` | **`SU(2)`** | `V_1 (8^4)` | `0.87632(4)` | `6.380(8)` (`1.453`) | `3.942(19)` (`0.898`) | **`3.372(51)` (`0.768`)** | `5,053` | **`+0.3296(769)`** (`+0.94σ` vs `+0.2575`) |
| `4.39` | `U(1)` | `V_1 (8^4)` | `0.96466(2)` | `8.531(18)` (`1.943`) | `4.922(28)` (`1.121`) | `3.702(58)` (`0.843`) | `10,097` | *(above)* |
| `4.39` | **`SU(2)`** | `V_2 (4^4)` | `0.88860(20)` | `7.127(46)` (`1.624`) | `3.419(70)` (`0.779`) | **`3.076(179)` (`0.701`)** | `5,347` | **`+0.9443(4718)`** (`+0.91σ` vs `+0.5150`) |
| `4.39` | `U(1)` | `V_2 (4^4)` | `0.96808(7)` | `9.963(71)` (`2.269`) | `5.895(162)` (`1.343`) | `4.021(436)` (`0.916`) | `9,429` | *(above)* |
| `5.60` | **`SU(2)`** | `V_1 (8^4)` | `0.90800(3)` | `8.948(9)` (`1.598`) | `5.480(16)` (`0.979`) | **`4.670(35)` (`0.834`)** | `6,195` | **`+0.4177(1069)`** (`+1.50σ` vs `+0.2575`) |
| `5.60` | `U(1)` | `V_1 (8^4)` | `0.97242(2)` | `10.973(14)` (`1.959`) | `6.388(44)` (`1.141`) | `5.088(101)` (`0.909`) | `10,290` | *(above)* |
| `5.60` | **`SU(2)`** | `V_2 (4^4)` | `0.91715(18)` | `10.285(50)` (`1.837`) | `5.524(64)` (`0.987`) | **`4.200(212)` (`0.750`)** | `6,333` | **`+1.0045(4669)`** (`+1.05σ` vs `+0.5150`) |
| `5.60` | `U(1)` | `V_2 (4^4)` | `0.97510(7)` | `12.767(52)` (`2.280`) | `7.671(154)` (`1.370`) | `5.205(416)` (`0.929`) | `9,603` | *(above)* |

### Table 4B — Direct `#346` $k = 2$ Conditional Bridge (`Nt = 12, Ls = 6, ell = 2`) at the `S_6`-Matched Couplings

| Target | Group | $b_{\rm matched}$ | $\langle P\rangle$ | `PolySp` $\rho$ (`SE`) | $\sigma$ below `0.50` | `Sq2x2Sp` $\rho$ | `PlaqSp` $\rho$ |
|---|---|---:|---:|---:|---:|---:|---:|
| `b4.39_V1_S6_SU2` | **`SU(2)`** | `3.372` | `0.7581` | **`+0.3238(263)`** | **`+6.7σ`** | `+0.0118(95)` | `+0.0238(49)` |
| `b4.39_V1_S6_U1` | `U(1)` | `3.702` | `0.9299` | `+0.4501(110)` | `+4.5σ` | `-0.0043(116)` | `-0.0145(109)` |
| **`b4.39_V2_S6_SU2`** | **`SU(2)`** | **`3.076`** | `0.7314` | **`+0.2912(148)`** (DROPS!) | **`+14.1σ`** | `+0.0067(77)` | `+0.0080(88)` |
| `b4.39_V2_S6_U1` | `U(1)` | `4.021` | `0.9357` | **`+0.4748(111)`** (CLIMBS!) | `+2.3σ` | `+0.0132(87)` | `-0.0078(77)` |
| **`b5.60_V2_S6_SU2`** | **`SU(2)`** | **`4.200`** | `0.8099` | **`+0.3038(192)`** | **`+10.2σ`** | `+0.0254(132)` | `-0.0088(111)` |
| `b_2.40_SU2_ref` | `SU(2)` | `2.400` | `0.6306` | `+0.2193(154)` | `+18.2σ` | `+0.0169(98)` | `+0.0085(92)` |
| `b_1.90_SU2_ref` | `SU(2)` | `1.900` | `0.4699` | **`-0.0117(120)`** | **`+42.8σ`** | `-0.0195(109)` | `+0.0031(88)` |
| `b_1.455_SU2_tgt` | `SU(2)` | `1.455` | `0.3512` | **`+0.0112(130)`** | **`+37.7σ`** | `+0.0109(112)` | `-0.0093(86)` |

---

## Epistemic Audit & Integrity Verification
- All 5 Phase 0 deterministic/exact checks passed (`5 / 5 PASS`, `6.17 s`).
- All production results strictly tagged `EMPIRICAL DIAGNOSTIC`; zero Rayleigh gap lower-bound claims (`#218`), zero external file modifications, zero compiler warnings (`-Wall -Wextra -Werror`).
- Note on `S_6` on `4^4 (V_2)`: because `cond(G_6) ≈ 5,350–10,290` on a `256`-site lattice (`4^4`), `V_2` `S_6` error bars (`±0.18–0.44`) are `3.5×–7.5×` wider than `V_1` (`8^4`, `4,096` sites, `±0.035–0.101`); combining `S_6` (zero overshoot) on `L >= 8` with `S_4` on `L = 4` remains the optimal statistical tradeoff.
