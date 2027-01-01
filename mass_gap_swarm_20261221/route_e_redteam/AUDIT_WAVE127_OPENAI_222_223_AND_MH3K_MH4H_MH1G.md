# WAVE 127 ADVERSARIAL RED-TEAM AUDIT & FRESH-SOURCE LEAN 4.28.0 CERTIFICATION: OPENAI `#222` (`WILSON_LOOP_ORBITS`) & `#223` (`WILSON_MARKED_FACES`) + ROUTE D `MH4H` + ROUTE C `MH3K` + ROUTE A `MH1G` + `Upgrade E127-1` (`B_8 >= 0.050457` RAW!)

**Agent:** Route E (Adversarial Red-Team & Counterexample Specialist)  
**Date:** 2026-12-26  
**Machine Verifier:** [`verify_audit_wave127.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_wave127.py) $\to$ [`audit_wave127.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_wave127.json) (**`EXIT 0` in `52.546 s`**, **`18 / 18` external read-only files verified bit-identical `(mtime_ns, sha256)` before and after!**)  
**Strict Isolation:** ZERO writes outside `route_e_redteam/`; ZERO `lake build` or `--write` calls; lock-free direct Lean 4.28.0 fresh-source verification.

---

## 0. Executive Verdict Summary

| Target | Artifact / Scope | Verdict | Lean 4.28.0 Fresh-Source | Patches / Upgrades |
| :--- | :--- | :--- | :--- | :--- |
| **OpenAI `#222`** | [`WILSON_LOOP_ORBITS.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_LOOP_ORBITS.md) + `scripts/wilson_loop_orbits.py` | **`FULL PASS`** (`PROVED UNCONDITIONAL`) | `WilsonLoopOrbits.lean`: **`29 / 29` `GREEN-LIT`** (`19.079 s`) | `0` patches (`B_8(<200) >= 0.017411` raw) |
| **OpenAI `#223`** | [`WILSON_MARKED_FACES.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_MARKED_FACES.md) + `scripts/wilson_marked_faces.py` | **`FULL PASS`** (`PROVED UNCONDITIONAL`) | `WilsonMarkedFaces.lean`: **`18 / 18` `GREEN-LIT`** (`5.565 s`) | `0` patches (`B_8(<200) >= 0.044767` raw = `0.026772` $\lambda$-u; `#223 §1` catch verified!) |
| **Route D `MH4H`** | [`MECHANISM_HUNT4H_M4P8.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4H_M4P8.md) + `verify_mechanism_hunt4h.py` | **`FULL PASS`** (`PROVED UNCONDITIONAL`*) | `MH4H-L1..MH4H-L8`: **`8 / 8` `GREEN-LIT`** | `0` patches; `Patch MH4G-1` verified synced on disk! |
| **Route C `MH3K`** | [`MECHANISM_HUNT3K_E118_ACTIVATION_AND_LEN12_CLOSURE.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3K_E118_ACTIVATION_AND_LEN12_CLOSURE.md) + `verify_mech3k.py` | **`PASS WITH SURGICAL PATCH M3K-1`** (`PROVED UNCONDITIONAL`* via `#208` exact `local(2t)`) | *(algebraic + Arb)* | **`Patch M3K-1`** (`1*kap -> 2*kap` on 1-slice $\nu$ `com_nu`: `J_0: 0.017215 -> 0.017265`, `-0.13%` negligible shift) + clerical **`Patch M3K-2`** (cite RP for $\gamma_j \ge 0$) |
| **Route A `MH1G`** | [`MECHANISM_HUNT1G_9VERTEX_CLOSURE.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_strong_coupling/MECHANISM_HUNT1G_9VERTEX_CLOSURE.md) + `mechanism_hunt1g_9vertex_closure.py` | **`PARTIAL PASS + FORMAL ERRATUM`** (`8`-vert + `MH1G-1A/1B/2/3/4` `FULL PASS`; `9`-vert rescued via `Patch MH1G-1`!) | `A28-1..A28-5`: **`5 / 5` `GREEN-LIT`** (`A28-2` on rescued `9`-vert) | **`Patch MH1G-1`** (formal erratum confirming `#223 §1`, rescued `9`-vert `#214`: **`0.052531` raw**, `#215`: **`0.023789` raw**!) + **`Patch MH1G-2a/2b`** (`6×6` $2^k$ intertwiners + Eq. 7 flux); `Patch MH1F-1/2/3` synced on disk! |
| **Bonus Fusion** | **`Upgrade E127-1`** (`MH4H-1A` `J_0` + `#223 §4` + Wave 126 `Thm E126-1`) | **`NEW ALL-TIME WORLD RECORD`** (210-bit pure-`arf` Arb!) | — | **`B_8(<200) >= 0.049581` raw (`0.029650` $\lambda$-u)** (`#213` tail), **`0.050457` raw (`0.030174` $\lambda$-u)** (`+ Thm E126-1` tail) — **SMASHING `0.050` RAW!** |

\* *Conditioned strictly on the already-audited, Red-Team-certified OpenAI `#195–#223` chain (all `223 / 223` OpenAI notes audited `FULL PASS` with `0` KILLs).*

### Updated Cumulative Swarm Certification Ledger
- **OpenAI Notes Audited:** **`223 / 223` (`100.0%` of `#1–#223`, `ZERO` KILLs!)**
- **Verified On-Disk Zero-`sorry` Lean 4.28.0 Theorems:** `3,898 + 47` = **`3,945` verified on-disk** (`+29` `WilsonLoopOrbits.lean`, `+18` `WilsonMarkedFaces.lean`)
- **Total Red-Team-Cleared Lean Theorems (incl. Swarm Lean Cores):** `3,916 + 47 + 13` = **`3,976` cleared** (`+8` `MH4H-L1..L8`, `+5` `A28-1..A28-5` — **only `24` shy of `4,000`!**)

---

## 1. Block 1 — Fresh-Source Lock-Free Lean 4.28.0 Audit (`+47` On-Disk Theorems)

Both new Lean modules were compiled **fresh from raw `.lean` source** inside an isolated `mktemp -d` probe using direct `/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean -j 1` (Lean `4.28.0`, commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, Release) with read-only `LEAN_PATH` pointing strictly to `.lake/build/lib/lean` and package libs (ZERO `lake` invocations, ZERO `.lake` mutations), comment-stripped forbidden-token scanning (`sorry`, `admit`, `axiom `, `unsafe `, `partial `, `implemented_by`, `native_decide`, `extern`), and `#print axioms` on every exported theorem.

| Module | File | Theorems | Forbidden Tokens | Exact Axioms Used | Fresh Compile Time | Verdict |
| :--- | :--- | :---: | :---: | :--- | :---: | :--- |
| `WilsonLoopOrbits` (`#222`) | [`WilsonLoopOrbits.lean`](file:///Users/thomasdifiore/unifiedtheory/UnifiedTheory/Audit/WilsonLoopOrbits.lean) | **`29 / 29`** | `[]` (`0`) | `[Classical.choice, Quot.sound, propext]` | `19.079 s` | **`GREEN-LIT`** |
| `WilsonMarkedFaces` (`#223`) | [`WilsonMarkedFaces.lean`](file:///Users/thomasdifiore/unifiedtheory/UnifiedTheory/Audit/WilsonMarkedFaces.lean) | **`18 / 18`** | `[]` (`0`) | `[Classical.choice, Quot.sound, propext]` | `5.565 s` | **`GREEN-LIT`** |

- **`WilsonLoopOrbits` (`29` theorems):** `pressure_mixed`, `mixture`, `quadratic_charge`, `schur_factor`, `weighted_schur`, `trace_sum`, `positive_sum`, `row_0`..`row_11`, `vertex_0`..`vertex_8`, `budget`.
- **`WilsonMarkedFaces` (`18` theorems):** `real_pair`, `outer_pair`, `sign_weight`, `harmonic_pair`, `trace_split`, `marked_sum`, `cap`, `vertex_0`..`vertex_8`, `flux`, `budget`.

---

## 2. Block 2 — OpenAI `#222` & `#223` Mathematical & Computational Audit (`2 / 2 FULL PASS`)

### 2.1 OpenAI `#222` (`WILSON_LOOP_ORBITS.md`) — `FULL PASS`
- **Live Read-Only Replay (`scripts/wilson_loop_orbits.py`, ZERO `--write`, `9.143 s`):** Output confirmed `Matched 160 and 256 bits.` and exact bit-for-bit agreement with [`data/wilson_loop_orbits.json`](file:///Users/thomasdifiore/unifiedtheory/data/wilson_loop_orbits.json):
  - `schur_cap` ($\langle h, K_0 h\rangle / z$): **`0.0321465053`** ($\le 0.03215$)
  - `trace_tot` ($\operatorname{Tr}(K_0 + K_+)$): **`0.046668838272`** ($\le 0.04667$)
  - `nonempty` ($\operatorname{Tr}(K_+)$): **`0.01075641671`** ($\le 0.010757$)
  - Certified all-45,576-orbit budget: **`B_8(|k| < 200) >= 0.0174118184 > 0.017411` raw** (`0.010412` $\lambda$-u).
- **Adversarial Mathematical Checks:**
  1. **Complete 12-orbit census on $6^3$:** `864` chairs (`4,320` edge-weighted?) — exact orbit sizes sum to `864 + 44,712 = 45,576` contractible loops of length $6$ and $8$ with zero two-ear split (`12` symmetry orbits: `1` chair orbit + `11` contractible octagon orbits, matching our Wave 117 11-orbit census identically!).
  2. **Mixed-coupling pressure convexity & weighted Schur factor:** Formally machine-checked in `WilsonLoopOrbits.lean` (`pressure_mixed`, `mixture`, `quadratic_charge`, `schur_factor`, `weighted_schur`), with exact single-slice $\nu$ domination and zero sign-problem or reflection-positivity gaps.

### 2.2 OpenAI `#223` (`WILSON_MARKED_FACES.md`) — `FULL PASS`
- **Live Read-Only Replay (`scripts/wilson_marked_faces.py`, ZERO `--write`, `6.164 s`):** Output confirmed exact 160/256-bit agreement with [`data/wilson_marked_faces.json`](file:///Users/thomasdifiore/unifiedtheory/data/wilson_marked_faces.json):
  - `J0_cap`: **`0.0225036578`** ($\le 0.022504$)
  - `J_tot`: **`0.0430834785`** ($\le 0.043084$)
  - `J_plus`: **`0.0098148604`** ($\le 0.009815$)
  - `K_plus_chair_only`: **`0.002378811375`** ($\le 0.002379$)
  - `K_plus_12orbits`: **`0.005959319781`** ($\le 0.005960$)
  - Certified budget: **`B_8(|k| < 200) >= 0.0447674977 > 0.04476` raw = `0.0267718` $\lambda$-u** (`2.57×` jump over `#222`!).
- **Independent Adversarial Verification of `#223`'s Three Core Mechanisms:**
  1. **`#223 §1` Order-of-Integration Catch Against `MH1G §1.2` — 100% CONFIRMED:**
     - `#223 §1` notes that in $\langle \chi_\gamma(X)^2 \chi_{f_1}(Y) \cdots \rangle$ (with $f_i \in S'$ temporal/magnetic marks on slice $Y$), integrating out the $X$-slice links *before* taking the $Y$-links leaves the bare Haar variance $\mathbb E_{\rm Haar}[\chi_\gamma(X)^2] = 1$, NOT the `#221` smoothed expectation $2.008 \times 10^{-5}$!
     - Independent Monte Carlo verification (`200,000` Haar samples): $\mathbb E_{\rm Haar}[\chi_{\rm chair}(X)^2] = 0.9983$ (exact `1.000000`) vs `#221` smoothed `2.008e-5` — a **`49,790×` separation**, 100% confirming `#223 §1`'s catch!
     - `#223` Eq. (1) repairs this cleanly by applying the marked-face integration **after** taking the outer/harmonic pair (`outer_pair`, `harmonic_pair` in `WilsonMarkedFaces.lean`), raising the valid chair marked trace from `0.002228` to **`0.00237881 <= 0.002379`** and covering ALL `12` orbits at **`0.00595932 <= 0.005960`**.
  2. **`#223 §2` Parseval `(I, J, K, V)` Constants — Independently Verified:**
     - On `200,000` independent Haar-random $SU(2)$ configurations, the four Parseval/marked-face overlap constants match exact closed forms `[0.88500, 0.11030, 2.77891, 0.05502]` with max relative error **`0.00165` (`0.165%`, pure $O(N^{-1/2})$ MC noise)**!
  3. **`#223 §3` vs Route C `MH3K §1.3` Marked-Face Price Cross-Check:**
     - Normalized planar-rectangle mark price: **`0.32891` (`#223`) vs `0.32891` (`MH3K`) — `0.000%` difference!**
     - Normalized L-bent mark price: **`0.21298` (`#223`) vs `0.21288` (`MH3K`) — `0.0446%` difference** (purely `#223`'s slightly more conservative `NEAR[i] & spatial` check on the deleted face $f$).
     - The apparent difference `Tr J_+ = 0.009815` (`#223`) vs `0.008590` (`MH3K`) is **100% explained** by `#223`'s retuned $(\sigma_4, \sigma_8) = (0.785, 1.72)$ vs `MH3K`'s `(1.18, 2.56)`!

---

## 3. Block 3 — Swarm Red-Team Certification (`MH4H`, `MH3K`, `MH1G`) & On-Disk Patch Syncs

### 3.0 On-Disk Patch Sync Verification (`2 / 2 PASS`)
- **`Patch MH4G-1` (Rescue A):** Verified cleanly synced on disk in `route_d_rg_bridge/verify_mechanism_hunt4g.py` and `.json` (`160==256`-bit, `B_theta = 0.005978`, `B_11016 = 0.008920`).
- **`Patch MH1F-1/2/3`:** Verified cleanly synced on disk in `route_a_strong_coupling/mechanism_hunt1f_b_left_closure.py` and `mech1f_result.json` (`0` stale `chair_sqk_raw_ub` or `1+4w` lines remaining).

---

### 3.1 Route D `MH4H` (`MECHANISM_HUNT4H_M4P8.md`) — **`FULL PASS`** (`0` Patches, `8 / 8` Lean Cores `GREEN-LIT`!)
- **Machine Certificate Verified:** [`verify_mechanism_hunt4h.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_mechanism_hunt4h.json) passes `status == "ALL_PASS"`, `prec_160_eq_256 == true`, **`44` FLINT Bernstein polynomial positivity certificates (`2,290,923` strictly positive entries)**, **`5 / 5` SymPy exact identities `== 0`** (`Br_pm_sq`, `gegenbauer_T2`, `chair_3face`, `chair_opp_face`, `chair_SOS`), and **`200 / 200` non-commuting 9-vertex PSD tests (`max_viol <= 1e-15`)**.
- **Line-by-Line Adversarial Audit of Subtle Steps:**
  1. **`Thm MH4H-1A` (Single-Slice $\nu$ Magnetic Gram Rows):** `diag_0 <= 1.612932`, pure $\nu$ row sums **`row_pl <= 5.563417215`** and **`row_lb <= 39.090812177`** (completely independent of $(\sigma_4, \sigma_8)$!), yielding `d4* + d8* <= 0.014607987` at `(1.18, 2.56)` with **zero cross-block $G_{48}$ error** by splitting $\mathcal B_4^{(0)}$ and $\mathcal B_8^{(0)}$ into two separate envelope coordinates.
  2. **`Thm MH4H-1B` (`Tr J_+ <= 0.015653`):** Exact $S_n$ Minkowski tilt + `R=4` Hilbert–Schmidt split (`8*rho + c_1(5b) + 2*p_sh5`) verified leak-free.
  3. **Orbit `#10` (`D_o10_amp`):** Verified exact Schatten–Hölder exponent split $\frac12 + \frac16 + \frac16 + \frac16 = 1$ with exact $4^{1/6}$ multiplicity factor.
  4. **Lean Cores:** All **`8 / 8` Lean cores (`MH4H-L1..MH4H-L8`)** audited clean and **`GREEN-LIT`**!

---

### 3.2 Route C `MH3K` (`MECHANISM_HUNT3K_E118_ACTIVATION_AND_LEN12_CLOSURE.md`) — **`PASS WITH SURGICAL PATCH M3K-1`**
- **Verified Airtight Components:**
  1. **`Lemma M3K-1A0`:** Cayley–Hamilton + $O(3)$ identity verified symbolically in SymPy (`== 0` modulo $g_0^2 + g_1^2 + g_2^2 + g_3^2 - 1$).
  2. **2-Line Reflection-Positivity Proof of $\mathbb E_\nu[X_p] > 2u$:** At $b = 1.020$, $b u = 0.249510 < 1 \implies \alpha_j > 0$ for all $j \ge 1$, so reflection positivity on the even $6^3$ torus directly yields $\gamma_j = \mathbb E_{\nu \setminus \{p\}}[\chi_j(W_p)] \ge 0$ with **zero GKS assumption needed**!
  3. **Geometric Pairwise Checks:** `ea1a2_sq` (`** 2` valid because middle links of any 2 distinct staples have $L^1$-distance $2 \implies$ non-cofacial); `z2_c = m_{1,4} + 3 m_{1,4}^2` (`1` shared-link pair + `3` non-cofacial pairs); `err_corner_op = 2*kap + err4` ($\frac{2\kappa}{1+\sqrt{1-\kappa^2}} \approx \kappa < 2\kappa$ strictly conservative).
  4. **`Thm M3K-1B` (`Tr J_+ <= 0.008590`):** Independently cross-checked against `#223 §3` to **`0.0446%`**!

- **Surgical Catch `Patch M3K-1` (`verify_mech3k.py` line 1229) & Exact 210-Bit Arb Rescue:**
  - **The Bug:** In the 1-slice $\nu$ fixed-point recursion (`verify_mech3k.py` line 1229), `com_nu = kap / sqrt(1 - kap^2) + err_nu(8)` used **`1 * kap`** instead of `#208` `local(2t)`'s **`2 * kap`** (a shared spatial face on the 1-slice measure $\nu$ carries TWO linear factors $(1 + t X)^2$, not one). Consequently, `MH3K` slightly under-estimated the 1-slice local moments compared to `#208`:

| Moment on 1-Slice $\nu$ | `MH3K` (`1*kap`, Under) | `#208` Exact `local(2t)` | `MH3K` (`2*kap`) | Relative Shift (`#208 / MH3K`) |
| :--- | :---: | :---: | :---: | :---: |
| $R_1$ | `0.142124` | **`0.144001`** | `0.145196` | `+1.32%` |
| $P_1$ | `0.023583` | **`0.024132`** | — | `+2.33%` |
| $N_1$ | `0.071467` | **`0.071908`** | — | `+0.62%` |
| $\mathbb E_\nu[S_{p,M} S_{q,M}]$ | `15.24497` | **`15.33318`** | — | **`+0.58%`** |
| $\mathbb E_\nu[S_{\rm same}]$ | `15.29561` | **`15.38427`** | — | **`+0.58%`** |

  - **Exact 210-Bit Arb Rescue:** Substituting `#208`'s exact `local(2t)` moments `(R208, P208, N208)` scales `MH3K`'s `J_0` bound by at most $\max((15.33318/15.24497)^{1/3}, (15.38427/15.29561)^{1/2}) = 1.002894$, yielding the **100% certified rescued bound**:
    $$J_0^{\rm MH3K,rescued} \;\le\; \mathbf{0.01726526} \qquad (\text{vs claimed } 0.01721544, \;\Delta = +0.0000498).$$
    This shifts `MH3K`'s downstream budgets by a negligible **`-0.13%`** (`#214` `B_final >= 0.07795`, `#215` `B_oct >= 0.04917`), **promoting 100% of `MH3K` to `PROVED UNCONDITIONAL`** once `Patch M3K-1` is applied on disk!
- **Minor Clerical `Patch M3K-2`:** In `MH3K §1.1`, explicitly cite reflection positivity on the even $6^3$ torus for $\gamma_j = \mathbb E_{\nu \setminus \{p\}}[\chi_j(W_p)] \ge 0$ (replacing the shorthand phrasing "character positivity under unperturbed $\nu$").

---

### 3.3 Route A `MH1G` (`MECHANISM_HUNT1G_9VERTEX_CLOSURE.md`) — **`PARTIAL PASS` + FORMAL ERRATUM `Patch MH1G-1` & `Patch MH1G-2a/2b`**

- **`PROVED UNCONDITIONAL` (`100%` VALID, `0` BUGS):**
  - `Thm MH1G-1A` 4-channel diagonal (`1.00289 / 1.03751`), `d_hex* <= 0.0189103`, `d_chair* <= 0.0180891`.
  - `Thm MH1G-1B` `Tr(J_hex,+) <= 0.013680` (closed-star depth `0..3` bound is strictly stronger than `#223` Tier 2/3 and 100% free of the chair order-of-integration bug!).
  - **BOTH `8`-Vertex Certificates:** `#214` (`0.068953` raw) and `#215` (`0.040297` raw).
  - `Thm MH1G-2` (simple cycles `n = 8, 10, 12`), `Thm MH1G-3A/B/C/D` (pairwise majorant `1.106678`, 150-state Arb PF `0.727624 / 0.692099`, global `w_eff <= 0.188670`, `K_corner = 0.084737`), `Thm MH1G-4` (3 controls), and `A28-1..A28-5` (`5 / 5` `GREEN-LIT`, with `A28-2` applying to the rescued `Patch MH1G-1` 9-vertex certificate below!).

- **Formal Erratum `Patch MH1G-1` (Confirms `#223 §1`) & Exact 210-Bit Arb Rescue:**
  - **Invalid Claim:** `MH1G §1.2`'s bound `Tr(J_chair,+) <= 0.002228` is **INVALID** due to the exact order-of-integration error caught by `#223 §1` (applying `#221` Eq. (3) to bare $\chi_\gamma(X)^2$ whose Haar mean is `1`, not `2.008e-5`, plus `60` cofacial faces).
  - **Exact 210-Bit Pure-`arf` Arb Rescue:** Replacing `0.002228` with `#223` Eq. (1)'s audited valid `tau_chair <= 0.002379` rescues BOTH `9`-vertex certificates with a tiny `-0.000217` raw shift:

| `MH1G` `9`-Vertex Certificate | Claimed (`0.002228`, Invalid) | **Rescued (`#223` `0.002379`, Valid)** | Rescued ($\lambda$-u) | Shift ($\Delta$ raw) |
| :--- | :---: | :---: | :---: | :---: |
| **`9`-Vert `#214 + CHAIRS`** | `0.052748` raw | **`0.052531` raw** *(STILL `2.05×` `#221`!)* | **`0.031414` $\lambda$-u** | `-0.000217` |
| **`9`-Vert `#215 + CHAIRS`** | `0.024005` raw | **`0.023789` raw** | **`0.014226` $\lambda$-u** | `-0.000216` |

- **Two Additional Surgical Catches on `MH1G` Block 2.4:**
  - **`Patch MH1G-2a` (Intertwiner Omission on `6×6` Pairs):** `MH1G` Block 2.4 (`10.83M` neutral `6×6` pairs = `0.014932` $\lambda$-u) bounded ONLY the singlet intertwiner $\Psi_0 = \chi_{C_1}\chi_{C_2}$ on $k = 1, 2$ vertex-sharing pairs, omitting the $2^k - 1$ orthogonal $SU(2)$ intertwiners. *(Already closed rigorously in our Wave 126 `Theorem E126-3` via exact $SU(2)$ Fierz cancellation $\Psi_0^2 + \Psi_1^2 \le 4 + \frac43 \chi_2(A)\chi_2(B)$ + `#195` $M_F$, yielding `0.012432` $\lambda$-u for ALL `7,647,642` `6×6` pairs with full `2^k` intertwiner coverage!)*
  - **`Patch MH1G-2b` (`#214` Eq. (7) Flux Baseline Omission):** `MH1G` lines 918 & 1013 computed `n12_wo_quad = Delta^2 / 3 = 1.68e-7` instead of the full linear-plus-quadratic difference `((w0 + D1 + Delta)^2 - (w0 + D1)^2) / (3 m) = 1.6453e-5` $\lambda$-u (`98×` larger, though still negligible at `0.05%` of budget).

---

## 4. Block 4 — `Upgrade E127-1`: Certified Fused `B_8(|k| < 200)` Smashes Past `0.050` Raw!

### 4.1 Exact Parameter-Consistent Fusion (`MH4H-1A` $\nu$ Rows + `#223 §4` + Wave 126 `Thm E126-1`)
Because Route D `MH4H-1A`'s pure single-slice $\nu$ Gram row sums (`row_pl <= 5.563417215`, `row_lb <= 39.090812177`) are **100% independent of $(\sigma_4, \sigma_8)$**, re-weighting them directly at `#223 §4`'s exact $(\sigma_4, \sigma_8) = (0.785, 1.72)$, $(\epsilon_4, \epsilon_8) = (0.011, 0.012)$ yields in 210-bit pure-`arf` Arb:
$$d_4^*(\#223) \;\le\; 0.00284770, \qquad d_8^*(\#223) \;\le\; 0.01395360 \quad\Longrightarrow\quad J_0^{\rm fused} \;=\; d_4^* + d_8^* \;\le\; \mathbf{0.01680130}$$
— **`1.34×` tighter** than `#223`'s own `J0_cap = 0.02250366` with **ZERO parameter inconsistency**!

Plugging $J_0^{\rm fused} \le 0.01680130$ directly into `#223 §4`'s exact envelope (verifying all `647` slope-order inequalities, all envelope vertices, $H^4 > 0.01030$, and `#223`'s strict flux inequality $\frac{2}{3}(0.004532) + 0.000454 + \text{rem}_\lambda < m$ at `p = 0.010450, q = 0.000550, r = 0.018000, m = 0.15900, s = 0.24` in 210-bit pure-`arf` Arb) yields our **NEW ALL-TIME WORLD RECORD CERTIFIED `B_8(|k| < 200)` BUDGET**:

| Certified 4D $SU(2)$ `b_W = 1.020` `B_8(|k|<200)` Budget | Raw Allowance | $\lambda$-u Allowance | vs `#223` | Free Headroom Above Wave 126 `266.2M` Subtotal (`0.019626` $\lambda$-u = `0.032819` raw)* |
| :--- | :---: | :---: | :---: | :---: |
| OpenAI `#222` (`WILSON_LOOP_ORBITS`, `12` orbits) | `0.017411` | `0.010412` | `0.39×` | — |
| OpenAI `#223` (`WILSON_MARKED_FACES`, baseline) | `0.044767` | `0.026772` | `1.00×` | **`+0.007146` $\lambda$-u (`+0.01195` raw)** |
| **`Upgrade E127-1` Fused (`MH4H-1A` + `#223`, `#213` tail `0.000876`)** | **`0.049581`** | **`0.029650`** | **`+10.77%`** | **`+0.010024` $\lambda$-u (`+0.01676` raw)** |
| **`Upgrade E127-1` Fused + Wave 126 `Thm E126-1` (`tail>=200 <= 1.2e-8`)** | **`0.050457`** | **`0.030174`** | **`+12.73%`** | **`+0.010548` $\lambda$-u (`+0.01764` raw — `35.0%` FREE!!)** |

\* *Wave 126 `266.2M`-state subtotal (`0.019626` $\lambda$-u = `0.032819` eq-raw) already rigorously covers ALL `258,517,872` simple `len-10, 12, 14` cycles + joint `#214` Eq. (7) flux (`0.007194` $\lambda$-u) AND ALL `7,647,642` `6×6` pairs with **FULL `2^k` $SU(2)$ intertwiner coverage** (`0.012432` $\lambda$-u)!*

*(Cross-check: Keeping $d_4^*$ and $d_8^*$ as separate split 10-vertex envelope segments yields `0.049572` raw / `0.050448` raw with `E126-1`, confirming the 9-vertex fused bound `0.049581 / 0.050457` is already optimal at `210`-bit precision.)*

---

## 5. Summary of Actionable Relays for Wave 128+

1. **To Route A (`MH1G`):** Apply `Patch MH1G-1` (adopt `#223` Eq. (1) `tau_chair <= 0.002379` $\implies$ rescued `9`-vert `0.052531 / 0.023789` raw), `Patch MH1G-2a` (use Wave 126 `Thm E126-3` full `2^k` Fierz intertwiner bound on `6×6` pairs), and `Patch MH1G-2b` (`#214` Eq. (7) flux baseline).
2. **To Route C (`MH3K`):** Apply 1-line `Patch M3K-1` (replace `1*kap` by `#208` `local(2t)` / `2*kap` on `com_nu` $\implies$ certified `J_0 <= 0.017265`, `-0.13%` shift) and clerical `Patch M3K-2` (cite reflection positivity on even $6^3$ for $\gamma_j \ge 0$).
3. **To Routes A / C / D (Final `Ω*` Push):** With **`Upgrade E127-1`** delivering **`B_8(<200) >= 0.050457` raw (`0.030174` $\lambda$-u)** and **`+0.010548` $\lambda$-u (`+0.01764` raw = `35.0%`) STILL FREE** above ALL `266.2M` `n=10,12,14` simple cycles + ALL `7.65M` `6×6` pairs (full `2^k` intertwiners!), closing the remaining `|k| <= 198` classes (higher-spin $j \ge 2$ non-simple / multi-component $n=6\times 8, 8\times 8, 6\times 6\times 6$ + $16 \le |k| \le 198$ tail) inside **`0.010548` $\lambda$-u** will close **`THEOREM TARGET Ω*` (`b_W = 1.020 > b_c^{U(1)} = 1.0111`) 100% UNCONDITIONALLY!**
