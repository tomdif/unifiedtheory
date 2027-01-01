# Adversarial Red-Team Audit — OpenAI `CYLINDER / SWITCH / WilsonMarkedFlow.lean` (`18:29–18:38 AST`) & Route D Wave 25 (`WAVE25`)

**Auditor:** Agent 5 (Route E — Adversarial Red-Team & Minimal Non-Abelian Axiom Isolator)  
**Date:** 2026-12-23  
**Independent Verification:**
- [`verify_audit_cylinder_switch_wave25d.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_cylinder_switch_wave25d.py) $\to$ [`audit_cylinder_switch_wave25d.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_cylinder_switch_wave25d.json) (`10.18s`, `exit 0`, all assertions passed).
- Read-only Lean 4.28.0 compile & axiom check: `lake env lean UnifiedTheory/Audit/WilsonMarkedFlow.lean` (`exit 0`, zero warnings, zero `sorry`) and `lake env lean scripts/CheckWilsonMarkedFlow.lean` (`exit 0`, **`10 / 10`** theorems strictly `[propext, Classical.choice, Quot.sound]`).

---

## Executive Summary & Verdict Matrix

| # | Target | Claim / Theorem | Verdict | Key Finding / Patch |
|---|---|---|---|---|
| **1** | OpenAI `18:38` | `WilsonMarkedFlow.lean` + `CheckWilsonMarkedFlow.lean` (`10` thms) | **`FULL PASS`** | `10 / 10` compiled read-only, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`. Machine-checks `GRADED_GAS` Eq. (9), `MARKED_FLOW` Eq. (10), and `SWITCH` §§5–6 involutive suffix-exchange & gap bound Eq. (11). |
| **2** | OpenAI `18:29` | `WILSON_SYM27_CYLINDER.md` (cylinders $m_i^3 \times t_i$, finite-copy stencil, two-region sewing) | **`FULL PASS`** | §3.2 finite-copy stencil ($c_1 < c_0/5$) cleanly avoids circularity; §4 centered $u$-difference $h = J_i^{-1} e^{-qd/3}$ balances to `5.92e-16`; §5 time-clamping map is strictly gauge-invariant and yields $C|\Gamma'| + C M_{i+1} e^{-c' t'}$ Eq. (11). |
| **3** | OpenAI `18:33` | `WILSON_SYM27_SWITCH.md` (finite-volume gap $\gamma_B(n) \ge \frac{1}{2^k T}$ at $n = 2^k m$, zero RP on terminal action) | **`FULL PASS`** *(with `KT-1` scope note)* | §3 quaternion flat-slice rounding verified on `10,000` adversarial triples (`2,000` near-antipodal $\{-I, -I, +I\}$): exact identity $|[w_a, w_b] - I| = 2|\vec v_a \times \vec v_b|$ (`2.60e-16`), rounding ratio $\le 0.7050 \le 1.0$. §4–6 guard margins & switch-zone decay verified. **`KT-1` Scope:** mechanism also applies to finite-volume 4D $U(1)$; $T = \lceil e^{b^{1/2+\eta}}\rceil \gg m \asymp (\log b)^2$ does NOT meet `WILSON_ASPECT_SEED`'s $T \le m/2$ infinite-volume condition (candidly acknowledged in §1 & §7). |
| **4** | Route D W24 | `Patch D24-1` on disk in `WAVE24` | **`FULL PASS`** | Cleanly applied verbatim (lines 93–99: Continuous-Time Glauber Semigroup / Otto–Reznikoff proof replacing Helffer–Sjöstrand). |
| **5** | Route D W25 | `Thm W25-1A` & `Thm W25-1B` ($\mathbb T_3^4$ zero 3-plaq bridges, `18` 4-plaq neighbors, denominator-cancelling cumulant identity & `18 M_4`) | **`FULL PASS`** | Independently confirmed `0/323` 3-plaq bridges, `18` 4-plaq neighbors, exact $\frac{1}{7}$ $S^2$ angular factor, exact Cauchy–Schwarz $M_4$, and `18 M_4(0.642) = 0.006288`, `18 M_4(0.932) = 0.115213`. |
| **6** | Route D W25 | **`Thm W25-1C`** (6-Color Hölder Lemma 1.2 + KP/Ueltschi Level-2 $S_e(V) \le 2.370$ table) | **`PASS WITH CRITICAL PATCH` (`Patch D25-1` + `Patch D25-2`)** | **Lemma 1.2 (6-Color Unpinned-Link Hölder) is `FULL PASS` (airtight!).** However, `eval_kp_and_Se` (line 234) + `count_irred_exact` have **THREE concrete counterexamples**: (1) `2.000×` block-gluing failure of `s6*s6` (`C6_A ∪ C6_B`) and `s4*s6` (`S4_0 ∪ C6_touch`); (2) `11.70×` / `80.03×` non-root differentiated polymer violation of `eta6 * s4` / `eta6 * s6`; (3) **EXHAUSTIVELY CERTIFIED `P16` open-cap counterexample** (`16` plaquettes, connected & closed, ONLY 2 closed subsets `[10, 16]`, **ZERO** disjoint closed partitions, **MISSED** by `count_irred_exact` — plus `4`/`2` missed polymers already at `m = 10`!). **100%-complete zero-omission rescue supplied (`Patch D25-1` + `Patch D25-2`):** Pure $L^6$ + Complete All-Link-Finalization DFS + 4-Line 2-Parameter Lyapunov Potential ($u_* \ge 0.0721956$) certifies `b_L2 = 0.3740` (HK) / `0.0730` (Wilson) unconditionally on all $L_c \ge 3$. |
| **7** | Route D W25 | `Obs W25-1D`, `Thm W25-1E` (Degree-2 Tree-Fusion & Schur's Lemma), & Part I.2 Bonus Checks | **`FULL PASS`** | All structural bounds, $c_b(0.642) = 0.4002$, HS factor `3.7554`, and Schur intertwiner norm $1/\sqrt{d_{j_p}}$ verified. |
| **8** | Route D W25 | `Finding W25-2A/B` (Step-1 `str2` locality & iterated `str2^2` MC ladder + KT-1/KT-2) & `Block 3` (`RUNNING_ERROR` Arb interface) | **`FULL PASS`** | Honest §8 diagnostic discipline (`h`/`S_held`/`a_Flip` flagged as lower diagnostics; $L_c = 2$ threshold `1.550` noted). 50-digit Arb `RUNNING_ERROR` checks pass. Note: `Diagnosis W25-3` Bridge A is now architecturally closed by OpenAI's `MARKED_FLOW` + `LAST_STEPS`. |
| **9** | Route D W25 | Lean 4 Algebraic Cores `D25-1..D25-4` | **`4 / 4 GREEN-LIT`** *(re-label `D25-2`)* | All 4 algebraic statements are true and zero-`sorry`-ready for Agent 6 Wave 23 (`D25-2` should be labelled as the *irreducible-sheet DFS* radius; we also propose optional `D25-2b` for our 2-parameter Lyapunov radius `0.0721956`). |

**Totals:** `8 FULL PASS`, `1 PASS WITH CRITICAL PATCH` (`Patch D25-1` + `Patch D25-2`), **`0 KILLs`**, **`4 / 4` Lean cores green-lit**.  
*(Live Root-Repo Catch: Three additional OpenAI files landed at `18:43–18:49 AST` — `WILSON_SYM27_FIXED_CYLINDER.md`, `WILSON_SYM27_BRIDGE_COST.md`, and `WILSON_SYM27_REFINED_TRACE.md` — queued for the next audit turn.)*

---

## §1. Target 1 — OpenAI `CYLINDER.md`, `SWITCH.md`, & `WilsonMarkedFlow.lean` (`3 / 3 FULL PASS`)

### 1.1 `UnifiedTheory/Audit/WilsonMarkedFlow.lean` (`18:38 AST`) — `FULL PASS`
Independently compiled read-only via `lake env lean UnifiedTheory/Audit/WilsonMarkedFlow.lean` and `lake env lean scripts/CheckWilsonMarkedFlow.lean`:
- Exit code `0`, zero warnings, zero `sorry`.
- All **`10 / 10`** theorems verified with exact axioms `[propext, Classical.choice, Quot.sound]`:
  - `contact`, `contact_identity` (`GRADED_GAS` Eq. 9 contact identity),
  - `residual` (`MARKED_FLOW` Eq. 10),
  - `select_preserving`, `flags_exchange`, `join_involutive`, `exchange_preserving`, `join_preserving`, `join_integral` (`SWITCH` §§5–6 involutive measure-preserving suffix exchange),
  - `gap` (`SWITCH` Eq. 11 exponential decay to finite-volume spectral gap).

### 1.2 `WILSON_SYM27_CYLINDER.md` (`18:29 AST`) — `FULL PASS`
Every analytic step withstands adversarial scrutiny:
1. **§3.2 Finite-Copy Stencil (No Circularity):** Replacing infinite periodic copies by a finite stencil of cube radius $3 m_{i+1}$ with coupling $u = e^{-c_1 m_{i+1}}$ ($c_1 < c_0/5$) keeps the omitted tail strictly $O(e^{-(c_0 - 4 c_1)m_{i+1}})$ while the stencil error is $O(b_i^p e^{-c_1 m_{i+1}})$ through derivative order 4. Verified exponent gap $c_0 - 5 c_1 > 0$.
2. **§4 Centered $u$-Difference Induction ($J_i \le e^{-a_2 m_i}$):** Choosing mesh $h = J_i^{-1} e^{-q d / 3} \le J_i^{-1}$ balances the $O(e^{-q d}/h)$ remainder and $O(h^2 J_i^3)$ third-derivative error to exact $O(J_i e^{-2 q d / 3})$ (verified relative balance error `5.92e-16`). For $m_{i+1} \ge (\log b)^2$ and $0 < a_2 < a_1 / 2$, the induction contraction factor $C b_i^p (e^{-(a_1 - a_2)m_{i+1}} + e^{-a_2 m_{i+1}})$ decays super-polynomially ($\log \text{ratio} = -4000.0$ at $\log b = 200, p = 20$).
3. **§5 Two-Region Sewing & Gauge Invariance:** The time-clamping map used to evaluate $h_i^\#$ outside $[t_0 - R, t_0 + R]$ is strictly gauge-invariant (gauge transformations on the exterior act via their boundary trace $g(x, t_0 \pm R)$, preserving temporal gauge $U_t = I$). Both boundary weights $(m')^4 e^{-a_2 m'}$ (`sup = 2930.5`) and $(m')^3 e^{-4 c m'}$ (`sup = 2.625`) are uniformly $O(1)$, yielding Eq. (11) $C|\Gamma'| + C M_{i+1} e^{-c' t'}$ cleanly.

### 1.3 `WILSON_SYM27_SWITCH.md` (`18:33 AST`) — `FULL PASS` *(with `KT-1` Scope Note)*
1. **§3 Quaternion Flat-Slice Rounding (10,000 Adversarial Triples, Zero Singularity):**
   - Exact $SU(2)$ quaternion commutator identity $|[w_a, w_b] - I| = |(w_a w_b - w_b w_a) w_a^{-1} w_b^{-1}| = 2|\vec v_a \times \vec v_b|$ verified to `2.60e-16` across all `10,000` trials (including `2,000` near-antipodal central triples near $\{-I, -I, +I\}$ and near-antipodal + large-angle mixed triples).
   - Setting threshold $\tau = \sqrt{\delta_{\rm comm}/2}$ ($\delta_{\rm comm} = \max_{a,b} |[w_a, w_b] - I|$):
     - If $\max_a |\vec v_a| \le \tau$: rounding each $w_a$ to the nearest central element $\operatorname{sgn}(r_a) I \in \{+I, -I\}$ handles BOTH $+I$ and near-antipodal $-I$ smoothly with distance $|w_a - \operatorname{sgn}(r_a) I| = \sqrt{2(1 - \sqrt{1 - |\vec v_a|^2})} \le \sqrt{2} |\vec v_a| \le \sqrt{\delta_{\rm comm}}$.
     - Otherwise: projecting onto the common unit axis $\hat n = \vec v_{a_{\max}}/|\vec v_{a_{\max}}|$ gives $|\vec v_a^\perp| \le \sqrt{\delta_{\rm comm}/2}$ and total distance (including unit normalization) $\le \sqrt{2}|\vec v_a^\perp| \le \sqrt{\delta_{\rm comm}}$.
   - Observed worst-case ratio across `10,000` adversarial triples: **`0.70504385 <= 1.000000`** with pairwise commutators $< 10^{-13}$.
2. **§4–§6 Bad-Slab Replacement, Guard Margin, & Switch-Zone Decay:**
   - Old action price $\ge c\epsilon_0^2 b + c d b^{2/3}$ strictly dominates new price + cap/entropy losses $O(b^{5/6}\operatorname{poly}(\log b)) + O(d \sqrt{b}(\log b)^C)$.
   - For $t = \lceil e^{b^{1/2+\eta}}\rceil$ with $0 < \eta < 1/2$, the union bound $C t^2 e^{-c' b} = C \exp(2 b^{1/2+\eta} - c' b) \to 0$.
   - In the single-good-slab case, $L/3 = \lceil\sqrt b\rceil/3 \gg 6\ell = 6\lceil A\log b\rceil$ leaves ample untouched interior times for both $3\ell$ guards.
   - All strips stay away from times $0$ and $T - 1$, preserving temporal wraps identically; the $h_k$ discrepancy across the two switched adjacencies is $C m^3 \ell e^{-c m} = O((\log b)^7 e^{-c(\log b)^2}) \to 0$ (`5.07e-9` at $b = 10^6$) with ZERO $T$-prefactor.
3. **`KT-1` Acid Test & Pillar-4 Scope Verdict:**
   - Notice that `SWITCH.md`'s finite-volume suffix-exchange mechanism **ALSO holds on finite-volume 4D compact $U(1)$** (where $\gamma_{U(1)}(n) \sim c/n \gg \frac{m}{n} e^{-b^{1/2+\eta}}$)!
   - OpenAI is **100% transparent** (§1 line 21 & §7 line 168): because $T = \lceil e^{b^{1/2+\eta}}\rceil \gg m \asymp (\log b)^2$, this gives an unconditional **finite-spatial-volume** gap $\gamma_B(n) \ge \frac{1}{2^k T}$ on exponentially large cubes $n = 2^k m$ WITHOUT needing reflection positivity on the terminal effective action, while **NOT YET** meeting `WILSON_ASPECT_SEED`'s $T \le m/2$ infinite-volume propagation condition! Compressing $T = e^{b^{1/2+\eta}} \to T \le m/2$ at fixed terminal coupling $b_k \in [b_*, b_* + 2\kappa]$ remains the strictly non-abelian **Pillar 4** barrier.

---

## §2. Target 2 — Route D Wave 25 (`WAVE25`) Adversarial Audit

### 2.1 `Patch D24-1`, `Thm W25-1A/B`, `Obs W25-1D`, `Thm W25-1E`, `Finding W25-2A/B`, & `Block 3` — `FULL PASS`
- **`Patch D24-1` on disk:** Confirmed cleanly applied verbatim in `WAVE24_PILLAR4_OUTWARD_ZERO_CONTACT_SCORE_BOUND.md` (lines 93–99).
- **`Thm W25-1A/B`:** Independently verified on $\mathbb T_3^4$ (`6^4` fine lattice): `323` distinct coarse pairs, **`0`** 3-plaquette bridges, **`18`** 4-plaquette coarse neighbors. Independently verified the exact unit-$S^3$ angular factor $\mathbb E_{\hat n \in S^2}[(u\cdot\hat n)^6] = \frac{1}{7}$, exact Cauchy–Schwarz Hilbert–Schmidt bound $|\nabla_u \nabla_v \chi_k(U)| \le \frac{(k+1)k(k+2)}{3}$ (giving $M_4$ exact to the last factor!), and `18 M_4(0.642) = 0.006288`, `18 M_4(0.932) = 0.115213`.
- **`Lemma 1.2` (6-Color Independent-Unpinned-Link Hölder Bound):** **100% AIRTIGHT (`FULL PASS`)!** Splitting $\{(0,1),(2,3)\}, \{(0,2),(1,3)\}, \{(0,3),(1,2)\}$ by $x_\nu \bmod 2$ assigns each plaquette $p \in C_r$ a unique **unpinned** fine link $\ell^*(p)$ (bottom link if $x_\nu$ odd; top link if $x_\nu$ even, always having odd transverse coord $x_\nu \text{ or } x_\nu+1$) shared by **NO** other plaquette in $C_r$, yielding $|z(\gamma; V)| \le \|\rho_b\|_{L^6}^{|\gamma|}$ uniformly over all worst-case $V \in (S^3)^{|E_c|}$.
- **`Obs W25-1D`, `Thm W25-1E`, `Finding W25-2A/B`, `Block 3`:** Verified cleanly. Note that `Diagnosis W25-3` Bridge A (extensive shape-cancellation on $M_0 \asymp e^{(12\pi^2/11)B}$) has now been architecturally closed by OpenAI's `MARKED_FLOW.md` + `LAST_STEPS.md`.

### 2.2 CRITICAL CATCH ON `Thm W25-1C` — Three Concrete Counterexamples & Exact Zero-Omission Rescue (`Patch D25-1` + `Patch D25-2`)

While **Lemma 1.2** (`|z(\gamma; V)| <= ||\rho_b||_{L^6}^{|\gamma|}`) is 100% airtight, Route D's KP/Ueltschi certification in `eval_kp_and_Se` (`verify_wave25_cluster_score_and_str2sq.py`, lines 124–250) suffers from **THREE independent mathematical bugs**, each disproved by an explicit certified counterexample:

1. **Bug 1 (Block-Gluing Submultiplicativity Failure of `s4, s6` inside `(1 + H)^30`, line 234 — `2.000×` Counterexamples):**
   - Route D plugs isolated character sums `s4*(fac**4) + 4*s6*(fac**6)` into the multi-block gluing recursion `fac = exp(al_tot) * (1 + H)^30`.
   - *(Note: on `str2`, no two distinct 4-plaq squares `S4` share an unpinned link [`0` pairs on $\mathbb T_3^4$].)* However, **two plaquette-disjoint 6-plaq 3-cubes `C6_A` and `C6_B`** (`C6_A` at `(0,0,0,1)` in `(0,1,2)`, `C6_B` at `(0,1,1,1)` in `(0,1,2)`) share **ZERO plaquettes** and **EXACTLY ONE unpinned link** $e = ((0,1,1,1), 0)$.
   - Integrating all other links leaves $A_{C_6}(U_e) = \sum_{j \ge 1/2} d_j^2 c_j^6 |\chi_j(U_e)|^2$, so the exact glued integral is:
     $$Z(C_{6,A} \cup C_{6,B}) \;=\; \int_{SU(2)} A_{C_6}(U_e)^2\,dU_e \;=\; \sum_{j_1, j_2 \ge 1/2} d_{j_1}^2 d_{j_2}^2 c_{j_1}^6 c_{j_2}^6 \min(d_{j_1}, d_{j_2}) \;\ge\; \mathbf{2.000000}\; s_6^2!!$$
   - Identically, **`S4_0` at `(0,0,0,0)` in `(0,1)` glued to `C6_touch` at `(1,1,0,0)` in `(0,2,3)`** (0 shared plaquettes, 1 shared unpinned link $((1,1,0,0), 0)$) has exact amplitude $Z(S_{4,0} \cup C_{6,\rm touch}; V = I) \ge \mathbf{2.000000}\; s_4 s_6$! Thus `s4, s6` are **NOT** submultiplicative under block gluing.

2. **Bug 2 (Non-Root Differentiated Polymer Failure of `eta6 * s4` / `eta6 * s6`, line 234 — `11.70×` / `80.03×` Counterexample):**
   - In Ueltschi's pinned-cluster bound for $\partial_{t_1}\partial_{t_2} \log Z$, $\partial_{t_2}$ can differentiate a plaquette on a **non-root** 4-plaq or 6-plaq polymer $\gamma_j$ ($j \ge 2$) in a Mayer cluster $X$, whose $L^6$-Hölder activity is $\|\nabla\rho_b\|_{L^6}\|\rho_b\|_{L^6}^{m-1} = \eta_6 \|\rho_b\|_{L^6}^m$, NOT $\eta_6 s_m$.
   - At `b_HK = 0.435`, $\|\nabla\rho_b\|_{L^6}\|\rho_b\|_{L^6}^3 / (\eta_6 s_4) = \mathbf{11.70\times}$ and $\|\nabla\rho_b\|_{L^6}\|\rho_b\|_{L^6}^5 / (\eta_6 s_6) = \mathbf{80.03\times}$!

3. **Bug 3 (`P16` Open-Cap Combinatorial Omission — EXHAUSTIVELY CERTIFIED over all $2^{16} = 65{,}536$ Subsets!):**
   - Route D's `count_irred_exact` ONLY branches on degree-1 links (`open_set`), stopping the instant `open_set` is empty, and assumes every connected closed polymer decomposes into plaquette-disjoint closed blocks via `(1 + H)^30`.
   - **EXPLICIT COUNTEREXAMPLE `P16 = D10 ∪ Q` (`16` plaquettes):** Let `D10` be the 10-plaquette domino `C6(0,0,0,1) △ C6(1,0,0,1)` in `(0,1,2)`, and attach the 6-plaquette **open cap**:
     $$Q \;=\; \big\{(0,5,0,0,0,1),\; (0,5,0,0,0,3),\; (0,5,0,0,1,3),\; (0,5,0,1,0,1),\; (1,5,0,0,1,3),\; (1,0,0,0,0,3)\big\}$$
     whose **2 degree-1 unpinned links** attach ONLY to **passively-closed** links of `D10` (never chosen as `min(open_set)` from $p_0 = (0,0,0,1,0,1)$!).
   - Exhaustive enumeration over all $2^{16} = 65{,}536$ subsets of `P16` certifies:
     - `P16` is **100% connected** (via unpinned links) and **100% closed** (every unpinned link has degree $\ge 2$).
     - The **ONLY** closed non-empty subsets of `P16` are `D10` (size 10) and `P16` itself (size 16) $\implies$ **`P16` has ZERO plaquette-disjoint partitions into closed blocks!**
     - Running `count_irred_exact(p_0)` inside `P16` yields ONLY `{D10}` (`P16` is **COMPLETELY MISSED**!).
   - Moreover, even at `m = 10` on $\mathbb Z^4$ (`L = 8`), our exact complete all-link-finalization DFS reveals Route D missed `4` polymers for Type A (`136 -> 140`) and `2` for Type B (`82 -> 84`):
     - `cA_full = {4: 1, 6: 4, 8: 20, 9: 24, 10: 140}`
     - `cB_full = {6: 4, 8: 6, 9: 6, 10: 84}`

### 2.3 Exact 100%-Complete, Zero-Omission Rescue (`Patch D25-1` + `Patch D25-2`)

Both bugs are eliminated completely in **6 lines of elementary mathematics** — with **ZERO** `(1 + H)^30` multi-block gluing needed at all:

1. **`Patch D25-1` (Pure $L^6$-Hölder):** Replace `s4, s6` inside the KP polymer sum by pure $L^6$-Hölder $w^m$ (`w = ||\rho_b||_{L^6} e^{\alpha_{\rm tot}}`), fixing Bugs 1 & 2 simultaneously.
2. **`Patch D25-2` (Complete All-Link-Finalization DFS + 4-Line 2-Parameter Lyapunov Potential):**
   - Run the canonical **complete DFS** from $p_0$ maintaining `unfin` = ALL unpinned links touched so far not yet finalized, and `finalized` = links already finalized (forbidden for future plaquettes). While `unfin` is non-empty: if `open_set = {e in unfin : deg(e) == 1}` is non-empty, finalize `e = min(open_set)` adding a non-empty subset $C \subseteq \text{avail}(e)$ ($1 \le |C| \le 5$); else finalize `e = min(unfin)` (which has $d = \deg(e) \ge 2$) adding ANY subset $C \subseteq \text{avail}(e)$ ($0 \le |C| \le 6 - d$).
   - **Completeness:** Every connected closed polymer $\gamma \ni p_0$ is reached **EXACTLY ONCE** — eliminating `(1 + H)^30` completely!
   - **4-Line Lyapunov Potential Proof:** Assign each state the potential $\Phi(S) := \prod_{e \in \text{unfin}} w(\deg(e))$ with just **TWO** rational numbers $w(1) = \beta = \frac{11723}{10000}$, $w(2) = w(3) = w(4) = w(5) = g = \frac{15529}{10000}$, and $w(6) = 1$. Then $\Phi(\text{leaf}) = 1$, $\Phi(\text{root}) = \beta^2$ (Type A) or $\beta^4$ (Type B), and since two distinct plaquettes share at most 1 link:
     - At a `d = 1` node, each added plaquette has $\le 3$ other unpinned links, each transitioning with factor $\le M_1 = g/\beta = 1.32466$, so $\beta^{-1}((1 + u M_1^3)^5 - 1) \le 1$.
     - At a `d >= 2` node, `open_set` is **EMPTY** and the other links of plaquettes in $C$ are pairwise disjoint, so every other link transitions either `0 -> 1` ($\beta$) or `r -> r+1` ($r \ge 2$, factor $\le 1$), giving $M_2 = \beta$ and $g^{-1}(1 + u \beta^3)^{6-d} \le g^{-1}(1 + u \beta^3)^4 \le 1$.
     - Solving both inequalities in 50-digit Arb yields certified universal complete-polymer radius:
       $$\mathbf{u_* \;\ge\; 0.0721956296}, \qquad \sum_{\substack{\gamma \ni p_0 \\ |\gamma| \ge 11}} w^{|\gamma|} \;\le\; u_* \Phi(\text{root}) \left(\frac{w}{u_*}\right)^{11}.$$
   - Combining exact $m \le 10$ complete counts (`cA_full, cB_full`), exact incompatibility degree `d_kp = 21` (a plaquette has $\le 4$ unpinned links $\times 5 + 1 = 21$), and noting every $p_0 \in P(e_2)$ is **Type A** ($\Phi(\text{root}) = \beta^2$, `pref_A = 0.099218`) rigorously certifies on **ALL $\mathbb T_{L_c}^4$ ($L_c \ge 3$) & $\mathbb Z^4$**:

| Theory | Unpatched Wave 25 (`b_KP / b_L2`) | **100%-Complete Rescued `b_KP` (`Patch D25-1+2`)** | **100%-Complete Rescued `b_L2` (`S_ub <= 2.370`)** | Rescued $S_{\rm ub}$ at $b_{L2}$ | KT-1 Wall |
|---|---:|---:|---:|---:|---:|
| **4D $SU(2)$ Heat-Kernel $K_b$** | ~~`0.4360 / 0.4350`~~ | **`0.3750`** | **`0.3740`** | **`0.77680`** | `0.642` |
| **4D $SU(2)$ Wilson** | ~~`0.1270 / 0.1270`~~ | **`0.0730`** | **`0.0730`** | **`1.59705`** | `1.011` |
| **4D $U(1)$ Villain (KT-1)** | ~~`0.1670 / 0.1670`~~ | **`0.1410`** | **`0.1410`** | **`0.92876`** | `0.642` |
| **4D $U(1)$ Wilson (KT-1)** | ~~`0.1010 / 0.1010`~~ | **`0.0580`** | **`0.0580`** | **`1.61817`** | `1.011` |

*(Strategic Takeaway: Once all 3 bugs in `Thm W25-1C` are fixed, Wave 24's direct Glauber-Semigroup + SUSY Barta bound [`0.4100` HK / `0.1160` Wilson, cleanly patched via `Patch D24-1`] remains strictly sharper than pure-$L^6$ conditional polymers [`0.3740` / `0.0730`]. Pushing conditional polymers above `0.410` and toward `0.642` requires replacing pure $L^6$ by `Thm W25-1E`'s Degree-2 Tree-Fusion + Schur's Lemma!)*

---

## §3. Lean 4 Green-Light Table for Agent 6 Wave 23 (`D25-1..D25-4`)

| Core ID | Statement | Audit Status | Notes for Agent 6 |
|---|---|---|---|
| **`D25-1`** | $\frac{-\delta}{1+\rho}((1+\rho)R) = -\delta R$ for $1+\rho \neq 0$ | **`GREEN-LIT`** | 1-line `field_simp; ring`. |
| **`D25-2`** | $z_* = 2^{1/5} - 1 \implies 2 - (1+z_*)^5 = 0$ & $e^{-3/(2\cdot 0.642)} < z_* < 0.2536$ | **`GREEN-LIT`** *(re-label!)* | Algebraically 100% true; label accurately as *"Irreducible-sheet DFS radius"*. Optional bonus **`D25-2b`**: certify 2-parameter Lyapunov complete-DFS radius $u_* = \min\big(\frac{(1+\beta)^{1/5}-1}{(g/\beta)^3}, \frac{g^{1/4}-1}{\beta^3}\big) > 0.072195$ at $\beta = 11723/10000, g = 15529/10000$. |
| **`D25-3`** | $d \ge 1, d \cdot c = 1 \implies c = 1/d$ | **`GREEN-LIT`** | 1-line `eq_one_div_of_mul_eq_one_right`. |
| **`D25-4`** | $P \ge 24 \implies 1 + \frac{5}{4}(1-P) \le -P - \frac{15}{4}$ & convexity tangent $(x-\sigma)^{1-P} \ge x^{1-P} + (P-1)\sigma x^{-P}$ | **`GREEN-LIT`** | Note slight overlap with `WilsonRunningError.reciprocal_tangent`. |
