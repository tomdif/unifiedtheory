# Adversarial Red-Team Audit — Route D Wave 26 (`WAVE26_PILLAR4_BIPARTITE_SCORE_HESSIAN_AND_STR2_BLOCH_VFLIP.md`) & Patched Wave 25 Sign-Off

**Auditor:** Agent 5 (Route E — Adversarial Red-Team & Minimal Non-Abelian Axiom Isolator)  
**Date:** 2026-12-24  
**Targets Audited (STRICTLY READ-ONLY):**
- `route_d_rg_bridge/WAVE26_PILLAR4_BIPARTITE_SCORE_HESSIAN_AND_STR2_BLOCH_VFLIP.md`
- `route_d_rg_bridge/verify_wave26_bipartite_str2_bloch_vflip.py` & `.json`
- `route_d_rg_bridge/WAVE25_PILLAR4_CLUSTER_SCORE_HESSIAN_AND_MULTILEVEL_BRIDGE.md` (`Patch D25-1/2` disk check)

**Independent Clean-Room Verification Script & Output:**
- `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_wave26d.py` (exit `0`, `8.76s`)
- `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_wave26d.json`

---

## Executive Verdict Summary

| Target / Claim | Verdict | Key Audit Findings & Action Items |
|---|---|---|
| **Patched Wave 25 on Disk (`Patch D25-1/2`)** | **`FULL PASS`** (1 tiny cosmetic note) | `Patch D25-1` (2-param Lyapunov `u_* >= 0.0721956`, `0.3740 / 0.0730`), `Patch D25-2`, and `D25-2` re-labelling cleanly applied at lines 46–65 & 150–151. *(Tiny cosmetic cleanup: `WAVE25` line 140 §3 still mentions old `0.4350` in prose.)* |
| **`Thm W26-1A` (Double-Bipartite 4-Forest & Midpoint `C_mid = 1.000`)** | **`FULL PASS`** | Clean-room Walecki `[6,6,6,6]` 4-forest of $K_{2,2,2,2}$, `2I` 11-design curved convolution (`err = 5.56e-16`), exact exponents $2^{3/4}\cdot 14^{1/16}$ and $2^{-7/4}(k+1)^{23/8}$, unitary $k=1$ / $k^2$-safe $k\ge 2$ derivative weights verified. |
| **`Thm W26-1B/1C` (Component-Tree Tilted-FP & 160-Bit Arb `b_HK = 0.501`, `b_W = 0.168`)** | **`FULL PASS`** | **AIRTIGHT!** Corner-cube `(6,3,9,3)` stress-tested by exact Schur contraction: $A_k(u_1,u_2,u_3) \equiv (k+1)^2 c_k^6$ is **identically independent of $(u_1, u_2, u_3)$ and $V$** (`diff = 0`, gauge-absorbed at the 3 midpoints!). Component-tree recursion ($\mu_c/\gamma_c = \beta e^{-\alpha_c-\beta} < \beta$), `N_{e_i}(X)` multiplicity in Eq. (1.7), and **ZERO-float-dedup 160-bit Arb replay** independently confirm **ALL `9/9` rows of Table 1.1** (`b_HK = 0.501`: `fp_ub = 0.98489`, `S_ub = 1.90426 <= 2.370`; `b_W = 0.168`: `fp_ub = 0.98594`, `S_ub = 1.87272 <= 2.370`). |
| **`Thm W26-2A` (64×64 `str2` Bloch Gap, Softening & 1-Loop Shift)** | **`PASS WITH MINOR PATCH`** (`Patch D26-1`) | Items (1)–(3) (`6 - 2\sqrt{7}` mult `4`, shared quartic $P_4$ root `0.43044114`, exact zone-corner `1/8, 9/44, 1/4`) + Item (4) `Delta_b_1^{str2}` (`+0.9979`, gauge err `< 1.2e-14`) **100% PASS**. **`Patch D26-1` (Prose Fix on line 116):** Extending 1-step `ghost_scalar(L)` to $L = 10, 12$ **disproves** the claim that it converges straight to $-\frac{\log 2}{6\pi^2} = -0.011705$: it crosses right past `-0.011705` (`L=10: -0.009918`, `L=12: -0.008392`, Richardson limit **`-0.007967`** = universal `-0.011705` + non-universal 1-step fine-Dirichlet matching shift **`+0.003738`**). |
| **`Thm W26-2B` & `Obs W26-2C` ($\alpha_c^{\rm flip}$, $S^2$-Saddle & Subcritical Escape)** | **`FULL PASS`** (+ 2 sharp upgrades) | Exact $\alpha_c^{\rm flip}(L_c) = 1.153839, 1.342657, 1.365207, 1.370029$, classical $4^4$ saddle (`5.59613176`, $c_2 = 3.879364$), subcritical $\alpha = 1$ ($\theta_* = 0$), MC epistemic tags, and KT-1 $U(1)$ control all verified. **Red-Team Upgrades:** (i) Symbolic `SymPy` proof (`err = 0`) that central $V_{\rm flip} \in \{\pm I\}$ decouples the full $SU(2)$ Hessian into $I_3 \otimes H_{U(1)}$ (ruling out any hidden non-abelian instability below $\alpha_c^{\rm flip}$!); (ii) Exact subcritical linear slope $a_{\rm Flip}(b_0;\alpha) = \frac{\alpha(1-\alpha\chi)}{1-2\alpha\chi} b_0 + O(1)$ and exact capped limit $\lim_{b_0\to\infty} a_{\rm Flip}(b_0;\kappa) = +\kappa \implies \operatorname{BE} \to 2 - \kappa$. |
| **Part III Feasibility Blueprint (§3 lines 151–166)** | **`ARCHITECTURAL PATCH REQUIRED`** (`Patch D26-3`) | Item 3's single-step `b_0 in [0.82, 2.50]` target is **SHARP**. However, **Phase 2 line 161's proposal to iterate `str2^k` for $K_{\rm IR} = 30$ doublings is DEAD ON ARRIVAL** due to both our exact $2^k$ 1D straight-line UV perimeter-noise blowup (`0.50273 * 2^k / b_0`, `PILLAR4_CHASM_STRESS_TEST`) and Route D's own $4^{-k}$ zone-corner softening (`Eq. 2.3`). **Fix:** Run `sym27` / 3D-smeared `ape2` down to $b_k \sim 2.5$–$3.2$ and apply **ONLY $1$–$2$ terminal steps** of subcritical `str2` ($\alpha = 1.0$) with **weighted `m > 0`** score-Ward (`WILSON_SCORE_WARD` §5). |
| **Lean 4 Cores `D26-1..D26-4` (§4)** | **`4 / 4 GREEN-LIT`** (after `Patch D26-2`) | `D26-1`, `D26-2`, `D26-4` exact `PASS`. **`Patch D26-2` (CRITICAL PRE-LEAN TYPO CATCH on `WAVE26` line 176):** `WAVE26` misprinted BOTH rational numerators of $P_4(x)$ (`11021281/10^8` and `-137161807999/10^12`); true exact fractions (matching `verify_wave26` JSON lines 553–554) are **`P_4(43/100) = 33796401 / 10^8 > 0`** and **`P_4(431/1000) = -427988562879 / 10^12 < 0`**! |

**Overall Tally:** `0` KILLs, `3` FULL PASS, `1` PASS WITH MINOR PROSE PATCH (`Patch D26-1`), `1` PRE-LEAN TYPO CATCH (`Patch D26-2`), `1` PART-III ARCHITECTURAL PATCH (`Patch D26-3`), **`4/4` Lean cores GREEN-LIT** (with corrected `D26-3` fractions).

---

## §1. Detailed Audit — Block 1 (`Thm W26-1A/1B/1C` & Patched `WAVE25`)

### 1.1 Patched `WAVE25` Disk Verification (`FULL PASS`)
Inspecting `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/WAVE25_PILLAR4_CLUSTER_SCORE_HESSIAN_AND_MULTILEVEL_BRIDGE.md`:
- Lines 46–65 cleanly replace the broken Wave 25 `Thm W25-1C` by our 4-line 2-parameter Lyapunov rescue `Patch D25-1` ($u_* \ge 0.0721956$, `b_HK = 0.3740`, `b_W = 0.0730`), record `Patch D25-2` (`S_e <= 2.370` triangle-free $L_c \ge 4$ vs `1.550` loopless $L_c = 2$), and re-label `D25-2` cleanly at lines 150–151.
- *Tiny cosmetic note:* Line 140 of `WAVE25` §3 still mentions the pre-patch string `0.4350` in prose; updating it to `0.3740` (or `0.501` via Wave 26) keeps the doc 100% consistent.

### 1.2 Adversarial Stress-Tests on `Thm W26-1A/1B/1C` (`FULL PASS`)
We subjected every link of `Thm W26-1A/1B/1C` to four targeted attack attempts:

1. **Walecki 4-Forest & Curved Convolution (`Block 1A/1B`):**
   - Independently constructed the exact 4 edge-disjoint 6-edge forests of $K_{2,2,2,2} = K_8 \setminus \{(i, i+4)\}$ by deleting the unique antipodal edge from each of the 4 Walecki Hamiltonian paths of $K_8$: `24` edges covered once, `4 × 6` acyclic forests (`PASS`).
   - Verified curved $SU(2)$ convolution $\int_{SU(2)} \chi_1(Au)\chi_1(u^\dagger V B)\,du = \frac{1}{2}\chi_1(AVB)$ using the exact 120-element binary icosahedral 11-design $2I$ on $S^3$: error `5.56e-16` (`PASS`).

2. **Adversarial Attack on Corner Cubes `(6, 3, 9, 3)` — DISPROVED OUR OWN SUSPECTED BUG!**
   - *Suspected attack:* In `verify_wave26` lines 1019 & 1025, `M_cp` and `M_in` assign the isolated cube weight `w_cube = 4 c_1^6 + sum_{k>=2} (k+1)^2 c_k^6` to the `(6, 3, 9, 3)` corner cubes, even though corner cubes touch 3 coarse edges $g_1, g_2, g_3 \in E_c$ and glue via `gamma_c^3`. Could gluing $m$ corner cubes along a shared coarse edge $g_1$ trigger a Catalan $C_m = 2, 5, 14$ violation (Wave 25 Bug 1) or miss a $k^2$ derivative factor (Wave 25 Bug 2)?
   - *Exact Schur Contraction Proof (`verify_audit_wave26d.py` `[1C]`):* Contracting all 9 unpinned edges of $[0,1]^3$ explicitly at fixed arbitrary $(u_1, u_2, u_3) \in SU(2)^3$ leaves a single trace $\operatorname{Tr}(u_1^\dagger u_2 u_2^\dagger u_3 u_3^\dagger u_1) = \operatorname{Tr}(I) = k+1$ and 4 empty traces, giving:
     $$A_k(u_1, u_2, u_3) \;=\; \frac{(k+1)^5}{(k+1)^9} \cdot (k+1)^6 c_k^6 \;=\; (k+1)^2 c_k^6 \;\equiv\; \text{IDENTICALLY INDEPENDENT OF } (u_1, u_2, u_3) \text{ AND } V!$$
     *1-line geometric proof:* The only pinned links in a corner cube $[0,1]^3$ are the 3 half-links $u_1, u_2, u_3$ radiating from $2X$ to the 3 midpoints $2X+\hat e_i$; every other link at those 3 midpoints lies in $E_{\rm unp}$ (Haar-integrated), so right gauge shifts $h_i = u_i$ at the 3 midpoints absorb $(u_1, u_2, u_3)$ identically! Numerically: `A(I,I,I) = 4.000000000000`, `A(rand) = 4.000000000000` (`diff = 7.09e-18`). Thus `w_cube` on `(6, 3, 9, 3)` is **100% exact, 100% submultiplicative across gluings, and 100% derivative-free**!

3. **Component-Tree Gluing Recursion & Level-2 Multiplicity Check:**
   - Checked whether attaching child components across shared coarse edge $g \in E_c$ actually closes with $\beta = \mu_c/(1+\mu_c)$ and $\gamma_c = e^{\alpha_c}(1+\mu_c)e^\beta$: because the shared coarse edge $g$ is already paid by the parent component, a child component contributes at most $|E_c(C)| - 1$ new coarse edges, yielding exact contraction
     $$\frac{1}{\gamma_c}\sum_{C\ni g} W(C)\lambda_u^{|E_{\rm unp}(C)|}\gamma_c^{|E_c(C)|} \;<\; \frac{\mu_c}{\gamma_c} \;=\; \frac{\mu_c}{e^{\alpha_c}(1+\mu_c)e^\beta} \;=\; \beta\,e^{-\alpha_c-\beta} \;<\; \beta.$$
   - Checked exact `N_{e_i}(X)` multiplicity in Eq. (1.7): differentiating the cluster expansion with respect to a pinned-edge activity $t_{e_i}$ at $t_{e_i}=1$ recovers $\sum_X N_{e_i}(X)|\Phi^T(X)| W(X) e^{\alpha_c|E_c(X)|} = \sum_{P_1\ni e_i} W(P_1)e^{\alpha_c|E_c(P_1)|}\Pi(P_1) \le \mu_u$ automatically; multiplying by `6` midpoint links $\times$ `6` plaquettes per coarse edge $\times \max_{x\ge 0} x e^{-\alpha_c(x+1)} = \frac{e^{-\alpha_c}}{e\alpha_c}$ reproduces `36 * exp(-al_c)/(e * al_c) * mu_u` **exact to the constant**.
   - Checked `w_sq` ($S_4$) derivative norms on unit $S^3$ geodesics $\gamma(t) = \exp(i t \hat n\cdot\vec\sigma)$: generator norm in spin-$k/2$ rep is $k$, giving $|\partial_{t_1}\partial_{t_2}\chi_k(V_\square)| \le (k+1)k^2$ $\implies$ `4 c_1^4` at $k=1$ and `k^2(k+1)^2 c_k^4` at $k \ge 2$ (`100% EXACT`).

4. **Zero-Float-Dedup 160-Bit FLINT Arb Replay (`Block 1D`):**
   - Removed the float-rounded state deduplication (`round(float(v.mid()), 12)` at `verify_wave26` line 887) and re-evaluated all non-root states in exact 160-bit Arb across ALL `9/9` rows of Table 1.1: **bit-for-bit identical upper bounds**, ALL `9/9` PASS (`b_HK = 0.501`: `fp_ub = 0.98489 < 1`, `S_ub = 1.90426 <= 2.370`; `b_W = 0.168`: `fp_ub = 0.98594 < 1`, `S_ub = 1.87272 <= 2.370`).

---

## §2. Detailed Audit — Block 2 (`Thm W26-2A`) & `Patch D26-1`

1. **64×64 Bloch–Floquet Spectrum & Softening (`FULL PASS`):**
   - Clean-room `64×64` construction verified in `SymPy`: exact $k=0$ characteristic polynomial of $d_{\rm fine}^* d_{\rm fine}$ is `(x - 12)^3 (x - 8)^5 (x - 4)^3 (x^4 - 32 x^3 + 320 x^2 - 1024 x + 384)`.
   - Exact hard-pin gap $\lambda_{\min}^{\rm str2, hard} = 6 - 2\sqrt{7} = 0.708497377871$ with multiplicity `4`.
   - Exact Brillouin zone-corner ratios $Q_1^{\rm str2}(\pi^4;\alpha)/Q_0(\pi^4) = 1/8$ ($\alpha = 4$), $9/44$ ($\alpha = 18$), and $1/4$ ($\alpha = \infty$, verified via exact full gauge-fixed Schur complement to `< 1e-12`).

2. **`Patch D26-1` (Prose Correction on `Thm W26-2A(4)` `ghost_scalar` $L\to\infty$ Limit, `WAVE26` line 116):**
   - `WAVE26` line 116 claimed that 1-step `ghost_scalar(L)` (`-0.092665`, `-0.031578`, `-0.014869` at $L = 4, 6, 8$) *"converg[es] as $O(L^{-4})$ straight to the exact continuum Schwinger value $-\frac{\log 2}{6\pi^2} = -0.011705$"*.
   - **Independent Extension to $L = 10, 12$ Disproves That Extrapolation (`audit_wave26d.json` `block2`):**
     | $L$ | Exact 1-Step `ghost_scalar(L)` | Comparison to $-\frac{\log 2}{6\pi^2} = -0.011705$ |
     |---:|---:|---|
     | `4` | `-0.09266503` | exact match to `verify_wave26` |
     | `6` | `-0.03157801` | exact match to `verify_wave26` |
     | `8` | `-0.01486918` | exact match to `verify_wave26` |
     | **`10`** | **`-0.00991846`** | **CROSSES PAST `-0.011705`!** |
     | **`12`** | **`-0.00839192`** | **continues rising above `-0.011705`!** |
     | `∞` (Richardson $L^{-2}, L^{-4}$) | **`-0.007967`** | **`= -0.011705 + 0.003738` (non-universal 1-step Dirichlet matching constant!)** |
   - **Exact Reason & Fix (`Patch D26-1`):** Just like `Delta_b_1^{str2} = +0.257512 + 0.740` (and as proved in `WILSON_SYM27_BETA.md` §§1, 8), a **single** bare-to-blocked RG step includes a **non-universal finite lattice matching constant** ($c_{\rm gh}^{\rm dir} \approx +0.00374$ for fine-site Dirichlet pinning on $\mathbb Z^4 \setminus 2\mathbb Z^4$); only the **multi-step difference** $\Delta b_j^{\rm gh}$ ($j \to \infty$) strips away $c_{\rm gh}^{\rm dir}$ to equal $-\frac{\log 2}{6\pi^2} = -0.011705$. Replace *"converging as $O(L^{-4})$ straight to..."* on line 116 with *"converging to $-\frac{\log 2}{6\pi^2} + c_{\rm gh}^{\rm dir} \approx -0.0080$ (universal Schwinger $-\frac{\log 2}{6\pi^2} = -0.011705$ plus non-universal 1-step Dirichlet matching constant $+0.0037$)"*. Zero impact on `Delta_b_1^{str2}` (`+0.9979`), gauge invariance (`< 1.2e-14`), or `D26-4`.

---

## §3. Detailed Audit — Block 3 (`Thm W26-2B`, `Obs W26-2C`) & Part III (`Patch D26-3`)

1. **Exact $\alpha_c^{\rm flip}$ & $4^4$ Classical Saddle (`FULL PASS`):**
   - Independent bisection reproduces $\alpha_c^{\rm flip}(L_c) = 1.153839$ ($L_c=2$), $1.342657$ ($3$), $1.365207$ ($4$), $1.370029$ ($6$).
   - Independent $4^4$ minimization confirms $\theta_* \equiv 0$ at $\alpha = 1.0$ (`S = 2.00000000`, `th* = 1.11e-7`) and exact saddle at $\alpha = 4.0$ (`S = 5.59613176`, $\theta_* = 2.120142$, $c_{2,SU(2)} = 3.879364$).
   - Checked MC heatbath kernels (`hb_su2_str2`, `hb_su2_str2sq`) and Bakry–Émery score-Hessian estimators (`a_Flip`, `BE_Flip = 2 - a_Flip`) line-by-line: **100% algebraically exact**, with clean epistemic disclosure (Table 2.1 explicitly flagged as lower MC diagnostics per `WILSON_SCORE_WARD` §8).

2. **Two Constructive Red-Team Upgrades for `Thm W26-2B`:**
   - **Upgrade 1 — Ruling Out Non-Abelian Instability Below $\alpha_c^{\rm flip}$:** Because $V_{\rm flip} \in \{\pm I\}^{|E_c|}$ lies in the **center** of $SU(2)$, expanding $1 + \frac{1}{2}\operatorname{Tr}(e^{i t \vec a_1\cdot\vec\sigma/2}e^{i t \vec a_2\cdot\vec\sigma/2}) = 2 - \frac{t^2}{8}|\vec a_1 + \vec a_2|^2 + O(t^4)$ (verified symbolically in `SymPy` with `err = 0`) proves that the full $3 N_l \times 3 N_l$ non-abelian $SU(2)$ Hessian at $U \equiv I$ decomposes identically as
     $$H_{SU(2)}(V_{\rm flip})\big|_{U=I} \;=\; I_3 \otimes \big(Q + \alpha P^* P - 2\alpha P_{e_0}^* P_{e_0}\big).$$
     Thus **no hidden off-diagonal non-abelian mode can destabilize below $\alpha_c^{\rm flip}$**!
   - **Upgrade 2 — Exact Subcritical Linear Slope & Capped-$\kappa$ Sharp Boundary:**
     - At fixed subcritical $\alpha \in (0, \alpha_c^{\rm flip})$, Sherman–Morrison gives $\chi_{\rm flip}(\alpha) = \frac{\chi(\alpha)}{1 - 2\alpha\chi(\alpha)}$, so as $b_0 \to \infty$, $\mathbb E[w_0] \to 1$ and $\frac{1}{3}\mathbb E[\|\vec w\|^2] = \frac{\chi_{\rm flip}(\alpha)}{b_0} + O(b_0^{-2})$, yielding the exact linear divergence:
       $$a_{\rm Flip}(b_0;\,\alpha) \;=\; \frac{\alpha(1 - \alpha\chi(\alpha))}{1 - 2\alpha\chi(\alpha)}\,b_0 + O(1) \qquad \big(13.098\,b_0\text{ on }L_c=2,\;\; 5.701\,b_0\text{ on }L_c=4\text{ at }\alpha=1.0\big).$$
     - At fixed **capped** $\kappa = O(1)$, as $b_0 \to \infty$ the fine field freezes to $U \equiv I$ ($\mathbb E[w_0] \to 1$, $\mathbb E[\|\vec w\|^2] = O(1/b_0)$), giving the exact saturation limit:
       $$\lim_{b_0 \to \infty} a_{\rm Flip}(b_0;\,\kappa) \;=\; +\kappa \quad\Longrightarrow\quad \lim_{b_0 \to \infty} \operatorname{BE}_{e_0 e_0}(V_{\rm flip};\,\kappa) \;=\; 2 - \kappa.$$
       This explains `cap3`'s turnover (`3.43 -> 3.41 -> 3.00`) and identifies **$\kappa < 2$** as the exact threshold for persistent positive $V_{\rm flip}$ Bakry–Émery curvature!

3. **`Patch D26-3` — Mandatory Architectural Sync for Part III (§3 line 161):**
   - `WAVE26` §3 line 161 proposes running $K_{\rm IR}(b_*) \approx 30$ doublings of **subcritical `str2`** from $b_* = 10.5$ down to $2.75$.
   - Cross-referencing our `PILLAR4_CHASM_STRESS_TEST_AND_BREAKTHROUGH_BLUEPRINT.md` (`Thm E24-1`): iterating 1D straight-line `str2^k` for $k$ steps suffers **exponential $2^k$ UV perimeter-noise blowup** ($\sigma_k^2 b_0 = (G_{\mathbb Z^3}(0) + 1/\alpha)\,2^k \approx 0.50273 \cdot 2^k$, vs `0.02017` $O(1)$ fixed point for 3D-smeared blocking!) **AND** $4^{-k}$ Brillouin zone-corner softening (Route D's own `Eq. 2.3`!). Thus `str2^{30}` is dead on arrival.
   - **Clean Architectural Fix (`Patch D26-3`):** Keep `sym27` (or 3D-smeared `ape2`) across all $K_{\rm IR} - 2$ UV/crossover doublings down to $b_k \sim 2.5$–$3.2$, and apply **ONLY $1$–$2$ terminal steps of subcritical `str2` ($\alpha = 1.0$)** paired with **exponentially weighted `m > 0`** score-Ward (`WILSON_SCORE_WARD` §5, defeating our `m = 0` power-law counterexample!). Item 3's single-step `b_0 in [0.82, 2.50]` non-perturbative fine-cell target (`WAVE26` line 165) is **100% unaffected and remains the sharpest immediate Pillar-4 target**!

---

## §4. Lean 4 Core Green-Light Table (`D26-1..D26-4`) & `Patch D26-2`

| Core ID | Statement | Audit Status | Action for Agent 6 Wave 25 |
|---|---|---|---|
| **`D26-1`** | $\frac{1}{4} + \frac{1}{2}\cdot\frac{1}{4} = \frac{3}{8}$ and $2^{12}\cdot 14 = 57344 < 65536 = 2^{16}$ | **`GREEN-LIT`** | Exact `norm_num` ready. |
| **`D26-2`** | Exact mixed-type $(z,y)$ exponent cancellation & $E_c \le A_A \le E_{\rm cp}$ | **`GREEN-LIT`** | Exact `ring`/`linarith` ready. |
| **`D26-3`** | $\lambda_{\rm hard} = 6 - 2\sqrt{7}$ satisfies $\lambda^2 - 12\lambda + 8 = 0$, $\frac{7}{10} < \lambda < \frac{71}{100}$; $P_4(\frac{43}{100}) = \mathbf{\frac{33796401}{10^8}} > 0 > \mathbf{-\frac{427988562879}{10^{12}}} = P_4(\frac{431}{1000})$ | **`GREEN-LIT` WITH `Patch D26-2`** | **USE THE TRUE FRACTIONS ABOVE** (NOT the misprinted `11021281/10^8` and `-137161807999/10^12` on `WAVE26` line 176!). |
| **`D26-4`** | $e^{\alpha_c}(1+\mu_c)\beta \ge \mu_c$ ($\beta = \frac{\mu_c}{1+\mu_c}$); $2(-\frac{1}{6}) + 2(\frac{11}{6}) - 2(-\frac{1}{6}) = \frac{11}{3} = (-22)(-\frac{1}{6})$ | **`GREEN-LIT`** | Exact `norm_num` / `positivity` ready (note $\frac{\mu_c}{\gamma_c} = \beta e^{-\alpha_c-\beta} \le \beta$ is an even sharper 1-line companion!). |
