# Wave 14B + Wave 15D + Wave 17A + OpenAI `NOISE / EXIT_MASKS / CLAMPED_GRID` — Master Red-Team Audit

**Auditor:** Agent 5 (Route E — Adversarial Red-Team & Minimal Non-Abelian Axiom Isolator)  
**Date:** 23 December 2026  
**Independent Verification Script:** [verify_audit_wave14b_15d_17a.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_wave14b_15d_17a.py) (`exit 0`, `0.964s`)  
**Machine Record:** [audit_wave14b_15d_17a.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_wave14b_15d_17a.json)

---

## Executive Verdict Matrix (`18 / 18 FULL PASS`, `0 PATCHES`, `0 KILLS`, `17 / 17` Lean Cores Green-Lit for `SwarmWave16.lean`)

| Block | Deliverable / Theorem | Verdict | Key Independent Verification |
|---|---|---:|---|
| **1. Route B W14** | **Thm W14-1A** (3-Line Sturm–Barta $\lambda_5(\mu_r^{S^3}) \ge 8$) | **FULL PASS** | Exact SymPy identities for $\ell \ge 2$, $\ell = 1$, $\ell = 0$ SUSY + deg-2 Barta; limit-point Sturm oscillation & nodal inclusion (incl. $\theta_* = \theta_0$) airtight |
| **1. Route B W14** | **Thm W14-1B** (Infinite-Dim Non-Abelian 2-Spin Floor `19.99/48`) | **FULL PASS** | Exact $L_{K_{2,2,2,2}}^+$, left-mult commutativity, line-by-line $R^a$/$(R^a)^*$/leakage check, `0.0` viol on tensor-subspace bound (proved via $AB^*=0$), 7 $S^3$ moments to `< 1e-13`, complete triangle coverage of $[0, 2.82]^2$; `0%` boost on $U(1)/O(2)$ |
| **1. Route B W14** | **Thm W14-1C** (**NEW WORLD RECORD `b <= 0.4685`**) | **FULL PASS** | $6b \le 2.811 < 2.82$ holds uniformly over $(\overline{B^4})^{24}$; exact interacting-marginal $C_{02} \le r_2$ & squared-radius `La`/`La_opp`; odd-period seam `9*C_gamma <= 36,184 < 65,536` |
| **1. Route B W14** | **Thm W14-2A, Thm W14-2B, Obs W14-2C & Patches `B1b..B13-4`** | **FULL PASS** | Exact Cauchy–Schwarz Peierls $(2\sqrt\varepsilon)^{|S|}$; independent Gaussian SVD confirms `B_2STAR = 1.163160`, `B_4STAR = sqrt(14)/3 = 1.247219`, `B_8STAR = 3/sqrt(5) = 1.341641` ($y = -1/7$ exact); all prior Route B patches cleanly applied on disk |
| **2. Route D W15** | **Thm W15-1A** ($L=2$ 16-Cube Obstruction & $L \ge 32$ Checkerboard) | **FULL PASS** | Exact $L=2$ ratio `1.000` counterexample; Case-2 parity-ball disjointness ($\|x_X - x_Y\|_\infty \ge L+1$) airtight; exact $\kappa_*(64) = 1.019334$, $\kappa_*(128) = 0.410230$ |
| **2. Route D W15** | **Thm W15-1B** ($|\det G_{\rm root}| \equiv 1$ & $\alpha$-Scheme Decomposition) | **FULL PASS** | Independent random curved $2^4$ cell gives $|\log|\det G_{\rm root}|| = 3.66\times 10^{-15}$; honest Dashen–Gross Step-$0\to 1$ scheme correction across $\alpha = 4, 18, 100$ |
| **2. Route D W15** | **Thm W15-1C** (Multiscale Architecture & `(B-1a)/(B-1b)` Ledger) | **FULL PASS** | Clean conditional bridge isolating the exact 2 open UV sub-barriers `(B-1a)` and `(B-1b)` |
| **2. Route D W15** | **Thm W15-2A** (24-Perm Area & Explicit `CURVED` Eq. (3) Constants) | **FULL PASS** | Exact `0.0` error on 500 random integer pairs; exact self-loop `3/16`, adjoint factor `2`, constants `1/e^2`, `2/e^2`, `4/e^2` |
| **2. Route D W15** | **Thm W15-2B** (Nonlinear `sym27` Polar Hessian & `2.2105e-5`) | **FULL PASS** | Direct 4th-order quaternion FD verifies Eq. (2.4) to `2.98e-10` (matched) & `4.22e-10` (mismatched); SymPy certifies `D15-3` norm domination; exact `(4, 18, 15)` weights & $\alpha=18$ Young splitting (`3.60`) |
| **2. Route D W15** | **Thm W15-2C** (**`b_ind^{sym27}(18_all) = 740,015 < 896,677`**) | **FULL PASS** | Independent 50-digit `mpmath` check at floored `delta = 2.21048e-5, E = 0.0001843542` confirms `q(740,014) = 0.02280010 > 0.0228` and `q(740,015) = 0.02279986 < 0.0228`! |
| **3. Route A W17** | **Thm 17A & Lem 17.A1/A2/A3** (All-Depth $S_j$ Dobrushin & Exit) | **FULL PASS** | Adversarial Hadamard test `max_ratio = 0.5812 <= 1`; multi-visit $SU(2)$ cross-Lip `max_W = 0.6870, max_Ad = 0.4508 <= 1`; all 4 cross-blocks (`42\sqrt 6 + (12\sqrt 6 + 48)t + 12t^2`) & core slab `[R+2, s_1-R-4]` exact! |
| **3. Route A W17** | **Prop 17A-2** ($S_{\rm LW}$ Depth-1 Star Ceiling $\le 0.18\%$) | **FULL PASS** | Exact 11-neighbor multi-face cancellation audit (`q_max = 3`) airtight |
| **3. Route A W17** | **Thm 17B & Lem 17.1** (Optimal-$v$ Supercharge `2.3×–98.9×`) | **FULL PASS** | SymPy derivative of $f_v(u)$ exact; 50-digit `mpmath` matches Table 2.1 verbatim; Stefan–Boltzmann Maxwell rejection widens cubically (`29.89× -> 1,776×`) |
| **3. Route A W17** | **Thm 17C** (Multiscale Contract + `Patch A17-1` Applied!) | **FULL PASS** | Cleanly integrates `WILSON_EXIT_MASKS.md`'s global-$\mathcal S_{\delta_*}$ catch (`(MS-2a/b/c)` replacements) with zero logical gap |
| **4. OpenAI 09:35** | **`WILSON_SYM27_NOISE.md`** (`wilson_sym27_noise.py` exit `0`) | **FULL PASS** | SymPy proves $S I_6 - D_r D_r^\top = d_{r,2}^\top d_{r,2}$; exact rational corner shared entry `= 35/1296` & corner residual `= 0` at $\kappa = 18$; §3–4 Eq. (1) airtight |
| **4. OpenAI 09:38** | **`WILSON_EXIT_MASKS.md`** (`wilson_exit_masks.py` exit `0`) | **FULL PASS** | Independent recursive triangulation on $\mathbb T_{3\times 3\times 2\times 2}$ confirms `39` seeds, `105 = 3(M-1)` zero-lookahead pivots; Eq. (1)–(7) factor-for-factor exact |
| **4. OpenAI 09:42** | **`WILSON_CLAMPED_GRID.md`** (`wilson_clamped_grid.py` exit `0`) | **FULL PASS** | Exact Riccati ODE & Bessel bound (`max_ratio = 0.999924 < 1`), exact $D$ series, exact Eq. (1) `8 N^4 D A / (1-DP)`; **KT-1/KT-2:** Eq. (1) regime rejects 4D $U(1)/O(2)$ by `>= 39.5×` at $v=2$! |

---

## Block 1: Route B Wave 14 — Critical World-Record Audit (`b <= 0.4685`)

Target: [WAVE14_BEYOND_04612_AND_WILSON_AVERAGED_W2.md](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/WAVE14_BEYOND_04612_AND_WILSON_AVERAGED_W2.md) + [verify_wave14.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_wave14.py).

1. **Theorem W14-1A (Sturm–Barta $\lambda_5(\mu_r^{S^3}) \ge 8$) — `FULL PASS`:**
   - Symbolic differentiation in SymPy confirms all three Sturm–Barta identities ($\ell \ge 2$ with $a = -\frac{\ell r}{2\ell+3}$; $\ell = 1$ with $a = -\frac{2r}{7}$ and $5 c_1 = \frac{3r}{7}(1-c_1^2)$; $\ell = 0$ SUSY with $a = -\frac{3r}{7}$ and $5 c_0 = \frac{r}{7}(1-c_0^2)$) plus the degree-2 Barta formula in `verify_wave14.py` line 181 to exact `0`.
   - Endpoint & nodal rigor check: in Liouville normal form $-\partial_\theta^2 + \frac{2}{\sin^2\theta} + \dots$, $\frac{2}{\theta^2} > \frac{3}{4\theta^2}$ is **limit-point** at both $0, \pi$, so Sturm's oscillation theorem holds unconditionally ($\psi_2$ and $u_2 = f_2'$ each have a unique interior zero $\theta_* \in (0, \pi)$). Even at the degenerate coincidence $\theta_* = \theta_0$, both $\psi_2$ and $\Phi_1$ have simple zeros, so $\psi_2/\Phi_1$ stays smooth and the boundary term $w\psi_2^2 \Phi_1'/\Phi_1 \to 0$ vanishes identically.
2. **Theorem W14-1B (Infinite-Dimensional Non-Abelian 2-Spin Floor `19.99/48`) — `FULL PASS`:**
   - Verified exact $L_{K_{2,2,2,2}}^+|_{\mathbf 1^\perp} = \frac{1}{6} I_8 - \frac{1}{48} B_4$ to `1e-14`, exact left-multiplication commutativity with right-action derivatives $R_i^a$, and exact line-by-line agreement of `R`, `CL`, `CS`, `B_LL`, `B_LS`, `B_SS`, `RTR`, and `m24_entry` in `verify_wave14.py` lines 259–385 (including $(R^a)^* = -R^a + r u_{a+1}$ from $R^a u_0 = -u_{a+1}$ and exact $|g_1'(r)| = \operatorname{Var}_{\mu_r}(u_0) \le 1/4$).
   - **Key Linear-Algebra Check on `g_III` (line 392):** Splitting $(P_{E_0}\otimes P_{E_1})(I - P_{V_1}\otimes P_{V_1}) = A + B$ with $A = (P_{E_0}(I-P_{V_1}))\otimes P_{E_1}$ and $B = (P_{E_0} P_{V_1})\otimes (P_{E_1}(I-P_{V_1}))$, we verified $A B^* = 0$ identically (from $(I-P_{V_1})P_{V_1} = 0$), hence $\|A+B\|_{\rm op}^2 = \|A A^* + B B^*\|_{\rm op} \le \|A\|_{\rm op}^2 + \|B\|_{\rm op}^2 \le s_2(r_0) + s_2(r_1)$ with **zero** factor-of-2 loss! Independently tested across 200 random projector pairs: max violation `0.0`.
   - All 7 $S^3$ quartic/cubic moments verified against 60-point Gauss–Chebyshev-2 quadrature at $r = 2.1$ to `< 1e-13`; quadtree subdivision lines 495–508 cover 100% of $\{0 \le r_0 \le r_1 \le 2.82\}$ (and by symmetry all of $[0, 2.82]^2$).
   - **KT-1/KT-2 Acid Test:** On 4D $U(1)$ and $O(2)$, $f(\theta_0, \theta_1) = \cos(\theta_0 + \theta_1)$ achieves exact ratio $1/8$ (`0.0%` boost), confirming `19.99/48` vs `3/8` (`+11.06%`) is a **purely non-abelian $SU(2)$ Lie-bracket ($C_2 > 0$) spectral gain**.
3. **Theorem W14-1C (New Zero-Cluster World Record `b <= 0.4685`) — `FULL PASS`:**
   - Confirmed $r_0, r_1 \le 6b \le 2.8110 < 2.82$ holds uniformly across the entire closed-ball convex hull $W \in (\overline{B^4})^{24}$; confirmed `verify_wave14.py` retains the exact interacting-marginal diagonal $C_{02} \le r_2$ and squared-radius chordal `La`/`La_opp`; confirmed odd-period seam averaging at $\gamma = 1/4000$ gives `9*C_gamma <= 36,184 < 65,536`!
4. **Theorems W14-2A, W14-2B, Obstruction W14-2C & Prior Patches — `FULL PASS`:**
   - Independent Gaussian SVD confirms every multi-star `Theorem E2` weak-coupling limit on `FLAT`: `B_2STAR = 1.163160` ($\sqrt{23/17}$), `B_4STAR = 1.247219` ($\sqrt{14}/3$), `B_8STAR = 1.341641` ($3/\sqrt 5$, via exact $y = -1/7$ minimization $12 + 8y + 28 y^2 = \frac{80}{7} + 28(y + \frac{1}{7})^2$). Confirmed Patches `B1b`, `B12-1`, `B13-1/2/3/4` are cleanly applied in Waves 11–13 on disk.
5. **Lean 4 Green-Lights (`7 / 7` for `SwarmWave16.lean`):** `sturm_barta_l1_identity`, `sturm_barta_l0_susy_identity`, `barta_general_l_ge_l_l_plus_2`, `s3_singularity_free_f1_minus_f2`, `k2222_exact_pseudoinverse`, `b8star_gaussian_odd_vertex_y_minus_one_seventh`, `coupling_invariant_peierls_cs`.

---

## Block 2: Route D Wave 15 — Polymer Re-Blocking `(B-1)` & Covariant `sym27` `(B-2)` Audit

Target: [WAVE15_POLYMER_REBLOCKING_B1_AND_COVARIANT_B2.md](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/WAVE15_POLYMER_REBLOCKING_B1_AND_COVARIANT_B2.md).

1. **Theorem W15-1A (4D Checkerboard Large-Polymer Re-Blocking) — `FULL PASS`:**
   - Verified $L = 2$ corner cube $\gamma_0 = \{-1, 0\}^4$ maps 16 fine sites to 16 coarse cubes (ratio `1.000`).
   - Verified Case 2 ($|\Gamma| \ge 17$, even $L = 2^r \ge 32$): witnesses in the same parity class $\Gamma_{\sigma^*}$ satisfy $\|x_X - x_Y\|_\infty \ge L + 1$, so radius-$L/2$ $\ell_\infty$-balls $U_X$ are pairwise disjoint and $\ell_\infty$-connectivity forces $|\gamma \cap U_X| \ge L/2 + 1 = n_0$, proving $|\gamma| \ge \frac{n_0}{16}|\Gamma|$, $|\gamma| - |\Gamma| \ge L/2 - 15$, and exact $\kappa_*(64) = 1.019334$, $\kappa_*(128) = 0.410230$.
2. **Theorem W15-1B (Cell-Tree vs. Lorenz FP & $\alpha$-Scheme Decomposition) — `FULL PASS`:**
   - Independent random curved $2^4$ cell test confirms $|\log|\det G_{\rm root}(U)|| = 3.66\times 10^{-15}$ (block lower-triangular with $SO(3)$ diagonal blocks $\implies |\det G_{\rm root}| \equiv 1$ identically!). The Dashen–Gross Step-$0\to 1$ scheme correction across $\alpha \in \{4, 18, 100\}$ honestly corrects Wave 14 §4 and cleanly preserves universal $+\frac{11}{3\pi^2}\log 2$ for $k \ge 1$ on $SU(2)$ vs. $0$ AF drift on $U(1)/O(2)$.
3. **Theorem W15-2A (24-Perm Area Identity & Explicit `CURVED` Eq. (3) Constants) — `FULL PASS`:**
   - Independent check over 500 random integer displacement pairs gives exact `0.0` error on Eq. (2.1); verified self-loop bound $\frac{3}{16}\|u\|_1^2$, exact adjoint rep factor $\|\operatorname{Ad}_{U_p} - I\|_{\rm op} = 2\sin\theta_p \le 2\delta_{\rm ch}(U)$, and exact Eq. (2.3) constants $1/e^2 = 0.135335$, $2/e^2 = 0.270671$, $4/e^2 = 0.541341$.
4. **Theorems W15-2B & W15-2C (Nonlinear `sym27` Polar Hessian & `b_ind = 740,015 < 896,677`) — `FULL PASS`:**
   - Independent 4th-order quaternion finite-difference check on a random multi-length curved polar average verifies Eq. (2.4) to **`2.98e-10`** (matched $V = F_0$) and **`4.22e-10`** (mismatched $V \neq F_0$)!
   - SymPy certifies `D15-3` ($|c\vec v + \vec s\times\vec v|^2 = |\vec v|^2 - (\vec s\cdot\vec v)^2 \le |\vec v|^2$); verified exact mismatch weights `(4, 18, 15)` and Young splitting at $\alpha = 18, a_p^{\rm eff} = 3$ (`3.60`).
   - Independent 50-digit `mpmath` replay of `WILSON_SYM27_SOFT` Eq. (6) at Route D's strictly outward-floored `delta = 2.21048e-5, E = 0.0001843542, c = 1/2` confirms **`q(740,014) = 0.02280010 > 0.0228`** and **`q(740,015) = 0.02279986 < 0.0228`** — certifying the exact milestone **`b_ind^{sym27}(\alpha=18, \text{all-depth}) = 740,015 < 896,677`**!
5. **Lean 4 Green-Lights (`5 / 5` for `SwarmWave16.lean`):** `D15-1` (`checkerboard_large_polymer_drop`), `D15-2` (`perm24_triangle_and_selfloop_area`), `D15-3` (`unit_quat_cross_norm_domination`), `D15-4` (`inv_sort_avg_local_area`), `D15-5` (`young_alpha18_splitting_positivity`).

---

## Block 3: Route A Wave 17 — All-Depth $S_j$ Exit & Optimal-$v$ Supercharge Audit

Target: [WAVE17_ALL_DEPTH_SJ_EXIT_AND_INTEGRAL_BRIDGE.md](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/WAVE17_ALL_DEPTH_SJ_EXIT_AND_INTEGRAL_BRIDGE.md).

1. **Theorem 17A & Lemmas 17.A1/A2/A3 (All-Depth Exponentially-Local $S_j$ Dobrushin & Exit) — `FULL PASS`:**
   - **Lemma 17.A1:** Holley–Stroock + `WILSON_STAR_GAP` Eq. (2) gives exact $\frac{b}{4} e^{b\Omega_K}$ factor (exponent $1$ on $e^{b\Omega_K}$ from $\sqrt{e^{b\Omega_K}\cdot e^{b\Omega_K}}$).
   - **Lemma 17.A2:** Stress-tested on 1,000 orthogonal/near-Hadamard & Gaussian $6\times 6$ matrices (`max_ratio = 0.5812 <= 1.0`, zero violations).
   - **Lemma 17.A3:** Stress-tested on 1,000 multi-visit ($m_X = m_Y = 2$) random quaternion products (`max_W_ratio = 0.6870 <= 1.0`, `max_Ad_ratio = 0.4508 <= 1.0`, zero violations).
   - **4 Cross-Blocks & Core Slab Audit:** Independently verified every constant in $\Omega_K = (12\sqrt 6 + \frac{6}{e\rho})\|K\|_\rho$ and $42\sqrt 6 + (12\sqrt 6 + 48)|z|_1 + 12|z|_1^2$: specifically verified Block (iv-a) (`sum_{e'} |sum_{a: e'\in(x,a)} <Delta_{e'} F, w_a>| <= 4 sum_a |w_a| <= 4 * 12 n_B(e) ||K||_op = 48 n_B(e) ||K||_op`, cleanly avoiding Hadamard loss!), exact $|t_{e'} - t_e| \le |z_0| + 1 \le |z|_1 + 1$ for both $z_0 \ge 0$ and $z_0 < 0$, and zero unfixed-temporal-link overlap on core $[R+2, s_1 - R - 4]$.
2. **Proposition 17A-2, Theorem 17B & Lemma 17.1, Theorem 17C — `FULL PASS`:**
   - Verified SymPy derivative $f_v'(u) = \frac{v(u^{v-1}-1)}{(1+u)(1+u^v)} < 0$ on $(0, 1)$, verified 50-digit `mpmath` values of $h_v(6.785/v)$ (`v=2`: `0.065013`, `v=5`: `1.144227`, `v=8`: `2.850285`, `v=16`: `8.053720`), verified exact $v$-independence of volume error $|v F(a) - F(N)| \le 2\epsilon N^4$, and verified cubic widening of 4D Maxwell/O(2) Stefan–Boltzmann rejection (`29.89× -> 1,776×`).
   - Confirmed `Patch A17-1` (incorporating `WILSON_EXIT_MASKS.md`'s global-$\mathcal S_{\delta_*}$ obstruction into `(MS-2a/b/c)`) is cleanly in place in §2.2 of `WAVE17_ALL_DEPTH_SJ_EXIT_AND_INTEGRAL_BRIDGE.md`.
3. **Lean 4 Green-Lights (`5 / 5` for `SwarmWave16.lean`):** `general_v_purity_gap_inversion`, `aspect_v_volume_error_invariance`, `op_norm_six_by_six_bilinear_bound`, `discrete_cross_leibniz_product`, `holley_stroock_chord_variance_lift`.

---

## Block 4: OpenAI's 3 Late-Morning Papers (`09:35–09:42 AST`)

Read-only replay of all 3 companion scripts (`wilson_sym27_noise.py`, `wilson_exit_masks.py`, `wilson_clamped_grid.py`) exited **`0`** cleanly!

1. **`WILSON_SYM27_NOISE.md` (`09:35`) — `FULL PASS`:**
   - Verified exact SymPy 2-form Hodge identity $S I_6 - D_r D_r^\top = d_{r,2}^\top d_{r,2}$ (3-form Bianchi curl squared!).
   - Independent exact rational computation of $R R^*$ at corner $k = (\pi,\pi,\pi,\pi)$ confirms shared-index entry `= 35/1296` **identically**, diagonal `+ 35/648 = 1/9` **identically**, and residual `1 - 1/9 - 16/18 = 0` **identically** at sharp threshold `18`!
   - Verified §3–4 nonlinear Young step Eq. (4) (`(1/18 - 1/\kappa)\|\nabla^U g\|^2`) and $\sum_{j < k} L_j^{-2} \le 1/3$ closing depth-independent Eq. (1) cleanly.
2. **`WILSON_EXIT_MASKS.md` (`09:38`) — `FULL PASS`:**
   - Independent recursive triangular-face builder on $\mathbb T_{3\times 3\times 2\times 2}$ ($M = 36$) verifies exact `39 = M + 3` seeds and `105 = 3(M - 1)` pivot faces with **zero lookahead**, validating Eq. (1)–(3) ($H = 6|b_{\rm plq}| + 18|b_{\rm rect}|$, matching our exact $\mathbb Z^4$ incidence count `6` plaqs + `18` rects!).
   - Verified §3 mask partition Eq. (4)–(5) and §4 flat-output Bernoulli Russo–Margulis interpolation Eq. (6)–(7) (confirming $\log w(h)$ cancels identically in $|L_t(s) - L_N(s)| \le 2 h P_{\rm conn}$!).
3. **`WILSON_CLAMPED_GRID.md` (`09:42`) — `FULL PASS` (with Sharp KT-1/KT-2 Verdict on $G_q$):**
   - Verified Riccati ODE $z' = 1 - (2\nu+1)z/H - z^2$ & strict Bessel upper bound $z < \exp(-\operatorname{arsinh}((\nu+1/2)/H))$ (`max_ratio = 0.999924 < 1`), exact series $\sum_{n\ge 1}(n+1)^2 x^n = (1+x)/(1-x)^3 - 1 = D$, and exact permutation-averaged active-graph path count Eq. (3) $\implies |\mathcal H_v^{\rm fine} - \mathcal H_v^{\rm grid}| \le 8 N^4 D A / (1 - DP)$.
   - **KT-1 / KT-2 Acid Test on $G_q$:**
     - In **Eq. (1)'s sparse-grid regime** ($8 N^4 D A / (1 - DP) \le B_v / 4$, i.e. spacing $m \gtrsim b$ or $m \gtrsim h$): $\mathcal H_v^{\rm grid} \ge \mathcal H_v^{\rm fine} - \frac{1}{4} B_v$, so gapless 4D $U(1)/O(2)$ violates the grid ceiling $\frac{3}{4} B_v$ by **$\ge 39.5\times$** at $v = 2$ (and $> 2{,}300\times$ at $v = 16$!) — **CLEAN REJECTION!**
     - In **§4's fixed-$m$, $b \to \infty$ regime** (where Eq. (1) does NOT hold because $7p > 1$), clamping a fixed-spacing grid imparts an artificial Proca mass $\sim 1/m$, so Eq. (4) holds for $U(1)/O(2)$ as well — confirming OpenAI §5's exact honest diagnosis that bridging Eq. (1)'s growing-$m$ regime and Eq. (4)'s fixed-$m$ regime requires genuine non-abelian dynamical input!
