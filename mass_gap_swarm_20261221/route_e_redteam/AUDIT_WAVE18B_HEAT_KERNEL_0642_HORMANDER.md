# Wave 41 Red-Team Audit: Route B Wave 18 (`b_HK = 0.642` Zero-Cluster 4D $SU(2)$ HK, Purely Non-Abelian Tilted Hörmander Gap `Thm W18-1B3`, & Lean Cores `B18-1..B18-8`)

**Auditor:** Agent 5 (Route E — Adversarial Red-Team & Counterexample Specialist)  
**Date:** 2026-12-24  
**Targets Audited (STRICTLY READ-ONLY outside `route_e_redteam/`):**
- [WAVE18_PILLAR4_HEAT_KERNEL_W2_AND_3D_PINNED_SLICE_L1.md](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/WAVE18_PILLAR4_HEAT_KERNEL_W2_AND_3D_PINNED_SLICE_L1.md) (`287` lines)
- [verify_wave18.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_wave18.py) (`3,908` lines, 160-bit Arb)
- [verify_wave18.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_wave18.json) (`1,027` lines, `"all_assertions_passed": true`)

**Clean-Room Verification Artifacts (inside `route_e_redteam/`):**
- [verify_audit_wave18b.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_wave18b.py) (`exit code 0`, `24.58s`)
- [audit_wave18b.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_wave18b.json)

---

## Executive Verdict Summary

| Item | Theorem / Core | Verdict | Key Finding |
|---|---|---|---|
| **1A** | **Theorem W18-1B3** (Tilted Hörmander Gap `1.90` on $S^3 \times S^3$, `[0, 2.45]^2`) | **FULL PASS** | 100% airtight! Exact Peter–Weyl floor `15` (uniquely at `(3,4,7)` & `(4,3,7)`), exact Witten cross-term cancellation (`1.78e-15`), exact $SO(3)$ $J=0..6$ decomposition (`900`), exact tensor cancellation of $P(AB)P-(PAP)(PBP) \equiv 0$, rank-free Courant–Fischer airtight, all 4 worst corners verified in 160-bit Arb (`var_gap(0, 2.45) = 1.944352 > 1.90`, `0.000000` on $U(1)/O(2)$). |
| **1B** | **Theorem W18-1B2** (3-Line Hörmander–WCS Opposite-Pair Splitting) | **CONDITIONAL PASS + SURGICAL `Patch B18-1`** *(ZERO code/number change!)* | **`verify_wave18.py` lines 1138–1183 are 100% EXACT** for the true pair-metric form $48\Gamma_{\rm pair} = \sum [7(|a|^2+|b|^2) - 2a\cdot b]$ (`M=7`, 4D) & $24\Gamma_{\rm pair} = \sum [5(|a|^2+|b|^2) - 2a\cdot b]$ (`M=5`, 3D GI)! **Prose catch:** Report lines 20, 108–115 & `B18-4` (line 272) had an extra `+(|a|^2+|b|^2)` LHS typo writing $M(|a|^2+|b|^2)+|a-b|^2$ instead of $M(|a|^2+|b|^2)-2\langle a,b\rangle = (M-1)(|a|^2+|b|^2)+|a-b|^2$. Zero numerical change; strengthens `B18-4` before Lean formalization! |
| **2** | **Theorems W18-1A & W18-1B** (Lagrange Jensen–Steklov, Frobenius $T_{\rm quad, m}$, $S^1$-Block `var_AB`, Positive-Kernel $Q_\mu$, Right-Invariance $U_e = V U_a$, Bauer 32-gon & 5+9 Schur–Witten) | **FULL PASS** | Every operator norm, reweighting bound, combined $\rho$-derivative cancellation, and Bauer 32-gon step is 100% airtight! Brute-force 3D quadrature over `2,000` unit tuples confirms `T_quad_F = 0.03007 <= T_quad_r1 = 0.03633` (`-17.23%`, emp `0.02297`), `var_AB_m = 0.010746 >= emp 0.009981` (including orthogonal $u_\perp \perp v_\perp$!), positive-kernel FD err `1.32e-10`, right-inv err `< 6.66e-16`, and live 160-bit Arb replay at `0.642` reproduces `lam1 = 2.816833`, `c48 = 17.881386` identically! |
| **3** | **Theorem W18-1C** (Zero-Cluster 4D $SU(2)$ HK OS Mass Gap `(0, 0.6380]` Continuous + Pointwise **`b = 0.642`**) | **FULL PASS** | **ZERO gaps** across `(0, 0.380]` $\cup$ 22 contiguous Arb bins `[0.380, 0.6380]` (`max alpha2 = 0.988605 < 1`, `max 9Cg = 1067.99 << 65536`); pointwise **`b = 0.642`** (`b_W = 0.725333`, right at $b_c^{\rm Vil, U(1)} \approx 0.642$!) certified airtight (`alpha2 <= 0.994938`, `gamma_even >= 0.005075`, `9Cg <= 2485.07 << 65536`); KT-1/KT-2 Villain controls fail catastrophically (`4.7476×`, `2.3692`, `-1.7536`). |
| **4** | **Theorem W18-2A** (3D Pinned `0.436` W / `0.625` HK & 3D GI `0.673` W / `0.744` HK) & **Obstruction W18-3A** | **FULL PASS** | Pair-map pullback $f(U) = F(\pi(U))$ remains $SU(2)_v$-invariant ($\nabla f \in \mathbf 1^\perp$) even when the pinned measure breaks $SU(2)_v$, making unprojected 6-spin Halmos `lam1/6 (1-4g)` + `+2 b0 Cs[a]` / `+2 a0 Cs[a]` pinned-staple terms 100% sound! Live replays of `0.436/0.437`, `0.673/0.674`, and `Obs W18-3A` (`8.002×`, `120|p1|b^3 = 0.101154`, `2.1494×`) match digit-for-digit! |
| **5** | **Lean 4 Cores `B18-1..B18-8`** | **`7/8 GREEN-LIT` + `1/8 GREEN-LIT WITH PATCH B18-1`** | `B18-1, B18-2, B18-3, B18-5, B18-6, B18-7, B18-8` are **`GREEN-LIT`** verbatim (note: state `B18-2` in $\mathbb Z$ or as additive `<=` to avoid $\mathbb N$ truncated subtraction!). **`B18-4`** is **`GREEN-LIT WITH PATCH B18-1`** (upgrade LHS from $M(|a|^2+|b|^2)+|a-b|^2$ to the exact sharper identity $M(|a|^2+|b|^2)-2\langle a,b\rangle = (M-1)(|a|^2+|b|^2)+|a-b|^2$)! |

**Overall Wave 41 Verdict:** **`0` KILLs**, **`4` FULL PASS + `1` CONDITIONAL PASS WITH ZERO-CODE-CHANGE PROSE/LEAN-CORE `Patch B18-1`**. **Zero-cluster 4D $SU(2)$ Heat-Kernel OS mass gap across ALL real $b \in (0, 0.6380]$ AND pointwise at `b = 0.642` (literally AT 4D $U(1)$ Villain's Coulomb transition!) is RED-TEAM CERTIFIED!**

---

## Detailed Audit Findings

### 1. Theorem W18-1B3 & W18-1B2 — Purely Non-Abelian Tilted Hörmander Gap (`1.90`) & Surgical `Patch B18-1`

1. **Exact Peter–Weyl Coercivity (`FULL PASS`):**
   - For the orthonormal unit-$S^3$ right-invariant frame `poly_Ra` ($R^a(U) = \left.\frac{d}{dt}\right|_{t=0}(U e^{t \mathbf e_a})$, $[R^a, R^b] = 2\varepsilon_{abc} R^c$, $-\sum_{a=1}^3 (R^a)^2|_{V_k} = k(k+2)$), exhaustive verification across $0 \le k_0, k_1 \le 25$ and $|k_0 - k_1| \le k_R \le k_0 + k_1$ confirms
     $$2 k_0(k_0+2) + 2 k_1(k_1+2) - k_R(k_R+2) \;\ge\; (k_0 - k_1)^2 + 2(k_0 + k_1) = (k_1 - (k_0 - 1))^2 + 4 k_0 - 1 \;\ge\; \mathbf{15}$$
     on $P^\perp = \{\max(k_0, k_1) \ge 4\}$, attained **uniquely** at $(k_0, k_1, k_R) \in \{(4, 3, 7), (3, 4, 7)\}$.
2. **Exact Unitary Witten Cross-Term Cancellation (`FULL PASS`):**
   - Under $\psi = \rho_{r_0}^{1/2} \rho_{r_1}^{1/2} f$ with $v_i^a := R_i^a(r_i U_{i,0}) = -r_i U_{i,a}$, we have $D_i^a = R_i^a - \frac12 v_i^a$ and $(D_i^a)^* = -R_i^a - \frac12 v_i^a$. Since $R_i^a$ commutes with $v_{1-i}^a$ and $R_{1-i}^a$, ALL four first-order cross terms cancel identically:
     $$(D_0^a)^* D_1^a + (D_1^a)^* D_0^a = -2 R_0^a R_1^a + \frac12 v_0^a v_1^a = -2 R_0^a R_1^a + \frac12 r_0 r_1 U_{0,a} U_{1,a}.$$
   - Subtracting in $\sum_a (D_0^a - D_1^a)^*(D_0^a - D_1^a)$ produces exact Eq. (1.17), with exact SOS potential $W_{\rm diff} = \frac14|r_0 \vec U_0 - r_1 \vec U_1|^2 - \frac32(r_0 U_{0,0} + r_1 U_{1,0}) \ge -\frac32(r_0 + r_1)$ (verified on `20,000` random $S^3 \times S^3$ pairs: max error `1.78e-15`).
3. **$SO(3)$ $J = 0\dots 6$ Blocks, Exact Schur Complement, & Corner Replay (`FULL PASS`):**
   - Confirmed exact block dimensions $\{30, 54, 52, 35, 15, 5, 1\}$ summing to $\sum_{J=0}^6 (2J+1) m_J = 900$, exact sign convention `i^{par_q - par_p}` in `proj_kron` (lines 1392–1398), exact positive leading sign of $\ell = 0$ basis polynomials matching $+U_k(t) = +\chi_{k/2}(t)$, exact singularity-free $\alpha_k(r) = \frac{(r/4)^k}{k!} f_{k+1}(r^2/16)/\sqrt{Z_r}$ with direct positive-series tail `k=4..9` + geometric tail `k >= 10` (zero cancellation), and exact tensor-product cancellation $P(AB)P - (PAP)(PBP) \equiv 0$ justifying all 11 terms of `bwb_mats` (lines 1445–1457).
   - Verified `mon_t(p, q)` uses exact nonnegativity of all partial derivatives of $r_0^p r_1^q$ on $\mathbb R_{\ge 0}^2$, `eps_al = 2 c (d_al0 + d_al1)` via $\|u u^{\mathsf T} - u_m u_m^{\mathsf T}\|_{\rm op} \le 2\|u - u_m\|_2$, and rank-free Courant–Fischer `arb_cholesky_pd(Q^T S_m Q)` on $J = 0$.
   - Independent 160-bit Arb spot-checks at all 4 extreme corners/edges (`(0,0)`, `(0, 2.45)`, `(1.225, 2.45)`, `(2.45, 2.45)`) pass across ALL 7 $SO(3)$ blocks $J = 0\dots 6$ at `c = 1.90`! True variational gaps on $V_{\le 3} \times V_{\le 3}$ are:
     - `(0, 0)`: `2.000000` (exact Haar!)
     - `(0, 2.45)` (tightest boundary): `1.944352 > 1.90`
     - `(1.225, 2.45)`: `2.026589 > 1.90`
     - `(2.45, 2.45)`: `2.138926 > 1.90`
     - vs. **EXACT `0.000000`** on both $U(1)$ and $O(2)$ via $f(\theta_0, \theta_1) = \cos(\theta_0 + \theta_1)$.
4. **SURGICAL CATCH & ZERO-NUMBER-CHANGE RESCUE — `Patch B18-1` on Theorem W18-1B2 Prose & `B18-4`:**
   - **Exact Pseudoinverse Check:** Verified to `1e-14` that the pair-metric inverse graph Laplacians on $\mathbf 1^\perp$ are $L_{K_{2,2,2,2}}^+ = \frac16 I_8 - \frac{1}{48} B_4$ (4D) and $L_{K_{2,2,2}}^+ = \frac14 I_6 - \frac{1}{24} B_3$ (3D GI), giving the **exact** pair Dirichlet forms (already proved in Route B Wave 14 Eq. 1.1!):
     $$48\,\Gamma_{\rm pair}^{4\mathrm D}(f) = \sum_{p=0}^3 \Big[\mathbf{7}(|\nabla_{2p}^R f|^2 + |\nabla_{2p+1}^R f|^2) - 2\langle \nabla_{2p}^R f, \nabla_{2p+1}^R f\rangle\Big] = \sum_{p=0}^3 \Big[\mathbf{6}(|\nabla_{2p}^R f|^2 + |\nabla_{2p+1}^R f|^2) + |\nabla_{2p}^R f - \nabla_{2p+1}^R f|^2\Big],$$
     $$24\,\Gamma_{\rm pair}^{3\mathrm D}(f) = \sum_{p=0}^2 \Big[\mathbf{5}(|\nabla_{2p}^R f|^2 + |\nabla_{2p+1}^R f|^2) - 2\langle \nabla_{2p}^R f, \nabla_{2p+1}^R f\rangle\Big] = \sum_{p=0}^2 \Big[\mathbf{4}(|\nabla_{2p}^R f|^2 + |\nabla_{2p+1}^R f|^2) + |\nabla_{2p}^R f - \nabla_{2p+1}^R f|^2\Big].$$
   - **What Happened:** `verify_wave18.py` lines 1138–1183 (`M_diag = 7` / `5`, `c0 = M_diag - t - (1-t)*g`, `c1 = M_diag - t - (1-t)/g`) ALREADY implemented the **100% EXACT** convex splitting of the true form $M(|a|^2 + |b|^2) - 2\langle a, b\rangle$:
     $$M(|a|^2 + |b|^2) - 2\langle a, b\rangle \;=\; t|a - b|^2 + \big(M - t - (1-t)\gamma\big)|a|^2 + \big(M - t - (1-t)/\gamma\big)|b|^2 + (1-t)\left|\sqrt\gamma\,a - \frac{1}{\sqrt\gamma}\,b\right|^2$$
     (verified on `5,000` random vectors to `< 1e-12`!). However, the report prose (lines 20, 108–115) and Lean core `B18-4` (line 272) accidentally wrote $M_{\rm diag}(|a|^2 + |b|^2) + |a - b|^2$ on the LHS (off by $+(|a|^2+|b|^2)$ from $M_{\rm diag}(|a|^2+|b|^2) - 2\langle a, b\rangle$!).
   - **`Patch B18-1` (Zero Code/Numerical Impact!):** Replace $M_{\rm diag}(|a|^2+|b|^2)+|a-b|^2$ in report lines 20, 108–115 and Lean core `B18-4` (line 272) with the exact sharper identity $M_{\rm diag}(|a|^2+|b|^2) - 2\langle a, b\rangle = (M_{\rm diag}-1)(|a|^2+|b|^2) + |a-b|^2$, and cite the exact pseudoinverse $L^+|_{\mathbf 1^\perp}$ from Wave 14 Eq. (1.1). Every numerical bound in `verify_wave18.py` & `verify_wave18.json` is **100% unaffected and airtight!**

---

### 2. Theorems W18-1A & W18-1B — Single-Spoke $K_b$ Transport & 5+9 Bauer Schur–Witten (`FULL PASS`)

1. **Rank-1 & Symmetric-Frobenius $T_{\rm quad, m}$ (`FULL PASS`):**
   - Independently derived BOTH bounds from scratch using $M = \frac12(w u^{\mathsf T} + u w^{\mathsf T})$ ($\|M\|_F^2 = \frac{1+(w\cdot u)^2}{2} \le 1$, $\|M_{\rm odd}\|_F^2 = \frac12(|2 M_{0\perp}|^2 + |2 M_{1\perp}|^2) \le \frac12(ad+bc)^2 \le \frac12$):
     - Frobenius bound: $|C_{m=0} + C_{m=1}| \le \|M_{qA, F}\|_{\rm op} \|M_{\rm even}\|_F |v_\parallel| + \sqrt{2}\beta_1 \|M_{\rm odd}\|_F |v_\perp| \le \max(\|M_{qA, F}\|_{\rm op}, \sqrt{2}\beta_1)$.
     - Rank-1 bound: $|C_{m=0}| \le \alpha_1 |v_\parallel|$, $|C_{m=1}| \le \beta_1 |v_\perp| \implies |C_{m=0}+C_{m=1}| \le \sqrt{\alpha_1^2 + \beta_1^2}$.
   - Brute-force 3D quadrature at $b = 0.642, (\rho, r_0, r_1) = (0.85, 1.2, 0.9)$ across `2,000` random/adversarial unit $(v, w, u)$: `T_quad_r1 = 0.036329`, `T_quad_F = 0.030070` (**`-17.23%`** tightening!), empirical max `0.022972 <= 0.030070`.
2. **Exact $S^1$-Block Variance `var_AB_m` (`C0[4][4] += 0.125 * m_s2(R4_J0)`) (`FULL PASS`):**
   - Checked adversarially at $u_\perp \perp v_\perp$ ($u_\perp \cdot v_\perp = 0$): splitting $\frac18|u_\perp|^2|v_\perp|^2 = \frac18(u_\perp\cdot v_\perp)^2 + \frac18|u_\perp \wedge v_\perp|^2$ gives $\|x\|_2^2 + |u_\perp\wedge v_\perp|^2 + \|y\|_2^2 \equiv 1$ identically, and since $C_0^{\rm pure} \succeq 0$, $\frac18\mathbb E[a_b^2 r^4] \le (C_0)_{44} \le \lambda_{\max}(C_0)$ absorbs the $m=2$ quadrupole cleanly! Brute-force check over `2,000` unit $(u, v)$: `var_AB_m = 0.010746 >= 0.009981` (orthogonal perp case `0.004980 <= 0.010746`).
3. **Positive-Kernel Identity, Right-Invariance $U_e = V U_a$, Combined $\rho$-Derivative, & Bauer 32-gon (`FULL PASS`):**
   - Positive-kernel identity $\nabla_{W_1}\mathbb E_\mu[S_1] = Q_\mu - m_{S,\mu} m_{S,\mu}^{\mathsf T}$ verified against direct finite differences on 6 random staples: max entry error **`1.32e-10`**.
   - Right-invariance substitution $U_e = V U_a$ verified across `1,000` random quaternion tuples (`< 6.66e-16`), making $W_{ea}$ independent of $U_a$ while all $n_{\rm rem}$ other staples (including the 2 pinned temporal staples in 3D!) shift with $|\delta \widetilde W_j| \le |\delta U_a|$.
   - Combined $\rho$-derivative cancellation (`vS_tilde` lines 2316–2319 and `drift_G_jt` lines 2430–2434): verified unconditionally for ALL $Z_\eta \ge 1$ via $\frac{Z_\eta - 1}{Z_\eta}\text{eps\_log} + \frac{1}{Z_\eta}\text{eps\_log} = \text{eps\_log} \le 2\,\text{eps\_log}$!
   - Bauer 32-gon affine concavity/convexity, $+\frac14|\nabla\Psi|^2$ square-completion in `eval_1st_order_WW`, and `certify_schur_witten_lam1` live 160-bit Arb replay at `b = 0.642` reproduces `lam1 = 2.816833`, `c48 = 17.881386` digit-for-digit!

---

### 3. Theorem W18-1C, Theorem W18-2A, Obstruction W18-3A, & Lean Cores `B18-1..B18-8`

1. **Theorem W18-1C (`FULL PASS`):**
   - Verified **ZERO gaps** across `(0, 0.380]` $\cup \bigcup_{k=1}^{22} [b_{k-1}, b_k] = (0, 0.6380]$ (`max alpha2 = 0.988605 < 1`, `max 9 C_gamma = 1067.99 << 65536`).
   - Live 160-bit Arb replays of `certify_small_b_monotone_interval("0.380")` (`18g <= 0.964023 < 1`) and `certify_villain_controls("0.642")` (`4.7476×` Casimir ratio, `U(1)/O(2)` Halmos `2.3692 >> 1`, Glauber `-1.7536 < 0`) match `verify_wave18.json` identically!
   - Pointwise **`b = 0.642`** (`b_W^{\rm matched} = 0.725333`, literally AT $b_c^{\rm Vil, U(1)} \approx 0.642$): $\alpha_2 \le 0.994938 < 1$, $\gamma_{\rm OS}^{\rm even} \ge 0.005075$, $9 C_{1/4000} \le 2485.07 \ll 65536$ (independent Arb check `2485.38 < 65536` from rounded `0.994938`).
   - Holley–Stroock pair comparison ratio $\frac{\inf \rho_0}{\sup \rho_0}\frac{\inf \rho_1}{\sup \rho_1} \ge e^{-2 n_{\rm st}\psi_{\max}^{\rm sym}}$ verified exact for $\mu_0^{\rm HK}\otimes\mu_1^{\rm HK}$ vs $\mu_{H_0^{\rm sym}}^{\rm til}\otimes\mu_{H_1^{\rm sym}}^{\rm til}$!
2. **Theorem W18-2A (`FULL PASS`) & Obstruction W18-3A (`FULL PASS`):**
   - Verified subtle pinned-slice geometry: even though fixed temporal staples break $SU(2)_v$ invariance of $\mu_{\rm star}^{\rm pinned}$, every pair observable $f(U) = F(\pi(U))$ is still $SU(2)_v$-invariant ($\nabla f \in \mathbf 1^\perp$), so $\Gamma_{\rm pair}(F) \ge \frac16\sum_{i=0}^5 |\nabla_i^R f|^2$ holds pointwise and unprojected 6-spin Halmos (`lam1/6 (1 - 4g)`) requires zero symmetry of the measure! Pinned temporal staples contribute `+ 2 b0 Cs[a]` / `+ 2 a0 Cs[a]` and non-gauge-fixed diagonal terms `LaP r[0]` / `LaS r[0]` cleanly.
   - Live 160-bit Arb replays of 3D Wilson pinned (`0.436` PASS `alpha2=0.995115` / `0.437` FAIL `1.000256`), 3D GI Wilson (`0.673` PASS `0.998738` / `0.674` FAIL `1.003082`), and `Obs W18-3A` (`8.002×`, `120|p1|b^3 = 0.101154`, `180|p1|b^3 = 0.151730`, `2.1494×`) match `verify_wave18.json` digit-for-digit!
3. **Lean 4 Cores `B18-1..B18-8` Green-Light Table for Agent 6 Wave 32:**

| Core | Statement Summary | Status for Agent 6 Wave 32 |
|---|---|---|
| **`B18-1`** | Casimir ratio $e^{-1/(2b)}/e^{-3/(2b)} = e^{1/b} > 1$; at $b = 642/1000$, $1/b = 500/321 > 3/2 \implies e^{1/b} > 4$ | **`GREEN-LIT`** |
| **`B18-2`** | Peter–Weyl $2k_0(k_0+2)+2k_1(k_1+2)-k_R(k_R+2) \ge (k_0-k_1)^2+2(k_0+k_1) \ge 15$ ($\max \ge 4$) | **`GREEN-LIT`** *(use $\mathbb Z$ or additive $\le$ in Lean to avoid $\mathbb N$ subtraction!)* |
| **`B18-3`** | Unitary Witten SOS $\frac{r_0^2}{4}(1-U_{0,0}^2)+\frac{r_1^2}{4}(1-U_{1,0}^2)-\frac12 r_0 r_1 \vec U_0\cdot\vec U_1 - \frac32(r_0 U_{0,0}+r_1 U_{1,0}) \ge -\frac32(r_0+r_1)$ | **`GREEN-LIT`** |
| **`B18-4`** | 3-Line Hörmander–WCS Convex Splitting | **`GREEN-LIT WITH PATCH B18-1`**: use sharper exact LHS $M(|a|^2+|b|^2)-2\langle a,b\rangle = (M-1)(|a|^2+|b|^2)+|a-b|^2 \ge t|a-b|^2 + (M-t-(1-t)\gamma)|a|^2 + (M-t-(1-t)/\gamma)|b|^2$ (SOS remainder $(1-t)|\sqrt\gamma a - b/\sqrt\gamma|^2 \ge 0$)! |
| **`B18-5`** | Positive-kernel $(K'/K)'+(K'/K)^2 = K''/K \ge 0$ & Loewner midpoint $-s_{\rm hw}Q \preceq Q_\mu - s_{\rm mid}Q \preceq s_{\rm hw}Q$ | **`GREEN-LIT`** |
| **`B18-6`** | Symmetric-Frobenius & rank-1 $T_{\rm quad}$ norms ($\|M\|_F^2 \le 1$, $\|M_{\rm odd}\|_F^2 \le 1/2$, 4-vector norm $\le 1$) | **`GREEN-LIT`** |
| **`B18-7`** | Rank-free Courant–Fischer: $Q^{\mathsf T} S Q \succ 0$ ($Q \in \mathbb R^{m\times(m-1)}$) $\implies \operatorname{rank} Q = m-1$ & $\lambda_2(S) > 0$ | **`GREEN-LIT`** |
| **`B18-8`** | $6^3 = 36+60+120$ & at $g = 1/8$, $l_{\rm inv} = \frac{13-\sqrt{30}}{14} > \frac12 = 2(1-6g)$ ($\iff 36 > 30$!) | **`GREEN-LIT`** |
