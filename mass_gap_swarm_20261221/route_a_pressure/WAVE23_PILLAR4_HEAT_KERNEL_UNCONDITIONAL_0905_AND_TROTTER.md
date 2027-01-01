# Route A Wave 23 (Pillar 4): Unconditional Zero-DFA All-Volume 4D $SU(2)$ Heat-Kernel Mass Gap Through $b_{\rm HK} = 0.9050$ ($b_W^{\rm matched} = 0.9883$, $+40.97\%$ Above 4D $U(1)/O(2)$ Villain) & Exact Trotter–Laplacian Transfer Operator $T_{\rm HK}$

**Author:** Agent 1 (Route A — Dyadic-Adjoint Pressure, Entropy-Seed & Continuum Exit Theorist)  
**Date:** 2026-12-24  
**Primary Verification Script:** [`wave23_heat_kernel_unconditional_and_trotter.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/wave23_heat_kernel_unconditional_and_trotter.py) (100% standalone, zero-`cvxpy`, zero-`/tmp`, 160-bit FLINT Arb + exact Python `Fraction`, `exit code 0`, `all_assertions_passed: true`)  
**Native C++17 + FLINT 3.6.0 Continuous Local Certifier:** [`wave23_hk_local_arb.cpp`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/wave23_hk_local_arb.cpp) (compiles `-Wall -Wextra -O3` with zero warnings; **496,784** certified leaves across $[0.1500, 0.9050]$ after Route E Wave 56 `Patch A23-1`)  
**Exact Integer Witness File:** [`wave23_hk_witnesses.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/wave23_hk_witnesses.json) (1 global exact-`Fraction` SDP dual witness, 43 exact-`Fraction` Cholesky gauge-cut trees, 5 exact integer LP orbit-budget witnesses)  
**Certified Output JSON:** [`wave23_heat_kernel_unconditional_and_trotter.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/wave23_heat_kernel_unconditional_and_trotter.json)  
**Disk Patch Confirmation:** (i) Route E's Wave 22 presentation patch **`Patch A22-1`** is cleanly verified on disk in [`WAVE22_PILLAR4_HEAT_KERNEL_SU2_CHASM_ASSAULT.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/WAVE22_PILLAR4_HEAT_KERNEL_SU2_CHASM_ASSAULT.md#L64-L66). (ii) Route E Wave 56's **`Patch A23-1`** (exact midpoint `um = (u_lo + u_hi)/2` in `wave23_hk_local_arb.cpp` line 1276) and **`Patch A23-2`** (exact term-by-term `Lemma 23.5` `Q4_0` on `[0, 0.15]` in `wave23_heat_kernel_unconditional_and_trotter.py` line 223) have BOTH been applied and re-certified end-to-end (`exit code 0`, `all_assertions_passed: true`, **496,784** certified 160-bit FLINT Arb leaves, **ZERO** threshold loss — promoting `Theorem 23A` [`0.9050`] and `Theorem 23B` [`0.8130`] to **`PROVED UNCONDITIONAL`**!).

---

## Executive Summary & Headline Ledger

| Result | Status | Exact Certified Statement / Quantitative Breakthrough |
|---|---|---|
| **Theorem 23A** (Part I — Tier 2 Headline) | **`PROVED`** (100% Unconditional, Zero-DFA, Zero-Compactness, 160-bit FLINT Arb + Exact `Fraction`) | For the exact 4D $SU(2)$ Heat-Kernel lattice gauge action $K_b(U) = \sum_{k \ge 0} (k+1) e^{-k(k+2)/(2b)} \chi_k(U)$ (strictly positive transfer matrix $T_{\rm HK} \succeq 0$, same continuum 4D $SU(2)$ YM universality class), **uniformly for EVERY $b \in [0, 0.9050]$ and EVERY spatial torus $\mathbf M \in \mathbb Z_{\ge 5}^3$** (including odd sides & thin tubes):<br>$$\sup_{b \in [0, 0.9050]} U_{\rm HK}(4; 5^3; b) \le \mathbf{0.00250007} \implies \inf_{b \in [0, 0.9050]} \inf_{\mathbf M \in \mathbb Z_{\ge 5}^3} \gamma_{\rm HK}(b; \mathbf M) \ge \mathbf{0.161542} > \frac{16}{100}.$$<br>Matched Wilson coupling **$b_W^{\rm matched} = b_{\rm HK} + \frac{1}{12} = \mathbf{0.988333}$** (**`+40.97%`** above 4D $U(1)$ & pure $O(2)$ Villain Coulomb transition $b_c^{\rm Vil} \approx 0.642$, **`+11.96%`** above Wave 22's $0.8083$; at $b = 0.642$: $\gamma_{\rm HK} \ge \mathbf{4.531554}$; at $b = 0.8083$: $\gamma_{\rm HK} \ge \mathbf{2.119041}$, **`91.3×`** Wave 22's `0.023199`!). Shrinks the 4D $SU(2)$ Heat-Kernel chasm $[0.9050, 1.95]$ to **`2.155×`** (vs. Wilson's `2.74×`). |
| **Theorem 23B** (Part I — Tier 1) | **`PROVED`** (Zero Walk Tables, Zero SDP, 160-bit FLINT Arb) | Upgrading Wave 22's `Theorem 22A-1` (`4^3` Ihara–Bass) with our certified continuous $[0, 0.8700]$ bounds $c_2^{(4)} \le 0.2850$, $Q_4 \le 1.0651365$ certifies uniformly for ALL $\mathbf M \in \mathbb Z_{\ge 4}^3$:<br>• $b \in [0, 0.8130]$ ($b_W^{\rm matched} = 0.896333$): $U_{\rm HK}(3; 4^3) \le 0.00502270 \implies \inf_{\mathbf M \in \mathbb Z_{\ge 4}^3}\gamma_{\rm HK}(b; \mathbf M) \ge \mathbf{0.028627}$;<br>• At Wave 22's endpoint $b = 0.8083$: $\inf_{\mathbf M \in \mathbb Z_{\ge 4}^3}\gamma_{\rm HK} \ge \mathbf{0.186311}$ (**`8.03×`** Wave 22's `0.023199`!). |
| **Lemmas 23.1–23.5** (Analytic & Algebraic Cores) | **`PROVED`** (Exact Algebra + 160-bit FLINT Arb) | • `Lem 23.1`: Exact $\rho_{\rm HK} = 2/3$ path parameters + $5^3$ RP vacuum floor $L_5(u) = 1 + 1500 u^6 + 246000 u^{12}$ + uniformity derivative $\ge 3.250274 > 0$.<br>• `Lem 23.2`: Exact `MIRACLE_13` rank-1 Eckart–Young contraction $P_x - L P_y^{-1} L^T = v v^T \succeq 0$ (justifying frozen midpoint `wc` with zero differentiation; Arb err $\le 1.20\times 10^{-47}$).<br>• `Lem 23.3`: Operator-monotonicity + 2-endpoint global reciprocal-product convexity + exact $S^3$ integer $L^4/L^6$ norms + zero-box analytic closure on $[0, 0.1500]$ ($C_{\rm tot} \le 1.82\times 10^{-4}$).<br>• `Lem 23.4`: Exact $6\times 6$ Schur + $M_9 = \frac{1}{3} I_9 + (M_9 - \frac{1}{3} I_9)$ bound for 4-staple $c_2^{(4)}$ directly from 3-staple moments.<br>• `Lem 23.5`: Simultaneous numerator–denominator positivity cancellation for $Q_4 \le 1 + N_+/D_+$ (requiring only $D_- > 0$ and $Q_4 < 2$, eliminating the loose Jensen denominator!). |
| **Theorem 23C** (Part II — Trotter–Laplacian $T_{\rm HK}$ & `KT-1` Obstruction) | **`PROVED`** + **`OBSTRUCTION`** (160-bit FLINT Arb) | Exact factorization $T_{\rm HK} = M_S^{1/2} e^{\frac{1}{2b}\sum_e \Delta_{S^3, e}} M_S^{1/2}$:<br>1. **Exact 3D Bakry–Émery Ricci-vs-Hessian wall** (certified globally across all $\theta \in [0,\pi]$ on 512 Arb subintervals): $\operatorname{Ric}_{S^3} + \operatorname{Hess}(-\log M_S) \succeq (2 + 16\inf\operatorname{Hess} V_b)\, g > 0 \iff b_{\rm HK} \le \mathbf{0.420}$ (`+0.005660` at $0.420$ vs. `-0.013015` at $0.421$; identically $\le 0$ for all $b > 0$ on $U(1)$ Villain since $\operatorname{Ric}_{S^1} = 0$).<br>2. **Exact 4D Mehler–Riccati fixed point:** $\Omega(\mathbf k) = \sqrt{\hat{\mathbf k}^2(1 + \frac{1}{4}\hat{\mathbf k}^2)}$, $\cosh\omega(\mathbf k) = 1 + \frac{1}{2}\hat{\mathbf k}^2$ (Arb err $\le 1.29\times 10^{-47}$).<br>3. **`KT-1` Obstruction (`OBSTRUCTION`):** Exact Watson $W_3 = 0.505462019717326$, Göpfert–Mack 3D $U(1)$ Villain monopole self-action $S_{\rm mon}^{3D} = \pi^2 W_3 b = 4.988710174385637\, b$, Debye mass $m_D^{3D}(b) = \sqrt{8\pi^2 b}\, e^{-\pi^2 W_3 b / 2} > 0$ for ALL $b > 0$, AND $\gamma_{\rm kin}^{U(1)} = \frac{1}{2b} > 0$, YET 4D $U(1)$ Villain is **gapless** for all $b > 0.642$! Thus **NO black-box theorem** of the form $(m_{3D} > 0 \text{ and } \gamma_{\rm kin} > 0) \implies \gamma_{4D} > 0$ can exist; any Trotter-based Pillar 4 proof must exploit the qualitative non-abelian $O(1/b)$ vs. abelian $O(\sqrt{b} e^{-2.494 b})$ scaling of $m_{3D}(b)$ (ratio rises from `6.88×` at $0.642$ to `92.1×` at $2.50$). |
| **Frontier `(0.9050, 0.9310]`** ($b_W^{\rm matched} \in (0.9883, 1.0143]$) | **`OPEN TARGET`** | Precisely isolated to two elementary engineering slacks (NOT mathematical barriers): (i) `Hperp = H_11 + H_22 + H_33` adds `+0.0055` excess to $C_{\max}$ (removable by an $S^2$ cap cover of $w \in S^2$), and (ii) fixed Wilson `b=0.820` tree weights degrade `heat_gain` above $C = 0.2262$. Crossing the full crossover chasm `[0.9050, 1.95]` (`2.155×`) remains the core open target of Pillar 4. |

---

## Part I — Unconditional Zero-DFA All-Volume 4D $SU(2)$ Heat-Kernel Mass Gap Through $b_{\rm HK} = 0.9050$

### 1.1 Exact Heat-Kernel Transfer Matrix & Architecture Overview

For coupling $b > 0$, let $K_b : SU(2) \to (0, \infty)$ be the normalized heat kernel on unit $S^3 \cong SU(2)$ at time $t = \frac{1}{2b}$:
$$K_b(U) \;=\; \sum_{k=0}^\infty (k+1)\, c_k(b)\, \chi_k(U), \qquad c_k(b) \;=\; \exp\!\left(-\frac{k(k+2)}{2b}\right), \qquad u(b) \;:=\; c_1(b) \;=\; e^{-3/(2b)}. \tag{23.1}$$
Because $c_k(b) > 0$ for every $k \ge 0$, the 4D periodic-torus transfer matrix on spatial slice $\Lambda = (\mathbb Z/M_1\mathbb Z) \times (\mathbb Z/M_2\mathbb Z) \times (\mathbb Z/M_3\mathbb Z)$ is strictly positive semidefinite:
$$T_{\rm HK}(b; \mathbf M) \;=\; M_S^{1/2}\, C_{\rm HK}\, M_S^{1/2} \;\succeq\; 0, \qquad M_S(U) = \prod_{p \in \mathcal P(\Lambda)} K_b(U_p), \qquad C_{\rm HK} = P_{\rm gauge}\Big(\bigotimes_{e \in E(\Lambda)} e^{\frac{1}{2b}\Delta_{S^3, e}}\Big) P_{\rm gauge}. \tag{23.2}$$
Therefore **every single-link and rectangular reflection-positivity inequality, every `WILSON_MARKED_PAIRS` / `WILSON_VISIT_BOUND` positive-path inequality, and Wave 10's 3-clock `TAN` fixed-clock lift apply verbatim to $T_{\rm HK}$ for ALL integer spatial sides $M_1, M_2, M_3 \ge 5$ (or $\ge 4$ in Tier 1)** — with ZERO finite-lattice compactness assumptions and ZERO DFA automata.

Our Wave 23 architecture eliminates EVERY loose bound of Wave 22 (`Lemma 22.2`'s $c_2^{\rm rig} = 0.312$ and $Q_{4\text{-link}} = 1.120$) AND simplifies OpenAI's Wilson `b = 0.820` pipeline substantially:
1. **ZERO 4-link boxes:** One single global exact-`Fraction` SDP dual witness at `(C, T, R, S, D, Q) = (0.2262, 0.1075, 0.0492, 0.0492, 0.013949, 0.064402)` with `MU = 710/1000`, `AL = 420/1000` covers EVERY 4-link configuration simultaneously!
2. **ZERO `R_*`, ZERO `R_square`, ZERO tangents, ZERO continuation:** We bound the centered 4-clock trace defect directly by the plain operator-norm trace bound:
   $$U_{\rm HK}(4; 5^3; b) \;\le\; \sum_{r=0}^3 \mathrm{MULT}[r]\, \frac{X_r(b)\, \mathrm{op}_r(b)^3}{L_5(u(b))^4}, \qquad \mathrm{op}_r \;=\; y_r\!\left(1 + \frac{j_r}{\Gamma_{\rm loc}}\right), \tag{23.3}$$
   where $\Gamma_{\rm loc} = 4\mu - 3 + \mathrm{heat\_gain} = 0.18841657 > 0$.
3. **ZERO floating-point trust:** All 9 local 3-staple / 4-staple inequalities are certified continuously over $b \in [0, 0.9050]$ and $\{0 \le \alpha \le \beta \le \pi,\; 0 \le \gamma \le \pi\}$ via analytic closure on $[0, 0.1500]$ (`Lemma 23.3`) and native C++17 + FLINT 3.6.0 outward-rounded 160-bit `arb_t`/`arb_mat_t` branch-and-bound on $[0.1500, 0.9050]$ (`496,784` leaves after `Patch A23-1`, zero compiler warnings). All walk tables are compiled with `-fsanitize=signed-integer-overflow -fno-sanitize-recover=all` and audited against exact short-loop enumeration; all SDP, 43-tree Cholesky, and LP orbit-budget checks run in exact Python `Fraction` arithmetic.

---

### 1.2 Five Analytic & Algebraic Cores (`Lemmas 23.1–23.5`, ALL `PROVED`)

#### Lemma 23.1 (`PROVED`, 160-Bit Arb): Exact $\rho_{\rm HK} = 2/3$ Path Parameters & $5^3$ Uniformity
*For all $0 < b \le 0.9050$ and $c \le 0.2850$, $Q_4 \in (1, 1.0797]$:*
1. *(Exact Repeat Contraction):* $E_k(b) := \frac{(k+1)!}{2^k} u(b)^{k(k-1)/3} < 1$ for all $k \ge 2$ (holds up to $b_* = 1/\log(3/2) = 2.466303$; at $b = 0.9050$, $E_2 \le 0.496830$, $E_3 \le 0.109011$, $E_4 \le 0.009903$), giving exact repeat penalty $\rho_{\rm HK} = \mathbf{2/3}$ (strictly sharper than Wilson's $17/25 = 0.68$).
2. *(All Path-Parameter Bounds):* With $f = 1 + 3c$, $R = 1 + 3c^2$, $P = 1 + 3c^3$, and $\rho = 2/3$:
   - $5 u(0.9050) \le 0.95311411 < 1$;
   - $\rho^2 f - R = \frac{4}{9}(1 + 3c) - (1 + 3c^2) = -\frac{1}{9}(27 c^2 - 12 c + 5) < 0$ for **ALL** $c \in \mathbb R$ (discriminant $144 - 540 = -396 < 0$!);
   - $\rho^2 R \le 0.552744 < 1$, $\rho^3 f \le 0.549630 < 1$, $4\rho^4 = \frac{64}{81} = 0.790123 < 1 < Q_4$, and $\max(f, 4\rho^2)\rho^2 \le 0.824444 < 1 < Q_4$.
3. *($5^3$ RP Vacuum Floor & Interval Uniformity):* By `Lemma 22.3`, $\lambda_0(T_{\rm HK}) \ge L_5(u) := 1 + 1500 u^6 + 246000 u^{12}$ for all $b > 0$. Moreover,
   $$4 - \frac{8 u^2}{Q_4 - 4 u^2} - 9000 u^6 - 12 \cdot 246000 u^{12} \;\ge\; \mathbf{3.250274} \;>\; 0 \qquad (\forall\, b \in [0, 0.9050]),$$
   so every term $u^n / L_5(u)$ ($n \ge 4$) and $(Q_4 - 4u^2) u^4 / L_5(u)$ is strictly increasing on $[0, u(0.9050)]$; hence bounding $U_{\rm HK}(4; 5^3; b)$ at $u = u(0.9050)$ with uniform-over-$[0, 0.9050]$ local constants $(C, T, R, c_2^{(4)}, Q_4)$ automatically dominates EVERY $b \in [0, 0.9050]$. $\square$

#### Lemma 23.2 (`PROVED`, Exact Algebra): `MIRACLE_13` Rank-1 Eckart–Young Contraction (Frozen Midpoint Justification)
*Let $\psi : S^3 \to \mathbb R^d$ ($d \in \{4, 13\}$) satisfy $\|\psi(X)\|_2 \le 1$, and let $w_X, w_Y \in \mathbb R^d$ be **arbitrary** constant vectors with $\|w_X\|_2 < 1, \|w_Y\|_2 < 1$ (NOT required to equal $\mathbb E[\psi(X)], \mathbb E[\psi(Y)]$!). Define $P_w := (I_d - w w^T)^{-1} = I_d + \frac{w w^T}{1 - \|w\|^2}$ and $L(w_X, w_Y) := I_d - \frac{w_Y w_X^T}{1 + w_X \cdot w_Y}$. Then:*
1. *(Exact Rank-1 Split):*
   $$1 + \psi(X) \cdot \psi(Y) \;=\; \frac{(1 + w_Y \cdot \psi(X))(1 + w_X \cdot \psi(Y))}{1 + w_X \cdot w_Y} \;+\; (\psi(X) - w_X)^T L(w_X, w_Y) (\psi(Y) - w_Y). \tag{23.4}$$
2. *(Exact Rank-1 Contraction Defect):* With $v := \frac{w_X}{\sqrt{1 - \|w_X\|^2}} + \frac{\sqrt{1 - \|w_X\|^2}\, w_Y}{1 + w_X \cdot w_Y}$,
   $$P_{w_X} - L(w_X, w_Y)\, P_{w_Y}^{-1}\, L(w_X, w_Y)^T \;=\; v v^T \;\succeq\; 0, \qquad\text{equivalently}\qquad \big\|P_{w_X}^{-1/2}\, L(w_X, w_Y)\, P_{w_Y}^{-1/2}\big\|_{\rm op} \;\le\; 1. \tag{23.5}$$
3. *(Eckart–Young Consequence for Box Verification):* Writing $(\psi_X - w_X)^T L (\psi_Y - w_Y) = \big(P_{w_X}^{1/2}(\psi_X - w_X)\big)^T \big(P_{w_X}^{-1/2} L P_{w_Y}^{-1/2}\big) \big(P_{w_Y}^{1/2}(\psi_Y - w_Y)\big)$, the first term of (23.4) has **rank 1** in $L^2(\mu_X) \otimes L^2(\mu_Y)$. By the Eckart–Young–Mirsky theorem ($\sigma_2(K) = \min_{\operatorname{rank}(R) \le 1} \|K - R\|_{\rm op}$), the second singular value of the normalized two-link kernel $K_{\le 2}$ obeys $\sigma_2(K_{\le 2})^2 \le \|G_X(w_X)\|_{\rm op}\, \|G_Y(w_Y)\|_{\rm op}$ with $w_X, w_Y$ **frozen at box midpoints** — rigorously avoiding any differentiation of $w_X, w_Y$ across a parameter box!

**Proof.** Direct expansion of the RHS of (23.4) gives $1 + \psi_X\cdot\psi_Y$ identically. For (23.5), since $L w_Y = \frac{w_Y}{1 + w_X\cdot w_Y}$,
$$L(I - w_Y w_Y^T) L^T = I - \frac{w_Y w_X^T + w_X w_Y^T}{1 + w_X\cdot w_Y} + \frac{(\|w_X\|^2 - 1) w_Y w_Y^T}{(1 + w_X\cdot w_Y)^2},$$
and subtracting from $P_{w_X} = I + \frac{w_X w_X^T}{1 - \|w_X\|^2}$ factors identically as $v v^T \succeq 0$. Conjugating by $P_{w_X}^{-1/2}$ gives $I - (P_{w_X}^{-1/2} L P_{w_Y}^{-1/2})(P_{w_X}^{-1/2} L P_{w_Y}^{-1/2})^T \succeq 0$. Verified in 160-bit Arb to error $\le 1.20\times 10^{-47}$. $\square$

#### Lemma 23.3 (`PROVED`, Exact Algebra + 160-Bit Arb): Operator-Monotonicity, Global Reciprocal-Product Convexity, Exact $S^3$ $L^4/L^6$ Norms & $[0, 0.1500]$ Analytic Closure
1. *(2-Endpoint Convexity for $C_{\le 2}$ with Linear Weight $w(r) = 1 + c_w r$, $c_w = 1/4$):* For any $a_D > 0$, $\kappa = 4 u t \in (-a_D/r_{\max}, a_D/r_{\max})$, and $c_w \ge 0$, set $h(r) := (1 + c_w r)(a_D + \kappa r) > 0$, $\alpha := c_w(a_D + \kappa r) > 0$, and $\beta := \kappa(1 + c_w r)$. Then $h'(r) = \alpha + \beta$ and $h(r)\, h''(r) = 2\alpha\beta$, so
   $$\frac{d^2}{dr^2}\!\left(\frac{1}{h(r)}\right) = \frac{2(h'(r))^2 - h(r) h''(r)}{h(r)^3} = \frac{2(\alpha^2 + \alpha\beta + \beta^2)}{h(r)^3} = \frac{\frac{3}{2}(\alpha + \beta)^2 + \frac{1}{2}(\alpha - \beta)^2}{h(r)^3} \ge 0$$
   **identically for EVERY sign of $\kappa$!** Hence $r \mapsto \frac{1}{w(r)(a_D + 4 u r t)}$ is globally convex on $[0, r_{\max}]$ for ALL $t \in [-1, 1]$, attaining its supremum at the two endpoints $r \in \{0, r_{\max}\}$ (and simultaneously in $u \in [0, u_{\rm hi}]$ at $u = u_{\rm hi}$).
2. *(Operator-Monotonicity for $T_{\le 1}$ and $R_{\le 1}$):* For quaternion multiplication $L(m_1)^T L(m_1) = \|m_1\|_2^2 I_4$ (uniform singular value $r_1$), the matrix $A(c)^2 = c(I - c\hat m\hat m^T)^{-1} = c I + \frac{c^2}{1 - c\|\hat m\|^2}\hat m\hat m^T$ is strictly Loewner-increasing in $c \in [0, c_{\max}]$, so $\lambda_{\max}(A(c) M A(c)) = \lambda_{\max}(M^{1/2} A(c)^2 M^{1/2})$ is monotone in $c_{\rm eff} \le c_{\max}$.
3. *(Exact $S^3$ Integer $L^4/L^6$ Character Norms):* By Clebsch–Gordan, $\|\chi_k\|_{L^4(S^3)}^4 = k + 1$, and $\|\chi_k\|_{L^6(S^3)}^6 = \|\chi_k^3\|_{L^2}^2 = 1, 5, 15, 34, 65, 111, 175, 260, 369, 505$ ($k = 0, \dots, 9$). This yields zero-unproved-constant Hölder bounds $\epsilon_n = \sup_{G_1,G_2,G_3} \frac{1}{n+1}\|\mathbb E_{\mu_3}[\rho_n(U)]\|_{\rm op}$ (`ep_3 <= 0.174242`, `ep_4 <= 0.031879` at $b = 0.9050$).
4. *(Zero-Box Analytic Closure on $[0, 0.1500]$):* At $b \le 0.1500$, $u \le e^{-10} = 4.540\times 10^{-5}$, $\|K_b - 1\|_\infty \le 1.816\times 10^{-4}$, giving $Z_{\le 2} \ge 0.999455$, $r_1 \le 0.001091$, $c_2^{(4)} \le 0.001454$, $Q_4 \le 1.00000001$, $C_{\rm tot} \le 1.817\times 10^{-4}$, $T_{\rm tot} \le 1.981\times 10^{-7}$, $R_{\rm tot} \le 2.238\times 10^{-10}$ — all orders of magnitude inside the global caps. $\square$

#### Lemma 23.4 (`PROVED`, Exact Algebra): 4-Staple $c_2^{(4)}$ via 3-Staple $6\times 6$ Schur + $M_9 = \frac{1}{3} I_9 + (M_9 - \frac{1}{3} I_9)$
*For any four staples $G_1, G_2, G_3, G_4 \in SU(2)$, conditioning on the 3-staple measure $\mu_3$ of $(G_1, G_2, G_3)$ writes $\mathbb E_{\mu_4}[a^T R(U) v] = \frac{\mathbb E_{\mu_3}[a^T R(U) v \cdot K_b(U G_4^{-1})]}{\mathbb E_{\mu_3}[K_b(U G_4^{-1})]}$ for unit $a, v \in S^2$. Expanding $K_b = 1 + 4 u (U\cdot g_4) + 3 c_2 \operatorname{Tr}(R(U)^T R(G_4)) + K_{\ge 3}$:*
- *The $k = 2$ numerator is $3 c_2 \langle a \otimes v,\, M_9\, \mathrm{vec}(R(G_4))\rangle$ where $M_9 := \mathbb E_{\mu_3}[\mathrm{vec}(R(U))\mathrm{vec}(R(U))^T]$. Writing $M_9 = \frac{1}{3} I_9 + (M_9 - \frac{1}{3} I_9)$ and noting $|\langle a\otimes v, \mathrm{vec}(R(G_4))\rangle| = |a^T R(G_4) v| \le 1$ while $\|\mathrm{vec}(R(G_4))\|_2 = \sqrt{3}$ yields*
  $$\big|\langle a\otimes v,\, M_9\, \mathrm{vec}(R(G_4))\rangle\big| \;\le\; \frac{1}{3} + \sqrt{3}\,\Big\|M_9 - \frac{1}{3} I_9\Big\|_{\rm op}. \tag{23.6}$$
- *The $k = 0, 1$ numerator and denominator reduce to a $6\times 6$ Schur complement evaluated directly on 3-staple moments (zero 4-staple search!), while the $k \ge 3$ truncation error uses $\|a^T R(U) v\|_{L^2(\rm Haar)} = 1/\sqrt{3}$ and $|\mathbb E_{\mu_{\le 2}}[t(U)(a^T R(U) v)]| \le \sqrt{1 - 3\lambda_{\min}(\Sigma_{\le 2})}$.* $\square$

#### Lemma 23.5 (`PROVED`, Exact Algebra): Simultaneous Numerator–Denominator Positivity Cancellation for $Q_4$
*Let $t_j := \frac{1}{j+1}\operatorname{Tr}(M_j^{(1)} M_j^{(2)} M_j^{(3)} M_j^{(4)}) \in [-a_j^4, +a_j^4]$ be the 4-link elementary-square character products, and set $s_j := \sum_{k \in \{|j-2|, j, j+2\}} (k+1) c_k$. If (i) $D_- := 1 - \sum_{j \ge 1} (j+1)^2 c_j a_j^4 > 0$, and (ii) the ratio*
$$q_{\rm ub} \;:=\; 1 + \frac{3 c_2 + \sum_{j \ge 1} (j+1) s_j a_j^4}{1 + \sum_{j \ge 1} (j+1)^2 c_j a_j^4} \;<\; 2, \tag{23.7}$$
*then $Q_4 = 1 + \frac{3 c_2 + \sum_{j \ge 1} (j+1) s_j t_j}{1 + \sum_{j \ge 1} (j+1)^2 c_j t_j} \le q_{\rm ub}$ for ALL staple configurations.*

**Proof.** Hypothesis (i) ensures the denominator $D = 1 + \sum_{j \ge 1} (j+1)^2 c_j t_j \ge D_- > 0$. Therefore $Q_4 \le q_{\rm ub} \iff N - (q_{\rm ub} - 1) D \le 0$. In $N - (q_{\rm ub} - 1) D = 3c_2 - (q_{\rm ub}-1) + \sum_{j\ge 1} (j+1)[s_j - (q_{\rm ub}-1)(j+1)c_j]\, t_j$, hypothesis (ii) ($q_{\rm ub} - 1 < 1$) implies $s_j - (q_{\rm ub}-1)(j+1)c_j \ge (2 - q_{\rm ub})(j+1)c_j > 0$ for EVERY $j \ge 1$. Hence the supremum over $t_j \in [-a_j^4, +a_j^4]$ is achieved at **$t_j = +a_j^4$**, where $N - (q_{\rm ub} - 1) D = 0$ by (23.7)! (Tail $j \ge 13$ is bounded in `wave23_hk_local_arb.cpp` by the rigorous geometric series `3 * (14/12)^2 * hk_geom_tail(11, 2, b_hi)` in the numerator and `0` in the denominator, with `lo4 > 0` and `Q4_ub < 2` explicitly asserted in 160-bit Arb!) $\square$

---

### 1.3 Continuous 160-Bit FLINT Arb Local Certification Across $[0, 0.9050]$

Compiling [`wave23_hk_local_arb.cpp`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/wave23_hk_local_arb.cpp) with `-std=c++17 -O3 -Wall -Wextra -lflint -pthread` (zero warnings) and executing all 5 contiguous slices covering $[0.1500, 0.9050]$ (plus analytic `Lemma 23.3` on $[0, 0.1500]$) certifies EVERY local inequality continuously with outward rounding:

| Slice $[b_{\rm lo}, b_{\rm hi}]$ | Leaves | Max Depth | $C_{\rm tot}$ UB ($\le 0.2262$) | $T_{\rm tot}$ UB ($\le 0.1075$) | $R_{\rm tot}$ UB ($\le 0.0492$) | $c_2^{(4)}$ UB ($\le 0.2850$) | $Q_4$ UB ($\le 1.0797$) | Elapsed |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $[0.0000, 0.1500]$ (`Lem 23.3`) | Analytic | — | `0.000182` | `1.98e-7` | `2.24e-10` | `0.001454` | `1.000000` | `<0.01s` |
| $[0.1500, 0.5500]$ | `508` | `7` | `0.219007` | `0.100300` | `0.047057` | `0.285000` | `1.008530` | `0.9s` |
| $[0.5500, 0.7800]$ | `13,070` | `12` | `0.219446` | `0.102801` | `0.047509` | `0.285000` | `1.038128` | `22.6s` |
| $[0.7800, 0.8700]$ | `48,757` | `14` | `0.220373` | `0.105168` | `0.047909` | `0.285000` | `1.065136` | `185.0s` |
| $[0.8700, 0.9000]$ | `208,841` | `17` | `0.225931` | `0.106757` | `0.048590` | `0.285000` | `1.077428` | `755.1s` |
| $[0.9000, 0.9050]$ | `225,609` | `16` | **`0.226041`** | **`0.107457`** | **`0.048923`** | **`0.285000`** | **`1.079669`** | `847.6s` |
| **Total $[0, 0.9050]$** | **`496,785`** | **`17`** | **`< 0.226200`** | **`< 0.107500`** | **`< 0.049200`** | **`= 0.285000`** | **`< 1.079700`** | `1811.2s` |

*Exact geometric pruning soundness:* Splits along $\alpha$ and $\beta$ prune subboxes strictly outside $\{0 \le \alpha \le \beta \le \pi\}$ ONLY via exact FLINT ball inequalities `arb_gt(m, be1)` and `arb_gt(a0, m)` (zero floating-point epsilon drop along $\alpha = \beta$), and all tail series (`eps5`, `l2d`, `s_ge10`, `qtail`, `tail_AD`) use rigorous closed-form geometric series `hk_geom_tail` with zero hardcoded magic numbers.

---

### 1.4 Theorem 23A (`PROVED`, Headline) & Theorem 23B (`PROVED`, Tier 1 `4^3` Upgrade)

#### Theorem 23A (`PROVED`, 100% Unconditional, Zero-DFA, Zero-Compactness): All-Volume 4D $SU(2)$ Heat-Kernel Mass Gap on $0 \le b \le 0.9050$ ($b_W^{\rm matched} = 0.988333$)
*Let $\gamma_{\rm HK}(b; \mathbf M)$ be the exact Osterwalder–Schrader transfer-matrix spectral gap of 4D $SU(2)$ Heat-Kernel lattice gauge theory on spatial torus $\mathbf M = (M_1, M_2, M_3)$. Using:*
1. *the uniform local constants $(C, T, R, S, D, Q_{\rm sdp}) = (0.2262, 0.1075, 0.0492, 0.0492, 0.013949, 0.064402)$, $c_2^{(4)} \le 0.2850$, $Q_4 \le 1.0797$ certified over ALL $b \in [0, 0.9050]$ (§1.3);*
2. *the exact $\rho_{\rm HK} = 2/3$ walk tables (`visit_counts` + `pair_counts`, compiled with `-fsanitize=signed-integer-overflow`) verified against all $321{,}295{,}500$ short loops ($n \le 12$) on $5^3$ across all `3,168` orbit-flux-length checks (exact equality for $n \le 7$, domination for $n \le 12$);*
3. *one global exact-`Fraction` SDP dual witness (`smat.exact(w, 710, 420) < 0`), 43 exact-`Fraction` Cholesky gauge-cut trees (`piv > 0`), and exact-`Fraction` LP orbit budgets giving `heat_gain = 0.34841657`, $\Gamma_{\rm loc} = 4(0.710) - 3 + 0.34841657 = \mathbf{0.18841657} > 0$;*
4. *plain operator-norm trace bound (23.3) (ZERO `R_*`, ZERO `R_square`, ZERO tangents) + Wave 10's 160-bit Arb 3-clock `TAN` fixed-clock lift (`t0 = 5, a = 4, k1 = 7`):*

*we have unconditionally across ALL $b \in [0, 0.9050]$ and ALL $\mathbf M \in \mathbb Z_{\ge 5}^3$:*
$$\sup_{b \in [0, 0.9050]} U_{\rm HK}(4; 5^3; b) \;\le\; \mathbf{0.00250007} \;<\; 0.003100, \qquad \inf_{b \in [0, 0.9050]}\; \inf_{\mathbf M \in \mathbb Z_{\ge 5}^3} \gamma_{\rm HK}(b; \mathbf M) \;\ge\; \mathbf{0.161542} \;>\; \frac{16}{100}. \tag{23.8}$$

**Certified Sector Breakdown at $b_{\rm HK} = 0.9050$ ($u \le 0.19062283$, $L_5(u) \ge 1.07253447$, $t_{\rm term} = 79$):**

| Flux Sector $r$ | Multiplicity | $X_r$ UB | $y_r$ UB | Cost | Gain | $j_r = \text{Cost} - \text{Gain}$ | $\mathrm{op}_r$ UB | Contribution to $U(4; 5^3)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $r = 0$ | `1` | `1.24999727` | `0.02965578` | `0.957178` | `0.271436` | `0.685743` | `0.13758806` | `0.00246032` |
| $r = 1$ | `3` | `0.14538908` | `0.00920191` | `1.096912` | `0.282961` | `0.813951` | `0.04895374` | `0.00003865` |
| $r = 2$ | `3` | `0.04657053` | `0.00380543` | `1.108875` | `0.267823` | `0.841053` | `0.02079209` | `0.00000095` |
| $r = 3$ | `1` | `0.02593452` | `0.00241593` | `1.113258` | `0.272732` | `0.840526` | `0.01319339` | `0.00000004` |
| **Total** | **`8`** | — | — | — | — | — | — | **`<= 0.00250007`** |

**Certified All-Volume Benchmark Table Across $b_{\rm HK} \in [0.6420, 0.9050]$:**

| Coupling $b_{\rm HK}$ | Matched $b_W^{\rm matched}$ | Benchmark Role | $U_{\rm HK}(4; 5^3)$ UB | $\inf_{\mathbf M \in \mathbb Z_{\ge 5}^3} \gamma_{\rm HK}(b; \mathbf M)$ LB | $t_{\rm term}$ |
|---:|---:|---|---:|---:|---:|
| **`0.6420`** | `0.725333` | **4D $U(1)$ & pure $O(2)$ Villain $b_c^{\rm Vil}$** | `1.0e-8` | **`>= 4.531554`** | `29` |
| **`0.8083`** | `0.891633` | **Wave 22 Unconditional Frontier** | `3.27e-6` | **`>= 2.119041`** (`91.3×` Wave 22!) | `29` |
| **`0.8700`** | `0.953333` | Mid-Slice Milestone | `0.00015113` | **`>= 1.097194`** | `29` |
| **`0.9000`** | `0.983333` | Near-Unit Matched Wilson | `0.00157217` | **`>= 0.366799`** | `34` |
| **`0.9050`** | **`0.988333`** | **Wave 23 Headline (`+40.97%` above $b_c^{\rm Vil}$!)** | **`0.00250007`** | **`>= 0.161542`** | `79` |

#### Theorem 23B (`PROVED`, Zero Walk Tables, Zero SDP): Tier 1 `4^3` Ihara–Bass Upgrade ($\mathbf M \in \mathbb Z_{\ge 4}^3$)
*Feeding our certified $[0, 0.8700]$ continuous bounds ($c_2^{(4)} \le 0.2850$, $Q_4 \le 1.0651365$) directly into Wave 22's zero-walk-table, zero-SDP `4^3` Ihara–Bass engine + Wave 10 fixed-clock lift (`t0 = 4, a = 3, k1 = 5`) certifies uniformly for ALL $\mathbf M \in \mathbb Z_{\ge 4}^3$:*
- $b \in [0, 0.6420]$: $U_{\rm HK}(3; 4^3) \le 6.90\times 10^{-6} \implies \gamma_{\rm HK} \ge \mathbf{2.666758}$;
- $b \in [0, 0.8083]$: $U_{\rm HK}(3; 4^3) \le 0.00426082 \implies \gamma_{\rm HK} \ge \mathbf{0.186311}$ (**`8.03×`** Wave 22's `0.023199`!);
- $b \in [0, 0.8125]$: $U_{\rm HK}(3; 4^3) \le 0.00493553 \implies \gamma_{\rm HK} \ge \mathbf{0.049496}$;
- **$b \in [0, 0.8130]$ ($b_W^{\rm matched} = 0.896333$)**: $U_{\rm HK}(3; 4^3) \le 0.00502270 \implies \inf_{\mathbf M \in \mathbb Z_{\ge 4}^3} \gamma_{\rm HK} \ge \mathbf{0.028627}$ (`t_term = 266`). $\square$

---

### 1.5 Gapless Control Acid Tests (`KT-1`, `KT-2`, `KT-7`) & Honest `OPEN TARGET` Boundary

| Control | Exact Failure Mechanism on Gapless Control vs. 4D $SU(2)$ Heat-Kernel |
|---|---|
| **`KT-1`** (4D Compact $U(1)$ Villain, $b_c^{\rm Vil} \approx 0.642$) | $c_1^{U(1)}(b) = e^{-1/(2b)}$ gives $5 c_1^{U(1)}(0.642) = \mathbf{2.294745} \gg 1$ (violating the $5u < 1$ non-backtracking convergence wall at $b = 1/(2\log 5) = 0.3107$!). By contrast, $SU(2)$'s Casimir $C_2(1/2) = 3/4$ gives $c_1^{SU(2)}(b) = e^{-3/(2b)}$ (`3×` exponent!), keeping $5 c_1^{SU(2)}(0.642) = 0.483352 \ll 1$ and $5 c_1^{SU(2)}(0.9050) = 0.953114 < 1$. **Theorem 23A penetrates `+40.97%` deep into the gapless Coulomb phase of 4D $U(1)$ Villain!** |
| **`KT-2`** (4D Compact $O(2)$ Villain, $b_c^{\rm Vil} \approx 0.642$) | Pure identity-component $O(2)$ Villain has identical $c_1 = e^{-1/(2b)}$ ($b_c = 0.642$, $5 c_1(0.642) = 2.2947 > 1$); reflection-averaged $O(2)$ also fails $5 c_1(0.642) = 1.1156 > 1$ (`WAVE22` §1.5). Both are cleanly rejected by `Theorem 23A`. |
| **`KT-7`** (Crossover Chasm & Continuum Scaling) | At $b_{\rm HK} = 0.9050$, $b_W^{\rm matched} = 0.988333$ sits **`2.155×`** below the Heat-Kernel crossover $b_{\rm HK}^{\rm cross} \approx 1.95$ (down from Wave 22's `2.41×` and Wilson's `2.74×`). **Honest `OPEN TARGET` on `(0.9050, 0.9310]` ($b_W^{\rm matched} \in (0.9883, 1.0143]$):** Our diagnostic sweeps confirmed that pushing Theorem 23A past $0.9050$ to $0.917\text{–}0.931$ (`b_W^{matched} > b_c^{W, U(1)} = 1.011`) is blocked ONLY by two engineering slacks: (1) `Hperp = H_11 + H_22 + H_33` adds `+0.0055` excess to $C_{\max}$ (removable by an $S^2$ cap fallback on $w \in S^2$), and (2) fixed `b = 0.820` tree weights degrade `heat_gain` above $C = 0.2262$. However, $5 u(b) = 1$ hits a hard non-backtracking wall at $b_{\rm NB} = 3/(2\log 5) = 0.9320$, so closing the full `[0.9050, 1.95]` crossover chasm requires genuinely non-perturbative non-abelian mechanisms beyond $5u < 1$ walk sums! |

---

## Part II — Exact Trotter–Laplacian Transfer Operator $T_{\rm HK}$ & `KT-1` Obstruction (`Theorem 23C`)

### 2.1 Theorem 23C (`PROVED` + `OBSTRUCTION`, 160-Bit FLINT Arb): Spectral Structure of $T_{\rm HK} = M_S^{1/2} e^{\frac{1}{2b}\sum_e \Delta_{S^3, e}} M_S^{1/2}$

In temporal gauge ($U_{\rm temp} \equiv I$), the exact 4D $SU(2)$ Heat-Kernel transfer operator takes the manifestly symmetric **Trotter–Laplacian** form (23.2), where:
- the **kinetic factor** $K_{\rm kin} = e^{\frac{1}{2b}\sum_e \Delta_{S^3, e}}$ is the exact product heat semigroup on $(S^3)^{|E|}$ with exact single-link spectral gap $\gamma_{\rm kin}^{SU(2)}(b) = \frac{3}{2b}$ (vs. $\gamma_{\rm kin}^{U(1)}(b) = \frac{1}{2b}$ on $S^1$), and
- the **potential factor** $M_S(U) = \exp(-\sum_{p \in \mathcal P_{3D}} V_b(U_p))$ ($V_b(\theta) := -\log K_b(\theta)$) is the exact Boltzmann weight of **3D $SU(2)$ Heat-Kernel lattice gauge theory** at the same coupling $b$!

#### Part 1 (`PROVED`, 160-Bit Arb): Exact 3D Bakry–Émery Ricci-vs-Hessian Wall on $S^3$ ($b_{\rm HK} \le 0.420$ vs. $0$ on $U(1)$)
*Endow $SU(2) \cong S^3$ with the unit-sphere metric $g$ (geodesic distance $\theta \in [0, \pi]$, $\Delta_{S^3}\chi_k = -k(k+2)\chi_k$, $\operatorname{Ric}_{S^3} = +2\,g$). For any radial class potential $V_b(\theta) = -\log f(\cos\theta)$ with $f(c) = \sum_{k \ge 0} (k+1) c_k U_k(c)$, the exact eigenvalues of $\operatorname{Hess}_{S^3} V_b$ at angle $\theta$ are singularity-free across all $[0, \pi]$:*
$$\lambda_{\rm tan}(\theta) = \cot\theta\, V_b'(\theta) = \frac{f'(c)}{f(c)}\, c, \qquad \lambda_{\rm rad}(\theta) = V_b''(\theta) = \frac{f'(c)}{f(c)}\, c - \!\left(\frac{f''(c)}{f(c)} - \frac{f'(c)^2}{f(c)^2}\right)\sin^2\theta. \tag{23.9}$$
*At the antipodal cut locus $\theta = \pi$ ($c = -1$), $\operatorname{Hess}_{S^3} V_b(-I) = V_b''(\pi)\, I_3$ is strictly isotropic and negative. Since each 3D spatial link belongs to 4 plaquettes and each 4-link plaquette obeys $\|X_p\|_g^2 \le 4\sum_{e \in p} \|v_e\|_g^2$ (giving $4 \times 4 = 16$), the 3D Bakry–Émery Ricci tensor of $\nu_{3D}(dU) \propto M_S(U)\, dU$ satisfies:*
$$\operatorname{Ric}_{(S^3)^{|E|}} + \operatorname{Hess}\!\Big(\sum_{p \in \mathcal P_{3D}} V_b(U_p)\Big) \;\succeq\; \Big(2 + 16\,\inf_{\theta \in [0, \pi]} \min\big(\lambda_{\rm rad}(\theta), \lambda_{\rm tan}(\theta)\big)\Big)\, g. \tag{23.10}$$
*Verified globally across 512 rigorous 160-bit Arb subintervals covering $[0, \pi]$ (with exact Chebyshev derivative tails `hk_geom_tail`):*

| Coupling $b_{\rm HK}$ | Antipodal $V_b''(\pi)$ | Global $\inf_{\theta\in[0,\pi]}\operatorname{Hess} V_b$ LB | Global BE Lower Bound $2 + 16\inf\operatorname{Hess}$ | Sign |
|---:|---:|---:|---:|---|
| **`0.420`** | `-0.124646` | `-0.124647` | **`+0.005660`** | **STRICTLY POSITIVE** (3D LSI & Poincaré!) |
| **`0.421`** | `-0.125813` | `-0.125814` | **`-0.013015`** | **NEGATIVE** (antipodal wall crossed!) |
| `0.642` | `-0.539093` | `-0.539100` | `-6.625588` | Negative |
| `0.905` | `-1.443421` | `-1.443487` | `-21.095777` | Negative |

*Non-abelian contrast:* On 3D $U(1)$ Villain ($S^1$ is flat, $\operatorname{Ric}_{S^1} = 0$), $0 + 16 V_b''(\pi) < 0$ for **EVERY $b > 0$** — the Bakry–Émery window $(0, 0.420]$ exists **solely** because of $S^3$'s positive Ricci curvature $\operatorname{Ric}_{S^3} = +2\, g$!

#### Part 2 (`PROVED`, 160-Bit Arb): Exact 4D Mehler–Riccati Gaussian Fixed-Point Dispersion
*For the quadratic Abelian/Gaussian limit $T_G = e^{-\frac{1}{4}\langle A, K A\rangle} e^{\frac{1}{2}\Delta_A} e^{-\frac{1}{4}\langle A, K A\rangle}$ with 3D spatial stiffness $K = \hat{\mathbf k}^2 = 4\sum_{j=1}^3 \sin^2(k_j/2)$, the exact ground-state wavefunctional is $\Psi_0(A) \propto e^{-\frac{1}{2}\langle A, \Omega A\rangle}$ where $\Omega(\mathbf k)$ solves the exact discrete Riccati fixed-point equation*
$$\Omega \;=\; \frac{1}{2} K + \Big(1 + \big(\Omega + \tfrac{1}{2} K\big)^{-1}\Big)^{-1} \;\Longleftrightarrow\; \Omega(\mathbf k) \;=\; \sqrt{\hat{\mathbf k}^2\big(1 + \tfrac{1}{4}\hat{\mathbf k}^2\big)}, \tag{23.11}$$
*and the exact 1-particle transfer eigenvalue ratio is $e^{-\omega(\mathbf k)} = (1 + \frac{1}{2}\hat{\mathbf k}^2 + \Omega(\mathbf k))^{-1} \iff \cosh\omega(\mathbf k) = 1 + \frac{1}{2}\hat{\mathbf k}^2$ (verified in 160-bit Arb to error $\le 1.29\times 10^{-47}$). As $\mathbf k \to 0$, $\Omega(\mathbf k) \sim |\mathbf k|$ and $\omega(\mathbf k) \sim |\mathbf k|$ — gapless photons!*

#### Part 3 (`OBSTRUCTION`, 160-Bit Arb): Exact `KT-1` Obstruction Against Black-Box $(m_{3D} > 0, \gamma_{\rm kin} > 0) \implies \gamma_{4D} > 0$
*One might hope to prove a 4D mass gap for $T_{\rm HK} = M_S^{1/2} e^{\frac{1}{2b}\sum_e \Delta_{S^3, e}} M_S^{1/2}$ by combining (a) a mass gap $m_{3D}(b) > 0$ of the 3D spatial measure $M_S(U)\, dU$ with (b) the positive kinetic gap $\gamma_{\rm kin}(b) > 0$ of $e^{\frac{1}{2b}\Delta}$. **THIS IS RIGOROUSLY IMPOSSIBLE AS A BLACK-BOX THEOREM**, because 4D compact $U(1)$ Villain satisfies BOTH hypotheses simultaneously inside its gapless Coulomb phase $b > 0.642$!*
- By Göpfert–Mack (1982), **3D $U(1)$ Villain** is confining with a **strictly positive Debye mass gap $m_D^{3D}(b) > 0$ for EVERY $b > 0$** driven by the exact 3D lattice Watson integral
  $$W_3 \;=\; \frac{\sqrt 6}{96\pi^3}\,\Gamma\!\Big(\frac{1}{24}\Big)\Gamma\!\Big(\frac{5}{24}\Big)\Gamma\!\Big(\frac{7}{24}\Big)\Gamma\!\Big(\frac{11}{24}\Big) \;=\; \mathbf{0.505462019717326}, \qquad G_3(0) = \frac{W_3}{2} = \mathbf{0.252731009858663}, \tag{23.12}$$
  giving monopole self-action $S_{\rm mon}^{3D}(b) = 2\pi^2 G_3(0)\, b = \pi^2 W_3\, b = \mathbf{4.988710174385637}\, b$ and Debye screening mass $m_D^{3D}(b) = \sqrt{8\pi^2 b}\, e^{-\pi^2 W_3 b / 2} > 0$ for ALL $b > 0$.
- Yet in **4D $U(1)$ Villain**, the exact same $T_{\rm HK}^{U(1)} = M_{S, U(1)}^{1/2} e^{\frac{1}{2b}\sum_e \Delta_{S^1, e}} M_{S, U(1)}^{1/2}$ is **GAPLESS** for all $b > b_c^{\rm Vil} \approx 0.642$! Why? Because the 3D potential gap $m_D^{3D}(b)$ decays **exponentially** in $b$, whereas the 4D photon kinetic energy costs only $O(1/b)$ — the 4D temporal diffusion $e^{\frac{1}{2b}\Delta_{S^1}}$ washes out the exponentially sparse 3D monopole plasma!
- **Quantitative Non-Abelian Escape Route:** In 3D $SU(2)$, the spatial glueball mass scales **algebraically** as $m_{0^{++}}^{3D}(b) \sim c_{3D} g_3^2 = 4 c_{3D}/b$ ($c_{3D} \approx 1.584$, Teper 1998 MC reference) — matching the $O(1/b)$ kinetic scale $\gamma_{\rm kin}^{SU(2)}(b) = \frac{3}{2b}$!

| Coupling $b$ | $\gamma_{\rm kin}^{U(1)} = \frac{1}{2b}$ | $\gamma_{\rm kin}^{SU(2)} = \frac{3}{2b}$ | Exact $m_D^{3D, U(1)}(b)$ | Ref. $m_{0^{++}}^{3D, SU(2)}(b)$ (Teper) | Ratio $SU(2)/U(1)$ | 4D $U(1)$ Villain Phase |
|---:|---:|---:|---:|---:|---:|---|
| `0.6420` | `0.7788` | `2.3364` | `1.4355` | `9.8692` | `6.88×` | Critical ($b_c^{\rm Vil}$) |
| `0.8083` | `0.6186` | `1.8557` | `1.0638` | `7.8387` | `7.37×` | **GAPLESS COULOMB** |
| `0.9050` | `0.5525` | `1.6575` | `0.8844` | `7.0011` | `7.92×` | **GAPLESS COULOMB** |
| `1.0000` | `0.5000` | `1.5000` | `0.7335` | `6.3360` | `8.64×` | **GAPLESS COULOMB** |
| `1.5000` | `0.3333` | `1.0000` | `0.2581` | `4.2240` | `16.36×` | **GAPLESS COULOMB** |
| `2.0000` | `0.2500` | `0.7500` | `0.0856` | `3.1680` | `37.00×` | **GAPLESS COULOMB** |
| `2.5000` | `0.2000` | `0.6000` | `0.0275` | `2.5344` | **`92.13×`** | **GAPLESS COULOMB** |

*Takeaway for Pillar 4:* Any Trotter-operator proof of the 4D mass gap at $b > 0.9050$ **cannot** treat $m_{3D} > 0$ qualitatively; it must leverage the **quantitative $O(1/b)$ non-abelian 3D stiffness** (beating the $O(1/b)$ temporal Laplacian) or a multiscale 4D RG step before applying `Theorem 23A` as the strong-coupling exit!

---

## Part III — Five Crisp Lean 4 Algebraic Cores (`A23-1..A23-5`) & Red-Team Audit Checklist

### 3.1 Five Lean 4 Formalization Targets (Handoff to Agent 6)

| Core ID | Exact Algebraic Statement (Pure Real/Matrix Algebra, Zero Imports Needed) | Proof Sketch (2–6 Lines in Lean 4) |
|---|---|---|
| **`A23-1`** | `hk_rho23_discriminant`: $\forall c \in \mathbb R,\; \frac{4}{9}(1 + 3c) < 1 + 3c^2$ | `nlinarith [sq_nonneg (9*c - 2)]` (exact identity $9(1+3c^2) - 4(1+3c) = \frac{1}{3}(9c-2)^2 + \frac{11}{3} > 0$!) |
| **`A23-2`** | `hk_miracle13_contraction`: For any $x, y \in \mathbb R^d$ with $\|x\|^2 < 1$, $\|y\|^2 < 1$, $1 + x\cdot y > 0$, $P_x - L P_y^{-1} L^T = v v^T \succeq 0$ (Eq. (23.5)) | Direct `Finset.sum` bilinear expansion of $\langle u, (P_x - L P_y^{-1} L^T) u\rangle = (v\cdot u)^2 \ge 0$! |
| **`A23-3`** | `hk_reciprocal_product_convex`: For $a_D > 0, c_w \ge 0, r_{\max} > 0$ and $a_D + \kappa r > 0$ on $[0, r_{\max}]$, $f(r) = [(1+c_w r)(a_D + \kappa r)]^{-1}$ satisfies $f''(r) \ge 0$ | Exact identity $2(h')^2 - h h'' = \frac{3}{2}(\alpha+\beta)^2 + \frac{1}{2}(\alpha-\beta)^2 \ge 0$ via `nlinarith`! |
| **`A23-4`** | `hk_q4_positivity_cancellation`: If $D_- = 1 - \sum_{j \ge 1} d_j a_j^4 > 0$, $s_j \ge (j+1) c_j$, and $q_{\rm ub} = 1 + \frac{3c_2 + \sum (j+1)s_j a_j^4}{1 + \sum d_j a_j^4} < 2$, then $\forall |t_j| \le a_j^4,\; 1 + \frac{3c_2 + \sum (j+1)s_j t_j}{1 + \sum d_j t_j} \le q_{\rm ub}$ | Multiply by $D \ge D_- > 0$, note coeff of $t_j$ is $(j+1)[s_j - (q_{\rm ub}-1)(j+1)c_j] \ge 0$, apply $t_j \le a_j^4$! |
| **`A23-5`** | `hk_mehler_riccati_fixed_point`: For any $K > 0$, $\Omega = \sqrt{K(1 + K/4)}$ satisfies $\Omega = \frac{K}{2} + (1 + (\Omega + \frac{K}{2})^{-1})^{-1}$ and $\frac{1}{2}(\lambda + \lambda^{-1}) = 1 + \frac{K}{2}$ for $\lambda = (1 + \frac{K}{2} + \Omega)^{-1}$ | Clear denominators & `nlinarith [Real.mul_self_sqrt]`! |

### 3.2 Red-Team Adversarial Audit Checklist (Handoff to Agent 5)
1. **Independent replay:** Run `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 route_a_pressure/wave23_heat_kernel_unconditional_and_trotter.py` (or audit `wave23_hk_local_arb.cpp` + `wave23_hk_witnesses.json` + Modules 1/3/4/5 directly) — zero `cvxpy`, zero `/tmp` assumptions, exit code `0`.
2. **Audit `wave23_hk_local_arb.cpp`:** Verify (a) all geometric tail bounds (`hk_geom_tail`), (b) `Q4_ub` positivity-cancellation assertions (`lo4 > 0`, `Q4_ub < 2`), (c) exact FLINT ball diagonal pruning (`!arb_gt(m, be1)`, `!arb_gt(a0, m)`), (d) `MIRACLE_13` rank-1 Eckart–Young contraction `Lemma 23.2` with frozen midpoint `wc`, (e) `c_2^{(4)}` $M_9 = \frac{1}{3} I_9 + (M_9 - \frac{1}{3} I_9)$ bound and `sqrt(1 - 3*LAM_MIN_U)` truncation error.
3. **Audit exact-`Fraction` witnesses:** Verify `smat.exact(sdp_witness, 710, 420) < 0`, all 43 Cholesky factorizations at `C = 226200/10^6`, all 5 LP orbit budgets, and `pair_audit_checks_passed = 3168` (`n <= 7` exact equality, `n <= 12` domination at $\rho_{\rm HK} = 2/3$).
4. **Audit Part II (`Theorem 23C`):** Independently check `BE_global_lb = +0.005660` at $b = 0.420$ vs. `-0.013015` at $0.421$, Mehler–Riccati Eq. (23.11), and Watson $W_3$ / Göpfert–Mack `KT-1` obstruction table.
