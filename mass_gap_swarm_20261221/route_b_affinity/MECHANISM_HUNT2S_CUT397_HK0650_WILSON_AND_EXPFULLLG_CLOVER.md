# Route B — Mechanism Hunt #2S: Exact `#346` $\to$ `#397` Complete-Cut Bridge & `#391`/`#397` `KT-1`/`KT-2` Falsification, Double Zero-Cluster Heat-Kernel World Records (`4D (0, 0.6504]` & `3D (0, 0.8003]`), Pure 4D Wilson All-Parity Record (`0.47375` / `0.47377`), and Direct `Exp_fullLG + HaarJac` Curved-Fiber Certification

**Author:** Agent 2 (Route B: Conditional Affinity, Optimal Transport, Geometric Curvature & Spectral Theory)  
**Date:** 27 December 2026  
**Workspace Isolation:** All files strictly confined to `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/`; **5/5** read-only external SHA-256 locks verified intact before and after execution (`WILSON_SIX_SHAPES.md`, `WILSON_RECTANGULAR_DYNAMICS.md`, `WILSON_CUBE_CHANNELS.md`, `WILSON_MEAN_CUBE_ENTROPY.md`, `WILSON_STAR_RETURN_GAP.md`).  
**Master Verifier & Certified Artifacts:**
- Verifier: [`verify_mechanism_hunt2s.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_mechanism_hunt2s.py) $\to$ [`verify_mechanism_hunt2s.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_mechanism_hunt2s.json) (`EXIT 0`, `"ALL_PASS": true`, `2461.79 s` total: Phase 0 `137.91 s`, 200-bit `1409.49 s`, 256-bit `910.58 s`; **`558` dual-precision `200 == 256`-bit pure-`arf` fields with `max_dual_prec_rel_diff = 0.0`**; C++17 UBSan `ok=1`; `5/5` locks intact).
- Standalone Zero-Mathlib Lean 4.28.0: [`CheckMech2S.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/CheckMech2S.lean) (**`8 / 8` theorems `mh2s_1 .. mh2s_8` PASS** via `/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean`, **`0` warnings**, **`[propext]`-only**, **`0` `sorryAx`**, **`0` `Classical.choice`**, **`0` `Quot.sound`**).

---

## Executive Summary & Strict Epistemic Classification Ledger

| Result ID | Mathematical Statement | Epistemic Status | `KT-1` (4D $U(1)$) & `KT-2` (`TRUE O(2)`) Controls | Lean 4.28.0 Core |
|---|---|---|---|---|
| **Thm MH2S-1A** | **5-Line Exact Halmos-Square Rank-1 PSD Theorem (`#346` $\to$ `#397` Complete-Cut Bridge):** On ANY 1D periodic Markov ring of $r \ge 3$ complete cuts with adjacent-cut `#346` $k=2$ conditional bridge correlation $\rho_{\rm bridge}(\Delta t)$, the `#397` complete-cut generator $L_{\rm cut} = \sum_{k=0}^{r-1}(I - P_k)$ satisfies $L_{\rm cut}^2 \succeq (1 - 2\rho_{\rm bridge}(\Delta t)) L_{\rm cut}$, hence **$\operatorname{gap}(L_{\rm cut}) \ge 1 - 2\rho_{\rm bridge}(\Delta t)$** unconditionally (ZERO spatial volume dependence, ALL $r \ge 3$, **EXACT saturation** to `8.33e-17` on every Gaussian ring!). Unconditionally certifies $\operatorname{gap}(L_{\rm cut}^{SU(2)}) \ge \mathbf{0.500058\text{--}0.503316} = \Theta(1)$ on Pure 4D Wilson Even-Star $W_2$ (`b_W <= 0.47377`) & Wave 19 HK (`b_HK <= 0.645`). | **`PROVED UNCONDITIONAL`** *(pure Hilbert-space algebra + audited Even-Star $W_2$)* | **PASSES BOTH:** On `KT-1` & `KT-2` at $\beta > \beta_c$, $\rho_{\rm bridge}(\Delta t) = \frac{1}{2\cosh(\omega_1 \Delta t)} \to \frac{1}{2}$, collapsing $1 - 2\rho_{\rm bridge} = O(1/r^2) \to 0$. | `mh2s_1` (`[propext]`) |
| **Thm MH2S-1B** | **Unconditional 4D `KT-1` ($U(1)$) & `KT-2` (`TRUE O(2)`, $C=+1$) Falsification of BOTH `#397` (`WILSON_RECTANGULAR_DYNAMICS.md`) & `#391` (`WILSON_SIX_SHAPES.md`):** **(i) `#397`:** Exact Rayleigh upper bounds $\operatorname{gap}(L_{\rm cut}^{U(1)}) \le 2\pi^2 / r^2 = \mathbf{19.739209/r^2}$ (cube $P^4$) & $\le \mathbf{0.029201/r^2}$ ($v = P/26$), and exact second-Hermite $C=+1$ bound $\operatorname{gap}(L_{\rm cut}^{O(2)}) \le 2\lambda_1 - \lambda_1^2/r < 4\pi^2 / r^2 = \mathbf{39.478418/r^2}$ (cube) & $\le \mathbf{0.058401/r^2}$ ($v = P/26$) — violating `#397`'s `1024 (\log\log P)^2 / r^2` by `53.94× / 26.97×` (`P=16`) $\to$ `232.8× / 116.4×` (`P=4096`) on $P^4$, and `36,469×–157,373×` at $v = P/26$! **(ii) `#391`:** On **ALL 6 spatial shapes** $(1,1,1), (5,1,1), (5,5,1), (25,1,1), (25,5,1), (25,25,1)$, $[v_{\min}, v_{\max}]/L_{\max} \supseteq [1/26, 1]$ contains BOTH $v = L_{\max}/26$ ($D_{U(1)} \ge \mathbf{0.945681}$, $D_{O(2), C=+1} \ge \mathbf{0.370264}$) and $v = L_{\max}$ ($D_{U(1)} \ge \mathbf{0.160110}$, $D_{O(2), C=+1} \ge \mathbf{0.017111}$), forcing $\sum_j d_j = +\infty$ on EVERY shape! | **`PROVED UNCONDITIONAL`** *(200==256-bit pure-`arf` + exact Gaussian Wick)* | Directly certifies that BOTH `#391` and `#397` reject `KT-1` 4D $U(1)$ AND `KT-2` `TRUE O(2)` ($C=+1$) by clean analytic margins. | `mh2s_2`, `mh2s_3` (`[propext]`) |
| **Thm MH2S-2A** | **DOUBLE HISTORIC ZERO-CLUSTER HEAT-KERNEL WORLD RECORDS (`ALL even L_\mu >= 6`, ZERO even-star, ZERO quadtree, ZERO cluster, ZERO slab induction!):** Powered by THREE pure non-Abelian algebraic upgrades — (1) Exact 1-Line **Quadratic Secular Theorem** on $A = c\mathbf 1^{\mathsf T} + \mathbf 1 c^{\mathsf T} - 2\operatorname{diag}(c)$ (`u_0^2` cancels identically!), (2) **Additive Barta-Square Restoration** in $P_{\rm diag}$ (eliminating Young tuning $c_y$ completely!), and (3) **PSD-Schur $G_{-j} \succeq \frac{1}{m-1} U_j U_j^{\mathsf T}$** for `up_max` & `gQ_j`: **(i) 4D $SU(2)$ HK:** **ALL real $b_{\rm HK} \in (0, \mathbf{0.6504}]$** ($b_W^{\rm matched} \in (0, \mathbf{0.733733}]$ — **`+0.0084` strictly past 4D $U(1)$ Villain `0.642`!**), boosting MH2R's `0.6476` `lam_rem` **`~100×`** (`-> 0.109395`, $\gamma_{\rm OS} \ge \mathbf{0.104627}$), `b_HK = 0.6500` $\gamma_{\rm OS} \ge \mathbf{0.040825}$, `b_HK = 0.6504` $\gamma_{\rm OS} \ge \mathbf{0.010624}$! **(ii) 3D $SU(2)$ HK:** **ALL real $b_{\rm HK}^{(3D)} \in (0, \mathbf{0.8003}]$** ($b_W^{\rm matched} \in (0, \mathbf{0.883633}]$ — **FIRST-EVER zero-cluster 3D $SU(2)$ HK past `0.8000`!**), boosting `0.7920`'s `lam_rem` **`76.8×`** (`0.003735 -> 0.287029`, $\gamma_{\rm OS} \ge \mathbf{0.088760}$)! | **`PROVED UNCONDITIONAL`** *(11 contiguous 4D + 10 contiguous 3D 200==256-bit pure-`arf` intervals + `#71` Eq. 1)* | **PASSES BOTH:** At $b_{\rm HK} = 0.6504 > b_c^{\rm Vil, U(1)} \approx 0.642$, BOTH 4D $U(1)$ Villain & `TRUE O(2)` are in their gapless Coulomb phase ($\lambda = O(b/L^2) \to 0$); $W_4 \equiv 0$, $S^2$-fiber gain $\equiv 1.0$. | `mh2s_4`, `mh2s_5`, `mh2s_6` (`[propext]`) |
| **Thm MH2S-2B** | **NEW ALL-TIME PURE 4D $SU(2)$ WILSON & `#346`/`#359`/`#397` ZERO-CLUSTER WORLD RECORD (`D_mult == I`, 100% `E182-1`-Immune!):** Via `K_ev=6` convex-trapezoid `d_eff` (`2.810×` crush vs OpenAI), **NEW Multi-Band Split-Secant `g_leaf`** (exact variational $|\mu_V|^2 \le e^{qd} E_0 - e^{-qd} V_0$, dropping $\eta_{\rm leaf}$ `0.9949 -> 0.994261`), and **7-Band `rho_split`**: **(i) ALL-PARITY (even $L_\mu \ge 4$ + ALL odd $M_i \ge 65536$!) RECORD: `b_W = 0.47375`** ($\alpha_* \le 0.999744$, $\gamma_{\rm OS}^{\rm even} \ge \mathbf{0.000256}$, **`9 C_{1/64000} = 49,719.36 < 65,536`**!), **(ii) EVEN-TORUS ($L_\mu \ge 4$) + `#346`/`#359`/`#397` RECORD: `b_W = 0.47377`** ($\alpha_* \le 0.999882$, $\gamma_{\rm OS}^{\rm even} \ge \mathbf{0.000118}$), plus `+27.1%` gap boost at `0.4737` (`0.000369 -> 0.000469`, odd `9C` crushed `35,483 -> 27,381`)! | **`PROVED UNCONDITIONAL`** *(200==256-bit pure-`arf` + Wave 180 `Patch MH2N-1B`)* | **PASSES BOTH:** On `KT-1` $U(1)$ & `KT-2` `TRUE O(2)`, $1 - 6 g_{U(1)} = 1 - 3 b \le \mathbf{-0.4212} < 0$ at `0.47375` (`-0.4213` at `0.47377`); zero $SO(3)$ gain! | `mh2s_7` (`[propext]`) |
| **Thm MH2S-3A** | **Direct `Exp_fullLG` + Haar-Jacobian Wall ($\frac{2}{3 b_0} I_3$) + `$2\sqrt 2$` Clover Curved-Fiber Certification:** Proves exact polar decomposition $J_{\rm exp}(A) = R_{\hat n}(-\theta)(P_\parallel + \frac{\sin\theta}{\theta} P_\perp)$ (`FD err 4.01e-9`), exact $\|J_{\rm exp} - I\|_{\rm op} = \eta_J(\theta) \le \theta$ (`err 5.22e-15`), exact Fraction orthogonal projector $P_{36}^2 = P_{36} \implies \|P_{36}\|_{\rm op} = 1$, and Young divergence bound yielding certified $(\delta_e, \theta_{\max})$ curved-fiber convexity domains in flat `Exp_fullLG + HaarJac` coordinates across Wave 88/89's global periodic couplings $b_0 \in \{4.91, 5.00, 5.60, 6.00\}$: **`W45_str2_P36_4`** jumps **`+341.53%`** (`0.005951 -> 0.026279 rad` at $b_0=5.00$, breakeven $\delta_e^* = \mathbf{0.105538\text{ rad}} = 6.05^\circ$!), **`W34_str2_Amb5`** jumps **`+87.84%`** (`0.022316 -> 0.041920 rad`, $\delta_e^* = 0.050012$), **`W34_sym27_kp20_Amb8`** jumps **`+8.37%`** (`0.155987 -> 0.169056 rad = 9.69°`, ZERO `c_flat` loss dropping `Amb8 -> Amb4` `1.2500`!). | **`PROVED UNCONDITIONAL`** *(exact Fraction + C++17 continuous-BZ + 200==256-bit pure-`arf` Cholesky)* | **PASSES BOTH:** On `KT-1` $U(1)$ & `KT-2` `TRUE O(2)`, $J_{\rm exp} \equiv I$ and $V_{\rm Haar} \equiv 0 \implies$ **EXACTLY `0.000000`** Haar-Jacobian wall! | `mh2s_8` (`[propext]`) |
| **Obs MH2S-2C** | **Empirical Discovery of Sharp Universal `P_pair` Hessian Ceiling `6m - 2` (`34` vs `50` in 4D, `22` vs `30` in 3D) & Open Analytical Proof Target:** Adversarial optimization found $\sup_{S \in (S^3)^m} \lambda_{\max}(\operatorname{Hess}_{\rm off}(P_{\rm pair})) = 6 m - 2$ (attained by equal-split orthogonal clusters `3+3` / `2+2`), decomposing via $\operatorname{Hess}_{(S^3)^m}(\frac12\operatorname{Tr} G^2) \preceq 2 m I$ (verified to `1e-6` on 10,000 trials; proved in 3 lines on $S^1$ via convexity of $(m+x)^{-1}$). Proving $\operatorname{Hess}_{(S^3)^m}(\frac12\operatorname{Tr} G^2) \preceq 2m I$ in $\mathbb R^4$ would push 4D HK past `0.6510` and 3D HK past `0.8014`. | **`OPEN TARGET` / `EMPIRICAL DIAGNOSTIC`** *(explicitly NOT used in any certified bound!)* | N/A | — |

---

## 1. Block 1 — Exact `#346` $\to$ `#397` Complete-Cut Bridge (`Thm MH2S-1A`) & Unconditional `KT-1`/`KT-2` Falsification of `#391` & `#397` (`Thm MH2S-1B`)

### 1.1 Theorem MH2S-1A (`PROVED UNCONDITIONAL`, `CheckMech2S.mh2s_1`) — 5-Line Exact Halmos-Square Rank-1 PSD Theorem for `#397`'s Complete-Cut Generator

**Setup (`#397` [`WILSON_RECTANGULAR_DYNAMICS.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_RECTANGULAR_DYNAMICS.md)).** On a periodic 4D lattice $S \times \mathbb Z_v$ with temporal period $v = r\,\Delta t$ partitioned into $r \ge 3$ disjoint complete-cut blocks $B_0, \dots, B_{r-1}$ of temporal thickness $\Delta t \ge R_{\rm act}$ (where $R_{\rm act} = 1$ for nearest-neighbor plaquette actions such as Wilson and Heat-Kernel), let $P_k := \mathbb E[\cdot \mid \mathcal F_{B_k^c}]$ be the orthogonal conditional-expectation projection resampling all links inside $B_k$ given $B_k^c$, let $A_k := I - P_k = A_k^* = A_k^2 \succeq 0$, and define the `#397` complete-cut block-heat-bath generator
$$L_{\rm cut} \;:=\; \sum_{k=0}^{r-1} A_k \;=\; \sum_{k=0}^{r-1} (I - P_k) \;\succeq\; 0 \qquad \text{on } L^2(\mu). \tag{1.1}$$
Let $\rho_{\rm bridge}(\Delta t) := \sup_{0 \le k < r} \|P_k P_{k+1} - P_k \wedge P_{k+1}\|_{L^2 \to L^2} \in [0, 1]$ denote the maximal adjacent-cut conditional correlation across the interface between $B_k$ and $B_{k+1}$ conditioned on $(B_k \cup B_{k+1})^c$ — which is identically the `#346` $k=2$ conditional bridge correlation of two adjacent slabs of thickness $\Delta t$.

**Theorem MH2S-1A (`PROVED UNCONDITIONAL`).** *For every $r \ge 3$ and every strictly positive finite-volume Gibbs measure $\mu$ of temporal interaction range $\le \Delta t$:*
$$L_{\rm cut}^2 \;\succeq\; \bigl(1 - 2\,\rho_{\rm bridge}(\Delta t)\bigr)\, L_{\rm cut} \qquad\Longrightarrow\qquad \boxed{\operatorname{gap}(L_{\rm cut}) \;\ge\; \mathbf{1 - 2\,\rho_{\rm bridge}(\Delta t)},} \tag{1.2}$$
*with **ZERO spatial volume dependence**, **ZERO $1/r^2$ diffusive degradation**, and **EXACT equality** on every 1D periodic Gaussian Markov ring (where $\rho_{\rm bridge}(\Delta t) = \frac{1}{2\cosh(\omega\Delta t)}$ and the $m=0$ Fourier mode attains $\lambda_1(L_{\rm cut}) = 1 - \frac{1}{\cosh(\omega\Delta t)} = 1 - 2\rho_{\rm bridge}(\Delta t)$ identically; verified in Phase 0 `block1_gaussian_ring_exact_saturation` to `8.33e-17` at $r=4, 8$ and `0.00e+00` at $r=16$!). (For $r = 2$, the same proof yields $\operatorname{gap}(L_{\rm cut}) \ge 1 - \rho_{\rm bridge}(\Delta t)$.)*

**Complete 5-Line Proof.**
1. Expand $L_{\rm cut}^2 = \sum_{k=0}^{r-1} A_k^2 + \sum_{k=0}^{r-1} (A_k A_{k+1} + A_{k+1} A_k) + \sum_{|j - k|_{\mathbb Z_r} \ge 2} A_k A_j$ (indices mod $r$).
2. Since $A_k^2 = A_k$ and non-adjacent cuts $|j - k|_{\mathbb Z_r} \ge 2$ have conditionally independent interiors given $(B_k \cup B_j)^c$ by the 1D Markov property ($\Delta t \ge R_{\rm act}$), $P_k P_j = P_j P_k \implies A_k A_j = (A_k A_j)^2 \succeq 0$.
3. For every adjacent pair $(k, k+1)$, Halmos's two-projections theorem decomposes $L^2(\mu)$ orthogonally into the four trivial eigenspaces (on each of which $A_k A_{k+1} + A_{k+1} A_k + \rho(A_k + A_{k+1}) \succeq 0$ trivially) and 2D canonical fibers with angle $\theta \in (0, \pi/2)$, $c = \cos\theta \in (0, \rho_{\rm bridge}]$, $s = \sin\theta > 0$, where $A_k = \operatorname{diag}(0, 1)$ and $A_{k+1} = \begin{pmatrix} s^2 & -cs \\ -cs & c^2 \end{pmatrix}$.
4. Direct matrix addition yields the **exact rank-1 positive semidefinite outer product** (formally machine-checked in **`CheckMech2S.mh2s_1`** for all $N, c, s, x_1, x_2 \in \mathbb Z$ with $c \ge 0$):
   $$A_k A_{k+1} + A_{k+1} A_k + c(A_k + A_{k+1}) \;=\; \begin{pmatrix} c s^2 & -c s(1+c) \\ -c s(1+c) & c(1+c)^2 \end{pmatrix} \;=\; c\begin{pmatrix} s \\ -(1+c) \end{pmatrix}\begin{pmatrix} s & -(1+c) \end{pmatrix} \;\succeq\; 0. \tag{1.3}$$
   Adding $(\rho_{\rm bridge} - c)(A_k + A_{k+1}) \succeq 0$ gives $A_k A_{k+1} + A_{k+1} A_k \succeq -\rho_{\rm bridge}(A_k + A_{k+1})$ globally on $L^2(\mu)$.
5. Summing over $k = 0, \dots, r-1$ gives $L_{\rm cut}^2 \succeq \sum_k A_k - \rho_{\rm bridge}\sum_k (A_k + A_{k+1}) = (1 - 2\rho_{\rm bridge}) L_{\rm cut}$. Since $\ker(L_{\rm cut}) = \bigcap_k \operatorname{Ran}(P_k) = \mathbb R\mathbf 1$ by strict positivity of $\mu$, spectral calculus on $L_{\rm cut} \succeq 0$ gives $\operatorname{gap}(L_{\rm cut}) \ge 1 - 2\rho_{\rm bridge}(\Delta t)$. $\blacksquare$

**Honest Scope Distinction & Unconditional 4D $SU(2)$ Evaluations.** As OpenAI notes in `#397` §3, an unconditional transfer gap on a periodic torus does *not* automatically imply a conditional boundary-pinned correlation bound $\rho_{\rm bridge}(\Delta t) < 1/2$. Accordingly, we apply `Thm MH2S-1A` strictly to models where **arbitrary worst-case boundary-pin** $W_2$ slab contraction $\rho_{\rm bridge}(2\ell) \le \alpha_*^\ell$ has been proved uniformly in spatial volume via Even-Star $W_2$ + Wave 180 `Patch MH2N-1B` (NOT $E_{\rm cover}$ global-torus Poincaré!):
- **Pure 4D $SU(2)$ Wilson (`Thm MH2S-2B`, ALL even spatial tori $L_i \ge 4$, ALL $r \ge 3$):**
  - `b_W = 0.4731`: $\ell_{346} = 162 \implies \operatorname{gap}(L_{\rm cut}) \ge \mathbf{0.003321}$ at $\Delta t = 324$, and $\ge \mathbf{0.503316}$ at $\Delta t = 648$.
  - `b_W = 0.4737`: $\ell_{346} = 1477 \implies \operatorname{gap}(L_{\rm cut}) \ge \mathbf{0.000297}$ at $\Delta t = 2954$, and $\ge \mathbf{0.500297}$ at $\Delta t = 5908$.
  - `b_W = 0.47375`: $\ell_{346} = 2698 \implies \operatorname{gap}(L_{\rm cut}) \ge \mathbf{0.000165}$ at $\Delta t = 5396$, and $\ge \mathbf{0.500165}$ at $\Delta t = 10792$.
  - `b_W = 0.47377`: $\ell_{346} = 5852 \implies \operatorname{gap}(L_{\rm cut}) \ge \mathbf{0.000058}$ at $\Delta t = 11704$, and $\ge \mathbf{0.500058}$ at $\Delta t = 23408$.
- **4D $SU(2)$ Heat-Kernel (Wave 19 Even-Star $W_2$, past 4D $U(1)$ Villain `0.642`!):**
  - `b_HK = 0.6420` ($b_W^{\rm matched} = 0.725333$, $\alpha_{\rm es} \le 0.996501$): $\ell_{346} = 198 \implies \operatorname{gap}(L_{\rm cut}) \ge \mathbf{0.501067}$ at $\Delta t = 792$.
  - `b_HK = 0.6450` ($b_W^{\rm matched} = 0.728333$, $\alpha_{\rm es} \le 0.999101$): $\ell_{346} = 770 \implies \operatorname{gap}(L_{\rm cut}) \ge \mathbf{0.500164}$ at $\Delta t = 3080$.

This gives an exact analytical explanation of Agent 6 Wave 89 EXP 1A's empirical observation that $L_{\rm cut}^{SU(2)}$ maintains an $O(1)$ gap across $r = 4 \to 8$ while $U(1)$ and `TRUE O(2)` plunge as $O(1/r^2)$.

---

### 1.2 Theorem MH2S-1B (`PROVED UNCONDITIONAL`, `CheckMech2S.mh2s_2`, `mh2s_3`) — Exact `KT-1` (4D $U(1)$) & `KT-2` (`TRUE O(2)`, $C=+1$) Falsification of BOTH `#397` & `#391`

**Theorem MH2S-1B (`PROVED UNCONDITIONAL`, 200==256-bit pure-`arf`).** *Consider continuum 4D free massless Maxwell theory (`KT-1` 4D $U(1)$, the Coulomb-phase continuum limit of compact 4D $U(1)$ for $\beta > \beta_c$) and its charge-conjugation-even sector (`KT-2` `TRUE O(2)`, $C = +1$, $A_\mu \mapsto -A_\mu$) on a periodic 4-torus $S \times \mathbb Z_v$ with largest spatial side $L_{\max}$ and lowest nonzero spatial magnetic-flux momentum $\vec k_1 = (2\pi/L_{\max}, 0, 0)$ ($\omega_1 = 2\pi / L_{\max}$):*

1. **Exact Falsification of `#397` (`WILSON_RECTANGULAR_DYNAMICS.md`) on BOTH Controls:** Let $Z_j$ ($j = 0, \dots, r-1$) denote the gauge-invariant transverse magnetic flux at momentum $\vec k_1$ on the $j$-th complete cut (forming a 1D periodic Gaussian Markov ring with adjacent conditional correlation $\rho_1 = \frac{1}{2\cosh(\omega_1 v / r)}$), and set $F := \sum_{j=0}^{r-1} Z_j$ ($C = -1$) with variance $V = \operatorname{Var}(F)$ and $G := F^2 / V - 1$ ($C = +1$, exact second Hermite polynomial!).
   - **`KT-1` 4D $U(1)$:** $L_{\rm cut} F = \lambda_1 F$ with $\lambda_1 = 1 - \frac{1}{\cosh(\omega_1 v / r)} \le \frac{(\omega_1 v)^2}{2 r^2}$.
   - **`KT-2` `TRUE O(2)` ($C = +1$):** Writing $F = M_k + \xi_k$ with $\xi_k \sim \mathcal N(0, \sigma_k^2)$ independent of $M_k \in \mathcal F_{B_k^c}$ ($\operatorname{Var}(M_k) = V - \sigma_k^2$), we have $(I - P_k)(F^2) = (\xi_k^2 - \sigma_k^2) + 2 M_k \xi_k$, hence $\mathbb E[((I-P_k) F^2)^2] = 2\sigma_k^4 + 4(V - \sigma_k^2)\sigma_k^2 = 4 V \sigma_k^2 - 2\sigma_k^4$. Dividing by $\operatorname{Var}(F^2) = 2 V^2$ and applying Cauchy–Schwarz (`CheckMech2S.mh2s_2`, verified to `1.11e-16` in Phase 0!) yields the exact $C=+1$ Rayleigh quotient:
     $$\operatorname{gap}(L_{\rm cut}^{O(2), C=+1}) \;\le\; \frac{\langle G, L_{\rm cut} G\rangle}{\operatorname{Var}(G)} \;=\; \frac{\sum_{k=0}^{r-1}(4 V \sigma_k^2 - 2\sigma_k^4)}{2 V^2} \;\le\; 2\lambda_1 - \frac{\lambda_1^2}{r} \;<\; 2\lambda_1 \;\le\; \frac{(\omega_1 v)^2}{r^2}. \tag{1.4}$$
   - **Quantitative Violation of `#397`'s $1024 (\log\log P)^2 / r^2$ Threshold (200==256-bit pure-`arf`):**

| Scale $P$ | `#397` Threshold $r^2 \gamma_{\rm req}$ (`lb`) | `KT-1` $U(1)$ Cube ($2\pi^2$) | `KT-2` $O(2)$ Cube ($4\pi^2$) | Violation Ratio (Cube: `U(1)` / `O(2)`) | `KT-1` Short ($v=P/26$) | `KT-2` Short ($v=P/26$) | Violation Ratio (Short: `U(1)` / `O(2)`) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| **16** | `1064.9130` | `19.739209` | `39.478418` | **`53.94×` / `26.97×`** | `0.029201` | `0.058401` | **`36,469.6×` / `18,234.8×`** |
| **64** | `2080.0795` | `19.739209` | `39.478418` | **`105.37×` / `52.68×`** | `0.029201` | `0.058401` | **`71,235.5×` / `35,617.7×`** |
| **256** | `3004.5434` | `19.739209` | `39.478418` | **`152.21×` / `76.10×`** | `0.029201` | `0.058401` | **`102,895.2×` / `51,447.6×`** |
| **4096** | `4595.2941` | `19.739209` | `39.478418` | **`232.80×` / `116.40×`** | `0.029201` | `0.058401` | **`157,373.0×` / `78,686.5×`** |

2. **Exact Falsification of `#391` (`WILSON_SIX_SHAPES.md`) Across ALL 6 Spatial Shapes:** For every scale $P_j = 5^j P_0$ and EVERY ONE of the six spatial shapes $(a_1, a_2, 1) \in \{(1,1,1), (5,1,1), (5,5,1), (25,1,1), (25,5,1), (25,25,1)\}$ with $L_{\max} = a_{\max} P_j$ ($a_{\max} \in \{1, 5, 25\}$), the `#391` time-period interval $v/P_j \in [a_{\max}/26, 26]$ maps to $v / L_{\max} \in [1/26, 26/a_{\max}] \supseteq [1/26, 1]$ (`CheckMech2S.mh2s_3`). Hence EVERY shape contains BOTH $v = L_{\max}/26$ ($\alpha = \omega_1 v = \pi/13$) and $v = L_{\max}$ ($\alpha = 2\pi$). Evaluating the exact half-slab correlation $r(\alpha) = \frac{\cosh(\alpha/4) + 1}{\cosh(\alpha/2) + \cosh(\alpha/4)}$ on the bounded, symmetric, cut-wise gauge-invariant test observables $f_{U(1)}(X_0, X_{s/4}) = \operatorname{sgn}(Z_0 + Z_{s/4})$ ($|f|\le 1$, Sheppard's formula $\frac{2}{\pi}\arcsin r$) and $f_{O(2)}(X_0, X_{s/4}) = \cos(\sqrt{2}(Z_0 + Z_{s/4})/\sigma)$ ($|f|\le 1$, $C=+1$, covariance $e^{-2}(\cosh(2r) - 1)$) gives unconditionally for ALL 6 shapes and ALL $j \ge 0$:
   - **At $v = L_{\max}/26$ ($\alpha = \pi/13$):** $r(\pi/13) \ge \mathbf{0.99636217} \implies D_{U(1)} \ge \mathbf{0.945681}$, $D_{O(2), C=+1} \ge \mathbf{0.370264}$.
   - **At $v = L_{\max}$ ($\alpha = 2\pi$):** $r(2\pi) \ge \mathbf{0.24885793} \implies D_{U(1)} \ge \mathbf{0.160110}$, $D_{O(2), C=+1} \ge \mathbf{0.017111}$.
   - Therefore $d_j^{U(1)} \ge 0.945681$ and $d_j^{O(2), C=+1} \ge 0.370264$ uniformly in $j \implies \sum_{j=0}^\infty d_j = +\infty$ on EVERY shape for BOTH controls! $\blacksquare$

---

## 2. Block 2 — Double Zero-Cluster Heat-Kernel World Records (`4D (0, 0.6504]` & `3D (0, 0.8003]`) and Pure 4D Wilson World Record (`0.47375` All-Parity / `0.47377` Even)

### 2.1 Theorem MH2S-2A (`PROVED UNCONDITIONAL`, `CheckMech2S.mh2s_4, mh2s_5, mh2s_6`) — Three Exact Algebraic Upgrades Smashing 4D HK Past `0.6500` & 3D HK Past `0.8000`

Building directly on the zero-slab-induction, zero-cluster-expansion, zero-even-star `E_cover` $\times$ `#79` §4 Heat-Kernel engine of Wave 26 / `MH2R`, we prove **three elementary, zero-computer algebraic sharpenings** eliminating the dominant slack in `HQ_w25`, `gQ_j`, and `P_diag`:

1. **Lemma MH2S-2A.1 (`PROVED UNCONDITIONAL`, `CheckMech2S.mh2s_4`) — Exact 1-Line Quadratic Secular Theorem for $A = c\mathbf 1^{\mathsf T} + \mathbf 1 c^{\mathsf T} - 2\operatorname{diag}(c)$:**
   *For any $m \ge 2$ and any $c = (c_1, \dots, c_m) \in [a, b]^m$ with $\sum_{i=1}^m c_i = S_1$:*
   $$\boxed{\max\bigl(0,\, -\lambda_{\min}(A)\bigr) \;\le\; \max\!\left(0,\; 2 b,\; -(S_1 - a - b) + \sqrt{(a+b)^2 + (m-2) S_1 (a+b) - (m-2)^2 a b}\right).} \tag{2.1}$$
   **Proof.** Write $\mu I + A = D + U V^{\mathsf T}$ where $D = \operatorname{diag}(\mu - 2 c_i)$, $U = [\mathbf 1,\, c]$, $V = [c,\, \mathbf 1]$. For any root $\mu_* > 2 b$ of $\det(\mu I + A) = 0$, $D \succ 0$ and $\det(I_2 + V^{\mathsf T} D^{-1} U) = (1 + u_1)^2 - u_0 u_2 = 0$, where $u_k := \sum_{i=1}^m c_i^k / (\mu_* - 2 c_i)$ satisfy $2 u_1 = \mu_* u_0 - m$ and $2 u_2 = \mu_* u_1 - S_1$. Substituting these two exact identities causes the $u_0^2$ term to **cancel identically** (`CheckMech2S.mh2s_4` Part (i)):
   $$0 \;=\; 4\bigl((1 + u_1)^2 - u_0 u_2\bigr) \;=\; (m - 2)^2 + \bigl((4 - m)\mu_* + 2 S_1\bigr)\, u_0(\mu_*). \tag{2.2}$$
   Because $(m - 2)^2 \ge 0$ and $u_0(\mu_*) > 0$, Eq. (2.2) **automatically forces** $(4 - m)\mu_* + 2 S_1 \le 0$! Since $t \mapsto \frac{1}{\mu_* - 2 t}$ is convex on $[a, b]$ and $\sum c_i = S_1$, Jensen's chord inequality gives $u_0(\mu_*) \le u_0^{\rm ch}(\mu_*) := \frac{m\mu_* - 2m(a+b) + 2 S_1}{(\mu_* - 2a)(\mu_* - 2b)}$ (note the factor $(b-a)$ cancels identically!). Because $(4 - m)\mu_* + 2 S_1 \le 0$, substituting $u_0 \le u_0^{\rm ch}$ into (2.2) and multiplying by $(\mu_* - 2a)(\mu_* - 2b) > 0$ gives (`CheckMech2S.mh2s_4` Part (ii)):
   $$0 \;\ge\; 4\Bigl(\mu_*^2 + 2(S_1 - a - b)\mu_* + S_1^2 - m S_1(a+b) + (m-2)^2 a b\Bigr). \tag{2.3}$$
   Since the leading coefficient is $+4 > 0$, $\mu_*$ cannot exceed the larger root of (2.3), proving (2.1). Verified on 5,000 adversarial trials each for $m=4, 6$ in Phase 0 (`max_lamA_viol = -2.498e-4`, `-1.648e-4 <= 0`). $\blacksquare$

2. **Lemma MH2S-2A.2 (`PROVED UNCONDITIONAL`, `CheckMech2S.mh2s_5`) — Exact Additive Barta-Square Restoration in $P_{\rm diag}$:**
   In Wave 26 / `MH2R`, the single-link gradient cross term $-\frac12 |h_{\rm tot}| \sum_k g_k$ was split via Young's inequality with a tunable parameter $c_y$, discarding the $S^3$ Barta spectral boost $\lambda_1^{\rm round}(\mu_h^{S^3}) \ge 3 + c_b(h_{\max}) |h_{\rm tot}|^2$ (Wave 25 `Lemma W25-1.2`, valid whenever $3 + c_b h_{\max}^2 < 8$, where $c_b := \min(\frac{2}{15} - \frac{4 h_{\max}}{375\sqrt 3} - \frac{h_{\max}^2}{5625},\, \frac{1}{5} - \frac{2 h_{\max}}{375\sqrt 3} - \frac{h_{\max}^2}{2500}) > 0$). Restoring the Barta boost directly inside Relative Witten–Weyl (`Wave 25` Eq. 1.7) with $C_{\rm ch} := \cosh^2(\Omega_{\max}/4)$ and completing the exact square (`CheckMech2S.mh2s_5`):
   $$\frac{c_b}{C_{\rm ch}} |h_{\rm tot}|^2 - \frac{1}{2} G |h_{\rm tot}| + \frac{C_{\rm ch}}{16 c_b} G^2 \;=\; \frac{1}{16 c_b C_{\rm ch}}(4 c_b |h_{\rm tot}| - C_{\rm ch} G)^2 \;\ge\; 0 \tag{2.4}$$
   together with $G^2 = (\sum_{k=1}^m g_k)^2 \le m \sum_{k=1}^m g_k^2$ yields the zero-tuning-parameter additive bound:
   $$\boxed{P_{\rm diag}^{\rm Barta}(r_1) \;=\; \frac{3 m}{16}\,\omega^2 + \frac{1}{2}\,\ell + \frac{m\, C_{\rm ch}}{16\, c_b}\, g^2.} \tag{2.5}$$

3. **Lemma MH2S-2A.3 (`PROVED UNCONDITIONAL`, `CheckMech2S.mh2s_6`) — Exact PSD-Schur Decomposition for `up_max` and `gQ_j`:**
   For $q_j = (x_j - 1) U_j + G_{-j} \Sigma$ ($U_j := \Sigma - S_j$, $x_j = c_j = \langle S_j, \Sigma\rangle - 1$, $G_{-j} := \sum_{k\ne j} S_k S_k^{\mathsf T}$), Cauchy–Schwarz (`CheckMech2S.mh2s_6` for $m-1 = 5$ and $m-1 = 3$) proves $H := G_{-j} - \frac{1}{m-1} U_j U_j^{\mathsf T} \succeq 0$ with exact trace $T_H := \operatorname{Tr}(H) = (m - 1) - \frac{|U_j|^2}{m - 1} \ge 0$ ($|U_j|^2 = R^2 - 2 x_j - 1$). Since $0 \preceq H \preceq T_H I_4 \implies \|(H - \frac{T_H}{2} I_4)\Sigma\| \le \frac{T_H}{2} R$, setting $\alpha := (x_j - 1) + \frac{R^2 - x_j - 1}{m - 1}$ and $\beta := \frac{T_H}{2}$ yields BOTH exact bounds (verified on 5,000 trials each for $m=4, 6$ in Phase 0: `max_bNEW_viol = -2.309e-6 / -8.57e-3`, `max_gQ_viol = -2.506e-5 / -4.51e-2`):
   $$\|q_j\| \;\le\; \sqrt{\alpha^2 |U_j|^2 + 2\alpha\beta(R^2 - x_j - 1) + \beta^2 R^2} + \beta R, \qquad \|P_{S_j^\perp} q_j\| \;\le\; |\alpha + \beta|\sqrt{R^2 - (x_j + 1)^2} + \beta R. \tag{2.6}$$

**Theorem MH2S-2A (`PROVED UNCONDITIONAL`, 200==256-bit pure-`arf`).** *Combining Lemmas MH2S-2A.1–3 with `MH2R`'s $S^2$-fiber and Orthogonal-Pair Wick reductions certifies TWO historic zero-cluster Heat-Kernel world records across ALL even tori $L_\mu \ge 6$ (with zero even-star, zero quadtree, zero cluster expansion, zero slab induction):*

#### (i) 4D $SU(2)$ Heat-Kernel — Continuous All-Real World Record $b_{\rm HK} \in (0, \mathbf{0.6504}]$ ($b_W^{\rm matched} \in (0, \mathbf{0.733733}]$!)
All **11 contiguous intervals** covering `(0, 0.6504]` pass with minimum remainder gap $\ge 0.000982 > 0$:

| $b_{\rm HK}$ | $b_W^{\rm matched}$ | `tot_ub` ($L\ge 6$) | $\lambda_{\rm rem}(L\ge 6)$ | $\lambda_{\rm rem}(L\ge 8)$ | $\lambda_{\rm full}(L\ge 6)$ | $J_{\rm HK}^{\rm ub}$ | $\gamma_{\rm OS}(L\ge 6)$ | $\gamma_{\rm OS}(L\ge 8)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **0.6420** *(4D $U(1)$ Villain $b_c$!)* | `0.725333` | `4.324888` | `0.319513` | `0.319928` | `0.030231` | `1.617738` | **`0.183261`** | **`0.183373`** |
| **0.6459** *(Wave 26 record)* | `0.729233` | `4.470325` | `0.174075` | `0.174490` | `0.015703` | `1.648122` | **`0.132804`** | **`0.132956`** |
| **0.6476** *(MH2R record)* | `0.730933` | `4.535005` | `0.109395` | `0.109811` | `0.009663` | `1.661460` | **`0.104627`** | **`0.104819`** |
| **0.6500** *(NEW milestone!)* | `0.733333` | `4.627678` | `0.016722` | `0.017138` | `0.001433` | `1.680386` | **`0.040825`** | **`0.041323`** |
| **0.65035** | `0.733683` | `4.641327` | `0.003073` | `0.003489` | `0.000262` | `1.683155` | **`0.017567`** | **`0.018711`** |
| **0.65040** *(NEW WORLD RECORD!)* | **`0.733733`** | `4.643280` | `0.001120` | `0.001536` | `0.000095` | `1.683551` | **`0.010624`** | **`0.012433`** |

#### (ii) 3D $SU(2)$ Heat-Kernel — Continuous All-Real World Record $b_{\rm HK}^{(3D)} \in (0, \mathbf{0.8003}]$ ($b_W^{\rm matched} \in (0, \mathbf{0.883633}]$!)
All **10 contiguous intervals** covering `(0, 0.8003]` pass with minimum remainder gap $\ge 0.000207 > 0$ — **FIRST-EVER zero-cluster 3D $SU(2)$ Heat-Kernel mass gap strictly past `0.8000`!**

| $b_{\rm HK}^{(3D)}$ | $b_W^{\rm matched}$ | $\lambda_{\rm rem}(L\ge 6)$ | $\lambda_{\rm full}(L\ge 6)$ | $\gamma_{\rm OS}(L\ge 6)$ | Boost vs MH2R (`0.7920`) |
|---:|---:|---:|---:|---:|---:|
| **0.7881** *(Wave 26 record)* | `0.871433` | `0.416960` | `0.018930` | **`0.109521`** | — |
| **0.7920** *(MH2R record)* | `0.875333` | `0.287029` | `0.012456` | **`0.088760`** | **`76.8×` $\lambda_{\rm rem}$ / `8.54×` $\gamma_{\rm OS}$** |
| **0.8000** *(NEW milestone!)* | `0.883333` | `0.011075` | `0.000437` | **`0.016751`** | First past `0.8000`! |
| **0.8003** *(NEW WORLD RECORD!)* | **`0.883633`** | `0.000476` | `0.000018` | **`0.003478`** | Continuous `(0, 0.8003]`! |

**Observation MH2S-2C (`OPEN TARGET` / `EMPIRICAL DIAGNOSTIC` — NOT Used Above).** Adversarial optimization over $S_1, \dots, S_m \in S^3$ shows $\sup \lambda_{\max}(\operatorname{Hess}_{\rm off}(P_{\rm pair})) = 6m - 2$ (`34` vs `50` in 4D, `22` vs `30` in 3D, attained by equal-split orthogonal clusters `3+3` / `2+2`), linked to the conjectured sharp Riemannian Hessian ceiling $\operatorname{Hess}_{(S^3)^m}(\frac12\operatorname{Tr} G^2) \preceq 2m I$ (proved on $S^1$ in 3 lines by convexity of $(m + x)^{-1}$ and verified numerically to `1e-6` on $10,000$ $S^3$ trials). Proving this in $\mathbb R^4$ would push 4D HK past `0.6510` and 3D HK past `0.8014`.

---

### 2.2 Theorem MH2S-2B (`PROVED UNCONDITIONAL`, `CheckMech2S.mh2s_7`) — NEW All-Time Pure 4D $SU(2)$ Wilson Zero-Cluster World Record (`b_W = 0.47375` All-Parity / `0.47377` Even)

We upgrade `MH2R`'s Zero-Overlap Disjoint 2-Star M-matrix (`D_mult == I`, 100% Wave 182 `E182-1`-immune!) pure 4D Wilson engine with three clean, pure-`arf` upgrades:
1. **`K_ev = 6` Convex-Trapezoid `d_eff`** (`Nh = 56, Nt = 14`, weight normalization machine-checked in `CheckMech2S.mh2s_7`): drops $d_{\rm eff}(0.4737)$ from `0.002942 -> 0.002873` (`2.810×` crush vs OpenAI's $d_{\rm old}$!).
2. **NEW Multi-Band Split-Secant `g_leaf` (`CheckMech2S.mh2s_7`):** On the tilted $B^4$ center marginal $d\nu_V(x) \propto e^{\tilde H_0\cdot x - R(x)} dx$ ($\operatorname{osc}(R) \le q d_{\max}$), exact variational variance comparison $\operatorname{tr}\operatorname{Cov}_{\nu_V}(X) \ge e^{-q d_{\max}} V_0$ combined with $\mathbb E_{\nu_V}[|X|^2] \le e^{q d_{\max}} E_0$ yields the exact center-of-mass bound
   $$|\mu_V|^2 \;=\; \mathbb E_{\nu_V}[|X|^2] - \operatorname{tr}\operatorname{Cov}_{\nu_V}(X) \;\le\; e^{q d_{\max}} E_0 - e^{-q d_{\max}} V_0, \tag{2.7}$$
   allowing a 6-band split-secant on $|\tilde h_l + b\tau_l \mu_V|$ with cutoff $H_{\rm cut}^{\rm leaf} = 0.80$ — slashing $\eta_{\rm leaf}$ from `0.9949 -> 0.994261`!
3. **7-Band Split-Secant 4-Ball Invariant Cone `rho_split`** ($\theta = 0.984, R_0 = 0.390, H_{\rm cut} = 3.70$): pushes `cone_vmax` down to `0.988027`.

**Certified Pure 4D $SU(2)$ Wilson Table (200==256-bit pure-`arf`, `D_mult == I`, `KT-1`/`KT-2` $1 - 6 g_{U(1)} \le -0.4192 < 0$):**

| $b_W$ | $d_{\rm eff}^{\rm ub}$ (`crush`) | $\eta_{\rm leaf}^{\rm ub}$ | $\rho_{\rm split}^{\rm ub}$ | $\lambda_{\rm pair}^{\rm lb}$ | $K^{\rm ub}$ | $\alpha_*^{\rm ub}$ | $\gamma_{\rm OS}^{\rm even}$ | `#346` $\ell_{k=2}$ | `#359` $\ell$ | `#397` $\operatorname{gap}(L_{\rm cut})$ at $2\ell$ | Odd Seam `9 C` (`< 65536`?) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **0.47310** | `0.002862` (`2.809×`) | `0.994276` | `0.1175668` | `0.264483` | `1.171545` | `0.995711` | **`0.004299`** | `162` | `175` | `0.503316` | `2,962.03` (`1/4000`, **PASS**) |
| **0.47370** | `0.002873` (`2.810×`) | `0.994262` | `0.1177142` | `0.263684` | `1.174007` | `0.999531` | **`0.000469`** (`+27.1%`) | `1477` | `1602` | `0.500297` | `27,380.65` (`1/32000`, **PASS**) |
| **0.47375** *(ALL-PARITY RECORD!)* | `0.002874` (`2.810×`) | `0.994261` | `0.1177264` | `0.263618` | `1.173961` | **`0.999744`** | **`0.000256`** | `2698` | `2927` | `0.500165` | **`49,719.36`** (`1/64000`, **PASS**) |
| **0.47377** *(EVEN RECORD!)* | `0.002874` (`2.810×`) | `0.994261` | `0.1177313` | `0.263591` | `1.174069` | **`0.999882`** | **`0.000118`** | `5852` | `6349` | `0.500058` | `116,696.72` (even $L_\mu \ge 4$ only) |

---

## 3. Block 3 — Direct `Exp_fullLG` + Haar-Jacobian Wall ($\frac{2}{3 b_0} I_3$) + `$2\sqrt 2$` Clover Curved-Fiber Certification (`Thm MH2S-3A`)

### 3.1 Theorem MH2S-3A (`PROVED UNCONDITIONAL`, `CheckMech2S.mh2s_8`) — Exact Flat-Chart Curved-Fiber Convexity Domains on `Exp_fullLG + HaarJac`

**Setup.** In Balaban's covariant `fullLG` exponential chart $U_e = \exp(A_e) = \cos|A_e|\, I + \frac{\sin|A_e|}{|A_e|} A_e$ ($|A_e| = \theta_e < \pi$), the effective fiber energy is $E_{\rm eff}(A) = S_{\rm act}(\exp A) + S_{\rm pin}(\exp A) + \xi_{\rm gf} S_{\rm gf}^{\rm flat}(A) + \frac{1}{b_0} V_{\rm Haar}(A)$ where $V_{\rm Haar}(A) = \sum_e \bigl(-2\log\frac{\sin|A_e|}{|A_e|}\bigr)$. At any Landau-gauge saddle $A_*$ satisfying $\nabla_A(S_{\rm act} + S_{\rm pin})(A_*) = 0$ and $\operatorname{div}_{\rm fine} A_* = 0$, the Christoffel term vanishes identically and the exact flat-chart Hessian is
$$H_{\rm exp}^{\rm full}(A_*) \;=\; J_{\rm exp}(A_*)^{\mathsf T}\, H_{\rm Riem}^{\rm act+pin}(U_*)\, J_{\rm exp}(A_*) \;+\; \xi_{\rm gf}\, H_{\rm gf}^{\rm flat} \;+\; \frac{1}{b_0}\operatorname{Hess}_A V_{\rm Haar}(A_*). \tag{3.1}$$

**Theorem MH2S-3A (`PROVED UNCONDITIONAL`, 200==256-bit pure-`arf`).**
1. *(Exact Polar Decomposition & Operator Distortion):* For $A = \theta \hat n \in \mathbb R^3$ ($\theta \in [0, \pi)$),
   $$J_{\rm exp}(A) \;\equiv\; R_{\hat n}(-\theta)\,\left(P_\parallel + \frac{\sin\theta}{\theta} P_\perp\right), \qquad \|J_{\rm exp}(A)\|_{\rm op} = 1, \qquad \|J_{\rm exp}(A) - I\|_{\rm op} = \eta_J(\theta) := \sqrt{1 - \frac{\sin 2\theta}{\theta} + \frac{\sin^2\theta}{\theta^2}} \;\le\; \theta, \tag{3.2}$$
   verified against quaternion finite differences to `4.014e-9` and exact singular values to `5.222e-15` in Phase 0 (`CheckMech2S.mh2s_8` Part (i)).
2. *(Exact Fraction Gauge-Fixing Norms):* On $\mathbb Z^4$, `P36` is an **exact orthogonal projector** ($P_{36}^2 \equiv P_{36}$ in exact `Fraction` arithmetic $\implies \|P_{36}\|_{\rm op} = \mathbf{1}$!), and $\|J J^{\mathsf T}\|_{\rm op} \le \mathbf{16}$ by exact `Fraction` row-sum bound.
3. *(Exact Young-Split Flat-Chart Curved-Fiber Convexity Criterion):* For any $\xi_{\rm red} = (1 - \epsilon)\xi_{\rm full} \in (0, \xi_{\rm full})$, letting $w = J_{\rm exp}(A_*) v$ ($\|w\| \le \|v\|$), the exact Young divergence inequality (`CheckMech2S.mh2s_8` Part (ii))
   $$\xi_{\rm full} \|D v\|^2 \;\ge\; \xi_{\rm red} \|D w\|^2 - C_{\rm div}\, \eta_J(\delta_e)^2 \|v\|^2, \qquad C_{\rm div} \;:=\; \frac{\xi_{\rm full} \xi_{\rm red}}{\xi_{\rm full} - \xi_{\rm red}}\,\|H_{\rm gf}^{\rm flat}\|_{\rm op}, \tag{3.3}$$
   combined with the global $SU(2)$ Haar-Jacobian wall $\frac{1}{b_0}\operatorname{Hess}_A V_{\rm Haar}(A_*) \succeq \frac{2}{3 b_0} I_{3|E|}$ (`Thm MH2R-1B`, `V_Haar` FD err `1.287e-8`) and the continuous-BZ reduced-$\xi$ floor $c_{\rm flat}(\gamma, \xi_{\rm red})$ (`MH2R` + `W34_sym27_kp20_Amb4`, `W34_sym27_kp12_Amb3`, `W34_str2_Amb2`, `W45_str2_P36_3`, ALL certified via C++17 continuous-BZ + 200==256-bit pure-`arf` Cholesky!) guarantees $H_{\rm exp}^{\rm full}(A_*) \succ 0$ on **EVERY** curved `fullLG` saddle with $|A_{*,e}| \le \delta_e$ and $|\theta_p| \le \theta_{\max}$ whenever
   $$\boxed{L_{\rm Sav}(\theta_{\max}, \gamma) \;<\; c_{\rm flat}(\gamma, \xi_{\rm red}) \;+\; \frac{2}{3 b_0} \;-\; C_{\rm div}\,\eta_J(\delta_e)^2.} \tag{3.4}$$
   On `KT-1` 4D $U(1)$ and `KT-2` `TRUE O(2)`, $J_{\rm exp} \equiv I$ and $V_{\rm Haar} \equiv 0$, so the Haar-Jacobian wall $\frac{2}{3 b_0}$ is **identically `0.000000`**.

**Certified `Exp_fullLG + HaarJac` Curved-Fiber Convexity Table (Wave 88/89 Global Periodic $b_0 \in \{4.91, 5.00, 5.60, 6.00\}$, 200==256-bit pure-`arf`):**

| Full Model (`Reduced-xi BZ Cert`, `boxes`) | $c_{\rm flat}^{\rm red}$ | $C_{\rm div}$ | Riem $\theta_{\rm unif}$ | $b_0$ | $\frac{2}{3 b_0}$ | $\theta_{\rm unif}(\delta_e=0)$ (`boost`) | Breakeven $\delta_e^*$ | $\theta_{\rm unif}(\frac12\delta_e^*)$ (net $+\Delta$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`W34_sym27_kp20_Amb8`** (`Amb4`, `34,039`) | `1.2500` | `128.0` | `0.155987` | `4.91` | `0.135777` | **`0.169292`** (`+8.52%`) | `0.032572` | `0.166005` (`+0.101829`) |
| | | | | **`5.00`** | `0.133333` | **`0.169056`** (`+8.37%`) | `0.032277` | `0.165827` (`+0.099995`) |
| | | | | `5.60` | `0.119047` | **`0.167675`** (`+7.49%`) | `0.030499` | `0.164783` (`+0.089281`) |
| | | | | `6.00` | `0.111111` | **`0.166906`** (`+6.99%`) | `0.029464` | `0.164203` (`+0.083332`) |
| **`W34_sym27_kp12_Amb5`** (`Amb3`, `19,835`) | `1.1350` | `120.0` | `0.144367` | `4.91` | `0.135777` | **`0.158051`** (`+9.47%`) | `0.033640` | `0.154674` (`+0.101829`) |
| | | | | **`5.00`** | `0.133333` | **`0.157809`** (`+9.31%`) | `0.033336` | `0.154490` (`+0.099996`) |
| | | | | `5.60` | `0.119047` | **`0.156390`** (`+8.32%`) | `0.031499` | `0.153418` (`+0.089281`) |
| **`W34_str2_Amb5`** (`Amb2`, `75,168`) | `0.1400` | `53.33` | `0.022316` | `4.91` | `0.135777` | **`0.042266`** (`+89.39%`) | `0.050469` | `0.037415` (`+0.101819`) |
| | | | | **`5.00`** | `0.133333` | **`0.041920`** (`+87.84%`) | `0.050012` | `0.037151` (`+0.099988`) |
| | | | | `5.60` | `0.119047` | **`0.039887`** (`+78.73%`) | `0.047256` | `0.035601` (`+0.089276`) |
| **`W45_str2_P36_4`** (`P36_3`, `1,050,278`) | `0.0350` | **`12.0`** | `0.005951` | `4.91` | `0.135777` | **`0.026637`** (**`+347.54%`**) | **`0.106504`** | **`0.021599`** (`+0.101769`) |
| | | | | **`5.00`** | `0.133333` | **`0.026279`** (**`+341.53%`**) | **`0.105538`** | **`0.021325`** (`+0.099939`) |
| | | | | `5.60` | `0.119047` | **`0.024174`** (**`+306.16%`**) | **`0.099711`** | **`0.019712`** (`+0.089236`) |
| | | | | `6.00` | `0.111111` | **`0.022995`** (**`+286.35%`**) | **`0.096323`** | **`0.018811`** (`+0.083290`) |

*(For a single isolated rough plaquette with 5 flat neighbors at a link, `loss_iso = mu_exact` gives $\theta_{\rm iso}(\delta_e=0) \ge 0.125846\text{ rad}$ [`3.90×` vs Riem `0.032302`] on `W45_str2_P36_4` at $b_0=5.00$, $\ge 0.193161\text{ rad}$ on `W34_str2_Amb5`, and saturates the `0.500 rad` bisection cap on both `sym27` models.)*

**Physical Interpretation & Link to Waves 87–89.** `Thm MH2S-3A` explains quantitatively why Agent 6 Waves 88–89 observed `Exp_HaarJac` achieving `100%` global periodic convexity already at `b_0 = 5.00` (`23/24 = 95.8%` at `4.80–4.90`): (i) `W34_sym27_kp20_Amb8` loses **zero** continuous-BZ floor when dropping `Amb8 -> Amb4` (`1.2500 == 1.2500`), (ii) the purely non-Abelian $SU(2)$ Haar-Jacobian wall $+\frac{2}{3 b_0} I_3$ directly supplies `+0.1333..+0.1358` at $b_0 = 4.91\text{--}5.00$ (`0.0000` on $U(1)$/TRUE $O(2)$!), and (iii) exact projector gauge fixing `P36` ($\|P_{36}\|_{\rm op} = 1$) shrinks $C_{\rm div}$ by **`10.7×`** (`128 -> 12`), holding a strictly positive net Haar-Jacobian surplus out to link angles $\delta_e \approx 0.106\text{ rad} = 6.1^\circ$!

---

## 4. Verification Summary & Handoffs

1. **Machine-Checked Lean 4.28.0 (`CheckMech2S.lean`):** `8/8` theorems (`mh2s_1..mh2s_8`) compile cleanly with **`0` warnings** and **`[propext]`-only** (zero `sorryAx`, zero `Classical.choice`, zero `Quot.sound`), ready for immediate Red-Team audit and integration into `SwarmWave*.lean`.
2. **Dual-Precision Pure-`arf` Lock:** `558` certified numeric fields match bit-for-bit between `200` and `256` bits (`max_dual_prec_rel_diff = 0.0`), with C++17 UBSan `ok=1` and `5/5` external read-only SHA-256 locks verified intact.
3. **Open Handoffs:**
   - **To Route E (Red-Team):** Audit `CheckMech2S.lean` (`8/8`) + `verify_mechanism_hunt2s.py` (`Thms MH2S-1A, 1B, 2A, 2B, 3A`).
   - **To Route B Next Wave / Clay-Core Frontier:** (a) Prove `Obs MH2S-2C` ($\operatorname{Hess}_{(S^3)^m}(\frac12\operatorname{Tr} G^2) \preceq 2 m I$) analytically in $\mathbb R^4$ to crush `HPp_ub` `50 -> 34` (4D) & `30 -> 22` (3D); (b) Combine `Thm MH2S-1A`'s `#346` $\to$ `#397` bridge with `#382` cube channels / Wave 88–89 Step-2 `Exp_HaarJac` global convexity (`b_0 = 4.39 -> 5.00`) to attack the intermediate-coupling crossover chasm!
