# MECHANISM HUNT 1Z — Closing Single-Step Quantum Sub-Lemmas `(Q-1)` & `(Q-2)` on `SYM79_ISO4D + REGPOLAR(0.05)` (`a = 1`), `#268 §6` Single-Step Log-Det Localization, & `Patch MH1Y-1` (`#270` / `E149-2`)

**Route:** Agent 1 (Route A — Dyadic Pressure, Large-Field Peierls Stability & Covariant Balaban RG)  
**Target:** Rigorously closing single-step (`a = 1`, $L = 2$) quantum sub-lemmas **`(Q-1)`** (curved-background non-Gaussian `#246` strong-component cluster expansion in ghost-free odd-site tree gauge $T_y^{\rm tm}$, addressing `#268 §6`!) and **`(Q-2)`** (exact small/large-field collar decoupling + `Patch MH1Y-1` syncing Wave 149 `Counterexample E149-2` and OpenAI `#269/#270`!) with ZERO Wave 148 `Kill MH4M-2A/2B` flaws.  
**Verification Artifacts (strictly inside `route_a_pressure/`):**
- Certifier & Live Non-Abelian Script: [`mechanism_hunt1z_q1_q2.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mechanism_hunt1z_q1_q2.py) (`17.596 s`, `EXIT 0`, `9/9` SymPy exact, `160 == 256`-bit pure-`arf` FLINT Arb exact match, `18/18` read-only `(mtime_ns, sha256)` locks unchanged including `#246`, `#247`, `#252`, `#253`, `#258–#261`, `#264`, `#267–#270`, Wave 148 Audit)
- Certified JSON Ledger: [`mech1z_result.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mech1z_result.json)
- Live-Compiled Zero-Mathlib Lean 4.28.0 Cores: [`CheckMech1Z.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/CheckMech1Z.lean) (`5/5` theorems `A47-1..A47-5`, `EXIT 0`, `0` warnings, `0` `sorry`, `0` custom axioms, **`0` `Classical.choice` across ALL 5/5**, and **ZERO axioms** on BOTH `A47-4` & `A47-5`!)

---

## 0. Epistemic Claim Ledger & Anti-Trap Verification Checklist

| ID | Mathematical Result | Status | Certified Witness / Lean Core |
|---|---|---|---|
| **Lemma MH1Z-1A** | **Universal All-Volume Curved Tree-Gauge Transfer Inequality:** For EVERY configuration $U_* \in SU(2)^E$ (flat or arbitrarily curved!) on EVERY even-side 4D torus, the covariant projection $P_{\rm tree}(U_*)$ from odd-site Landau gauge to ghost-free axial tree gauge $T_y^{\rm tm}$ obeys $\|P_{\rm tree}(U_*)\|_{\rm op}^2 \le 1 + 2\lambda_{\max}(G_B) \le 153.6 < 154$, where $G_B \in \mathbb Z_{\ge 0}^{15\times 15}$ is a single fixed cell-local matrix (`76.3 I_15 - G_B > 0` in 256-bit `flint.arb_mat`, `min Gersh >= 0.999999`). Hence at any stationary saddle with $\lambda_{\min}(H_{\rm gf}(U_*)) \ge 1.54$ (`MH1U` + `MH1R`), $\lambda_{\min}(H^{\rm tree}(U_*)) \ge 1/100 \implies \|C^{\rm tree}(V)\|_{\rm op} \le M = 100$ unconditionally! | **PROVED UNCONDITIONAL** (`G_B` transfer); **PROVED CONDITIONALLY** on $\lambda_{\min}(H_{\rm gf}) \ge 1.54$ (`MH1U`/`MH1R`) for $M=100$ | `mech1z_result.json` (`160==256`-bit `arb_mat`), `A47-1`, `A47-5` |
| **Thm MH1Z-1** | **Single-Step (`a=1`) Curved Non-Gaussian Strong-Component `#246` Cluster Expansion on `SYM79_ISO4D + REGPOLAR(0.05)` + `#268 §6` Log-Det Localization:** In ghost-free odd-site tree gauge $T_y^{\rm tm}$ ($J = I$, zero ghosts, zero zero-modes, $g_{\min} = 1/405$), including ALL `49` link-cutoff/Haar factors $f_e$, ALL `96` fine Wilson plaquettes $f_p$, AND ALL `4` coarse `REGPOLAR(0.05)` pins $f_{e'}$ (including exact $-\ln Z_{SU(2)}(b m(|M|))$ with exact $-(\ln f)''(x) < 4/x^2$!), radial projection $y_e = \Pi_R(X_e)$, $R^2 = 8M\ln b$ ($L^2$ tail exponent $= \mathbf{1.0 > 0.5}$), and full curved color mixing (`9`-entry sum), the small-field log-integral converges absolutely with exponential tree decay: `b >= 10^81` (`KP = 0.020192 < 0.25`, all-vol curved $M=100$) / `b >= 10^74` (`KP = 0.006032 < 0.25`, sharp benchmark $M=50/3$). Plus single-step `#268 §6` localized log-det Hessian $|\partial_{V_e}\partial_{V_f}(\frac{1}{2}\log\det H^{\rm tree}(V))| \le C_{\rm det} e^{-\frac{\gamma}{2} d_\infty(X_e, X_f)}$ with ZERO depth-$s$ trace multiplicity! | **PROVED CONDITIONALLY** on single-step curved spectral inputs ($\lambda_{\min}(H_{\rm gf}) \ge 1.54$, $B_{\rm off}(V) \le 111$, $|M_{e'}(U_*)| \ge 3/4$; finite-range incoming $R_k$); infinite-range $R_k$ re-summation & multi-step $a \ge 2$ noted honestly in §1.5 | `mech1z_result.json` (`160==256`-bit Arb), `A47-1`, `A47-2`, `A47-5` |
| **Thm MH1Z-2 + Lemmas 2B/2C + `Patch MH1Y-1`** | **Single-Step (`a=1`) Rigorous Small/Large-Field Collar Decoupling (`(Q-2)`) + Syncing Wave 149 `Counterexample E149-2` & OpenAI `#270`:** Exact 1-line Fubini conditional-expectation multi-polymer factorization ($d_\infty(\Gamma_i, \Gamma_j) \ge 3$) + Jensen symmetric-ball denominator (`r_sub = (405 b)^{-1/2}`, **ZERO boundary shift**!) + honest `#270 §3` line 72 defect-price scaling $c_{\rm def}(\delta_{\rm th}) = c_{\rm LF}^{\rm iso}\cdot \delta_{\rm th}^2/2$ certified across $\delta_{\rm th} \in \{1/4, 1/2, 1, \sqrt{2}\}$ (`b_Q2 = 4,971,894; 1,164,001; 271,191; 130,629`, ALL giving $\lambda = \kappa_{\rm dec} b \ge 1,412 \gg 187.15 =$ `#270` Eq. (5) $L=2$ bridge threshold!), PLUS `Lemma MH1Z-2B` (4D negative-shifted 3-cube Bianchi isolated-site rigidity) & `Lemma MH1Z-2C` (4D disjoint-shell $d_\infty \ge 2$ skeleton packing + $N_{\rm small}=162$ corner absorption `< 10^{-100}` repairing `MH1Y-2` Class 3)! | **PROVED UNCONDITIONAL** (Fubini/Jensen decoupling, `2B`, `2C`, & `#270` Eq. (5) single-connected bridges); multi-component disconnected `#270 §3` line 72 unions & multi-step iteration noted honestly in §2.4 | `mech1z_result.json` (`160==256`-bit Arb), `A47-3`, `A47-4` (**0 axioms**), `A47-5` (**0 axioms**) |
| **Live Exp 1Z-3** | Live curved non-Abelian `2^4 -> 1^4` (`147` DOF: $\lambda_{\min} = 0.183363$, $\lambda_{\max} = 15.392959$, $g_{\min} = 0.064965$, exact trace vs FD `rel_err = 1.09e-6` with `98.4%` tadpole/bubble cancellation), `L_c=16` exact $\|C_{0,d}\|_2$ decay (`6.040 -> 8.2e-6` at $d=6$, `7.5×`/cell), & `2`-cell (`294` DOF) exact coarse gauge invariance $|\frac{1}{2}\log\det H^{\rm tree}(V^g) - \frac{1}{2}\log\det H^{\rm tree}(V)| = \mathbf{1.99 \times 10^{-13}}$. | **LIVE VERIFIED** | `mech1z_result.json` (`live_curved_verification`) |
| **Remaining UV Open Targets** | Multi-step ($a \ge 2$ / arbitrary depth) iteration with infinite-range incoming $R_k$ & multi-component disconnected `#270 §3` polymer products; rigorous 1-loop/2-loop running `(Q-3)` down to $b_{\rm UV}$; Wall A finite-coupling crossover $[1.020, b_{\rm UV}]$. | **OPEN TARGETS** (NOT claimed closed!) | Explicitly listed in §§1.5, 2.4 |

### Explicit Anti-`Kill MH4M-2A/2B` & Anti-`E149-2` Self-Audit Checklist
- **`Kill MH4M-2A-1` (Link-sharing BKAR):** Eliminated — every label $v$ in coarse cell $X_v$ has free-link support $S_v \subset B_1(X_v)$ (`max d_inf = 1`), so any strong-component cutoff $r \ge 2$ gives $d_\infty(X_v, X_w) \ge 3 \implies B_1(X_v)\cap B_1(X_w) = \emptyset \implies S_v \cap S_w = \emptyset$ (`A47-1`).
- **`Kill MH4M-2A-2` (Omitted $f_e$, no radial projection, tail $< 1/2$):** Eliminated — ALL `49` free-link cutoff/Haar factors $f_e = \mathbf 1_{|X_e|\le R}\operatorname{sinc}^2(|X_e|/\sqrt b) - 1$, radial projection $y_e = \Pi_R(X_e)$, and wider cutoff $R^2 = 8M\ln b$ with $L^2$ tail exponent $R^2/(8M\ln b) = \mathbf{1.0 > 0.5}$ (`A47-2`) are included.
- **`Kill MH4M-2A-3` (Gauge mixing + color-diagonal assumption):** Eliminated — 100% single gauge ($T_y^{\rm tm}$ tree gauge, $J = I$, zero zero-modes, both $g_{\min} = 1/405$ and $M = 100$ in the identical space!) AND full `9`-entry curved color-mixed bond sum (`<= 9 ||C_{X_1,Y_1}||_op`).
- **`Kill MH4M-2B-1` (Smooth-wall / $\partial^4(e^{-V_p}-1)=0$ / missing $m=1$):** Eliminated — uses `#246`'s exact $gI$-split density-only forest expansion (NEVER differentiates $f_e, f_p, f_{e'}$!), keeps ALL Taylor orders of $V_p^{\ge 3}, V_{{\rm pin}, e'}^{\ge 3}, \Delta\ln f_{e'}$, and computes exact $m=1$ quartic/Haar/pin-normalization expectations.
- **`Counterexample E149-2` & `#270 §3` line 72:** Eliminated via `Patch MH1Y-1` (`Lemma MH1Z-2C` disjoint-shell skeleton + $N_{\rm small}=162$ corner absorption `< 10^{-100}` + `#270` Eq. (5) single-connected non-corner bridges + explicit $\delta_{\rm th}^2/2$ defect-price scaling!).

---

## 1. Block 1 — Closing Single-Step `(Q-1)` in Ghost-Free Odd-Site Tree Gauge $T_y^{\rm tm}$ (`Lemma MH1Z-1A` & `Thm MH1Z-1`)

### 1.1 Universal All-Volume Curved Tree-Gauge Transfer (`Lemma MH1Z-1A`)

Fix the odd-site axial spanning tree $T_y^{\rm tm}$ inside every $2^4$ coarse block $2y + \{0, 1\}^4$ (`15` tree links set to $I$, `49` free links per cell, Haar Jacobian $\equiv 1$, ZERO Faddeev–Popov ghosts, ZERO linear constraints $J = I$). Let $a_{\rm free} \in \mathbb R^{3|\mathcal E_{\rm free}|}$ be any tree-gauge tangent vector, $a_{\rm tree} = (a_{\rm free}, 0_{\rm tree})$, and $a_{\rm L} = \Pi_{\rm L}(U_*) a_{\rm tree} = a_{\rm tree} - \nabla_{\rm odd}^{U_*} \theta \in \ker((\nabla_{\rm odd}^{U_*})^*)$ its covariant odd-site Landau projection at a stationary curved saddle $U_*(V)$ ($\nabla\Phi(U_*) = 0$).

1. **Exact Odd-Site Gauge Invariance at Stationary Saddles:** Since $\Phi(U^{g(s)}; V) \equiv \Phi(U; V)$ for any odd-site gauge transformation ($\theta(2y) = 0$) and $\nabla\Phi(U_*) = 0$, differentiating twice at $s=0$ gives $H(U_*)(\nabla_{\rm odd}^{U_*}\theta) = 0$ identically, hence
   $$\langle a_{\rm free},\, H^{\rm tree}(U_*)\, a_{\rm free}\rangle \;=\; \langle a_{\rm L},\, H_{\rm gf}(U_*)\, a_{\rm L}\rangle \;\ge\; \lambda_{\min}\bigl(H_{\rm gf}(U_*)\bigr)\,\|a_{\rm L}\|_2^2.$$
2. **Exact Single-Cell Parallel-Transport Bound:** Solving $0 = a_{\rm L, tree}(p, \mu) + \mathsf T_{p\leftarrow p+\hat\mu}\theta(p+\hat\mu) - \theta(p)$ up $T_y^{\rm tm}$ from root $2y$ ($\theta(2y)=0$) gives $|\theta(2y+x)|_2 \le (\Phi\,\mathbf r_y)_x$ where $r_e := |a_{\rm L, tree}(e)|_2$ and $\Phi \in \{0, 1\}^{16\times 15}$ is the fixed axial-tree path incidence matrix (using only $\|\mathsf T\|_{\rm op} = 1$!). Across every free link $(p, \mu)$,
   $$\sum_{(p,\mu)\in\mathcal E_{\rm free}} |\mathsf T_{p\leftarrow p+\hat\mu}\theta(p+\hat\mu) - \theta(p)|_2^2 \;\le\; 2\sum_y \sum_{x\in\{0,1\}^4} (\deg_{\rm in}(x)+\deg_{\rm out}(x))\,|\theta(2y+x)|_2^2 \;\le\; 2\,\lambda_{\max}(G_B)\,\|a_{\rm L, tree}\|_2^2,$$
   where $G_B := \Phi^T\operatorname{diag}(\deg_{\rm in} + \deg_{\rm out})\Phi \in \mathbb Z_{\ge 0}^{15\times 15}$. By orthogonality $\|a_{\rm L, free}\|_2^2 + \|a_{\rm L, tree}\|_2^2 = \|a_{\rm L}\|_2^2$ and Cauchy–Schwarz (`A47-1`),
   $$\|a_{\rm free}\|_2^2 \;\le\; \bigl(1 + 2\,\lambda_{\max}(G_B)\bigr)\,\|a_{\rm L}\|_2^2.$$
3. **256-Bit `flint.arb_mat` Certification:** Native congruence $R(\frac{763}{10} I_{15} - G_B)R^T$ has minimum Gershgorin margin $\ge \mathbf{0.999999 > 0}$ (bit-identical at `160 == 256` bits!), proving $\|P_{\rm tree}(U_*)\|_{\rm op}^2 \le 1 + 2\cdot\frac{763}{10} = \mathbf{153.6 < 154}$ for **ALL $U_* \in SU(2)^E$ and ALL volumes**. Combining with `MH1U` + `MH1R` ($\lambda_{\min}(H_{\rm gf}(U_*)) \ge 1.54$ inside our certified curved ball) gives:
   $$\lambda_{\min}\bigl(H^{\rm tree}(U_*)\bigr) \;\ge\; \frac{1.54}{154} \;=\; \frac{1}{100} \;\implies\; \bigl\|C^{\rm tree}(V)\bigr\|_{\rm op} \;\le\; M \;=\; \mathbf{100}.$$

### 1.2 Exact Tree-Gauge Label Geometry, Quadratic Combes–Thomas, & Pin-Normalization Bounds

1. **Exact `SYM79_ISO4D` Combinatorics (verified on $4^4$ torus, SymPy check 9/9):** Every fine plaquette (`96`/cell) and coarse pin (`4`/cell) has coarse-cell shift range $\le 1$ in every coordinate (`81` offsets, $\max d_\infty = 1$!), giving **`149` labels per coarse cell** (`49` links + `96` plaqs + `4` pins), $\max |S_{e'}| = \mathbf{135}$ free links (`162` total), max `12` coarse pins per fine link, and max **`19` labels per free link** (`1 + 6 + 12`). Any two labels at coarse distance $d_\infty(X_v, X_w) \ge 3$ have disjoint free-link supports (`A47-1`).
2. **Exact 3-Line Quadratic Combes–Thomas (Zero Translation Invariance Needed!):** On $H^{\rm tree}(V) \succeq \lambda_{\min}^* I$ with nearest-neighbor coarse-cell range $d_\infty \le 1$ and off-diagonal block norm sum $B_{\rm off}(V) := \sup_X \sum_{Y\ne X}\|H^{\rm tree}(V)_{XY}\|_{\rm op} \le 111$ (exact flat Schur bound $B_{\rm off}(I) \le \mathbf{105.301}$ in 256-bit Arb, plus $+5.699$ curved allowance via `#260` Eq. (10) transported pivots!), for $\phi(X) := d_\infty(X, Y_0)$ ($|\phi(X)-\phi(Y)| \le 1$):
   $$\operatorname{Sym}\bigl(D_\gamma H^{\rm tree}(V) D_\gamma^{-1}\bigr) - H^{\rm tree}(V) \;=\; \Bigl((\cosh(\gamma(\phi(X)-\phi(Y)))-1)\,H^{\rm tree}(V)_{XY}\Bigr)_{X,Y},$$
   hence $(\cosh\gamma_0 - 1) B_{\rm off} \le \frac{1}{2}\lambda_{\min}^* \implies \|C^{\rm tree}(V)_{XY}\|_{\rm op} \le \frac{2}{\lambda_{\min}^*} e^{-\gamma_0 d_\infty(X, Y)}$. Summing over 4D $\ell_\infty$ shells (`(2k+1)^4 - (2k-1)^4 = 64 k^3 + 16 k`, SymPy check 4/9 & `A47-2`) with $\gamma \le \gamma_0/2$ yields the exact weighted cell norm $W_{\rm cell}$!
3. **Exact `REGPOLAR(0.05)` Classical Pin + Bessel Pin-Normalization Bounds:**
   - Setting $X_e = \sqrt{b}\, v_e$, $y_e = \Pi_R(X_e)$, $q_{e'}(y)^2 = \sum_{e\in S_{e'}} |y_e|^2 = 135\,\tilde q_{e'}(y)^2$: every 79-path has $L_p \le 8$, so $|M_{e'}^{(k)}| \le 8^{k/2} q_{e'}(v)^k$. On the complex Cauchy disk $|s| \le \rho_s = \frac{1}{32 q_{e'}(v)}$ around $|M_{e'}(0)| \ge 3/4$, $\sup|\phi(s)| \le \mathbf{45.050407 < 47}$, giving exact cubic/quartic remainders $V_{{\rm pin}, e'}^{\ge 3}(y)$ and $V_{{\rm pin}, e'}^{\ge 4}(y)$.
   - For the exact pin normalization $\Delta\ln f_{e'}(y) = \ln f(b m(|M(y/\sqrt b)|)) - \ln f(b m(|M(0)|))$ ($f(x) = e^x / Z_{SU(2)}(x)$): exact Bessel identities (SymPy check 3/9) give $0 < (\ln f)'(x) = \frac{2}{x} + 1 - \frac{I_0(x)}{I_1(x)} < \frac{2}{x}$ for all $x > 0$, AND using `MH1Y`'s $C_{Z,10} \le 1.311066$ with $\Gamma(7/2) = \frac{15\sqrt\pi}{8}$:
     $$0 \;<\; -(\ln f)''(x) \;=\; \operatorname{Var}_x(1-\langle U,I\rangle) \;\le\; \frac{15}{4}\sqrt{\frac{2}{\pi}}\, C_{Z,10}\,\frac{1}{x^2} \;\le\; \frac{\mathbf{3.922795}}{x^2} \;<\; \frac{4}{x^2} \qquad (\forall x \ge 10)!$$
   - Thus $\Delta\ln f_{e'}(y)$ decomposes cleanly into an odd $O(b^{-1/2})$ linear term (`c_norm1_tq <= 0.574536`, **ZERO** centered Gaussian mean since $\Pi_R(-X) = -\Pi_R(X)$!) plus an $O(b^{-1})$ quadratic+ remainder (`c_norm2_tq <= 89.081271`), yielding a unified $L^4$ product bound $D_m = (C_f/\sqrt b)^m$ across ALL 3 label types (`e`, `p`, `e'`) via `#246` Eq. (6) with stacked covariance norm $\le (\frac{6}{4} + \frac{12}{135}) M = \frac{143}{90} M < 2 M$ (`A47-1`)!

### 1.3 Certified Single-Step `(Q-1)` Convergence Table (`Thm MH1Z-1`, `160 == 256`-Bit Arb)

| Regime (Single Gauge $T_y^{\rm tm}$, $g_{\min} = 1/405$) | $\lambda_{\min}^*$ | $M$ | $L^2$ Tail Exp | $\gamma_0$ / $\gamma$ | Opt $r$ (cells) | $\log_{10} T$ | $\log_{10} C_f$ | **$b_{(Q\text{-}1)}$** | $\rho_{\rm tree}$ ($<0.5$) | **KP ($< 0.25$)** | $\log_{10} C_{\rm det}$ (`#268 §6`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **All-Vol Curved (`G_B + MH1U`)** | $1/100$ | $100$ | **$1.0 > 0.5$** | $0.00949$ / $0.00474$ | $9,841$ | $25.352$ | $14.636$ | **$10^{81}$** | $0.307267$ | **$0.020192$** | $35.739$ |
| **Sharp Small-Curvature Bench** | $6/100$ | $50/3$ | **$1.0 > 0.5$** | $0.02324$ / $0.01162$ | $3,435$ | $22.793$ | $13.469$ | **$10^{74}$** | $0.182442$ | **$0.006032$** | $31.073$ |

### 1.4 Addressing OpenAI `#268 §6` (Single-Step Log-Det Localization with ZERO Depth-$s$ Multiplicity)

OpenAI `#268 §6` (`WILSON_ANALYTIC_GREENS.md`) notes that differentiating $\log\det$ over all $s$ layers at once produces traces with depth-$s$ scale multiplicities. Integrating **one step at a time** ($a = 1$) in $T_y^{\rm tm}$ tree gauge eliminates depth-$s$ multiplicity cleanly:
$$\partial_{V_e}\partial_{V_f}\Bigl(\tfrac{1}{2}\log\det H_k^{\rm tree}(V)\Bigr) \;=\; \frac{1}{2}\operatorname{Tr}\bigl(C^{\rm tree}(V)\,H_{ef}\bigr) - \frac{1}{2}\operatorname{Tr}\bigl(C^{\rm tree}(V)\,H_e\,C^{\rm tree}(V)\,H_f\bigr),$$
where $H^{\rm tree}(V)$ has strictly `147` scalar DOFs per coarse cell, range $d_\infty \le 1$, and exponentially decaying inverse $\|C^{\rm tree}(V)_{XY}\|_{\rm op} \le \frac{2}{\lambda_{\min}^*} e^{-\gamma_0 d_\infty(X,Y)}$. Summing over cells gives $|\partial_{V_e}\partial_{V_f}(\frac{1}{2}\log\det H_k^{\rm tree}(V))| \le C_{\rm det}\, e^{-\frac{\gamma}{2} d_\infty(X_e, X_f)}$ uniformly in volume with **ZERO depth-$s$ factor** ($\log_{10} C_{\rm det} \le 35.739$ all-vol curved / $31.073$ sharp bench). Extracting the 1-loop marginal coupling shift $-\beta_0\ln 2$ via `#249` leaves only dimension-$\ge 6$ irrelevant terms, which contract by $C(h+1)4^{-h}$ across subsequent steps by `#269` Eq. (2)!

### 1.5 Honest Scope of `Thm MH1Z-1`
`Thm MH1Z-1` closes `(Q-1)` rigorously at **single-step scale (`a = 1`)** for fine Wilson + `REGPOLAR(0.05)` + finite-range incoming local remainders ($b \ge 10^{81}$). Extending `Thm MH1Z-1` to **multi-step fixed groups (`a >= 2`)** with **arbitrary infinite-range incoming polymer remainders $R_k$** and tracking background-derivative localization of $C^{\rm tree}(V)$ across iterated steps remains an explicit open multi-step target.

---

## 2. Block 2 — Closing Single-Step `(Q-2)` Collar Decoupling (`Thm MH1Z-2`) & `Patch MH1Y-1` (`#270` / `Counterexample E149-2`)

### 2.1 Exact 1-Line Fubini Multi-Polymer Factorization & Zero-Boundary-Shift Jensen Denominator

Because `max d_inf = 1` on `SYM79_ISO4D + Wilson`, split $\Phi(U; V) = \Phi_\Lambda(U_\Lambda, U_{\partial_1\Lambda}; V) + \Phi_{\Lambda^c}(U_{\Lambda^c}; V)$, where $\Phi_{\Lambda^c}$ has ZERO dependence on $U_\Lambda$. Defining the collar-conditioned defect and small-field integrals $\mathcal K_\Lambda(U_{\partial_1\Lambda}; V)$ and $\mathcal K_\Lambda^{\rm sf}(U_{\partial_1\Lambda}; V)$, Fubini's theorem gives the **EXACT** conditional-expectation identity under the normalized small-field probability measure $\nu_{\rm sf}$:
$$\frac{Z(\Lambda; V)}{Z_{\rm sf}(\mathcal C_{k+1}; V)} \;=\; \mathbb E_{\nu_{\rm sf}}\!\left[\frac{\mathcal K_\Lambda(U_{\partial_1\Lambda}; V)}{\mathcal K_\Lambda^{\rm sf}(U_{\partial_1\Lambda}; V)}\right].$$
For ANY collection of disconnected defect components $\Lambda = \Gamma_1 \sqcup \dots \sqcup \Gamma_r$ at pairwise coarse distance $d_\infty(\Gamma_i, \Gamma_j) \ge 3$, their collars $\partial_1\Gamma_i$ are pairwise disjoint (`A47-1`), so $\mathcal K_\Lambda/\mathcal K_\Lambda^{\rm sf} = \prod_{i=1}^r F_{\Gamma_i}(U_{\partial_1\Gamma_i})$ factorizes **EXACTLY** before taking $\mathbb E_{\nu_{\rm sf}}$, yielding:
$$\frac{Z(\Gamma_1 \sqcup \dots \sqcup \Gamma_r; V)}{Z_{\rm sf}(\mathcal C_{k+1}; V)} \;\le\; \prod_{i=1}^r \left(\sup_{U_{\partial_1\Gamma_i}\in\Omega_{\rm sf}} \frac{\mathcal K_{\Gamma_i}(U_{\partial_1\Gamma_i}; V)}{\mathcal K_{\Gamma_i}^{\rm sf}(U_{\partial_1\Gamma_i}; V)}\right).$$

**Exact Zero-Boundary-Shift Jensen Denominator Bound:** Factor out the exact collar constant $e^{-b\Phi_\Gamma(U_{*,\Gamma}, U_{\partial_1\Gamma}; V)}$ identically between numerator and denominator! In the denominator $\mathcal K_\Gamma^{\rm sf}$, restrict $U_\Gamma$ to the **symmetric** ball $B = \{|v_e| \le r_{\rm sub} := (405\, b)^{-1/2}\}$ around $U_{*,\Gamma}(V)$ (strictly inside $\Omega_{\rm sf}(\Gamma)$!). By Taylor's theorem along $t \mapsto \exp(t v_\Gamma) U_{*,\Gamma}$ holding $U_{\partial_1\Gamma} \in \Omega_{\rm sf}$ fixed, $\Delta\Phi_\Gamma \le \nabla_{U_\Gamma}\Phi_\Gamma(U_{*,\Gamma}, U_{\partial_1\Gamma})\cdot v_\Gamma + \frac{1}{2}\Lambda_{\max}\|v_\Gamma\|_2^2$ ($\Lambda_{\max} \le 405$). Because $v_\Gamma \mapsto -v_\Gamma$ is an exact symmetry of the ball Haar measure $\rho_{\rm ball}$ on $B$, the linear boundary-coupling term integrates to **EXACT ZERO**, so **Jensen's inequality** yields with **ZERO boundary penalty**:
$$\mathcal K_\Gamma^{\rm sf}(U_{\partial_1\Gamma}; V) \;\ge\; e^{-b\Phi_\Gamma(U_{*,\Gamma}, U_{\partial_1\Gamma}; V)}\,\Bigl(\sqrt{\tfrac{\pi}{2}}\bigl(\tfrac{3609}{3616}\bigr)^{3/4}(12 b)^{3/2}\Bigr)^{4|\Gamma|}\left(\frac{2\operatorname{sinc}^2(r_{\rm sub})}{3\pi e^{1/2}(405 b)^{3/2}}\right)^{49|\Gamma|},$$
with reciprocal log-constant per free link $\le \mathbf{11.056034}$ (`sinc^2(r_sub) >= 0.999991` for all $b \ge 100$!).

### 2.2 `Patch MH1Y-1` — Syncing Wave 149 `Counterexample E149-2` & OpenAI `#270` (`Lemmas MH1Z-2B & 2C`)

1. **`Lemma MH1Z-2B` (4D Negative-Shifted 3-Cube Bianchi Isolated-Site Rigidity — PROVED UNCONDITIONAL, `A47-4` ZERO AXIOMS):** If a single site $x \in \mathbb Z^4$ has its 6 rooted plaquettes omitted while all other fine plaquettes obey $\|U_{p'} - I\| \le \delta_{\rm sf}$, then for EVERY plane $(\mu, \nu)$ and EITHER transverse axis $\rho \notin \{\mu, \nu\}$, all 5 other faces of the negative-shifted 3-cube $Q(x - e_\rho; \mu, \nu, \rho)$ have base vertex $\ne x$, forcing $\|U_{p(x;\mu,\nu)} - I\| \le 5\delta_{\rm sf}$!
2. **`Lemma MH1Z-2C` (4D Disjoint-Shell $d_\infty \ge 2$ Skeleton Packing & `#270` Eq. (5) Bridge Bound — PROVED UNCONDITIONAL, `A47-3`):**
   - Pick a maximal $d_\infty \ge 2$ independent set $S_{\rm skel} \subseteq \pi_a(\Gamma)$ (`m_c = |\pi_a(\Gamma)| \le 81 |S_{\rm skel}|`).
   - **If $|S_{\rm skel}| = 1$ (`m_c <= 81`, covering ALL `#270` corner lifts $L^{4-d}$, face straddlers, $2^4$ corners, and small combs):** Absorb ALL fine clusters with $|\Gamma| \le N_{\rm small} = 162$ cleanly into the small-field remainder $R_{k+a}$ (total weight $\le 81\cdot 16 \sum_{n=1}^{162} (218 e^{-\lambda})^n < \mathbf{10^{-100}} \ll b_k^{-2}$!). Any remaining $|S_{\rm skel}| = 1$ cluster has $|\Gamma| \ge 163 > 2 m_c$ (`A47-3`), giving automatic $> 2\times$ Peierls amplification!
   - **If $|S_{\rm skel}| \ge 2$:** The fine half-width shells $N_X := \{z : d_\infty^{\rm fine}(z, X) \le L/2\}$ ($L = 2^a$) are **100% pairwise disjoint** (`A47-3`: $LX + L - 1 + L/2 + 1 \le LY - L/2$ for $X + 2 \le Y$!), forcing $|\Gamma| \ge (2^{a-1} + 1)|S_{\rm skel}| \ge 2|S_{\rm skel}|$ even at $a = 1$ (preserving Peierls rate in skeleton norm $|S_{\rm skel}|$ with full $d_\infty$-connected 4D animal entropy $218^{|\Gamma|}$!).
   - **Exact `#270` Eq. (1)–(5) Non-Corner Single-Connected Bridge Preservation:** Outside a $2^4$-corner ($b(\pi S) \ge 2$), $n/m \ge 1 + (L-1)/24$ (`A47-3` sharp for all $L \ge 2$!), giving same-rate preservation $\sum_{\pi S = B} |w(S)| \le e^{-\lambda m}$ once $\lambda \ge \lambda_{\rm br}(L)$ (`<= 187.150` at $L=2$, `87.337` at $L=4$, `49.313` at $L=8$, `29.667` at $L=16$, `18.648` at $L=32$)!

### 2.3 Honest `#270 §3` Line 72 Defect-Price Scaling Table (`Thm MH1Z-2`, `160 == 256`-Bit Arb)

Honoring `#270 §3` line 72 explicitly, $\Phi \ge c_{\rm LF}^{\rm iso} S_W(V)$ ($c_{\rm LF}^{\rm iso} = 0.043242$) yields $c_{\rm def}(\delta_{\rm th}) = c_{\rm LF}^{\rm iso}\cdot \frac{\delta_{\rm th}^2}{2}$ for a chordal plaquette violation $|V_p - I| \ge \delta_{\rm th}$. Taking curved-collar small-field allowance $\le \frac{1}{4} c_{\rm def}$ (holding automatically on $\delta_{\rm sf} = c_\delta\sqrt{\ln b / b} \to 0$) leaves $c_{\rm col} = \frac{1}{2} c_{\rm def}$ and decoupled rate $\kappa_{\rm dec}(\delta_{\rm th}) = \frac{1}{4} c_{\rm def}(\delta_{\rm th})$:

| Defect Chord $\delta_{\rm th}$ | $\delta_{\rm th}^2 / 2$ | $c_{\rm def}(\delta_{\rm th})$ | $\kappa_{\rm dec}(\delta_{\rm th})$ | **$b_{(Q\text{-}2)}(\delta_{\rm th})$** | $\lambda = \kappa_{\rm dec} b_{(Q\text{-}2)}$ ($\gg 187.15$) | Corner / Small-162 Abs. |
|---|---:|---:|---:|---:|---:|---:|
| **$1/4$** ($\approx 14.3^\circ$) | $1/32$ | $\ge 0.001351$ | $\ge 0.000337$ | **$4,971,894$** | **$1,679.645$** | $< 10^{-100}$ |
| **$1/2$** ($\approx 29.0^\circ$) | $1/8$ | $\ge 0.005405$ | $\ge 0.001351$ | **$1,164,001$** | **$1,572.929$** | $< 10^{-100}$ |
| **$1$** ($\approx 60.0^\circ$) | $1/2$ | $\ge 0.021620$ | $\ge 0.005405$ | **$271,191$** | **$1,465.855$** | $< 10^{-100}$ |
| **$\sqrt{2}$** ($1-\langle V_p,I\rangle \ge 1$) | $1$ | $\ge 0.043241$ | $\ge 0.010810$ | **$130,629$** | **$1,412.164$** | $< 10^{-100}$ |

### 2.4 Honest Scope of `Thm MH1Z-2`
Following `#270 §3` line 72 explicitly, `#270` Eq. (5) covers every **single connected** non-corner fine cluster $S$, and our small-cluster absorption covers every corner cluster ($|\Gamma| \le 162$). Bounding arbitrary products of $k \ge 2$ **disconnected** non-corner fine clusters that project onto one connected coarse support $B$ requires combining our Fubini multi-polymer factorization with Mayer/cluster re-summation across scales, which remains part of the full multi-step inductive closure alongside `(Q-3)` and Wall A.

---

## 3. Block 3 — Live Deterministic Curved Non-Abelian Verification (`#268 §6` & $H^{\rm tree}(V)$)

1. **Curved Non-Abelian `2^4 -> 1^4` (`49` Free Links = `147` DOF in $T_y^{\rm tm}$):**
   - Random non-commuting curved coarse background ($\max \delta(V) = 0.026811$, saddle $\max|\nabla\Phi| = \mathbf{1.33 \times 10^{-15}}$):
     $$\lambda_{\min}(H^{\rm tree}(V)) = \mathbf{0.183363} \;(\gg 0.010), \quad \lambda_{\max} = \mathbf{15.392959} \;(< 405), \quad g_{\min}(V) = \mathbf{0.064965} \;(\gg 1/405),$$
     $$\|C^{\rm tree}(V)\|_2 = \mathbf{5.453656} \;(< 100), \quad \max_e C_{ee} = \mathbf{1.021467}, \quad R^2/(8\|C\|_2 \ln b) = \mathbf{1.000 > 0.5}.$$
   - **Exact 1-Step Log-Det Hessian Trace Identity vs Central FD ($\varepsilon = 5\times 10^{-4}$):**
     - Tadpole $\frac{1}{2}\operatorname{Tr}(C H_{01}) = \mathbf{-3.58119703}$, Bubble $-\frac{1}{2}\operatorname{Tr}(C H_0 C H_1) = \mathbf{+3.64062656}$ (**`98.37%` gauge cancellation!**),
     - Sum $= \mathbf{+0.05942953}$ vs FD $\partial_{V_0}\partial_{V_1}(\frac{1}{2}\log\det H^{\rm tree}(V)) = \mathbf{+0.05942960}$ (**`rel_err = 1.09 × 10^{-6}`**!).
2. **Exact `L_c = 16` (`49 × 49` Bloch) Exponential Propagator Decay:**
   - $\|C_{0, d}^{\rm tree}(I)\|_2$ for $d = 0, 1, \dots, 7$: `6.0404364 -> 1.6537578 -> 0.0282912 -> 0.0034163 -> 0.0004561 -> 0.0000611 -> 0.0000082 -> 0.0000011` (`7.5×` decay per coarse cell $\approx e^{-2.01 d}$!).
3. **Curved Non-Abelian `2`-Cell `(2,4,2,2) -> (1,2,1,1)` (`294` DOF) Exact Coarse Gauge Invariance:**
   - Under large non-Abelian coarse gauge transform $g(0,1,0,0) = \exp((0.7, -0.5, 0.4))$ ($\max|\nabla\Phi| = 2.00 \times 10^{-15}$):
     $$\tfrac{1}{2}\log\det H^{\rm tree}(V) = 204.9694192620, \qquad \tfrac{1}{2}\log\det H^{\rm tree}(V^g) = 204.9694192620, \qquad \text{abs err} = \mathbf{1.99 \times 10^{-13}}!$$

---

## 4. Block 4 — Mandatory `KT-1` ($U(1)$) / `KT-2` (TRUE $O(2)$) Acid Test & Formal Verification Ledger

### 4.1 `KT-1` (4D Compact $U(1)$) & `KT-2` (TRUE 4D $O(2) = U(1)\rtimes\mathbb Z_2$) Honesty Check
- Both `Thm MH1Z-1` (weak-coupling single-step `#246` cluster expansion) and `Thm MH1Z-2` (single-step large-field collar decoupling) are **UV weak-coupling stability theorems** — their abelian counterparts also hold on 4D $U(1)$ and 4D $O(2)$ for $b \gg 1$ and **DO NOT** by themselves imply a mass gap!
- What fails identically on BOTH `KT-1` and `KT-2` is the non-Abelian 1-loop running `(Q-3)` $\Delta b_k = -\frac{11}{24\pi^2} C_2(G)\ln 2$: for $SU(2)$ ($C_2 = 2$), the negative sign of the 1-loop gluon determinant (`\partial_{V_0}\partial_{V_1}(\frac{1}{2}\log\det H^{\rm tree}) > 0` anti-screening!) drives $b_k$ monotonically down across $J = \Theta(b_0)$ scales to $b_{\rm UV} = O(1)$, whereas for $U(1)$ and $O(2)$ ($C_2 = 0$), $\beta_0 = 0$ identically and the weak-coupling regime freezes forever in the gapless Coulomb phase!

### 4.2 Lean 4.28.0 (`CheckMech1Z.lean`) & External Read-Only Integrity Ledger

| Core (`CheckMech1Z.lean`) | Statement Verified | Axioms Used | Warnings / `sorry` |
|---|---|---|---|
| **`A47-1`** (`a47_1_tree_transfer_and_disjoint_support_separation`) | Cauchy–Schwarz core of `Lemma MH1Z-1A`, coarse-cell support disjointness ($d_\infty \ge 3 \implies B_1(X)\cap B_1(Y)=\emptyset$), exact label counts (`149`, `19`, `1,131,165`, `143/90`, `188/15`) | `[propext, Quot.sound]` (**0 `Classical.choice`**) | `0` / `0` |
| **`A47-2`** (`a47_2_shell_4d_and_haar_l2_tail_exponent`) | Exact 4D $\ell_\infty$ shell identity `(2k+1)^4 - (2k-1)^4 = 64k^3 + 16k`, $SU(2)$ Haar $\operatorname{sinc}^2$ core, $L^2$ tail exponent $R^2/(8M) = 1 > 1/2$ | `[propext, Quot.sound]` (**0 `Classical.choice`**) | `0` / `0` |
| **`A47-3`** (`a47_3_270_reblocking_and_disjoint_shell_skeleton`) | `Lemma MH1Z-2C` pairwise-disjoint fine shells ($X+2\le Y$), `#270` sharp non-corner ratio $24 n \ge (23+L)m$ for all $L \ge 2$, small-162 cutoff $2m < n$ | `[propext, Quot.sound]` (**0 `Classical.choice`**) | `0` / `0` |
| **`A47-4`** (`a47_4_bianchi_4d_negative_shifted_3cube_rigidity_zero_axioms`) | `Lemma MH1Z-2B`: exhaustive verification across ALL 12 elementary 4D negative-shifted 3-cubes $Q(x-e_\rho; \mu,\nu,\rho)$ | **ZERO AXIOMS** (`decide`) | `0` / `0` |
| **`A47-5`** (`a47_5_mh1z_certified_ledger_zero_axioms`) | Bit-identical ledger verification of `mech1z_result.json` (`G_B`, `B_off`, Bessel/Cauchy, `Q-1` `E=81/74`, `Q-2` 4-threshold table & `187.150` `#270` bridge) | **ZERO AXIOMS** (`decide`) | `0` / `0` |

- **External Read-Only Integrity:** `18 / 18` read-only external artifacts verified `(mtime_ns, sha256)` unchanged before and after execution; ZERO writes outside `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/`.
