# Wave 33 — Route C (Outside-the-Box Pillar 4): Light-Cone Anisotropic Ellipsoid `#72`, Zero-$1/\epsilon$-Blowup Two-Stage Continuous-Time `#71` Two-Seam Purity, Exact Local $L^2$/Lipschitz Geometry & Universal Optimal-$c_1^*(d)$ Law of $H_{\rm parent}$, & Honest Single-Scale Feynman–Kac Ceiling

**Date:** 2026-12-24  
**Author:** Agent 3 (Route C — Crossover Chasm, Multiscale Spectral Gap & Strong-to-Weak Band Crossing)  
**Verified Code & Data (strictly inside `route_c_crossover/`):**
- Master 300-bit FLINT Arb + exact `Fraction` verifier: [`verify_wave33_lightcone_ellipsoid_and_l2_parent_bridge.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_wave33_lightcone_ellipsoid_and_l2_parent_bridge.py) (`exit 0`, 300-bit Arb + exact `Fraction`, all assertions passed)
- Certified JSON output: [`wave33_lightcone_ellipsoid_and_l2_parent_bridge_result.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/wave33_lightcone_ellipsoid_and_l2_parent_bridge_result.json)
- Lean 4.28.0 algebraic certificate: [`CheckWave33Algebra.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/CheckWave33Algebra.lean) (`6/6` theorems: `W33-L1`..`W33-L6`, zero `sorry`, zero warnings, strictly `[propext, Classical.choice, Quot.sound]`)
- **Block 0 (`Patch C30-1` cleanly applied & re-certified on disk):** Updated [`verify_wave30_real_axis_cc_and_branch_points.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_wave30_real_axis_cc_and_branch_points.py) (`exit 0` in `5.58 s`, restoring exact $c_{4\rho-2\ell_c} = (35q+28q^8)/18$ on $X_1 X_3$ and adding `assert max(a_rat) <= a_rat[0]`) and [`WAVE30_REAL_AXIS_RECENTERED_COUPLED_CLUSTER_AND_BRANCH_POINTS.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/WAVE30_REAL_AXIS_RECENTERED_COUPLED_CLUSTER_AND_BRANCH_POINTS.md) Table 4 (all 6 other thresholds — including **`b_iso = 1477/10000`** and `tau = 1 -> 1420/10000` — unchanged; `tau = 3/4` shifts by $-10^{-4}$ to **`1304/10000`**).

---

## Executive Summary & Epistemic Ledger

Wave 33 upgrades our Wave 32 continuous-time temporal-gauge bridge (`Thm W32-2B`, $\lambda_{\rm phys} = \gamma_{\rm KS}^2$) onto the **relativistic light cone**, resolves the UV $1/\epsilon$-blowup obstruction of continuous-time `#71` two-seam purity via an exact 3-step heat-kernel buffer, and performs a brutal, 100%-honest $L^2$/sub-Gaussian/optimal-$c_1^*$ audit of perturbing the 3D Greensite parent $H_{\rm parent}(c_1)$ (`Cor W32-1B` through $d \le 2.0496$ & OpenAI `#77` through $d \le 2.82$) to true 3+1D Kogut–Susskind $H_{\rm KS}(d)$:

| Result | Epistemic Tag | Headline Statement |
|---|---|---|
| **Block 0 (`Patch C30-1`)** | **PROVED UNCONDITIONAL** (300-bit Arb, `exit 0` in `5.58 s`) | Route E Wave 54 surgical patch cleanly applied on disk: exact $c_{4\rho-2\ell_c} = (35q+28q^8)/18$ on $X_1 X_3$ and `assert max(a_rat) <= a_rat[0]` re-certify all 7 long-$\tau$ & isotropic 4D pure-Wilson rows (`b_iso = 1477/10000` exact, `tau = 3/4 -> 1304/10000`). |
| **Thm W33-1A** (§1) | **PROVED** (exact rational + 28-basis RR + Lean `W33-L1`, `W33-L2`) | **Exact Light-Cone Anisotropic Ellipsoid `#72` Criterion + All-$\alpha$ `KT-1` Photon Refutation:** Replacing the isotropic ball $B_R$ in `Thm W32-2B(ii)` by the 4D light-cone ellipsoid $t^2/R_t^2 + |x|^2/R_s^2 < 1$ ($R_s = \alpha\sqrt d\, R_t$) eliminates the linear-$d$ blowup completely: $\Gamma_{L_{\rm phys}} \ge \frac23\lambda_*(R_t, R_s) - \frac{4 + 16/\alpha^2}{R_t^2}$ ($\alpha = 2 \implies \frac23\lambda_* - \frac{8}{R_t^2}$, massive Proca passes at **$m R_t > 1.5370$** independent of $d$!). A **single fixed divergence-free polynomial** $\vec A_* = (1-\tilde t^2-|\tilde x|^2)(1-\frac23|\tilde x|^2)(\tilde x_2, -\tilde x_1, 0)$ proves `KT-1` 3+1D $U(1)$ / `KT-2` $O(2)$ fails strictly for **EVERY $\alpha > 0, d > 0$** ($\frac{125}{29} + \frac{665}{29\alpha^2} < 6 + \frac{24}{\alpha^2}$)! On compact $U(1)$, quantized static charges satisfy $E_{\rm flat}^{U(1)}(\mathbf n) \ge \frac{1}{12} = O(1)$ (`W33-L2`), proving the transverse photon IS the genuine slow mode. On frozen-exterior ellipsoids, Route D `Thm W44-2A` BPST sphaleron shell pinning persists with exact half-instanton action ratio $\frac{1}{2}(\alpha + \alpha^{-1})$ ($1$ at $\alpha=1$, $5/4$ at $\alpha=2$). |
| **Thm W33-1B** (§2) | **PROVED** (exact + 300-bit Arb + Lean `W33-L3`) | **Exact Zero-$1/\epsilon$-Blowup Two-Stage Continuous-Time `#71` Two-Seam Purity Criterion (Periodic Torus — Zero Frozen Sphaleron Shell!):** Eliminates the $O(\epsilon^{-3})$ single-slice UV blowup of cutting a continuous-time temporal bond via a two-stage deformation: Stage 1 ($s \in [0,1]$) linearly turns off $d V$ on two $\sigma$-slabs ($\mathcal E_{\rm phys}(H_{\rm seam}) \le 48 d^2 \sigma V$); Stage 2 ($u \in [0,1]$, $\tilde\tau(u) = \frac{\sigma}{3} - \frac{2}{3}\log u$) stretches the center step of the exact 3-step semigroup buffer $e^{-\tau H_0} = e^{-\frac{\sigma}{3} H_0} e^{-\tilde\tau(u) H_0} e^{-\frac{\sigma}{3} H_0}$ to exact rank-1 ($u = 0$), with unit-weight buffer slices at $r \equiv 0, L_t$ contributing **zero** to $J$. Because $p_n = \frac{n(n+2)}{3} \ge \frac83 > 2$ for all $n \ge 2$ (`W33-L3`), all Stage-2 seam constants are $C^2([0,1])$-bounded ($\sigma = 6$: $K_{\min} \ge 0.797828$, $M_0 \le 0.259735$, $M_1 \le 0.329277$, $M_2 \le 0.084404$, buffer BE curvature $\ge 1.350815$!). Certified across 7 $(d, L_t)$ regimes: massive theories pass for $m L_t > C_0\log V + C_1$, while `KT-1` 3+1D $U(1)$ Maxwell fails strictly by **`101×–299×`** on every tested light-cone torus! |
| **Thm W33-2A** (§3.1–3.2) | **PROVED** (exact `Fraction` + 1-cube `dim=91` + Lean `W33-L4`, `W33-L5`, `W33-L6`) | **Exact $\mathbb Z^3$ Local $L^2$/Lipschitz Geometry of $\phi_e = \frac12|\nabla_e V|^2$ & Universal All-Valence Optimal-$c_1^*(d)$ Law:** Exact support `13` links, exact spatial overlap $|N_{\rm ov}(e)| = 63$ (`3.02×` tighter than plaquette-pair decomposition), exact Haar mean $3/2$, variance $19/16$ ($\text{RMS} = \sqrt{19}/4 = 1.089725$, `5.96×` below centered $L^\infty = 13/2$), exact 1-line global gradient-squared supremum $\sup_{(S^3)^5}\sum_{\ell}|\nabla_\ell\phi_e|^2 = \mathbf{112}$ (`W33-L5`), and exact plaquette-valence-independent cancellation (`W33-L6`) yielding the universal optimal parent-coupling law **$6 c_1 + c_1^3 = d$** across 1-plaquette, 1-cube, 2D, and $\mathbb Z^3$! On 1-cube (`dim=91`), optimizing $c_1^*(d) < d/6$ cuts $\|\widetilde W\|_{L^2}$ by **`1.17×`** at `#77`'s $d = 2.82$ ($b_{3D}^*: 0.940 \to 0.879$, gap accuracy `98.01% -> 99.17%`) and **`1.90×`** at $d = 4.0$ ($b_{3D}^*: 1.333 \to 1.126$, gap `85.30% -> 94.89%`). |
| **Obs W33-2B** (§3.3) | **OBSTRUCTION / NO-GO** (300-bit Arb + Lean `W33-L4`) | **Honest Single-Scale Feynman–Kac Ceiling Around $H_{\rm parent}$:** **(i) Herbst sub-Gaussian obstruction:** even with $O(1)$ 3D Bakry–Émery LSI $\rho = \frac{14}{5} - 12 b_{3D}$, $\sqrt{112/\rho} > 13/2 = \|\widetilde\phi_e\|_\infty$ for ALL $b_{3D} > \frac{21}{1690} = 0.012426$ (`W33-L4`; and `10^9×` worse with `#77`'s $\rho = 5.26\times 10^{-19}$!). **(ii) Single-scale KP ceiling:** around `Cor W32-1B` ($\gamma_p = 0.8766$ at `0.4182`), continuous-time KP stops at **$d^* = 0.1684$** ($L^\infty$) and **$0.4112 < 0.4183$** (ideal $L^2$-RMS), and around `#77` ($\gamma_p = 0.060$ at `2.82`) stops at **$0.0441$ / $0.1076$** — **pinpointing the exact `6×` artificial gap loss** (`0.877` unprojected 1-link gap vs true $\mathcal G_3$-invariant 1-plaquette gap `~6.0`, where even single-scale KP reaches **`0.4405 > 0.4183`** in $L^\infty$ and **`1.0758 > 0.728`** in $L^2$-RMS!). |

---

## §1. Block 1A — Exact Light-Cone Anisotropic Ellipsoid `#72` Criterion (`Thm W33-1A`)

### 1.1 Theorem W33-1A (`PROVED`, Exact Rational + 28-Basis RR + Lean `W33-L1`, `W33-L2`)

On the temporal-gauge time-sliced 3+1D $SU(2)$ lattice $\mathcal T_\epsilon = (\epsilon\mathbb Z/L_t\mathbb Z) \times (\mathbb Z/L_s\mathbb Z)^3$ with Wilson-bond action $S_\epsilon^{\rm TG}(U) = \sum_k [-\frac{1}{\epsilon}\sum_e \langle U_{e,k}, U_{e,k+1}\rangle_{\mathbb R^4} - \epsilon d \sum_p X_p(U_k)]$ and physical diffusion generator $L_{\rm phys} = \frac{1}{\epsilon}\sum_{e, k} \nabla_{e, k}^* \nabla_{e, k}$ (Wave 32 `Thm W32-2B`), replace the isotropic 4-ball $B_R$ by the **4D anisotropic space-time ellipsoid** of semi-axes $(R_t, R_s)$ ($L_t > 4 R_t + 8\epsilon$, $L_s > 4 R_s + 8$) with quadratic profile
$$a(t, x) \;:=\; \left(1 - \frac{t^2}{R_t^2} - \frac{|x|^2}{R_s^2}\right)_+, \qquad V \;=\; \frac{\pi^2}{2} R_t R_s^3.$$

1. **Exact Light-Cone Ellipsoid Gap Inequality (`W33-L1`):**
   Under the linear rescaling $(\tilde t, \tilde x) = (t/R_t, x/R_s)$ (Jacobian $R_t R_s^3$), $B = \int a = V/3$, $D = C(0) = V/6$, $\frac{B^2}{V D} = \frac{2}{3}$, and for every displacement $h = (h_t, h_s)$ with ellipsoidal norm $\tilde h^2 := h_t^2/R_t^2 + |h_s|^2/R_s^2$, $D - C(h) \le 2 D \tilde h^2$ and $1 - C(h)/D \ge \frac{2\tilde h^2}{2 + 3\tilde h^2}$. Evaluating the continuous-time mixed-term row sum per link $(e, k)$ — $2$ temporal neighbors ($h_t = \pm\epsilon$, $\|M_{12}\|_{\rm op} \le 1/\epsilon$) giving $\frac{4 D}{R_t^2}$, plus $12$ spatial cofacial neighbors ($\sum |h_s|^2 = 4\cdot 1 + 8\cdot \frac12 = 8$, $\|M\|_{\rm op} \le \epsilon d$) giving $\frac{16 D d}{R_s^2}$ — proves in the $\epsilon \to 0^+$ limit:
   $$\boxed{\Gamma_{L_{\rm phys}} \;\ge\; \frac{2}{3}\,\lambda_*(R_t, R_s) \;-\; \frac{4}{R_t^2} \;-\; \frac{16 d}{R_s^2}, \qquad \gamma_{\rm KS}^{\rm phys}(d) \;\ge\; \sqrt{\big(\Gamma_{L_{\rm phys}}\big)_+}.} \tag{1.1}$$
   Setting the light-cone aspect ratio **$R_s = \alpha\sqrt{d}\, R_t$** ($\alpha > 0$) **eliminates the linear-$d$ blowup completely**:
   $$\Gamma_{L_{\rm phys}} \;\ge\; \frac{2}{3}\,\lambda_*(R_t, \alpha\sqrt d\, R_t) \;-\; \frac{4 + 16/\alpha^2}{R_t^2} \;>\; 0 \quad\Longleftrightarrow\quad \lambda_* \;>\; \frac{6 + 24/\alpha^2}{R_t^2} \qquad \left(\alpha = 2:\; \lambda_* > \frac{12}{R_t^2}\right). \tag{1.2}$$

2. **Exact Single-Polynomial All-$\alpha$ All-$d$ `KT-1` 3+1D $U(1)$ / `KT-2` $O(2)$ Transverse-Photon Refutation (`W33-L1`):**
   On 3+1D $U(1)$ Maxwell in temporal gauge, the physical Langevin Hessian $\mathcal H_{\rm Langevin}^{U(1)} = -\partial_t^2 + d\,\mathrm{curl}^*\mathrm{curl}$ rescales on $E(R_t, \alpha\sqrt d\, R_t)$ to $R_t^{-2}\big(-\partial_{\tilde t}^2 + \alpha^{-2}\mathrm{curl}_{\tilde x}^*\mathrm{curl}_{\tilde x}\big)$ on the unit 4-ball $B_1$. Take the **single fixed explicitly divergence-free ($\nabla_{\tilde x}\cdot\vec A_* \equiv 0$), Dirichlet ($\vec A_*|_{\partial B_1} \equiv 0$) polynomial vector field**:
   $$\vec A_*(\tilde t, \tilde x) \;:=\; \big(1 - \tilde t^2 - |\tilde x|^2\big)\!\left(1 - \frac{2}{3}|\tilde x|^2\right)\,(\tilde x_2,\; -\tilde x_1,\; 0). \tag{1.3}$$
   Exact rational monomial integration (verified by two independent methods — direct gradient energy and IBP $-\Delta_3(f(r) x_2) = -(f_{rr} + \frac{4}{r} f_r) x_2$ — in `verify_wave33` and certified in Lean `W33-L1`) gives:
   $$\lambda_{\rm trans}^{U(1)}(R_t, \alpha\sqrt d\, R_t) \;\le\; \frac{1}{R_t^2}\left(\mathbf{\frac{125}{29} + \frac{665}{29\,\alpha^2}}\right) \;=\; \frac{4.310345 + 22.931034/\alpha^2}{R_t^2} \;<\; \frac{6 + 24/\alpha^2}{R_t^2} \qquad (\forall\,\alpha > 0,\;\forall\,d > 0)!! \tag{1.4}$$
   Thus gapless `KT-1` 3+1D $U(1)$ (and `KT-2` true $O(2)$) fails `Thm W33-1A` **strictly for every aspect ratio $\alpha > 0$ and every coupling $d > 0$**.

3. **Compact-vs-Noncompact Static-Charge Dichotomy (`W33-L2`):**
   On **non-compact** $U(1)$, longitudinal modes $A = \nabla_3\phi$ have continuous charge and Dirichlet gap $\pi^2/(4 R_t^2)$. On **compact** 3+1D $U(1)$ (and compact $SU(2)$), freezing $U_{\rm ext} \equiv I$ at $d \to \infty$ yields the exact flat-connection Hamiltonian $H_{\rm flat}^{U(1)} = -\frac12\sum_{x, y} G_{3D}^{\rm Dir}(x, y)\partial_{\theta_x}\partial_{\theta_y}$ on $(S^1)^{V_{\rm int}}$ with quantized charges $\mathbf n \in \mathbb Z^{V_{\rm int}}\setminus\{0\}$. For any $\mathbf n \neq 0$, picking $x_*$ with $|n_{x_*}| \ge 1$ and solving $-\Delta_3^{\rm Dir}\Phi = \mathbf n$ gives by Cauchy–Schwarz (`W33-L2`):
   $$1 \;\le\; |n_{x_*}|^2 \;=\; \left(\sum_{e \ni x_*} (\nabla_3\Phi)_e\right)^2 \;\le\; 6\sum_e |(\nabla_3\Phi)_e|^2 \;\Longrightarrow\; E_{\rm flat}^{U(1)}(\mathbf n) \;=\; \frac{1}{2}\langle \mathbf n, G_{3D}^{\rm Dir}\mathbf n\rangle \;\ge\; \mathbf{\frac{1}{12}} \;=\; O(1)!! \tag{1.5}$$
   *(Verified on $3^3, 5^3, 7^3$ Dirichlet cubes: min single-charge energy `0.09270..0.09279 > 1/12 = 0.08333`, nn-dipole `0.1604..0.1662 -> 1/6`.)* Consequently, on compact 3+1D $U(1)$ at large $R_t$, static-charge modes are $O(1)$-gapped and the **transverse photon (1.3)–(1.4) IS the genuine slow mode**.

4. **Massive Proca Scale-Free Crossing & Route D `Thm W44-2A` BPST Sphaleron Persistence (`W33-L2`):**
   - For a massive 3+1D Proca field ($\lambda_*^{\rm Proca} = m^2 + \lambda_{\rm trans}(\alpha)/R_t^2$), `Thm W33-1A` fires as soon as $m R_t > \sqrt{6 + 24/\alpha^2 - \lambda_{\rm trans}(\alpha)}$ — **`1.5370`** at $\alpha = 2$ (and optimal **`1.5215`** near $\alpha = 3$), **100% independent of $d$** (slashing Wave 32's isotropic-ball $m R > \sqrt{6 + 24 d} \sim 4.90\sqrt d$ blowup to $O(1)$!).
   - **Honest Sphaleron-Boundary Comparison with Route D `Thm W44-2A`:** Rescaling to continuum Euclidean time $\tau_{\rm cont} = \sqrt d\, t$ maps $E(R_t, \alpha\sqrt d\, R_t)$ to the relativistic 4-ellipsoid of semi-axes $(R_{\rm phys}, \alpha R_{\rm phys})$. By exact self-duality $|F_{0i}|^2 = |F_{jk}|^2$ of the unit-ball BPST half-instanton, the ellipsoid-adapted $Q = \pm \frac12$ half-instanton double well $M_\pm$ has exact action ratio (`W33-L2`):
     $$\frac{S_{\rm half}(\alpha)}{S_{\rm half}(1)} \;=\; \frac{1}{2}\left(\alpha + \frac{1}{\alpha}\right) \;\ge\; 1 \qquad \left(\alpha = 1 \to 1,\quad \alpha = 2 \to \frac{5}{4} = 1.25\right). \tag{1.6}$$
     At $\alpha = 1$, $E(R_t, \sqrt d\, R_t)$ IS the exact round Euclidean 4-ball of Route D `Thm W44-2A`, confirming that frozen-exterior sphaleron shell pinning ($S_{\rm inst}/(2\kappa_{\rm AF} b_{\rm Ham}) = 11/3$) persists on physical-scale frozen ellipsoids — motivating our periodic-torus `Thm W33-1B` below!

#### Table 1.1 — Exact 28-Basis Transverse-Photon Eigenvalues, Massive Proca Threshold, & BPST Ratio Across $\alpha$ (`verify_wave33.json`)

| $\alpha = R_s/(\sqrt d\,R_t)$ | Threshold $6 + 24/\alpha^2$ | Exact $\lambda_{\rm trans}^{\rm RR28}$ (`KT-1` photon) | Closed-form $\vec A_*$ $\frac{125}{29} + \frac{665}{29\alpha^2}$ | Ratio $\lambda_{\rm trans}/\text{Thr}$ | Massive Proca $m R_t^{\rm crit}$ | BPST $S_{\rm half}(\alpha)/S_{\rm half}(1)$ |
|---:|---:|---:|---:|---:|---:|---:|
| `0.25` | `390.000` | `341.989441` | `371.206897` | `0.876896` | `6.9290` | `2.1250` |
| `0.50` | `102.000` | `90.948823` | `96.034483` | `0.891655` | `3.3243` | `1.2500` |
| **`1.00`** | **`30.000`** | **`26.374616`** ($= j_{2,1}^2$!) | `27.241379` | `0.879154` | `1.9040` | **`1.0000`** (exact `Thm W44-2A`) |
| `1.50` | `16.667` | `14.051205` | `14.501916` | `0.843072` | `1.6172` | `1.0833` |
| **`2.00`** | **`12.000`** | **`9.637696`** | **`10.043103`** | `0.803141` | **`1.5370`** | **`1.2500`** ($= 5/4$) |
| `3.00` | `8.667` | `6.351653` | `6.858238` | `0.732883` | `1.5215` | `1.6667` |
| `5.00` | `6.960` | `4.444727` | `5.227586` | `0.638610` | `1.5860` | `2.6000` |
| `10.00` | `6.240` | `3.346748` | `4.539655` | `0.536338` | `1.7010` | `5.0500` |

*(Cross-check at $\alpha = 1$: 28-basis RR reproduces BOTH exact 4D unit-ball Bessel zeros to 10 digits: scalar $j_{1,1}^2 = 14.6819706421$ and toroidal $\ell=1$ $j_{2,1}^2 = 26.3746164272$.)*

---

## §2. Block 1B — Exact Zero-$1/\epsilon$-Blowup Two-Stage Continuous-Time `#71` Two-Seam Purity Criterion (`Thm W33-1B`)

Cutting a single temporal bond of coupling $1/\epsilon$ on the time-sliced circle $\mathbb R/(2 L_t\mathbb Z) \times \mathbb T_{L_s}^3$ produces an $O(\epsilon^{-3})$ UV blowup in $\mathcal E_{\rm phys}(H_0)$ as $\epsilon \to 0^+$. We eliminate this UV obstruction completely via a **two-stage deformation** with a **3-step heat-kernel buffer** on the periodic torus (zero frozen exterior $\implies$ zero sphaleron-shell pinning!):

### 2.1 Theorem W33-1B (`PROVED`, Exact + 300-Bit FLINT Arb + Lean `W33-L3`)

Fix a spatial 3-torus $\mathbb T_{L_s}^3$ ($V = L_s^3$), bulk duration $L_t > 0$, and seam buffer duration $\sigma > 0$ (explicitly certified at $\sigma = 6$). Let $z_{\rm KS}(T) := \operatorname{Tr}_{\mathcal H_{\rm phys}}(e^{-T H_{\rm KS}}) / e^{-T E_0}$ be the exact continuous-time 3+1D Kogut–Susskind partition ratio on $\mathcal H_{\rm phys} = L^2(\mathcal Q_3)$.

1. **Exact Two-Stage Deformation to Rank-1 (`W33-L3`):**
   - **Stage 1 ($s \in [0, 1]$):** On a periodic time circle of length $2(L_t + \sigma)$, linearly scale the spatial magnetic coupling $d \mapsto s d$ inside two opposite $\sigma$-slabs: $M_s^{(1)} = e^{-\frac{L_t}{2} H_{\rm KS}} e^{-\sigma(H_0 - s d V)} e^{-\frac{L_t}{2} H_{\rm KS}}$. At $s = 1$, $e_1^{(1)} = e^{-(L_t+\sigma) H_{\rm KS}}/\sqrt{Z_{\rm KS}(2(L_t+\sigma))}$. The seam observable $H_{\rm seam}^{(0)} = d\int_0^\sigma \sum_p X_p(U(t))\,dt$ satisfies (uniformly as $\epsilon \to 0^+$):
     $$\int_0^1 \operatorname{Var}_s(H_{\rm seam}^{(0)})\, ds \;\le\; 6 d \sigma V, \qquad \mathcal E_{\rm phys}(H_{\rm seam}^{(0)}) \;\le\; \mathbf{48\, d^2 \sigma V}. \tag{2.1}$$
   - **Stage 2 ($u \in [0, 1]$, $\tau(u) = \sigma - \frac{2}{3}\log u \in [\sigma, \infty]$):** Deform $M_u^{(2)} = e^{-\frac{L_t}{2} H_{\rm KS}} e^{-\tau(u) H_0} e^{-\frac{L_t}{2} H_{\rm KS}}$ from $e_1^{(2)} = e_0^{(1)}$ to the **exact rank-1 projection** $e_0^{(2)} = \frac{e^{-L_t H_{\rm KS}/2}|\mathbf 1\rangle\langle\mathbf 1|e^{-L_t H_{\rm KS}/2}}{\|e^{-L_t H_{\rm KS}/2}\mathbf 1\|^2}$. Insert the **exact 3-step semigroup buffer**
     $$e^{-\tau(u) H_0} \;=\; e^{-\frac{\sigma}{3} H_0}\, e^{-\tilde\tau(u) H_0}\, e^{-\frac{\sigma}{3} H_0}, \qquad \tilde\tau(u) \;:=\; \frac{\sigma}{3} - \frac{2}{3}\log u \;\ge\; \frac{\sigma}{3}, \tag{2.2}$$
     represented by two intermediate unit-weight ($w = 1$) 3D link slices $V^{(0)}, W^{(0)}$ inside Seam 0 (and $V^{(1)}, W^{(1)}$ inside Seam 1) with center log-kernel $\Phi_u^{(0)} = \sum_e \log K_{\tilde\tau(u)}((V_e^{(0)})^\dagger W_e^{(0)})$ and observable $H_u^{(0)} = \partial_u \Phi_u^{(0)} = \sum_e h_u((V_e^{(0)})^\dagger W_e^{(0)})$. Because $K_{\tilde\tau(u)}(\theta) = 1 + \sum_{n \ge 1}(n+1)(q_0 u)^{p_n}\chi_{n/2}(\theta)$ ($q_0 = e^{-\sigma/2}$) has exact exponent $p_1 = 1$ and $p_n = \frac{n(n+2)}{3} \ge \frac{8}{3} > 2$ for ALL $n \ge 2$ (`W33-L3`), $h_u(\theta), \partial_\theta h_u(\theta), \partial_u h_u(\theta)$ are **uniformly bounded on $[0, 1] \times [0, \pi]$** by constants $M_0(\sigma), M_1(\sigma), M_2(\sigma)$ (100% independent of $\epsilon$!). By the exact telescoping identity $\frac{d}{du}\mathbb E_u[H_u^{(0)}] = \operatorname{Var}_u(H_u^{(0)}) + C_u^{(2)} + \mathbb E_u[\partial_u^2\Phi_u^{(0)}]$ with $C_u^{(2)} \ge 0$:
     $$\int_0^1 \operatorname{Var}_u(H_u^{(0)})\, du \;\le\; 3 V\big(2 M_0(\sigma) + M_2(\sigma)\big), \qquad \mathcal E_{\rm phys}(H_u^{(0)}) \;\le\; 6 V\, M_1(\sigma)^2. \tag{2.3}$$
   - **Zero-Interference Weighted Witten Laplacian:** Equip bulk slices with weight $w = 1/\epsilon$ and buffer slices $V, W$ with weight $w = 1$. Then $L_{\rm phys} = \sum_i w_i \nabla_i^*\nabla_i$ is the exact 0-form Witten Laplacian of $M = \prod_i (S^3, w_i^{-1} g_{S^3})$, so its 1-form intertwiner $A_{\rm phys} = d_g d_g^* + d_g^* d_g \succeq 0$ unconditionally! Assigning coordinate $r \equiv 0$ on ALL slices of Seam 0 (including buffer & boundary slices), $r \equiv L_t$ on ALL slices of Seam 1, and linear $r(t) \in [0, L_t]$ inside both bulk blocks makes EVERY seam-to-bulk bond have $r_i = r_j$ — canceling identically out of `#71` §2 Eq. (3) and leaving the exact continuous-time propagation constant $\lim_{\epsilon\to 0^+} J_{\rm phys}(\epsilon)(\cosh(\mu\epsilon) - 1) = \mu^2$!

2. **Exact Continuous-Time Two-Seam Purity Bound (`W33-L3`, 300-Bit Arb at $\sigma = 6$):**
   Combining Stages 1–2 via $(a + b)^2 \le 2(a^2 + b^2)$ yields, for every $\lambda > 0$, $Q > \lambda$, $\mu \in (0, \sqrt{Q - \lambda})$, $\delta = Q - \lambda - \mu^2 > 0$, integer $k \ge 0$, $y \ge 1$ with $P = \mu L_t - k y \ge 0$:
   $$\boxed{1 - \frac{1}{z_{\rm KS}\big(2(L_t + \sigma)\big)} \;\le\; \frac{W_\lambda^{(1)} + W_\lambda^{(2)}}{2} \;+\; \frac{2 V\Big[\big(6 d\sigma + 6 M_0(\sigma) + 3 M_2(\sigma)\big) + \big(48 d^2\sigma + 6 M_1(\sigma)^2\big) C_{\rm arc}^{\rm phys}\Big]}{\Phi_{\rm phys}(\lambda)},} \tag{2.4}$$
   where $C_{\rm arc}^{\rm phys} = \frac{2 Q}{(Q-\lambda)\delta y^k}$ and $\Phi_{\rm phys}(\lambda) = (1 + \lambda/Q)\cosh(P\sqrt{\lambda/Q})(\frac{\sinh(y\sqrt{\lambda/Q})}{y\sqrt{\lambda/Q}})^k$. At $\sigma = 6$ ($q_0 = e^{-3}$), 300-bit FLINT Arb certifies uniformly over ALL $(u, \theta) \in [0, 1] \times [0, \pi]$ (exact finite sum $n \le 16$ + geometric tail):
   $$K_{\min} \ge 0.797828,\quad M_0(6) \le 0.259735,\quad M_1(6) \le 0.329277,\quad M_2(6) \le 0.084404,\quad \rho_{\rm BE}^{\rm buf} = 2 - 2\sup|\operatorname{Hess}\log K_2| \ge \mathbf{1.350815} > 0. \tag{2.5}$$
   *(Honest Volume-Lift Distinction: On a fixed spatial 3-torus $\mathbb T_{L_s}^3$, $1 - 1/z_{\rm KS}(T) \le \eta < 1$ immediately implies the finite-box gap $\gamma_{\rm KS}(L_s) \ge \frac{1}{T}\log\frac{1-\eta}{\eta} > 0$; upgrading to all larger spatial cubes $M \ge 4 L_s$ via `WILSON_SPARSE_PURITY` uses equal-axis transfer symmetry, so isotropic discrete time `#71` §5 or anisotropic spatial RP matching $L_s \sim \sqrt d\, L_t$ is required for the infinite-volume lift.)*

#### Table 2.1 — Certified 300-Bit Arb `Thm W33-1B` Threshold ($B_{\rm cont} \le \eta_{11} = 1 - e^{-h_2(11)/2}$, $Q=16\lambda, k=2, y=2$) vs `KT-1` 3+1D $U(1)$ Maxwell on Light-Cone Torus $L_s = \lceil 4\sqrt d\, L_t\rceil$ (`verify_wave33.json`)

| $d$ | $L_t$ | $L_s = \lceil 4\sqrt d\,L_t\rceil$ | $\lambda_{\rm crit}$ (upper) | $\sqrt{\lambda_{\rm crit}}\, L_t$ | `KT-1` $U(1)$ $\lambda_{\rm sym}^{U(1)}$ | `KT-1` $\sqrt{\lambda_{\rm sym}^{U(1)}}\, L_t$ | Ratio $\lambda_{\rm crit}/\lambda_{\rm sym}^{U(1)}$ | `KT-1` Verdict |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `0.5` | `20` | `57` | `2.449781` | `31.30` | `0.024277` | `3.1162` | **`100.91×`** | **FAILS STRICTLY** |
| `1.0` | `20` | `80` | `2.787414` | `33.39` | `0.024661` | `3.1408` | **`113.03×`** | **FAILS STRICTLY** |
| `1.0` | `50` | `200` | `0.564372` | `37.56` | `0.003948` | `3.1415` | **`142.97×`** | **FAILS STRICTLY** |
| `2.0` | `50` | `283` | `0.639334` | `39.98` | `0.003943` | `3.1398` | **`162.13×`** | **FAILS STRICTLY** |
| `2.0` | `100` | `566` | `0.189086` | `43.48` | `0.000986` | `3.1398` | **`191.80×`** | **FAILS STRICTLY** |
| `4.0` | `100` | `800` | `0.211435` | `45.98` | `0.000987` | `3.1416` | **`214.23×`** | **FAILS STRICTLY** |
| `4.0` | `500` | `4000` | `0.011815` | `54.35` | `0.000039` | `3.1416` | **`299.28×`** | **FAILS STRICTLY** |

*(For any massive theory with $\lambda_{\rm phys} = m^2 > 0$, $\sqrt{\lambda_{\rm phys}}\,L_t = m L_t$ grows linearly while $\sqrt{\lambda_{\rm crit}}\,L_t = O(\log V)$ grows only logarithmically — crossing cleanly at $m L_t \approx 31\text{–}55$, with ZERO frozen boundary and ZERO BPST sphaleron shell!)*

---

## §3. Block 2 — Exact Local $L^2$/Lipschitz Geometry of $H_{\rm parent}(c_1)$, Universal Optimal-$c_1^*(d)$ Law, 1-Cube Benchmark through `d = 4.0`, & Honest Single-Scale Feynman–Kac Ceiling

For the 3D Greensite parent $H_{\rm parent}(c_1) = H_0 - 6 c_1 V + \frac{c_1^2}{2}\Gamma(V, V)$ (vacuum $\Psi_0(c_1) \propto e^{c_1 V}$, $\nu_{c_1} \propto e^{2 c_1 V}\,dU$, $b_{3D} = 2 c_1$), the exact perturbation to true 3+1D Kogut–Susskind $H_{\rm KS}(d) = H_0 - d V$ is $H_{\rm parent}(c_1) - H_{\rm KS}(d) = \sum_{e \in E_3} W_e(c_1; d)$, where
$$W_e(c_1; d) \;=\; (d - 6 c_1)\, V_e + c_1^2\,\phi_e, \qquad V_e \;:=\; \frac{1}{4}\sum_{p \ni e} X_p, \qquad \phi_e(U) \;:=\; \frac{1}{2}|\nabla_e V|^2 \;=\; \frac{1}{2}\Big(|\Sigma_e|^2 - \langle U_e, \Sigma_e\rangle_{\mathbb R^4}^2\Big) \in [0, 8]. \tag{3.1}$$

### 3.1 Theorem W33-2A (`PROVED`, Exact `Fraction` + Lean `W33-L4`, `W33-L5`, `W33-L6`)

1. **Exact $\mathbb Z^3$ Support, Overlap, Haar Moments, & 1-Line Global Lipschitz Supremum `112` (`W33-L4`, `W33-L5`):**
   - $|\operatorname{supp}(\phi_e)| = \mathbf{13}$ links ($e$ + 12 cofacial links), exact spatial overlap neighborhood $|N_{\rm ov}(e)| = \mathbf{63}$ edges (`3.02×` tighter than decomposing $|\nabla_e V|^2$ into $4$ single-plaquette and $6$ adjacent-pair terms!).
   - Under Haar $\mu_0$ on $\mathbb Z^3$: $\mathbb E_{\mu_0}[\phi_e] = \mathbf{\frac{3}{2}}$, $\mathbb E_{\mu_0}[\phi_e^2] = \frac{55}{16}$, **$\operatorname{Var}_{\mu_0}(\phi_e) = \frac{19}{16} = 1.1875$** ($\text{RMS} = \frac{\sqrt{19}}{4} = 1.089725$, `5.96×` smaller than centered $L^\infty$ norm $\|\phi_e - \frac32\|_\infty = \mathbf{\frac{13}{2}} = 6.5$).
   - **Exact Global Gradient-Squared Supremum (`W33-L5`):** Writing $R = |\Sigma_e| \le 4$, $y = |\Sigma_{e,\perp}|^2 \in [0, R^2]$, and $c_k = \langle \Sigma_{e,\perp}, S_k\rangle$ ($\sum_{k=1}^4 c_k = y \implies \sum_{k=1}^4 c_k^2 \ge y^2/4$ by Cauchy–Schwarz), across all 13 links:
     $$\sum_{\ell \in \operatorname{supp}(\phi_e)} |\nabla_\ell \phi_e|^2 \;=\; (R^2 - y) y + 3\sum_{k=1}^4 (y - c_k^2) \;\le\; (R^2 + 12) y - \frac{7}{4} y^2 \;\le\; \mathbf{112 - \frac{7}{4}(y - 8)^2 \;\le\; 112} \tag{3.2}$$
     (exact global maximum `112.0000000000` attained when all 4 staples align and $\theta_e = \pi/4$; $\|\nabla\phi_e\|_2 \le 4\sqrt 7 = 10.583005$).

2. **Exact Universal All-Valence Optimal-$c_1^*(d)$ Law (`W33-L6`):**
   Because every plaquette $q \notin \{p \ni e\}$ has $\ge 1$ link outside $\operatorname{supp}(\phi_e)$, its Haar integral against $(V_e, \phi_e)$ vanishes identically at $O(c_1)$. On ANY lattice where every edge meets $m$ plaquettes ($m = 1$ 1-plaquette, $m = 2$ 1-cube/2D, $m = 4$ $\mathbb Z^3$), $\mathbb E[R^2] = m$, $\mathbb E[R^4] = \frac{m(3m-1)}{2}$, so the $3 m^2$ terms cancel **identically for all $m \ge 1$** (`W33-L6`):
   $$\mathbb E_{\mu_0}\!\left[\left(\sum_{k=1}^m X_k\right)^2\left(\phi_e - \frac{3m}{8}\right)\right] \;=\; \frac{1}{16}\cdot\frac{m(3m-1)}{2} - \frac{3 m^2}{32} \;=\; -\frac{m}{32} \quad\Longrightarrow\quad \frac{\operatorname{Cov}_{\nu_{c_1}}(V_e, \phi_e)}{\operatorname{Var}_{\nu_{c_1}}(V_e)} \;=\; -c_1 + O(c_1^3). \tag{3.3}$$
   Minimizing $\operatorname{Var}_{\nu_{c_1}}\!\big((d - 6 c_1) V_e + c_1^2 \phi_e\big)$ yields the **plaquette-valence-independent optimal coupling law**:
   $$\boxed{6 c_1 + c_1^3 \;=\; d \quad\Longleftrightarrow\quad c_1^*(d) \;=\; \frac{d}{6}\left(1 - \frac{d^2}{216} + O(d^4)\right) \;<\; \frac{d}{6}.} \tag{3.4}$$
   Shifting $c_1^*(d) < d/6$ **simultaneously** lowers the 3D parent coupling $b_{3D}^* = 2 c_1^*(d)$ (extending the $d$-reach of both `Cor W32-1B` and `#77`!) AND slashes the $L^2(\nu_{c_1})$ perturbation norm $\|\widetilde W\|_{L^2}$.

#### Table 3.1 — Exact 1-Cube (`dim = 91`) `H_parent(c_1)` vs `H_KS(d)` Through `d = 4.0` (Including `#77` Endpoint `d = 2.82`) (`verify_wave33.json`)

| $d$ | True `gap_KS` | Std $c_1 = d/6$ ($b_{3D}$) | Std `gap_p` (% KS) | Std $\|\widetilde W\|_2$ | **Opt $c_1^*$ ($b_{3D}^*$)** | Cubic law $c_1^{\rm cub}$ | **Opt `gap_p` (% KS)** | **Opt $\|\widetilde W\|_2$ (Cut)** |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0.418` | `6.001488` | `0.0697` (`0.1393`) | `5.99918` (`99.96%`) | `0.009412` | `0.0696` (`0.1391`) | `0.0696` | `5.99919` (`99.96%`) | `0.009381` (`1.00×`) |
| `0.728` | `6.002219` | `0.1213` (`0.2427`) | `5.99593` (`99.90%`) | `0.028631` | `0.1208` (`0.2416`) | `0.1210` | `5.99599` (`99.90%`) | `0.028354` (`1.01×`) |
| `1.000` | `5.998804` | `0.1667` (`0.3333`) | `5.98848` (`99.83%`) | `0.054241` | `0.1653` (`0.3306`) | `0.1659` | `5.98879` (`99.83%`) | `0.053272` (`1.02×`) |
| `2.000` | `5.902424` | `0.3333` (`0.6667`) | `5.87446` (`99.53%`) | `0.224988` | `0.3229` (`0.6457`) | `0.3275` | `5.88710` (`99.74%`) | `0.209959` (`1.07×`) |
| **`2.820`** (`#77`) | `5.746552` | `0.4700` (`0.9400`) | `5.63227` (`98.01%`) | `0.496376` | **`0.4397` (`0.8793`)** | `0.4544` | **`5.69890` (`99.17%`)** | **`0.424173` (`1.17×`)** |
| **`4.000`** | `5.653134` | `0.6667` (`1.3333`) | `4.82228` (`85.30%`) | `1.815279` | **`0.5628` (`1.1257`)** | `0.6258` | **`5.36421` (`94.89%`)** | **`0.954137` (`1.90×`)** |

---

### 3.2 Observation W33-2B (`OBSTRUCTION / NO-GO`, 300-Bit Arb + Lean `W33-L4`) — Honest Single-Scale Feynman–Kac Ceiling Around $H_{\rm parent}$

Does replacing crude $L^\infty$ by $L^2$/Herbst sub-Gaussian concentration in a single-scale space-time Feynman–Kac expansion around `Cor W32-1B` or OpenAI `#77` break past `d = 0.4183` on true 3+1D $H_{\rm KS}(d)$? **HONEST VERDICT: NO — and we prove the EXACT two bottlenecks:**

1. **Exact Herbst Sub-Gaussian Obstruction (`W33-L4`):**
   Because $\phi_e$ is a bounded function of 13 links with $\|\widetilde\phi_e\|_\infty = \frac{13}{2}$ and Lipschitz constant $\|\nabla\phi_e\|_2 = \sqrt{112}$, Herbst concentration ($\sigma_{\rm Herbst} = \sqrt{112/\rho_{\rm LSI}}$) is **strictly worse than the trivial $L^\infty$ bound $\frac{13}{2}$** whenever $\rho_{\rm LSI} < \frac{448}{169} = 2.6509$. Even using direct $O(1)$ 3D Bakry–Émery LSI $\rho_{\rm BE}^{\rm 3D} = \frac{14}{5} - 12 b_{3D}$ (`Thm W31-1A`), this fails for **ALL $b_{3D} > \frac{21}{1690} = 0.012426$** (`d > 0.0373`), and for slab-induction LSI (`Cor W32-1B` $\rho \sim 10^{-141320}$ at `0.4182`, `#77` $\rho = 5.26\times 10^{-19}$ at `2.82`) Herbst is $10^{9}\text{–}10^{70660}\times$ worse than $L^\infty$!
2. **Exact Continuous-Time Kotecký–Preiss Ceiling & the `6×` Unprojected-vs-Gauge-Invariant Gap Loss:**
   With exact spatial overlap $|N_{\rm ov}(e)| = 63$, continuous-time Dyson–KP convergence $e \cdot 63 \cdot \frac{d^2}{36} \cdot \|\widetilde\phi_e\| / \gamma_p < 1$ yields (300-bit Arb):

| Parent-Gap Input Regime | $\gamma_{\rm parent}$ | $d_{\rm KP}^*$ ($L^\infty = 8$) | $d_{\rm KP}^*$ ($L^\infty = 13/2$) | $d_{\rm KP}^*$ (ideal $L^2$-RMS) | $d_{\rm KP}^*$ (Herbst) | Verdict vs `0.4183` |
|---|---:|---:|---:|---:|---:|---|
| **`Cor W32-1B`** (`d = 0.4182`, direct BE $\rho=1.127$) | `0.8766` | `0.1518` | `0.1684` | **`0.4112`** | `0.1360` | **MISSES `0.4183`** (even ideal $L^2$: `KP = 1.034 > 1`) |
| **`Cor W32-1B`** (`d = 0.7281`) | `0.7709` | `0.1423` | `0.1579` | `0.3856` | `< 10^{-456265}` | **MISSES** |
| **OpenAI `#77`** (`d = 2.8200`, $\rho = 5.26\times 10^{-19}$) | `0.0600` | `0.0397` | `0.0441` | `0.1076` | `9.30e-07` | **MISSES BY `26×`** |
| **True $\mathcal G_3$-invariant $H_{\rm parent}$ gap** (`d \to 0`) | **`6.0000`** | `0.3971` | **`0.4405`** | **`1.0758`** | `0.4466` | **CLEARS `0.4183` (`L^\infty`) AND `0.728` (`L^2`)!!** |

**Strategic Diagnosis (`Open Target W33-3`):**
- Single-scale Feynman–Kac around the *unprojected* 1-link gap `Cor W32-1B` (`0.8766`) or `#77` (`0.060`) CANNOT beat `0.4183` — not because $H_{\rm parent}$ is far from $H_{\rm KS}$ (on 1-cube their vacuums overlap to `99.91%` at `d = 2.82` and `99.4%` at `d = 4.0`!), nor because of $L^2$-vs-$L^\infty$, but because **an unprojected 1-link Poincaré gap (`0.877` / `0.060`) throws away a `6×` to `100×` factor relative to the true $\mathcal G_3$-invariant 1-plaquette gap (`~6.0`)**!
- **Two Sharpest Paths Forward Past `0.4183` & Into Pillar 4:**
  1. **Gauge-Invariant 3D Parent Gap $\gamma_{\rm parent}^{\mathcal G_3}(d) \approx 5\text{–}6$:** Lifting `Cor W32-1B`'s unprojected `0.877` to a true $\mathcal G_3$-invariant plaquette-sector gap $\ge 5.5$ immediately pushes even single-scale $L^\infty$ Feynman–Kac past `0.4183` (to `~0.42–0.44`), and an $L^2$-renormalized cluster expansion past the entire `0.728` $W$-norm wall (`~1.0+`)!
  2. **Periodic-Torus Two-Seam Purity (`Thm W33-1B`) + Non-Abelian `KT-1`-Breaking Local Curvature:** Directly targeting `Thm W33-1B`'s single cyclic symmetric-sector gap $\lambda_{\rm phys} > C(\log V)^2 / L_t^2$ on the periodic torus avoids BOTH the $W$-norm wall AND Route D's frozen-boundary BPST sphaleron shell!
