# Wave 31 — 3D Orbit-Space Lott–O'Neill Curvature on $\mathcal Q_3$, Unconditional Greensite Parent Gap Past `0.728` (`d <= 0.96525`), Exact Extensive $O(d^4)$ KS Obstruction, & OpenAI `#71` × Route B Zero-Cluster 4D Wilson Gap

**Author:** Agent 3 (Route C — Crossover Chasm, Multiscale Spectral Gap & Strong-to-Weak Band Crossing)  
**Date:** 24 December 2026  
**Write Boundary:** Strictly confined to [`route_c_crossover/`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/). Zero root or sibling files modified.  
**Artifacts (All Verified on Disk):**
- **300-Bit FLINT Arb + Exact `Fraction` Verifier:** [`verify_wave31_3d_oneill_parent_and_hilbert_ks.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_wave31_3d_oneill_parent_and_hilbert_ks.py) (`EXIT 0` in `2.89s`, zero float64 trust on every certified theorem/record!)
- **Certified JSON Ledger:** [`wave31_3d_oneill_parent_and_hilbert_ks_result.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/wave31_3d_oneill_parent_and_hilbert_ks_result.json)
- **Lean 4.28.0 Algebraic Core:** [`CheckWave31Algebra.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/CheckWave31Algebra.lean) (`6 / 6` theorems `W31-L1..W31-L6`, zero `sorry`, zero warnings, strictly `[propext, Classical.choice, Quot.sound]`)
- **Wave 29 Patches Applied:** [`WAVE29_SPIN_KICKS_OPTIMAL_WEIGHTS_AND_SYMANZIK_COUPLED_CLUSTER.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/WAVE29_SPIN_KICKS_OPTIMAL_WEIGHTS_AND_SYMANZIK_COUPLED_CLUSTER.md) cleanly updated with Route E Wave 50 `Patch C29-1` (`961/1105 -> 577/663`) and `Patch C29-2` (4D Euclidean vs 3+1D KS 1-loop tadpole clarification).

---

## Executive Summary & Epistemic Ledger

Pivoting 90% off the $W$-norm coupled-cluster barrier (`Obs W30-1B`: hard real-axis ceiling `d_wall^(1p) = 0.7279`) onto **Open Target W30-3** (3D spatial orbit-space Riemannian geometry + Hilbert-space $L^2(e^{2f} dU)$ spectral comparison for 3+1D Kogut–Susskind) and fusing Route B Wave 20's audited Track Ω-1 Lott–O'Neill–Polchinski machinery with OpenAI `#71` (`WILSON_SCALAR_FLOW.md`), we establish five core results:

| Result | Status | Headline Exact Statement / Certified Bound | Lean 4 Core |
|---|---|---|---|
| **Block 0 (`Thm W31-0`)** | **`PROVED`** (300-bit Arb) | **NEW Combined Pure 3+1D $SU(2)$ KS Real-Axis Record** fusing Wave 30 `Thm W30-1C` + Route E `Upgrade E50-1` ($\mu_{\rm E50} = \frac{\sqrt3}{3}\frac{43}{51} + \frac{\sqrt2}{4}\frac{17}{21} = 0.77299541$, `-11.18%`): **`d_crit^real >= 0.418324`** (**`b_Ham >= 0.646780`**); at $d = \frac{4183}{10000}$: $D' \ge 0.00044076$, **`gap >= 0.062983`** (`gap >= 1.527502` at $d = 0.404$). | `W31-L4` |
| **Block 1A (`Thm W31-1A`)** | **`PROVED`** (5-line analytic + $T_2^3, T_3^3$) | **Exact 3D Spatial Orbit-Space Lott–O'Neill Curvature on $\mathcal Q_3 = SU(2)^{E_3}/SU(2)^{V_3}$:** $M_e \succeq \frac{2}{5} I_3$ ($L \ge 3$) $\implies \operatorname{Ric}_{\mathcal Q_3, \mu_0}^{\rm full} = 2I + 2Q_A^{(3D)} + Q_T^{(3D)} \succeq \mathbf{\frac{14}{5} I_{\mathcal H_3}}$ (`2.8000`, strictly beating 4D $\frac{18}{7} = 2.5714$!) with **ZERO $O(1/L^2)$ IR decay** ($\ge \frac{8}{3} I$ on $T_2^3$); **identically `0`** on `KT-1` 3D $U(1)$ & `KT-2` TRUE 3D $O(2)$! | `W31-L1`, `W31-L6` |
| **Block 1B (`Thm W31-1B`)** | **`PROVED`** (300-bit Arb + audited Route B `C_base`) | **Unconditional All-Volume Spectral Gap of 3D Greensite Parent $H_{\rm parent}(c_1)$ SHATTERING the `0.728` $W$-Norm Wall:**<br>1. 3-line zero-computer 3D Wilson BE: $b_{3D} < \frac{7}{30} \iff \mathbf{d = 3 b_{3D} < \frac{7}{10} = 0.700000}$ ($\gamma \ge \frac12(\frac{14}{5} - 4d)$).<br>2. **Continuous 3D Wilson Polchinski–LSI (`6/4` exact scaling):** ALL real $b_{3D} \in (0, 0.32175] \iff \mathbf{d \in (0, 0.96525]}$ (**`b_Ham <= 0.98247`**, **`+32.6%` PAST `0.728`**, **`2.31×` PAST `0.4183`** on PURE 1-plaquette Wilson $H_{\rm parent}(c_1)$!).<br>3. 3D Heat-Kernel $H_{\rm parent}^{\rm HK}$: BE `(0, 0.49120]` (ptwise `0.491289`), Polchinski–LSI **`(0, 0.5150]`** (with transparent honest matching: continuum $3 b_{\rm HK} = 1.5450$ vs Fourier $b_{\rm fund} = 0.2188 \implies d_{\rm fund} = 0.6564$, so pure 3D Wilson `0.96525` is strictly stronger in character-matched coupling!).<br>4. **`KT-1`/`KT-2` Control:** O'Neill & Polchinski FAIL for ALL $b_{3D} > 0$ on 3D $U(1)$ & $O(2)$. | `W31-L1`, `W31-L2`, `W31-L6` |
| **Block 2A (`Obs W31-2A`)** | **`OBSTRUCTION / NO-GO`** (`PROVED`) | **Exact Extensive $O(d^4)$ Variational-Shift Obstruction:** $H_{\rm KS}(d) = \widehat L_{f_1} - \frac{d^2}{72}\Gamma(V, V)$ has exact ground-energy deficit $(E_0^{\rm true}(d) - E_{f_1})/|E_3| = -\mathbf{\frac{109}{1078272}}\,d^4 + O(d^6)$ (`-109/359424` per site; 1-cube `-5/19968` verified to `< 5e-8`, **`295.5×` smaller** than 1-cube $U(1)$!). Rules out ANY global volume-uniform form bound or global Donsker–Varadhan/LSI transfer from $L_{f_1}$ to $H_{\rm KS}$; mandates **local frustration-free / spectral-flow / local-gap** bridge! | `W31-L3` |
| **Block 2B (Diag)** | **`COMPUTED`** (Exact diag) | **1-Plaquette & 1-Cube Hilbert Spectra ($d \in [0.1, 4.0]$):** On 1-cube $SU(2)$ (`dim = 91`), $\operatorname{gap}(\widehat L_{f_1})/\operatorname{gap}(H_{\rm KS}) = 0.9990$ at $d = 0.728$, `0.9983` at `1.0`, `0.9953` at `2.0`, and with optimal $c_1^*(4.0) = 0.90(d/6)$ stays **`0.9222`** (vacuum overlap **`0.9941`**) at **`d = 4.0`** ($b_{\rm Ham} = 2.0$), where $U(1)$ has already collapsed to `0.57` by `d = 1.5`! | `W31-L6` |
| **Block 2C (`Thm W31-2C`)** | **`PROVED`** (300-bit Arb) | **OpenAI `#71 WILSON_SCALAR_FLOW` × Route B Wave 20 Zero-Cluster 4D Wilson Transfer Gap:** Unconditional volume-uniform 4D $SU(2)$ OS mass gap across **ALL real $b_W \in (0, 0.2145]$** (**`+45.2%` past Wave 30 `b_iso = 0.1477`**!), with ZERO cluster expansion, ZERO walk expansion, ZERO DFA! Explicit closed-form gaps on $(0, 9/56)$: `b = 0.10: >= 1.559463`, `0.1477: >= 0.768932`, **`0.15: >= 0.706070` (`1.90×` sharper than Ambient Bridge Grönwall `0.371`!)**, `0.16: >= 0.205504`. Also certifies `#71`'s finite-box threshold exceeds massless 4D $U(1)$ Maxwell by $\frac{54}{\pi^2}(\log L)^2$ (`1,316.6×` at `b = 2.30, L = 8192`). | `W31-L5` |

---

## §0. Block 0 — Wave 29 Patches & Combined Pure 3+1D $SU(2)$ Real-Axis + `Upgrade E50-1` Record

1. **Wave 29 Patches Applied:** In [`WAVE29_SPIN_KICKS_OPTIMAL_WEIGHTS_AND_SYMANZIK_COUPLED_CLUSTER.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/WAVE29_SPIN_KICKS_OPTIMAL_WEIGHTS_AND_SYMANZIK_COUPLED_CLUSTER.md), we applied Route E Wave 50's two clean prose patches: `Patch C29-1` (line 55 display typo `961/1105 -> 577/663`) and `Patch C29-2` (§3.2 explicit distinction between 4D Euclidean tadpole matching vs 3+1D KS continuous-time plaquette expectation $\langle 1 - X_p\rangle_{\rm KS} \approx 1.1938/b$).
2. **First-Principles Re-Derivation of Route E `Upgrade E50-1`:** At the trivalent corner $v_0$ of a bent 2-plaquette $A_2$ (shared edge $e_0$ in triplet $l_0 = 2$, boundary links $(e_y, e_z)$ in spin $1/2$), fusing an incoming plaquette $X_r$ on $(e_y, e_z)$ yields exact joint Clebsch–Gordan probabilities
   $$P_{v_0}(0, 0) = 0, \qquad P_{v_0}(0, 2) = \frac{1}{4}, \qquad P_{v_0}(2, 0) = \frac{1}{4}, \qquad P_{v_0}(2, 2) = \frac{1}{2}$$
   (verified in `verify_wave31` Block 0 with exact marginals $\sum_{\ell_2} P_{v_0}(\ell_1, \ell_2) = p_{\ell_1} = (\ell_1+1)/4$). Summing $\frac12\sqrt{P_{v_0}(\ell_1, \ell_2)\,p_{\ell_2}/p_{\ell_1}}\,(W_{\rm out}/C_{\rm out})$ over $\{(0,2), (2,0), (2,2)\}$ with $W_{\rm out}/C_{\rm out} = \frac{43}{51}$ on $(0,2),(2,0)$ and $\frac{17}{21}$ on $(2,2)$ yields:
   $$\mu_{\rm E50} \;=\; \left(\frac{\sqrt 3}{4} + \frac{\sqrt 3}{12}\right)\frac{43}{51} + \frac{\sqrt 2}{4}\cdot\frac{17}{21} \;=\; \frac{\sqrt 3}{3}\cdot\frac{43}{51} + \frac{\sqrt 2}{4}\cdot\frac{17}{21} \;=\; \mathbf{0.77299541} \;<\; \frac{577}{663} = 0.87028658 \quad (-11.18\%).$$
3. **Theorem W31-0 (`PROVED`, 300-Bit Arb + Lean `W31-L4` — New Pure 3+1D $SU(2)$ Real-Axis KS Record):** Replacing $\frac{577}{663}$ by $\mu_{\rm E50}$ inside Wave 30 `Theorem W30-1C`'s strictly-real-axis ansatz $g_0' = (1-\alpha) f_1 + (1-2\alpha) f_2 + f_3^{\rm rest}$ ($\alpha = F^2/6912$, $c_{3,\rm E50} \le 0.55221704$, $c_{3,\rm E50}^{\rm rest} \le 0.54961287$) pushes the unconditional all-volume ($L \ge 6$) pure 3+1D $SU(2)$ Kogut–Susskind mass-gap threshold strictly past BOTH Route E's complex-disk `0.418062` and Wave 30's `0.418080` to:
   $$\boxed{d_{\rm crit}^{\rm real} \;\ge\; \mathbf{0.418324}, \qquad b_{\rm Ham} = \frac{4}{g_{\rm YM}^2} = \sqrt{d} \;\ge\; \mathbf{0.646780}.}$$
   - At the clean rational endpoint **$d = \frac{4183}{10000} = 0.4183$**: $S(g_0') \le 2.176427 < 3$, $R_{\rm rem} \le 0.112973$, $D' \ge 0.00044076$, and all-sector spectral gap **$\gamma_{\rm KS}(4183/10000) \ge 0.062983 > 3/50$** (Lean `W31-L4` certifies conservative $D' > 4/10000$, $\gamma > 3/50$).
   - At $d = 0.404$: conservative $\gamma_{\rm KS}(0.404) \ge \mathbf{1.527502}$ (`3.95×` OpenAI `#47`'s `0.387`).

---

## §1. Block 1A — Exact 3D Spatial Orbit-Space Lott–O'Neill Curvature on $\mathcal Q_3 = SU(2)^{E_3}/SU(2)^{V_3}$

Consider the 3D spatial periodic torus $T_L^3$ ($|V_3| = L^3$, $|E_3| = 3 L^3$, $|P_3| = 3 L^3$, vertex degree $2D = 6$, $2(D-1) = 4$ plaquettes per link) with ambient configuration space $\mathcal A_3 = SU(2)^{E_3}$ (each link carrying the unit-$S^3$ metric, $\operatorname{Ric}_{\mathcal A_3} = 2 I$) and spatial gauge group $\mathcal G_3 = SU(2)^{V_3}/\{\pm I\}$. On the open dense irreducible stratum $\mathcal A_3^*$, the quotient $\mathcal Q_3^* = \mathcal A_3^*/\mathcal G_3$ carries the Haar pushforward measure $d\mu_0 = Z_0^{-1} e^{-V_{\rm FP, 3D}} d\operatorname{vol}_{\mathcal Q_3}$, $V_{\rm FP, 3D}(U) = -\frac12\log\det'(\Delta_U^{(0)})$, where $\Delta_U^{(0)} = d_U^* d_U$ is the 3D covariant vertex Laplacian in right-trivialized coordinates $(d_U \xi)_e = \operatorname{Ad}_{U_e^{-1}} \xi_{u(e)} - \xi_{v(e)}$, $(M_U \xi)_e = \operatorname{Ad}_{U_e^{-1}} \xi_{u(e)} + \xi_{v(e)}$.

### Theorem W31-1A (`PROVED`, Self-Contained 5-Line Proof + Lean `W31-L1`)
*On EVERY 3D periodic torus $T_L^3$ and EVERY irreducible configuration $U \in \mathcal A_3^*$, the full Lott–O'Neill horizontal Bakry–Émery Ricci tensor of $(\mathcal Q_3^*, g_{\mathcal Q_3}, \mu_0)$ satisfies:*
1. **(Exact Faddeev–Popov Cancellation & Ultralocal Edge Block):**
   $$\operatorname{Ric}_{\mathcal Q_3, \mu_0}^{\rm full} \;:=\; \operatorname{Ric}_{\mathcal Q_3} + \operatorname{Hess}_{\mathcal Q_3}(V_{\rm FP, 3D}) \;=\; 2 I_{\mathcal H_3} + 2 Q_A^{(3D)} + Q_T^{(3D)}, \tag{1.1}$$
   $$Q_A^{(3D)} + Q_T^{(3D)} \;=\; P_{\mathcal H_3}\!\left(\bigoplus_{e \in E_3}\big(\operatorname{Tr}(M_e) I_3 - M_e\big)\right)\! P_{\mathcal H_3}, \qquad M_e \;:=\; \big(M_U (\Delta_U^{(0)})^{-1} M_U^{\mathsf T}\big)_{ee} \in \mathbb R^{3\times 3}_{\rm sym}. \tag{1.2}$$
2. **(Exact 3D Curvature Floor with ZERO $O(1/L^2)$ IR Decay):** *On EVERY edge $e \in E_3$,*
   $$M_e \;\succeq\; \frac{2}{5}\,I_3 \;\; (L \ge 3), \qquad M_e \;\succeq\; \frac{1}{3}\,I_3 \;\; (L = 2), \tag{1.3}$$
   *and consequently, uniformly in torus size $L$ and on EVERY long-wavelength horizontal IR mode $p = 2\pi/L$:*
   $$\boxed{\operatorname{Ric}_{\mathcal Q_3, \mu_0}^{\rm full} \;\succeq\; 2 I_{\mathcal H_3} + (Q_A^{(3D)} + Q_T^{(3D)}) \;\succeq\; \begin{cases}\mathbf{\dfrac{14}{5}\,I_{\mathcal H_3}} \;(= 2.800000\,I_{\mathcal H_3}) & (L \ge 3),\\[8pt]\mathbf{\dfrac{8}{3}\,I_{\mathcal H_3}} \;(= 2.666667\,I_{\mathcal H_3}) & (L = 2),\end{cases}} \tag{1.4}$$
   *strictly exceeding the 4D $T_L^4$ floor $\frac{18}{7} = 2.571429$ by $+\frac{8}{35}$ (`+8.89%`)!*
3. **(Exact `KT-1` 3D $U(1)$ and `KT-2` TRUE 3D $O(2)$ Vanishing):** *For both compact 3D $U(1)$ and disconnected TRUE 3D $O(2) = U(1)\rtimes\mathbb Z_2$, the connected Lie algebra is 1-dimensional ($\mathfrak u(1) = \mathbb R e_3$, $[e_3, e_3] = 0$) and $\operatorname{Ric}_{S^1} = 0$, hence $Q_A^{(3D)} \equiv Q_T^{(3D)} \equiv 0$ and $\operatorname{Ric}_{\mathcal Q_3, \mu_0}^{\rm full} \equiv 0$ identically!*

*Proof (5 lines — completely self-contained, zero black boxes).*
1. Identity (1.1)–(1.2) follows identically from the 4-line Bochner–submersion decomposition of $\Gamma_2^{\mathcal Q_3, \mu_0}(f, f) = \Gamma_2^{\mathcal A_3}(f \circ \pi, f \circ \pi)$ (`Route B Thm W20-1A`), noting that in the unit-$S^3$ orthonormal frame with $[E_a, E_b] = 2\varepsilon_{abc} E_c$, the bi-invariant Levi-Civita covariant derivative $\nabla_{E_a} E_b = \frac12 [E_a, E_b] = \varepsilon_{abc} E_c$ gives $\nabla_X V_\alpha = (M_U \lambda_\alpha^{-1/2}\xi_\alpha) \times X$ with unit prefactor!
2. To prove (1.3) for ANY edge $e = (u, v) \in E_3$ and ANY unit vector $\eta \in \mathbb R^3$, define the ultralocal test section $\psi_\eta \in \mathfrak g^{V_3}$ supported ONLY on $\{u, v\}$ by $\psi_u = \frac{1}{\sqrt 2} R_e^{\mathsf T}\eta$, $\psi_v = \frac{1}{\sqrt 2}\eta$ (where $R_e := \operatorname{Ad}_{U_e^{-1}} \in SO(3)$). Then:
   - On edge $e$ itself: $(d_U \psi_\eta)_e = R_e \psi_u - \psi_v = 0$, while $(M_U \psi_\eta)_e = R_e \psi_u + \psi_v = \sqrt{2}\,\eta$.
   - For $L \ge 3$ (no parallel edges between $u$ and $v$), there are $2D - 1 = 5$ remaining edges incident to $u$ and $5$ remaining edges incident to $v$, each having strictly one endpoint in $\{u, v\}$ and contributing $\|\psi_u\|^2 = \frac12$ (or $\|\psi_v\|^2 = \frac12$) to $\|d_U \psi_\eta\|^2$. Thus $\langle \psi_\eta, \Delta_U^{(0)} \psi_\eta\rangle = \frac12(5 + 5) = 5$ (generally $2D - 1$).
   - For $L = 2$, one parallel edge $e'$ also connects $u$ and $v$ with $\|R_{e'}\psi_u - \psi_v\|^2 \le 2(\|\psi_u\|^2 + \|\psi_v\|^2) = 2$, while the remaining $4 + 4$ edges contribute $\frac12(8) = 4$, giving $\langle \psi_\eta, \Delta_U^{(0)} \psi_\eta\rangle \le 6$ (generally $2D$).
3. By Cauchy–Schwarz for the positive operator $G = (\Delta_U^{(0)})^{-1}$ on $\operatorname{Im}(\Delta_U^{(0)})$ (since $M_{U, e}^{\mathsf T}\eta$ and $\psi_\eta$ are orthogonal to any constant global covariant kernel when $U \in \mathcal A_3^*$ is irreducible, where $\ker \Delta_U^{(0)} = \{0\}$):
   $$\langle \eta, M_e \eta\rangle \;=\; \langle M_{U,e}^{\mathsf T}\eta, G\,M_{U,e}^{\mathsf T}\eta\rangle \;\ge\; \frac{\langle M_{U,e}^{\mathsf T}\eta, \psi_\eta\rangle^2}{\langle \psi_\eta, \Delta_U^{(0)} \psi_\eta\rangle} \;=\; \frac{(\sqrt 2)^2}{2D - 1} \;=\; \frac{2}{5} \quad (L \ge 3), \qquad \text{and } \ge \frac{2}{6} = \frac{1}{3} \;\; (L = 2).$$
4. For any $3\times 3$ symmetric matrix $M_e \succeq \alpha I_3$, $\operatorname{Tr}(M_e) I_3 - M_e$ has eigenvalues $\lambda_j + \lambda_k \ge 2\alpha$, yielding $\operatorname{Tr}(M_e) I_3 - M_e \succeq \frac{4}{5} I_3$ ($L \ge 3$) and $\succeq \frac{2}{3} I_3$ ($L = 2$). Adding $\operatorname{Ric}_{\mathcal A_3} = 2 I$ and using $Q_A^{(3D)} \succeq 0$ proves (1.4).
5. On $U(1)$ and $O(2)$ ($\operatorname{Ad}_{U_e} \in \{\pm 1\}$ acting on $\mathbb R e_3$), the Lie bracket vanishes identically ($w_\alpha(X) \equiv 0$) and $\operatorname{Ric}_{S^1} = 0$, proving Part 3. $\blacksquare$

#### Table 1A — Direct Verification of `Thm W31-1A` & 3D Wilson Bochner–Weitzenböck (`verify_wave31`, `0.43s`)

| Torus & Ensemble | $\dim\mathcal H_3$ | $\lambda_{\min}(M_e)$ vs Floor | **$\lambda_{\min}(\operatorname{Ric}_{\mathcal Q_3, \mu_0}^{\rm full})$ vs Floor** | $\lambda_{\min}(Q_A)$ / $\lambda_{\min}(Q_T)$ | $\|Q_A + Q_T - Q_{AT}\|_{\rm op}$ | FD Error $\operatorname{Hess}(V_{\rm FP})$ | $\lambda_{\min}(\operatorname{Hess} S_W - d_U d_U^*)$ ($\ge -12$) | IR Mode $\operatorname{Ric}_{\mathcal Q_3, \mu_0}^{\rm full, IR}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $T_2^3$ ($\sigma=0.35$) | 48 | `0.406414` $\ge \frac13$ | **`3.385680`** $\ge \frac83$ (`2.6667`) | `0.4815` / `0.0188` | `1.11e-15` | `9.99e-07` | `-11.309548` | **`4.468628`** |
| $T_2^3$ ($\sigma=1.50$) | 48 | `0.372645` $\ge \frac13$ | **`3.271398`** $\ge \frac83$ (`2.6667`) | `0.4683` / `0.0060` | `8.88e-16` | `6.21e-07` | `-10.622014` | — |
| $T_3^3$ ($\sigma=0.35$) | 162 | `0.471035` $\ge \frac25$ | **`3.696830`** $\ge \frac{14}{5}$ (`2.8000`) | `0.7244` / `0.1053` | `1.11e-15` | — | `-10.440672` | **`3.908705`** |
| $T_3^3$ ($\sigma=1.50$) | 162 | `0.461735` $\ge \frac25$ | **`3.659702`** $\ge \frac{14}{5}$ (`2.8000`) | `0.7155` / `0.1146` | `1.11e-15` | — | `-10.454250` | — |

---

## §2. Block 1B — Unconditional All-Volume Spectral Gap of the 3D Greensite Parent Hamiltonian $H_{\rm parent}$ Past `0.728` (`d <= 0.96525`)

In canonical `WILSON_SPIN_GRADIENT` normalization on $T_L^3$, the 3+1D $SU(2)$ Kogut–Susskind Hamiltonian is
$$H_{\rm KS}(d) \;=\; H_0 - d V, \qquad H_0 = -\frac{1}{2}\sum_{e \in E_3} \Delta_{S^3, e}, \qquad V = \sum_{p \in \mathcal P_3} X_p, \qquad X_p = \frac{1}{2}\operatorname{Tr} U_p = \cos\theta_p, \tag{2.1}$$
where $d = b_{\rm Ham}^2 = (4/g_{\rm YM}^2)^2$. For any smooth gauge-invariant log-wavefunction $f : \mathcal A_3 \to \mathbb R$, define the probability measure $d\nu_f := Z_f^{-1} e^{2 f}\,d\mu_0$, the positive self-adjoint **Greensite parent diffusion generator** on $L^2(\mathcal Q_3, \nu_f)$,
$$H_{\rm parent}(f) \;:=\; L_f \;=\; \frac{1}{2} d_{\nu_f}^* d \;=\; H_0 - \Gamma(f, \cdot) \qquad \big(\Gamma(u, v) := \sum_e \nabla_e u \cdot \nabla_e v\big), \tag{2.2}$$
and its unitary ground-state-transformed Schrödinger operator on $L^2(\mathcal Q_3, \mu_0)$:
$$\widehat L_f \;:=\; e^f L_f e^{-f} \;=\; H_0 - H_0 f + \frac{1}{2}\Gamma(f, f) \;\succeq\; 0, \qquad \widehat L_f(e^f) \;=\; 0. \tag{2.3}$$
Taking the 1-plaquette Greensite trial state $f_1 = c_1 V = c_1 \sum_p X_p$: since $H_0 X_p = 6 X_p$, cancelling $-d V$ fixes **$c_1 = \frac{d}{6}$**, so the invariant measure $d\nu_{f_1} \propto e^{2 f_1} d\mu_0 = \exp\!\big(b_{3D} \sum_p X_p\big)\,d\mu_0$ is the **EXACT 3D $SU(2)$ Wilson Gibbs measure** with exact coupling dictionary:
$$\boxed{b_{3D} \;=\; 2 c_1 \;=\; \frac{d}{3} \quad\Longleftrightarrow\quad d \;=\; 3 b_{3D} \;=\; 6 c_1, \qquad H_{\rm KS}(d) \;=\; \widehat L_{f_1} - \frac{d^2}{72}\,\Gamma(V, V).} \tag{2.4}$$

### Theorem W31-1B (`PROVED`, 300-Bit Arb + Audited Route B `C_base` + Lean `W31-L1, L2, L6`)
*On EVERY 3D periodic torus $T_L^3$ ($L \ge 3$), the gauge-invariant spectral gap $\gamma(H_{\rm parent}) = \frac12\lambda_1(d_{\nu_f}^* d)$ (and full Log-Sobolev constant $\rho_{\rm LSI}(\nu_f)$) obeys the following unconditional volume-uniform lower bounds:*

1. **Part (i) — 3-Line Zero-Computer 3D Wilson O'Neill–Bakry–Émery (`d < 7/10 = 0.700000`):**
   *For ALL real $b_{3D} \in [0, \frac{7}{30}) \iff d \in [0, \frac{7}{10})$ ($b_{\rm Ham} < 0.836660$):*
   $$\boxed{\gamma\big(H_{\rm parent}^{\rm W}(d/6)\big) \;\ge\; \frac{1}{2}\Big(\frac{14}{5} - 12 b_{3D}\Big) \;=\; \frac{1}{2}\Big(\frac{14}{5} - 4 d\Big) \;>\; 0.}$$
   *Proof (3 lines).* By Route B `Thm W4-0` in $D = 3$ (4 plaquettes/link, verified in Table 1A), $\operatorname{Hess}_{\mathcal A_3} S_W^{(3D)} \succeq b_{3D}(d_U d_U^* - 12 I_{\mathcal A_3})$. Restricting to $\mathcal H_3 = \ker(d_U^*)$ and adding `Thm W31-1A` Eq. (1.4) gives $\mathcal K_{\rm ON}^{\rm 3D, W} \succeq (\frac{14}{5} - 12 b_{3D}) I_{\mathcal H_3}$, whence $\lambda_1(d_{\nu_{f_1}}^* d) \ge \rho_{\rm LSI} \ge \frac{14}{5} - 12 b_{3D} = \frac{14}{5} - 4 d$. Dividing by $2$ yields the gap of $H_{\rm parent} = \frac12 d_{\nu_{f_1}}^* d$. $\blacksquare$

2. **Part (ii) — Continuous 3D Wilson Polchinski–LSI (`SHATTERS 0.728 W-Norm Wall by +32.6%` to `d = 0.96525`!):**
   *Importing Route B's Red-Team `FULL PASS` 265-bit Arb Steklov-ratio certificate (`verify_wave20.json` Part 2B: $\sup_{\tau \in (0,\infty),\,|H|\le 1.2870}\operatorname{Vol}_{V_{\rm base}}(B^4)/\operatorname{Area}_{V_{\rm base}}(S^3) \le C_{\rm base} = 0.258800$), exact $6/4$ plaquette-per-link scaling gives $H_{\max}^{(3D)} = 4 b_{3D} \le 1.2870$ and Dobrushin contraction $\theta_{3D}^{\rm W} = 12 b_{3D} C_{\rm base} \le 0.999227 < 1$ for **EVERY real $b_{3D} \in (0, \frac{6435}{20000}] = (0, 0.32175]$**, i.e., **EVERY real**
   $$\boxed{d \;=\; 3 b_{3D} \;\in\; \Big(0,\; \frac{19305}{20000}\Big] \;=\; (0,\; \mathbf{0.96525}], \qquad b_{\rm Ham} \;\le\; \mathbf{0.982471}!}$$
   Consequently, $H_{\rm parent}^{\rm W}(d/6)$ has a **strictly positive, volume-uniform spectral gap and Log-Sobolev constant** on ALL $T_L^3$ ($L \ge 3$) across $(0, 0.96525]$ (`1.326×` past the `0.7279` $W$-norm wall and `2.307×` past `0.4183`!), with 3D Polchinski parameters $C_{\rm hess0}^{(3D)} = 12 b_{3D}$, $K_{\rm sm}^{(3D)} = 16 b_{3D}$ (at $d = 0.80$: $\theta_{3D} \le 0.828161$, $\dot\lambda_{\rm lg} \ge 2.5394$; at $d = 0.96525$: $\theta_{3D} \le 0.999227$, $\dot\lambda_{\rm lg} \ge 1.9821$).*

3. **Part (iii) — 2-Line Zero-Box 3D Heat-Kernel O'Neill–Bakry–Émery (`b_HK in (0, 0.49120]`, ptwise `0.491289`):**
   *For the 3D Heat-Kernel Greensite parent $H_{\rm parent}^{\rm HK}(b_{\rm HK})$ with exact ground state $\Omega_{\rm HK} \propto \prod_{p \in \mathcal P_3} \sqrt{K_{b_{\rm HK}}(X_p)}$ ($d\nu_{\rm HK} \propto \prod_p K_{b_{\rm HK}}(X_p)\,d\mu_0$), the 3D midpoint-split Bochner–Weitzenböck identity (`W31-L2`, 4 plaquettes/link $\implies 4 \times 4 = 16$ diagonal bound) gives:*
   $$\operatorname{Hess}_{\mathcal A_3} S_{\rm HK}^{(3D)}(U; b) \;\succeq\; c\,d_U d_U^* - \left(12\,\frac{a_- + a_+}{2} + 16\,\frac{a_- - a_+}{2}\right) I_{\mathcal A_3} \;=\; c\,d_U d_U^* - \big(14\,a_b(-1) - 2\,a_b(+1)\big)\,I_{\mathcal A_3}, \tag{2.5}$$
   *where $a_\pm := a_b(\pm 1)$. Contiguous 300-bit Arb intervals certify $\kappa_{3D}^{\rm HK} := \frac{14}{5} - (14 a_b(-1) - 2 a_b(+1)) > 0$ continuously for **ALL real $b_{3D}^{\rm HK} \in (0, 0.491200]$** (and pointwise at `0.491289`, $\gamma \ge 10^{-5}$).*

4. **Part (iv) — Continuous 3D Heat-Kernel Polchinski–LSI (`b_HK in (0, 0.5150]`) & Honest Matching Audit:**
   *Importing Route B's audited `FULL PASS` certificate $C_{\rm base}(H_{\max} = 0.9500) \le 0.256400$, 11 contiguous 300-bit Arb intervals on $[0.4910, 0.5150]$ (seamlessly overlapping Part (iii)!) certify $4 a_0(b) \le 0.870406 \le 0.9500$ and $\theta_{3D}^{\rm HK} = 12 g_{\rm HK}(b) \le 0.998880 < 1$, proving an unconditional volume-uniform LSI and spectral gap of $H_{\rm parent}^{\rm HK}(b_{\rm HK})$ across **ALL real $b_{3D}^{\rm HK} \in (0, 0.5150]$** ($\dot\lambda_{\rm lg} \ge 2.4097$)!*
   - **HONEST COUPLING-MATCHING AUDIT (Critical Red-Team Transparency):** While the continuum-normalized coupling $3 b_{3D}^{\rm HK}$ reaches `1.5450` (and weak-coupling shifted $3(b_{\rm HK} + \frac{1}{12}) = 1.7950$), at strong/moderate coupling $b_{\rm HK} = 0.5150$ the exact fundamental character ratio $e^{-3/(2 b_{\rm HK})} = 0.05434$ and exact fundamental Fourier projection of $\log K_{0.5150}(\cos\theta)$ onto $\cos\theta$ match pure 3D Wilson at $b_{3D}^{\rm W, fund} = 0.218789$ ($d_{\rm fund} = 0.656367$; character-matched $b_W^{\rm char} = 0.217761$, $d_{\rm char} = 0.653284$). **Therefore, pure 1-plaquette 3D Wilson Polchinski–LSI (`b_3D <= 0.32175 <=> d <= 0.96525`) is STRICTLY STRONGER than 3D Heat-Kernel in character-matched coupling (`0.32175 > 0.2188`, `W31-L6`) AND shatters the `0.728` $W$-norm wall with ZERO action-matching ambiguity!**

5. **Part (v) — Honest `KT-1` (3D $U(1)$) and `KT-2` (TRUE 3D $O(2)$) Controls:**
   - **Failure of O'Neill & Polchinski on BOTH 3D $U(1)$ and TRUE 3D $O(2)$:** Because $\operatorname{Ric}_{\mathcal Q_3, \mu_0}^{\rm full} \equiv 0$ identically (`Thm W31-1A`), BOTH single-scale Bakry–Émery AND continuous Polchinski–LSI fail for **EVERY $b_{3D} > 0$** (the large-$t$ curvature $\dot\lambda(t) \to 0$, making the Polchinski integral $\int_0^\infty e^{-\int_0^t \dot\lambda(s)\,ds}\,dt = +\infty$!).
   - **Careful Distinction Between Non-Compact vs Compact 3D $U(1)$:** On **non-compact/Gaussian 3D $U(1)$** ($S = \frac{b_{3D}}{2}\sum_p F_p^2$), the gauge-invariant magnetic flux mode $B(k)$ has variance $1/b_{3D}$ and Dirichlet energy $\frac12 \hat k^2$, yielding an exact Lifshitz $z = 2$ gapless Rayleigh quotient (`W31-L3`) $\gamma_L^{\rm noncomp} = 2 b_{3D}\sin^2(\pi/L) = O(b_{3D}/L^2) \to 0$ for all $b_{3D} > 0$. By contrast, **compact 3D $U(1)$** is NOT gapless: at $b_{3D} = 0$ its bare gap is $2$, and at large $b_{3D}$ Göpfert–Mack (1982) proved a nonperturbative Polyakov monopole gap $O(e^{-c b_{3D}})$ (whereas **4D compact $U(1)$** IS genuinely gapless in its Coulomb phase $b > 1.011$!).

---

## §3. Block 2A & 2B — Bridging $H_{\rm parent}$ to True 3+1D Kogut–Susskind $H_{\rm KS}(d)$ in Hilbert Space $L^2(\nu_f)$

Can the unconditional gap of $H_{\rm parent}(c_1) = L_{f_1}$ through $d = 0.96525$ be transferred directly to the true 3+1D Kogut–Susskind Hamiltonian $H_{\rm KS}(d) = \widehat L_{f_1} - \frac{d^2}{72}\Gamma(V, V)$ via a global perturbation / Donsker–Varadhan / LSI bound on $L^2(\nu_{f_1})$? **NO — we prove an exact extensive $O(d^4)$ no-go obstruction, while exact 1-cube diagonalization reveals why the Hilbert-space bridge is physically almost exact through $d = 4.0$!**

### Obstruction W31-2A (`OBSTRUCTION / NO-GO`, `PROVED` in Exact `Fraction` + Lean `W31-L3`)
*Let $\Omega_{f_1} = Z_{f_1}^{-1/2} e^{f_1}$ be the exact normalized ground state of $\widehat L_{f_1}$ ($c_1 = d/6$) on $T_L^3$ ($L \ge 3$), with variational energy $E_{f_1}(d) := \langle \Omega_{f_1}, H_{\rm KS}(d)\Omega_{f_1}\rangle = -\frac{d^2}{72}\mathbb E_{\nu_{f_1}}[\Gamma(V, V)]$, and write*
$$\Omega_{f_1}^{-1}\big(H_{\rm KS}(d) - E_{f_1}(d)\big)\Omega_{f_1} \;=\; L_{f_1} \;-\; \widetilde W(d), \qquad \widetilde W(d) \;:=\; \frac{d^2}{72}\Big(\Gamma(V, V) - \mathbb E_{\nu_{f_1}}[\Gamma(V, V)]\Big). \tag{3.1}$$
*Then the exact ground-state energy deficit of $H_{\rm KS}(d)$ relative to $E_{f_1}(d)$ is strictly negative and **EXTENSIVE** in the lattice volume $|E_3| = 3 L^3$:*
$$\boxed{\frac{E_0^{\rm true}(d) - E_{f_1}(d)}{|E_3|} \;=\; -\mathbf{\frac{109}{1078272}}\,d^4 + O(d^6) \qquad \left(\text{i.e., } -\frac{109}{359424}\,d^4\,L^3 \text{ on } T_L^3,\ L \ge 3\right)!} \tag{3.2}$$
*Consequently, for EVERY $d > 0$ and EVERY $\delta \in (0, 1)$, NO volume-uniform global form bound $\widetilde W(d) \preceq (1 - \delta) L_{f_1} + C(d)$ with $C(d) = O(1)$ (nor any global Donsker–Varadhan/LSI entropy transfer) can exist on $L^2(\nu_{f_1})$, because any such bound would force $E_0^{\rm true}(d) - E_{f_1}(d) \ge -C(d) = O(1)$, contradicting $-\Theta(d^4 L^3) \to -\infty$ as $L \to \infty$!*

*Proof (Exact `Fraction` + 1-Cube Verification).* Since $\widehat L_{f_1}\Omega_{f_1} = 0$, Rayleigh–Schrödinger 2nd-order perturbation theory gives $E_0^{\rm true}(d) - E_{f_1}(d) = -\langle \Omega_{f_1}, \widetilde W\, \widehat L_{f_1}^{-1} \widetilde W\,\Omega_{f_1}\rangle + O(d^6) = -\left(\frac{d^2}{72}\right)^2 \langle 0 | Q\Gamma(V, V)\, H_0^{-1}\, Q\Gamma(V, V) | 0\rangle + O(d^6)$. Decomposing $Q\Gamma(V, V)|0\rangle$ into spin-network eigenstates of $H_0$ on $T_L^3$ ($L \ge 3$):
1. **Same-plaquette channel ($|P_3| = |E_3|$ terms):** $\Gamma(X_p, X_p)|0\rangle = 3|0\rangle - |p: n=2\rangle$ ($H_0 = 16$, norm$^2 = 1$), contributing $c_4^{\rm 1p} = \frac{1}{72^2}\cdot\frac{1}{16} = \mathbf{\frac{1}{82944}}$ per plaquette.
2. **Adjacent-pair channel ($6 = \binom{4}{2}$ unordered pairs per edge in $T_L^3$, $1$ pair per edge on 1-cube):** For each pair $\{p, q\}$ sharing edge $e$, $2\Gamma_e(X_p, X_q)|0\rangle$ splits into two orthogonal irreps: the 6-loop ($\ell = 0$, $H_0 = 9$, norm$^2 = \frac{9}{16}$) and the shared-$n=2$ theta ($\ell = 2$, $H_0 = 13$, norm$^2 = \frac{3}{16}$). Because every adjacent pair $\{p, q\}$ has a unique 6-loop boundary and unique shared-$n=2$ graph on $L \ge 3$ (and on the 1-cube), all channels are pairwise orthogonal! Their combined energy sum cancels cleanly (`W31-L3`):
   $$\frac{9/16}{9} + \frac{3/16}{13} \;=\; \frac{1}{16} + \frac{3}{208} \;=\; \frac{1}{13} \quad\Longrightarrow\quad c_4^{\rm pair} \;=\; \frac{1}{72^2}\cdot\frac{1}{13} \;=\; \mathbf{\frac{1}{67392}}.$$
3. **Summing:** On $T_L^3$ ($L \ge 3$), $c_4^{\rm 3D} = c_4^{\rm 1p} + 6 c_4^{\rm pair} = \frac{1}{82944} + \frac{6}{67392} = \mathbf{\frac{109}{1078272}}$ per edge ($\frac{109}{359424}$ per site). On the 1-cube ($6$ faces, $12$ edges, $1$ pair/edge), $c_4^{\rm cube} = 6 c_4^{\rm 1p} + 12 c_4^{\rm pair} = \mathbf{\frac{5}{19968}} = 0.000250400641$, matching exact 1-cube diagonalization (`-0.000250420` at $d = 0.05$) to $1.9 \times 10^{-8} = O(d^2)$! $\blacksquare$

#### Table 2B — Exact 1-Plaquette & 1-Cube Hilbert-Space Spectral Comparison ($SU(2)$ `dim=91` vs $U(1)$ `dim=334`)

| Coupling $d$ | 1p $\gamma_{\rm KS}$ / $\gamma_{\widehat L_1}$ / $\gamma_{\widehat L_{12}}$ | 1-Cube $SU(2)$ $\gamma_{\rm KS}$ | 1-Cube $SU(2)$ $\gamma_{\widehat L_{f_1}}$ (ratio) | 1-Cube $SU(2)$ $\langle\Omega_{\rm KS}|\Omega_{f_1}\rangle$ | 1-Cube $SU(2)$ Opt $c_1^*/\frac{d}{6}$ ($\gamma_{\rm opt}/\gamma_{\rm KS}$) | 1-Cube $U(1)$ $\gamma_{\rm KS}$ | 1-Cube $U(1)$ $\gamma_{\widehat L_{f_1}}$ (ratio) | 1-Cube $U(1)$ $\langle\Omega_{\rm KS}|\Omega_{f_1}\rangle$ |
|---:|---|---:|---:|---:|---|---:|---:|---:|
| `0.100` | `6.0006` / `6.0004` / `6.0006` | `6.000106` | `5.999967` (`0.99998`) | `1.000000` | `1.000` (`0.99998`) | `1.997380` | `1.996305` (`0.99946`) | `0.999999` |
| `0.400` | `6.0093` / `6.0071` / `6.0093` | `6.001392` | `5.999272` (`0.99965`) | `1.000000` | `1.000` (`0.99965`) | `1.886839` | `1.884667` (`0.99885`) | `0.999728` |
| **`0.728`** | `6.0308` / `6.0236` / `6.0309` | `6.002219` | `5.995933` (**`0.99895`**) | **`0.999997`** | `1.000` (**`0.99895`**) | `1.705945` | `1.617362` (`0.94807`) | `0.996698` |
| **`1.000`** | `6.0580` / `6.0444` / `6.0583` | `5.998804` | `5.988476` (**`0.99828`**) | **`0.999988`** | `0.995` (**`0.99831`**) | `1.756498` | `1.446723` (`0.82364`) | `0.990610` |
| `1.500` | — | `5.970151` | `5.953029` (**`0.99713`**) | **`0.999935`** | `0.990` (**`0.99740`**) | `2.323706` | `1.325902` (`0.57060`) | `0.979085` |
| `2.000` | `6.2277` / `6.1776` / `6.2328` | `5.902424` | `5.874461` (**`0.99526`**) | **`0.999781`** | `0.985` (**`0.99630`**) | — | *(cutoff)* | — |
| `3.000` | — | `5.716052` | `5.557786` (`0.97231`) | `0.998754` | `0.960` (`0.98118`) | — | — | — |
| **`4.000`** | `6.8526` / `6.7090` / `6.9248` | **`5.653134`** | `4.822280` (`0.85303`) | **`0.994076`** | **`0.900` (`0.92223`)** | — | — | — |

**Key Structural Takeaways from Table 2B & `Obs W31-2A`:**
1. On the 1-cube, the $O(d^4)$ variational deficit of $SU(2)$ (`c4_cube = 0.0002504`) is **`295.45×` smaller** than $U(1)$ (`-0.073981`!), and the 1-plaquette Greensite parent $\widehat L_{f_1}$ tracks the true $SU(2)$ Kogut–Susskind gap to **`99.90%`** at the `0.728` $W$-norm wall, **`99.53%`** at `d = 2.0`, and **`92.22%`** (with `0.9941` vacuum overlap!) all the way to **`d = 4.0`** ($b_{\rm Ham} = 2.0$)!
2. Adding the 2-plaquette coupled-cluster term $f_2$ on 1-plaquette cancels $O(d^4)$ identically (`dE` drops `5,150×` at $d = 0.1$ and `100×` at $d = 0.728$), confirming that the extensive shift $E_0^{\rm true} - E_{f_1} = -\frac{109}{1078272} d^4 |E_3|$ is purely a **local, short-range vacuum-energy renormalization** (NOT a spectral-gap instability!).
3. **Exact Open Target (`Open Target W31-3`):** Because `Obs W31-2A` kills global form-bound/LSI comparison, transferring `Thm W31-1B`'s gap of $L_{f_1}$ ($d \le 0.96525$) to true $H_{\rm KS}(d)$ requires a **local spectral-flow / Michalakis–Zwolak stability** argument on $L^2(\nu_{f_1})$ (controlling the *local* commutator $[\widetilde W_e, L_{f_1}]$ using the **exponential correlation decay** already implied by `Thm W31-1B`'s volume-uniform LSI on $\nu_{f_1}$, rather than the extensive sum $\sum_e \widetilde W_e$!).

---

## §4. Block 2C — OpenAI `#71 WILSON_SCALAR_FLOW` × Route B Wave 20 Zero-Cluster 4D Wilson Transfer Mass Gap

OpenAI `#71` (`WILSON_SCALAR_FLOW.md` Eq. (1) & §6) proved that for the isotropic 4D $SU(2)$ Wilson Gibbs measure $\propto \exp(b \sum_p X_p)\,d\mu_0$ on an infinite-time cylinder with any finite spatial torus of sides $M_i \ge 4$, ANY gauge-invariant scalar Poincaré lower bound $\lambda(b) \|f\|_{L^2(\nu)}^2 \le \|df\|_{L^2(\nu)}^2$ on smooth gauge-invariant cylinders immediately implies the exact physical transfer-matrix mass gap:
$$\gamma_{\rm OS}(b) \;\ge\; \sup_{Q > \lambda(b)} \sqrt{\frac{\lambda(b)}{Q}}\,\operatorname{arcosh}\!\left(1 + \frac{Q - \lambda(b)}{3 b}\right) \;>\; 0, \tag{4.1}$$
with **ZERO conditional one-slice constant**, **ZERO one-form gap**, and **ZERO cluster or walk expansion**!

### Theorem W31-2C (`PROVED`, 300-Bit Arb + Lean `W31-L5` — Zero-Cluster 4D Wilson Mass Gap Through `b_W = 0.2145`)
*Combining Route B Wave 20's Red-Team `PROVED UNCONDITIONAL` volume-uniform 4D $SU(2)$ gauge-invariant scalar Poincaré / LSI bounds (`Route E Wave 51 FULL PASS`) with OpenAI `#71` Eq. (1) yields an **unconditional, volume-uniform 4D $SU(2)$ Wilson OS transfer mass gap** on every spatial torus $M_i \ge 4$ for **EVERY real $b_W \in (0, 0.2145]$** (**`+45.2%` past Wave 30's isotropic `b_iso = 0.1477`** and beating Wave 24's spin-foam `0.180` — using purely Riemannian curvature + Polchinski flow + scalar resolvent!):*
1. **Closed-form Lott–O'Neill BE regime $b_W \in (0, \frac{9}{56})$ ($\lambda(b) = \frac{18}{7} - 16 b$):** Because `#71` scales as $\sqrt{2\lambda/(3b)} = O(\sqrt{9/56 - b})$ near the $9/56$ boundary (instead of linear $O(9/56 - b)$!), it beats Wave 4 + Route E Wave 5's Ambient Bridge Grönwall bound (`0.371`) by **`1.903×`** at $b_W = 0.15$!
2. **Polchinski–LSI continuous extension $b_W \in [\frac{9}{56}, 0.2145]$:** Route B's audited 4D Polchinski–LSI gives a strictly positive, volume-uniform $\lambda(b) \ge \rho_{\rm LSI}^{\rm 4D}(b) > 0$ on ALL finite 4D tori $T_{M_0, M_1, M_2, M_3}$ ($M_\mu \ge 3$), which passes to the infinite-time cylinder limit $M_0 \to \infty$ identically and drives $\gamma_{\rm OS}(b) > 0$ uniformly in $(M_1, M_2, M_3)$ across ALL real $b_W \in (0, 0.2145]$!

#### Table 4A — Certified 300-Bit Arb Zero-Cluster 4D $SU(2)$ Wilson Transfer Mass Gaps (`verify_wave31` Block 2C)

| $b_W$ | Exact $\lambda(b) = \frac{18}{7} - 16 b$ | Exact $Q$ Witness | **Certified $\gamma_{\rm OS}(b) \ge$ (`#71` × Route B)** | Comparison vs Previous Non-Cluster / Isotropic Bounds |
|---:|---:|---:|---:|---|
| `0.0100` (`1/100`) | `422/175` (`2.411429`) | `20571/5000` | **`3.636041`** | Zero-cluster, zero-walk! |
| `0.0500` (`1/20`) | `62/35` (`1.771429`) | `2448/625` | **`2.300032`** | Zero-cluster, zero-walk! |
| `0.1000` (`1/10`) | `34/35` (`0.971429`) | `7031/2500` | **`1.559463`** | vs Ambient Bridge Grönwall `1.870` |
| **`0.1477`** (`1477/10000`) | `911/4375` (`0.208229`) | `2677/2500` | **`0.768932`** | Right at Wave 30 `b_iso = 0.1477` endpoint! |
| **`0.1500`** (`3/20`) | `6/35` (`0.171429`) | `4749/5000` | **`0.706070`** | **`1.903×` SHARPER** than Ambient Bridge Grönwall (`0.371`)! |
| `0.1600` (`4/25`) | `2/175` (`0.011429`) | `499/2500` | **`0.205504`** | $\sqrt{\lambda/b}$ square-root advantage near $9/56$! |
| **`(0, 0.2145]`** | $\rho_{\rm LSI}^{\rm 4D}(b) > 0$ (Polchinski) | $Q > \rho_{\rm LSI}^{\rm 4D}$ | **$> 0$ (volume-uniform!)** | **`+45.2%` past Wave 30 `b_iso`**, beats Watson `0.2131` & W24 SF `0.180`! |

#### Table 4B — OpenAI `#71` Finite-Box Scalar Threshold vs Gapless 4D $U(1)$ Maxwell Control

On $2L \times (4L)^3$, massless 4D $U(1)$ Maxwell has lowest gauge-invariant scalar magnetic-curl eigenvalue $\lambda_{\rm Maxwell}^{2L\times(4L)^3} = 4 b \sin^2\!\big(\frac{\pi}{4L}\big) \sim \frac{\pi^2 b}{4 L^2}$ (and $\sim \frac{\pi^2 b}{L^2}$ on $(2L)^4$). Since `#71` §5 requires $\lambda_{\rm req}(L) = C b \left(\frac{\log L}{L - 1}\right)^2$ with asymptotic constant $C > \frac{27}{2}$ (`W31-L5`):
- **Asymptotic ratio over massless 4D $U(1)$:** $\frac{27}{2\pi^2}(\log L)^2 = \mathbf{1.367835}\,(\log L)^2$ on $(2L)^4$ and $\frac{54}{\pi^2}(\log L)^2 = \mathbf{5.471343}\,(\log L)^2$ on $2L \times (4L)^3$ (diverges as $(\log L)^2 \to \infty$, cleanly excluding gapless 4D $U(1)$!).
- **At $b = 2.30, L = 8192$ (`#71` Table line 154):** $\lambda_{\rm req} = 0.000111341$ vs $\lambda_{\rm Maxwell}^{2L\times(4L)^3} = 8.456 \times 10^{-8}$ — ratio **`1,316.64×`**!
- **At $b = 0.8255, L = 512$ ($C = 96$, just above strong-coupling `0.822`):** $\lambda_{\rm req} = 0.01181089$ vs $\lambda_{\rm Maxwell}^{2L\times(4L)^3} = 7.770 \times 10^{-6}$ — ratio **`1,520.08×`**!

---

## §5. Concrete Cross-Swarm Handoffs & Open Targets

1. **Handoff to Route E (Red-Team Audit):** Ready for immediate Wave 55/56 audit: [`verify_wave31_3d_oneill_parent_and_hilbert_ks.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_wave31_3d_oneill_parent_and_hilbert_ks.py) (`2.89s`, 300-bit Arb), [`CheckWave31Algebra.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/CheckWave31Algebra.lean) (`6/6`), and Wave 29 `Patch C29-1/2`.
2. **Handoff to Route B (Track Ω-1):** Our 5-line Cauchy–Schwarz proof of `Thm W31-1A` gives the general $D$-dimensional floor $\operatorname{Ric}_{\mathcal Q_D, \mu_0}^{\rm full} \succeq (2 + \frac{4}{2D-1}) I_{\mathcal H}$ (`14/5` in 3D, `18/7` in 4D) with zero external Foster-resistance imports, and our `Thm W31-2C` immediately converts ANY improvement of Route B's 4D scalar Poincaré/LSI threshold past `b_W = 0.2145` (e.g., via multi-scale Polchinski or `SpIwasaki` 1-slice RP) straight into a zero-cluster 4D Wilson OS transfer mass gap!
3. **Open Target W31-3 (Local Spectral-Flow / Frustration-Free Stability from $H_{\rm parent}$ to $H_{\rm KS}$):** With `Thm W31-1B` establishing an unconditional all-volume gap and LSI of $H_{\rm parent}^{\rm W}(d/6)$ through $d = 0.96525$ (`+32.6%` past the `0.728` $W$-norm wall!) and `Obs W31-2A` ruling out global form bounds, the exact next Hilbert-space frontier is proving **local spectral stability** of the family $H(s) = \widehat L_{f_1} - s\frac{d^2}{72}\Gamma(V, V)$ ($s \in [0, 1]$) using local exponential decay of $\nu_{f_1}$ (Michalakis–Zwolak / Hastings quasi-adiabatic continuation on $L^2(\nu_{f_1})$)!
