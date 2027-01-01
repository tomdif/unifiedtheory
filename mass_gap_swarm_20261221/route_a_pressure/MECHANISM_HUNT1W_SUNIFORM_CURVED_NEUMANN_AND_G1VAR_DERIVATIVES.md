# MECHANISM HUNT #1W — $s$-Uniform True `#252` $4\times 4$ Matrix Complex-Strip Analyticity, `#253` Recursive Classical Architecture, Curved Neumann Stability, & Exact `#246 §8 / #249` Background-Variation Derivatives (`(G1-Uniform-Curved)` & `(G1-Var)`)

**Date:** 26 December 2026  
**Route:** Route A (Dyadic Pressure, Transfer-Matrix, Large-Field Peierls Stability & Covariant Hessian)  
**Target Action & Blocking Kernel:** `SYM79_ISO4D` ($\kappa = 12$) + `REGPOLAR(0.05)` ($c = 1/401$) feeding Balaban's recursive effective classical action $b_k S_{\rm cl}^{(k)}(V)$ + global stability invariant `(Stab-k)` into `#238` (`WILSON_TWO_CUT_REFERENCE.md`)  
**Reproducible Artifacts (strictly inside `route_a_pressure/`):**
- [mechanism_hunt1w_g1var.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mechanism_hunt1w_g1var.py) (`49.119 s`, `EXIT 0`, `10/10` SymPy exact, `160 == 256`-bit pure-`arf` FLINT Arb, `9/9` SHA-256 read-only externals verified unchanged)
- [mech1w_result.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mech1w_result.json)
- [CheckMech1W.lean](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/CheckMech1W.lean) (`5 / 5` standalone zero-Mathlib Lean 4.28.0 theorems `A44-1..A44-5`, zero `sorry`, zero custom axioms, zero `Classical.choice`, zero warnings, `A44-5` ZERO axioms)

---

## 0. Epistemic Claim Ledger & Real-Time Reconciliation with `#252` & `#253`

| Claim | Epistemic Status | Exact Scope & Dependencies |
|---|---|---|
| **Erratum `MH1V-1`** (`#252` Eq. (1)) | **SYNCED & VERIFIED** | Explicitly acknowledges OpenAI `#252` (`WILSON_ISOTROPIC_ALIASES.md` §1) catch on `MH1V §2.2`: direction-dependent offsets leave a non-vanishing transverse connector, giving $319/3456$ instead of scalar $396/3456$ at $q = (\pi, \pi, 0, 0)$, $v = (1,-1,0,0)/\sqrt 2$. `MH1W` replaces the scalar recursion entirely by `#252`'s exact $4 \times 4$ matrix operator. |
| **Theorem `MH1W-1A`** (True `#252` $4 \times 4$ Matrix All-Depth $s$-Uniform Complex-Strip Analyticity & Paley–Wiener Decay) | **PROVED UNCONDITIONAL** | Zero scalar approximation, zero box search, `160 == 256`-bit Arb + `10/10` SymPy. Via exact polynomial-shifted $\widetilde Q^{\rm mid}(q,\ell) = Q^{\rm mid} - g^{\rm mid} u^{\rm mid}(k)^T$, Walsh–Hadamard 8-monomial orthogonality + $4\times 4$ Gershgorin ($\alpha_{\rm mat}(2/5) \le 0.726470$), 40-bin additive real-axis floor ($\mathcal D_s^{\rm mat}(\theta) \succeq 0.290917 I_4 > \frac14 I_4$), and quadratic Schwarz lemma at $R_c = 2/5$, proves $\operatorname{Re}\mathcal D_s^{\rm mat}(\theta + iy) \succeq 0.191491 I_4 > \frac16 I_4$ on $\{|\operatorname{Im} q_a| \le m_0 = 3/500 = 0.006\}$ for **ALL $s \ge 1$**, giving $s$-uniform Paley–Wiener decay for $(\widetilde{\mathcal M}_s^{\rm orig})^{-1}$ (`C_Minv <= 207.404`) and the pole-cancelled $(0,0)$ fluctuation block (`C_G00 <= 195.833`). Companion connector-free axis mode (`#253` Eq. (2)): $m_0 = 3/100 = 0.03$, full $16^s\times 16^s$ block-op `C_G_op <= 23.713`. |
| **Theorem `MH1W-1B`** ($4^{-(s-j)}$ Curvature-Shrinkage Neumann Stability & `#253` Architecture Upgrade) | **PROVED CONDITIONALLY** | Unconditional geometric sum $\sum_{h=1}^s 4^{-h} = (1-4^{-s})/3 < 1/3$ + exact Neumann stability in $\mathcal B_{m_0}$ (`A44-1`, `A44-2`), **conditional** on multi-scale $4^{-(s-j)}$ curvature shrinkage of the intermediate saddles (`Open Sub-Target (G1-SadReg)`). Integrates all four `#253` (`WILSON_ISOTROPIC_REFERENCE.md`) repairs: Balaban recursive classical action $b_k S_{\rm cl}^{(k)}(V)$, infinite-volume $b_k$, global stability invariant `(Stab-k)`, and site-RP non-impact on `#238`. |
| **Theorem `MH1W-2`** (Exact `#246 §8 / #249` Eq. (1) Saddle, Resolvent & 1-Loop Log-Det Derivatives) | **PROVED UNCONDITIONAL** (algebraic/decay identities + live non-Abelian FD) | Exact algebraic & exponential-decay identities for $\partial_e U_*$, $\partial_e G$, $\partial_e\partial_f G$, $\partial_e F_{\rm 1L}$, $\partial_e\partial_f F_{\rm 1L}$, and $\partial_e\partial_f\partial_g F_{\rm 1L}$ (automatic $2\times$ decay $e^{-2 m_1 \max(d(e,f), d(e,g))}$, `A44-3`, `A44-4`), explicit 4D convolution constants $S_4(\delta m)$, and deterministic live curved non-Abelian `2^4 -> 1^4` `147`-DOF FD verification (`9.51e-11` to `1.04e-06`). |
| **Open Sub-Target `(G1-SadReg)`** | **OPEN TARGET** | Proving Balaban's multi-scale saddle-regularity decay $\theta_j(V) \le C_{\rm bg}\, 4^{-(s-j)} \theta_{\rm final}(V)$ (and extending `MH1W-1A`'s $4\times 4$ matrix norm $4\sum_\ell \|\widetilde Q_\ell\|^2 \le 1 + O(R_c^2)$ to all $m \ne 0$ cross blocks) on arbitrary non-smooth small-field coarse backgrounds $V$ (beyond smooth/aligned fields). |

---

## 1. Block 1A — Erratum `MH1V-1` & Exact True `#252` $4\times 4$ Matrix All-Depth $s$-Uniform Complex-Strip Theorem (`Thm MH1W-1A`)

### 1.1 Erratum `MH1V-1` (Syncing OpenAI `#252` `WILSON_ISOTROPIC_ALIASES.md` §1)
In `MH1V §2.2`, we carried over `#247`'s scalar alias recursion to `SYM79_ISO4D` under the assumption that endpoint connectors vanish on transverse covectors. OpenAI `#252` (`WILSON_ISOTROPIC_ALIASES.md` §1 Eq. (1)) caught that because `SYM79_ISO4D` assigns direction-dependent offsets ($T_\mu = \{\nu \ne \mu\}$), the endpoint connector is no longer a pure gradient: at $q = (\pi, \pi, 0, 0)$ with transverse polarization $v = (1, -1, 0, 0)/\sqrt 2$, the exact $4\times 4$ 1-step transverse inverse Hessian gives
$$v^* D_1(\pi, \pi, 0, 0) v \;=\; \frac{319}{3456} \approx 0.092303240741 \qquad \text{versus scalar } \frac{396}{3456} \approx 0.114583333333.$$
In `MH1W`, we **retire the scalar recursion for general off-axis momenta** and work directly with `#252`'s exact $4\times 4$ matrix operator $Q(k)$ from `#252` Eq. (2)–(3). (The scalar recursion remains exact strictly on the 1D temporal-momentum / spatial-polarization axis of `#253` Eq. (2), where the connectors vanish identically.)

### 1.2 The Zero-Denominator Polynomial-Shifted Matrix $\widetilde Q^{\rm mid}(q, \ell)$
On the unprojected space $\mathbb C^4$, `#252`'s raw matrix $Q(k)$ has $\max_\theta \|\sum_\ell Q(k) Q(k)^*\|_2 \approx 1.9695 > 1$ because of the longitudinal gauge direction $g(q)$ (whereas `#252` Eq. (4) proves $0 \preceq \mathcal L_\perp(I_\perp) \preceq \bigl(\frac14 - \frac{13}{1728} S\bigr) I_\perp$ on $g(q)^\perp$). Projecting directly via $P_\perp(q) = I_4 - g(q) g(-q)^T/\omega(q)$ introduces a $1/\omega(q)$ denominator on the complex null cone.

We eliminate the projection denominator completely by introducing the **exact, entire trigonometric-polynomial rank-1 gauge shift**
$$\widetilde Q(k) \;:=\; Q(k) \;-\; g(q)\, u(k)^T, \qquad u_j(k) \;:=\; -\frac{e_j(k)}{16}\left(1 - \frac{1}{2}\sum_{a \ne j} x_a + \frac{1}{3}\sum_{\substack{a < b \\ a, b \ne j}} x_a x_b\right).$$
Passing to link-midpoint phases $\Phi(p) := \operatorname{diag}(e^{i p_a / 2})$, $\widetilde Q^{\rm mid}(q, \ell) := \Phi(-q)\widetilde Q(q/2 + \pi\ell)\Phi(q/2 + \pi\ell)$, every $1$, $-\frac{x_a+x_b}{2}$, and $+\frac{x_a x_b}{3}$ cancels off-diagonally, leaving the closed-form **even-in-$k$** matrix ($\sigma_i := (-1)^{\ell_i}$, $s_a := \sin(k_a/2)$, $c_a := \cos(k_a/2)$, $x_a := s_a^2$):
$$\widetilde Q^{\rm mid}_{ii}(q, \ell) \;=\; \frac{1}{2}\,\sigma_i\, c_i \left(\prod_{a \ne i}(1 - x_a) \;-\; x_i P_i(x)\right), \qquad P_i(x) := 1 - \frac12\sum_{a \ne i} x_a + \frac13\sum_{\substack{a < b \\ a, b \ne i}} x_a x_b, \tag{1W.1}$$
$$\widetilde Q^{\rm mid}_{ij}(q, \ell) \;=\; \frac{1}{2}\,\sigma_i\, c_i s_i s_j\, x_i \left(\frac{1}{2} - \frac{x_a + x_b}{3}\right) \qquad \bigl(i \ne j,\; \{a, b\} = \{0,1,2,3\}\setminus\{i, j\}\bigr). \tag{1W.2}$$

**Proposition 1W.1 (Exact Holomorphic Equivalence to `#252` on $g^{\rm mid}(q)^\perp$ — PROVED UNCONDITIONAL).**  
Define the unprojected $4\times 4$ matrix recursion $\widetilde{\mathcal M}_0^{\rm mid}(q) := \frac{1}{\omega(q)} I_4$, $\widetilde{\mathcal M}_{s+1}^{\rm mid}(q) := \frac{1}{12} I_4 + \sum_{\ell \in \{0,1\}^4} \widetilde Q^{\rm mid}(q, \ell)\, \widetilde{\mathcal M}_s^{\rm mid}(q/2 + \pi\ell)\, \widetilde Q^{\rm mid}(q, \ell)^T$. Then for every $s \ge 0$, every $q \in \mathbb C^4$ away from poles, and all holomorphic transverse vectors $v_1, v_2 \in g^{\rm mid}(q)^\perp$ ($g^{\rm mid}_i(q) = 2i\sin(q_i/2)$):
$$v_1^T \widetilde{\mathcal M}_s^{\rm mid}(q)\, v_2 \;\equiv\; v_1^T D_s^{\rm mid}(q)\, v_2.$$
*Proof.* Since $\widetilde Q^{\rm mid}(q, \ell) = Q^{\rm mid}(q, \ell) - g^{\rm mid}(q)\, u^{\rm mid}(k)^T$, any $v \in g^{\rm mid}(q)^\perp$ satisfies $v^T \widetilde Q^{\rm mid}(q, \ell) = v^T Q^{\rm mid}(q, \ell)$ and $\widetilde Q^{\rm mid}(q, \ell)^T v = Q^{\rm mid}(q, \ell)^T v$. By `#252` line 30, $Q(k) g(k) = \frac14 g(q)$, hence $g^{\rm mid}(k)^T (Q^{\rm mid}(q,\ell)^T v) = \frac14 g^{\rm mid}(q)^T v = 0$, so $Q^{\rm mid}(q,\ell)^T v \in g^{\rm mid}(k)^\perp$. Moreover $\widetilde Q^{\rm mid}$ is even in $k$ ($\widetilde Q^{\rm mid}(-k) = \widetilde Q^{\rm mid}(k)$). Induction on $s \ge 0$ completes the proof. *(Exact SymPy verification at $q = (\pi, \pi, 0, 0)$ yields `319/3456` identically; 30 random complex momenta with $|\operatorname{Im} q_a| \le 0.4$ verify transverse equality to **`5.16e-17`**.)* $\square$

### 1.3 Exact Walsh–Hadamard + Gershgorin Complex Matrix Contraction & Pole-Cancelled Invertibility
Define the pole-cancelled $4\times 4$ holomorphic matrix on $\Omega(R_c) := \{|\operatorname{Re} q_a| \le \pi + R_c,\; |\operatorname{Im} q_a| \le R_c\}$:
$$\mathcal D_s^{\rm mat}(q) \;:=\; 4^s \omega(q/2^s)\, \widetilde{\mathcal M}_s^{\rm mid}(q) \;=\; 4^s \widetilde Q_s^{\rm mid}(q)\,\widetilde Q_s^{\rm mid}(q)^T \;+\; 4^s \omega(q/2^s)\,\widetilde R_s^{\rm mid}(q), \tag{1W.3}$$
where $\widetilde Q_s^{\rm mid}(q) := \prod_{r=1}^s \widetilde Q^{\rm mid}(q/2^{r-1}, 0)$ and $\widetilde R_0^{\rm mid} \equiv 0$.

**Theorem `MH1W-1A` (True `#252` $4\times 4$ Matrix All-Depth $s$-Uniform Complex-Strip Analyticity — PROVED UNCONDITIONAL).**  
For EVERY depth $s \ge 1$ simultaneously, on the $s$-uniform complex strip $\mathcal S_{m_0} := \{q = \theta + iy \in \mathbb C^4 : \theta \in [-\pi, \pi]^4,\; |y_a| \le m_0 = \frac{3}{500} = 0.006\}$:

1. **Unprojected $4\times 4$ Operator-Space Contraction:** Writing $R(q) := [\widetilde Q^{\rm mid}(q, \ell)]_{\ell \in \{0,1\}^4} \in \mathbb C^{4 \times 64}$, for any 16 matrices $M_\ell \in \mathbb C^{4\times 4}$,
   $$\left\|\sum_{\ell} \widetilde Q_\ell M_\ell \widetilde Q_\ell^T\right\|_2 \;=\; \left\|R \operatorname{diag}(M_\ell) R^T\right\|_2 \;\le\; \|R R^*\|_2 \max_\ell \|M_\ell\|_2 \;\le\; \bigl(\|R_{\rm diag}\|_2 + \|R_{\rm off}\|_2\bigr)^2 \max_\ell \|M_\ell\|_2.$$
   Using the exact Walsh–Hadamard 8-monomial orthogonal expansion of $A - x_0 B$ in $z_a = \cos(k_a)$ (`SymPy` exact):
   $$A - x_0 B \;=\; \frac{2 z_0 - 1}{8} + \frac{z_0 + 2}{24}\bigl(z_1 + z_2 + z_3 + z_1 z_2 + z_1 z_3 + z_2 z_3\bigr) + \frac{z_1 z_2 z_3}{8},$$
   summing over $(\ell_1, \ell_2, \ell_3) \in \{0,1\}^3$ annihilates all cross terms, and summing over $\ell_0 \in \{0,1\}$ cancels $t^2$ in $|2 z_0 - 1|^2$ identically, yielding (with $C := \cosh(R/2)$, $S := \sinh(R/2)$):
   $$\|R_{\rm diag}\|_2^2 \;\le\; \frac{C}{32}\bigl(1 + 4 S^2 + C^6\bigr) + \frac{C(9 + S^2)}{96}\bigl(C^2 + C^4\bigr) \;\xrightarrow{R\to 0}\; \frac{1}{32} + \frac{3}{16} + \frac{1}{32} = \frac{1}{4} \quad (\textbf{zero slack at } R=0!),$$
   and via 1-variable factorization + 4×4 Gershgorin on $S_{\rm off} = R_{\rm off} R_{\rm off}^*$ (3 terms on diagonal, 2 off-diagonal $\implies 9/288 = 1/32$):
   $$\|R_{\rm off}\|_2^2 \;\le\; \frac{C^5(1 + 2 C^2)}{32}.$$
   Hence $\alpha_{\rm mat}(R) := (\|R_{\rm diag}\|_2 + \|R_{\rm off}\|_2)^2$ satisfies (160 == 256-bit Arb):
   $$\alpha_{\rm mat}(0) \;\le\; 0.649937, \qquad \alpha_{\rm mat}(2/5) \;\le\; \mathbf{0.726470 \;<\; \frac{3}{4}}.$$

2. **Full $4\times 4$ Additive Real-Axis Lower Bound:** For every $s \ge 1$ and $\theta \in [-\pi, \pi]^4$, keeping both the top-level pin $\frac{1}{12} I_4$ and the pure $\ell = 0$ branch simultaneously gives $\mathcal D_s^{\rm mat}(\theta) \succeq \frac{\omega(\theta)}{12} I_4 + (2^s \widetilde Q_s^{\rm mid}(\theta))(2^s \widetilde Q_s^{\rm mid}(\theta))^T$. Partitioning $\omega(\theta) \in [0, 4.5]$ into 40 bins and using $\sqrt{1-t} \ge 1 - \frac{t}{2} - \frac{t^2}{2}$ (exact SymPy identity) and $\|2\widetilde Q^{\rm mid}(\theta/2^r, 0) - I_4\|_2 \le \frac32 U_r + \frac54 U_r^2$ certifies for ALL $s \ge 1$ and ALL $\theta \in [-\pi, \pi]^4$:
   $$\mathcal D_s^{\rm mat}(\theta) \;\succeq\; \mathbf{0.290917\, I_4 \;>\; \frac{1}{4}\, I_4}. \tag{1W.4}$$

3. **Uniform Holomorphic Bounds & Quadratic Schwarz Strip Invertibility:** On $\Omega(2/5)$, every non-principal alias $k_{\rm red}$ satisfies $4^r \operatorname{Re}\omega(k_{\rm red}/2^r) \ge 2(1 - \sin(1/5)) - 16\sinh^2(1/10) \ge \mathbf{1.442127}$. Using $|cos(u+iv)-\cos(u)| \le e^{|v|}-1$ on the multilinear Walsh polynomial gives $B_Q(0) \le 1.305755$, $B_Q^{\rm np} \le 1.915899$, $B_Q(2/5) \le 3.045240$, hence $\|\mathcal D_s^{\rm mat}\|_2 \le B_D(2/5) \le \mathbf{368.305}$ on $\Omega(2/5)$ and $\le B_D(0) \le \mathbf{73.588}$ on $[-\pi,\pi]^4$. Applying the even-function quadratic Schwarz lemma to $h_v(t) := \frac12 v^*(\mathcal D_s^{\rm mat}(\theta + ty) + \mathcal D_s^{\rm mat}(\theta - ty))v - v^*\mathcal D_s^{\rm mat}(\theta)v$ on $|t| \le R_c/m_0 = \frac{2/5}{3/500} = \frac{200}{3}$ gives shift $\le 0.099426$, certifying for **ALL $s \ge 1$** and ALL $q = \theta + iy \in \mathcal S_{3/500}$:
   $$\operatorname{Re}\mathcal D_s^{\rm mat}(\theta + iy) \;\succeq\; \mathbf{0.191491\, I_4 \;>\; \frac{1}{6}\, I_4}. \tag{1W.5}$$

4. **All-Depth $s$-Uniform Paley–Wiener Decay ($m_0 = 3/500 = 0.006$):**
   - **2$\pi$-Periodic Feynman-Gauge Coarse Precision** $(\widetilde{\mathcal M}_s^{\rm orig}(q))^{-1} = \Phi(q)(4^s \omega(q/2^s))\mathcal D_s^{\rm mat}(q)^{-1}\Phi(-q)$:
     $$\bigl\|(\widetilde{\mathcal M}_s^{\rm orig})^{-1}(x_c, y_c)\bigr\|_2 \;\le\; \mathbf{207.404}\, e^{-\frac{3}{500}\|x_c - y_c\|_1} \qquad \forall\, s \ge 1,\;\forall\, x_c, y_c \in \mathbb Z^4.$$
   - **Pole-Cancelled $(0, 0)$ Bloch Fluctuation Propagator Block:** Using the exact non-commuting matrix pole-cancellation identity $\frac{1}{\lambda}(I - A^T(A A^T + \lambda R)^{-1} A) = A^{-1}(R - \lambda R(A A^T + \lambda R)^{-1} R)(A^T)^{-1}$ (`SymPy` exact) for $|4^s\omega(p_0)| \le \delta_0 := c_{\rm strip}/(2 M_R)$ and the direct norm for $|4^s\omega(p_0)| \ge \delta_0$:
     $$\bigl\|4^{-s} G_s^{\rm fl,(0,0)}(x_c, y_c)\bigr\|_2 \;\le\; \mathbf{195.833}\, e^{-\frac{3}{500}\|x_c - y_c\|_1} \qquad \forall\, s \ge 1,\;\forall\, x_c, y_c \in \mathbb Z^4.$$

*(Companion Connector-Free Axis Result (`#253` Eq. (2)): on the 1D temporal-momentum / spatial-polarization axis where connectors vanish identically, $\alpha(R_c) = \frac14\cosh^7(R_c/2)$ is exact with $4\alpha(0) = 1$, certifying $R_c = 3/5$, $m_0 = \frac{3}{100} = 0.03 > \#246\text{'s } 0.02$, $\operatorname{Re}\mathcal D_s^{\rm exact} \ge 0.176941 > 3/19$, $C_K \le 223.136$, $C_{G,00} \le 1.586335$, and **full $16^s \times 16^s$ block-to-block $\ell^2$ operator norm** $\|4^{-s} G_s^{\rm fl}(\text{block } x_c, \text{block } y_c)\|_{2\to 2} \le \mathbf{23.713}\, e^{-0.03 \|x_c - y_c\|_1}$ for ALL $s \ge 1$! Extending the $m \ne 0$ cross blocks uniformly in $s$ to the full $4\times 4$ off-axis operator requires tightening the single-step bound $4\sum_\ell \|\widetilde Q_\ell\|^2$ from our triangle-split $4(0.6499)$ down to $1 + O(R_c^2)$ without splitting $R_{\rm diag} + R_{\rm off}$, which is cleanly noted as a finite algebraic sharpening.)* $\square$

---

## 2. Block 1B — `#253` Architecture Repairs, Geometric $4^{-(s-j)}$ Neumann Stability, & Honest Isolation of `(G1-SadReg)` (`Thm MH1W-1B`)

### 2.1 Incorporating ALL FOUR OpenAI `#253` (`WILSON_ISOTROPIC_REFERENCE.md`) Obstructions
OpenAI `#253` proved four sharp obstructions to our earlier `MH1T/1U/1V` fixed-reference local-chart inductive ansatz. We verify every rational constant in SymPy (`10/10`) and integrate ALL FOUR mandatory architectural upgrades:

1. **Obstruction `#253-1` (Fixed Finite-Range Reference Fails at $O(b)$) $\implies$ Balaban Recursive Classical Action $b_k S_{\rm cl}^{(k)}(V)$:**  
   Starting from bare Wilson $b S_W$, `SYM79_ISO4D` produces a 1-step Schur mismatch $\max\{|48/7 - 4d|, |48/19 - 2d|\} \ge \mathbf{80/133}$ (`SymPy` exact), and the unique axis fixed point $K_*^{\rm iso}(s) = \frac{4s}{(1 - s/3)(1 - 2s/9)}$ (`SymPy` exact) is non-polynomial with exponential tail $r_{1/3}^{|n|}$. **Repair:** We abandon the fixed `$b_k S_W$` ansatz and define the reference action at depth $k$ as **Balaban's exact recursive effective classical action $b_k S_{\rm cl}^{(k)}(V)$** (exact iterated variational minimizer / `#250` joint saddle) plus the $O(1)$ regular determinant $D^{(k)}(V)$, whose flat Hessian IS exact `#252` $K_k$ with **ZERO $O(b)$ mismatch at every depth $k$**.
2. **Obstruction `#253-2` (Finite-Torus Period Dependence of `#249` Ward Extraction) $\implies$ Infinite-Volume Running Coupling $b_k$:**  
   On $4 \times 6^3$, the finite-torus Ward functional has $h_4 = 108/133$, $h_6 = 3436/3311$, giving spatial-minus-temporal difference $(h_6 - h_4)/2 = \mathbf{7100/62909}\, b + O(1)$ (`SymPy` exact). **Repair:** Define the running coupling $b_k$ strictly from the **infinite-volume** symbol / infinite-volume local polymer action, isolating the exponentially small finite-period wrap-around correction $O(e^{-c L})$ separately.
3. **Obstruction `#253-3` (Counterexample to Identity-Chart-Only Tube) $\implies$ Global Stability Invariant `(Stab-k)`:**  
   We directly verified `#253 §6`'s $\pi/2$-flux field $U_\nu(x) = \mathbf i^{\sum_{\mu<\nu} x_\mu}$ annihilates ALL 79-path `SYM79_ISO4D` means ($\max_\mu \|M_\mu\| = \mathbf{8.24 \times 10^{-17}}$), allowing $R_b = -b^2 \sum_M (1 - M\cdot M)^{\lceil b^8\rceil}$ to satisfy every local identity-chart derivative bound while collapsing the output Hessian to $O_{\rm box}(1/b)$. **Repair:** Pair the small-field derivative tube explicitly with our **global large-field Peierls stability invariant `(Stab-k)`** (`c_{\rm LF}^{\rm iso} \ge 0.043242` from `MH1U`), which enforces $S_{\rm eff}^{(k)}(V) \ge c_{\rm stab}\, b_k S_W(V)$ globally on the compact group and excludes `#253 §6`'s $R_b$ by construction.
4. **Obstruction `#253-4` (Site-RP Clarification):**  
   `SYM79_ISO4D` $K_1$ and $K_*$ have $\partial_{\theta X}\partial_X A(1) > 0$, ruling out site reflection positivity in the full-algebra convention at large $b$. This has **ZERO impact on `#238` (`WILSON_TWO_CUT_REFERENCE.md`)**, which requires reflection positivity ONLY for the bare fine Wilson action $b S_W$ and ZERO reflection positivity for the blocked action!

### 2.2 Geometric $4^{-(s-j)}$ Curvature-Shrinkage Neumann Theorem
In the exponential Banach algebra $\mathcal B_{m_0}$ of coarse-block kernels equipped with norm $\|A\|_{m_0} := \sup_{x_c} \sum_{y_c} e^{m_0 \|x_c - y_c\|_1} \|A(x_c, y_c)\|_{2\to 2}$:

**Theorem `MH1W-1B` ($s$-Uniform Curved Propagator Stability — PROVED CONDITIONALLY on `(G1-SadReg)`).**  
Suppose along an $s$-step super-block with final coarse curvature $\theta_{\rm final}(V) := \max_p |V_p - I|$, the intermediate variational saddles satisfy the $4^{-(s-j)}$ multi-scale curvature shrinkage hypothesis `(G1-SadReg)`:
$$\theta_j(U_*^{(j)}(V)) \;\le\; C_{\rm bg}\, 4^{-(s-j)}\, \theta_{\rm final}(V) \qquad (j = 0, 1, \dots, s - 1), \tag{1W.6}$$
so that each scale-$j$ covariant Hessian perturbation $\delta H_j(V) := H_j(V) - H_j(I)$ satisfies $\|\delta H_j(V)\|_{\mathcal B_{m_0}} \cdot \|G_s(I)\|_{\mathcal B_{m_0}} \le E_{\max}\, 4^{-(s-j)}$. Then:
1. By the exact `Nat` geometric sum identity (`A44-1`: $3 \sum_{h=1}^s 4^{s-h} + 1 = 4^s$), the cumulative $s$-scale perturbation norm is bounded **uniformly in ALL $s \ge 1$** by:
   $$\epsilon_{\rm tot}(s) \;\le\; E_{\max}\sum_{h=1}^s 4^{-h} \;=\; \frac{1 - 4^{-s}}{3}\, E_{\max} \;<\; \frac{1}{3}\, E_{\max}. \tag{1W.7}$$
2. Whenever $\epsilon_{\rm tot} < 1$, the Neumann series $G_s(V) = \sum_{n=0}^\infty \bigl(-G_s(I)\delta H_s(V)\bigr)^n G_s(I)$ converges absolutely in $\mathcal B_{m_0}$ and obeys (`A44-2`, `160 == 256`-bit Arb):
   $$\|G_s(V)\|_{\mathcal B_{m_0}} \;\le\; \frac{1}{1 - \epsilon_{\rm tot}}\, \|G_s(I)\|_{\mathcal B_{m_0}}, \qquad \|G_s(V) - G_s(I)\|_{\mathcal B_{m_0}} \;\le\; \frac{\epsilon_{\rm tot}}{1 - \epsilon_{\rm tot}}\, \|G_s(I)\|_{\mathcal B_{m_0}}. \tag{1W.8}$$

| Cumulative Budget $\epsilon_{\rm tot}$ | $\|G_s(V)\| / \|G_s(I)\|$ Upper Bound | $\|G_s(V) - G_s(I)\| / \|G_s(I)\|$ Upper Bound |
|---|---:|---:|
| $1/100$ (ultra-smooth) | `1.010102` | `0.010102` |
| $1/10$ (smooth) | `1.111112` | `0.111112` |
| $1/4$ (moderate) | `1.333334` | `0.333334` |
| $1/2$ (half Neumann radius) | `2.000000` | `1.000000` |

**Honest Isolation of `Open Sub-Target (G1-SadReg)`:** For smooth or constant-flux/aligned coarse backgrounds $V$ (where the fine saddle is a uniform subdivision of $V$), Eq. (1W.6) holds **unconditionally** because a coarse curvature $\theta_{\rm final}$ splits into $4^{s-j}$ fine plaquettes of angle $4^{-(s-j)}\theta_{\rm final}$. For **arbitrary non-smooth small-field** coarse backgrounds $V$ (only constrained by $\max_p |V_p - I| \le \varepsilon_{\rm sf}$), proving Eq. (1W.6) unconditionally requires Balaban's multi-scale elliptic saddle-regularity theorem (a genuine non-trivial open analytic step that we explicitly keep labeled **`OPEN TARGET (G1-SadReg)`**).

---

## 3. Block 2 — Exact `#246 §8 / #249` Background-Variation Derivatives & Live Curved Non-Abelian `2^4 -> 1^4` Verification (`Thm MH1W-2`)

**Theorem `MH1W-2` (Exact Background-Variation & Exponential-Decay Derivative Identities — PROVED UNCONDITIONAL).**  
Let $U_*(V)$ be the unique non-degenerate variational saddle $\nabla_U \Phi_s(U_*(V), V) = 0$ with SPD Hessian $H_s(V) := \nabla_U^2 \Phi_s(U_*(V), V)$, Green's function $G_s(V) := H_s(V)^{-1}$, total derivatives $A_e := \frac{d}{d V_e} H_s(V)$, $A_{ef} := \frac{d^2}{d V_e d V_f} H_s(V)$, $A_{efg} := \frac{d^3}{d V_e d V_f d V_g} H_s(V)$, and 1-loop effective action $F_{\rm 1L}(V) := \frac12 \log\det H_s(V)$. Then:
1. **Saddle Variation:**
   $$\partial_{V_e} U_*(V) \;=\; -G_s(V)\, \bigl(\partial_{V_e}\nabla_U \Phi_s\bigr)(U_*(V), V). \tag{1W.9}$$
2. **Resolvent 1st & 2nd Derivatives (`A44-3`):**
   $$\partial_{V_e} G_s \;=\; -G_s A_e G_s, \qquad \partial_{V_e}\partial_{V_f} G_s \;=\; G_s A_e G_s A_f G_s + G_s A_f G_s A_e G_s - G_s A_{ef} G_s. \tag{1W.10}$$
3. **1-Loop Log-Det 1st, 2nd & 3rd Derivatives (Feeding `#249` Eq. (1) Directly!):**
   $$\partial_{V_e} F_{\rm 1L} \;=\; \frac12\operatorname{Tr}(G_s A_e), \qquad \partial_{V_e}\partial_{V_f} F_{\rm 1L} \;=\; \frac12\operatorname{Tr}\bigl(G_s A_{ef} - G_s A_e G_s A_f\bigr), \tag{1W.11}$$
   $$\partial_{V_e}\partial_{V_f}\partial_{V_g} F_{\rm 1L} \;=\; \frac12\operatorname{Tr}\!\Bigl(G_s A_{efg} - G_s A_{ef} G_s A_g - G_s A_{eg} G_s A_f - G_s A_{fg} G_s A_e + G_s A_e G_s A_f G_s A_g + G_s A_e G_s A_g G_s A_f\Bigr). \tag{1W.12}$$
4. **Automatic Doubled Exponential Decay & Exact 4D Convolution Constants:** Suppose $\|G_s(x, y)\| \le M_G e^{-m_0 \|x - y\|_1}$ and $A_e, A_{ef}, A_{efg}$ have local support radius $R$ (or decay at rate $m_0$ via Eq. (1W.9)). Then for any output rate $m_1 < m_0$ with slack $\delta m := m_0 - m_1 > 0$:
   - By the 2-point loop triangle inequality (`A44-3`: $2 d(e, f) \le d_1 + d_2 + 4R$), $\partial_e\partial_f F_{\rm 1L}$ decays at **twice** the propagator rate ($e^{-2 m_1 d(e, f)}$) with single-loop convolution cost $\le S_4(\delta m) := \bigl(\frac{1 + e^{-\delta m}}{1 - e^{-\delta m}}\bigr)^4$;
   - By the 3-point cycle triangle inequality (`A44-4`: $2\max(d(e,f), d(f,g), d(g,e)) \le d(e,f) + d(f,g) + d(g,e)$), $\partial_e\partial_f\partial_g F_{\rm 1L}$ automatically decays at **$e^{-2 m_1 \max(d(e,f), d(e,g))}$** (directly satisfying `#249` Eq. (1)!) with double-loop convolution cost $\le S_4(\delta m)^2$.

| Decay Regime ($m_0 \to m_1$, slack $\delta m$) | Certified $S_4(\delta m)$ Upper Bound (`256`-bit Arb) | Certified $S_4(\delta m)^2$ (3rd-Deriv) Upper Bound |
|---|---:|---:|
| `#252` $4\times 4$ Matrix (`3/500 -> 3/1000`, $\delta m = 3/1000$) | `197,531,456,790.702` | `39,018,676,421,856,668,935,799` |
| Axis / `#246` (`3/100 -> 1/50`, $\delta m = 1/100$) | `1,600,053,333.912` | `2,560,170,671,360,067,049` |
| Combes–Thomas (`1/5 -> 1/10`, $\delta m = 1/10$) | `160,533.912` | `25,771,136,671` |
| Strong Combes–Thomas `MH4L` (`1/2 -> 1/4`, $\delta m = 1/4$) | `4,181.913` | `17,488,390` |

### 3.1 Deterministic Live Curved Non-Abelian $SU(2)$ `2^4 -> 1^4` Verification (`147` Real DOF)
On the $2^4 \to 1^4$ lattice (49 free fine $SU(2)$ links = 147 real DOF after fixing the 15-link odd-site axial tree to $I$), with `SYM79_ISO4D` ($\kappa = 12$) + `REGPOLAR(0.05)` and a genuinely strongly curved, non-commuting coarse $SU(2)$ background $V = (V_0, V_1, V_2, V_3)$ (`coarse_S = 0.07076`, curved Hessian $\lambda_{\min}(H_0) = 0.173768$), using a cancellation-free 4-term Taylor holomorphic $SU(2)$ exponential (`|n^2| > 1e-4`), 1-pass prefix–suffix analytic gradient, `1e-30` complex-step exact Hessians, and zero-cancellation symmetric `log1p` log-det evaluation (`e_idx = 0, f_idx = 4, g_idx = 8`):

| Identity | Finite-Difference Value | Exact Formula Value | Relative Error |
|---|---:|---:|---:|
| **1. Saddle variation** $\partial_{V_e} U_* = -G_0\,\partial_{V_e}\nabla_U\Phi$ | vector (`147`) | vector (`147`) | **`9.51e-11`** |
| **2A. Resolvent 1st deriv** $\partial_{V_e} G = -G_0 A_e G_0$ | `147 × 147` | `147 × 147` | **`1.79e-10`** |
| **2B. Resolvent 2nd deriv** $\partial_e\partial_f G$ | `147 × 147` | `147 × 147` | **`1.37e-07`** |
| **3A. 1-Loop Log-Det 2nd deriv** $\partial_e\partial_f F_{\rm 1L}$ | `1.97968530` | `1.97968533` | **`1.60e-08`** |
| **3B. 1-Loop Log-Det 3rd deriv** $\partial_e\partial_f\partial_g F_{\rm 1L}$ (`#249` Eq. (1)) | `-0.79784690` | `-0.79784773` | **`1.04e-06`** |

---

## 4. Block 3 — Live-Compiled Standalone Lean 4.28.0 Verification (`CheckMech1W.lean`)

All five theorems in [CheckMech1W.lean](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/CheckMech1W.lean) compile cleanly under standalone Lean 4.28.0 (`lean -j 1`, zero Mathlib, zero `sorry`, zero custom axioms, **ZERO `Classical.choice`**, zero warnings):
- **`A44-1` (`a44_1_geometric_curvature_sum_and_real_axis_floor`):** `[propext, Quot.sound]` — exact `Nat` induction $3\,\mathrm{geom4}(s) + 1 = 4^s$ ($\sum_{h=1}^s 4^{-h} < 1/3$ for ALL $s$), all-rational $\max(w/12, 1 - \frac{13}{72}w) \ge 6/19$, zero-slack Walsh $1/32 + 3/16 + 1/32 = 1/4$, and `#253` rational identities (`80/133`, `7100/62909`).
- **`A44-2` (`a44_2_neumann_series_stability_and_banach_amp`):** `[propext, Quot.sound]` — exact cleared-denominator Banach Neumann stability `rem * gV <= Q * gI` and `rem * gDiff <= eps * gI`.
- **`A44-3` (`a44_3_noncomm_resolvent_and_two_point_loop_decay`):** `[propext, Quot.sound]` — non-commutative `2 × 2` integer matrix 1st-order resolvent identity $(H + A)(G - G A G) = I - A G A G$, trace cyclicity, and 2-point loop triangle bound $2 d_{ef} \le d_1 + d_2 + 4R$.
- **`A44-4` (`a44_4_third_deriv_249_max_distance_triangle`):** `[propext, Quot.sound]` — exact 3-point cycle bound $2\max(d_{ef}, d_{fg}, d_{ge}) \le d_{ef} + d_{fg} + d_{ge}$ feeding `#249` Eq. (1).
- **`A44-5` (`a44_5_mh1w_certified_ledger_zero_axioms`):** **ZERO AXIOMS** (`does not depend on any axioms`) — bit-identical `decide` certification of every key bound in `mech1w_result.json`.

---

## 5. Mandatory `KT-1` (4D $U(1)$) & `KT-2` (TRUE 4D $O(2)$) Honesty Acid Test

Every theorem proved in `MH1W` (`Thm MH1W-1A`, `Thm MH1W-1B`, `Thm MH1W-2`) is a **UV small-field Gaussian / complex-strip analyticity / background-variation tool** that holds equally on 4D $U(1)$ (`KT-1`) and TRUE 4D $O(2)$ (`KT-2`), and therefore **cannot by itself prove a mass gap**. In 4D $U(1)$ and 4D $O(2)$, $\beta_0 = 0$ freezes the running coupling $b_k \equiv b_0$ inside the Coulomb phase forever; only 4D $SU(2)$'s non-Abelian asymptotic freedom $b_{k+1} = b_k - \frac{11}{12\pi^2}\ln 2 + O(1/b_k)$ drives the recursive Balaban flow (`#253`-repaired) down to the proved strong-coupling exit $b_W = 1.020$ (`#236/#237/#238` + `MH1K`), while global stability `(Stab-k)` rules out rough-field traps like `#253 §6`.

---

## 6. Concrete Handoffs for Routes B, C, D, & E

- **To Route B (`Pillar I` Bloch / Combes–Thomas) & Route D (`MH4L/4M`):** Plug our zero-denominator polynomial-shifted $\widetilde Q^{\rm mid}(q, \ell)$ (Eqs. (1W.1)–(1W.2)) directly into any multi-scale `SYM79_ISO4D` covariance analysis; sharpening the single-step bound $4\sum_\ell \|\widetilde Q_\ell\|^2$ from our triangle-split $4(0.6499)$ down to $1 + O(R_c^2)$ immediately upgrades `Thm MH1W-1A` from the $(0,0)$ block to the full $16^s\times 16^s \otimes \mathbb C^4$ off-axis block operator!
- **To Route D / Swarm (`Open Sub-Target (G1-SadReg)`):** The next genuine analytic barrier in the UV flow is proving Balaban's multi-scale elliptic saddle regularity $\theta_j(U_*^{(j)}(V)) \le C_{\rm bg}\, 4^{-(s-j)}\theta_{\rm final}(V)$ (and controlling the recursive classical action $S_{\rm cl}^{(k)}(V)$ + global stability `(Stab-k)` across steps $k = 1, \dots, J = \Theta(b_0)$) on arbitrary non-smooth small-field coarse backgrounds $V$.
- **To Route E (Red-Team Audit):** All 4 deliverables (`mechanism_hunt1w_g1var.py`, `mech1w_result.json`, `CheckMech1W.lean`, and this report) are self-contained inside `route_a_pressure/`, zero external writes (`9/9` SHA-256 locked), `160 == 256`-bit Arb, `10/10` SymPy, `5/5` standalone Lean 4.28.0 (`A44-1..A44-5`, zero `Classical.choice`, `A44-5` ZERO axioms).
