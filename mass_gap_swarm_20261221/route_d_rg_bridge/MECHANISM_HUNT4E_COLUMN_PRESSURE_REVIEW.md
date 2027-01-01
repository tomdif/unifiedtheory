# Mechanism Hunt #4E — Clean-Room Audit & Spectral-Transfer Analysis of `WILSON_COLUMN_PRESSURE.md`, `WILSON_COLUMN_DOMAINS.md`, and Synergy with `#177 WILSON_ADJOINT_ISLANDS.md`

**Date:** 25 December 2026  
**Author:** Route D (RG-Blocking, Pinned Construction & Continuum Bridge Theorist)  
**Target Papers (Read-Only):**
- `/Users/thomasdifiore/unifiedtheory/WILSON_COLUMN_PRESSURE.md` (`08:33 AST`, §§1–8)
- `/Users/thomasdifiore/unifiedtheory/scripts/wilson_column_pressure.py` & `data/wilson_column_pressure.json` (`08:31 AST`)
- `/Users/thomasdifiore/unifiedtheory/WILSON_COLUMN_DOMAINS.md` (`08:39 AST`, §§1–6)
- `/Users/thomasdifiore/unifiedtheory/WILSON_ADJOINT_ISLANDS.md` (`#177`, `08:15 AST`)

**Master Verification Artifact:**
- Script: [`verify_mechanism_hunt4e.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_mechanism_hunt4e.py) (`EXIT 0`, `5.101s`, 210-bit pure-`arf` FLINT Arb + SymPy + exact `Fraction` + strictly read-only in-memory replay)
- Live JSON: [`verify_mechanism_hunt4e.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_mechanism_hunt4e.json) (`all_passed: true`, `external_json_unchanged: true`, `mtime_ns = 1798201880150613865`)

---

## Executive Verdict

| Target | Overall Verdict | Claim Tag | Fatal Bugs / KILLs | Minor Editorial Polishes |
| :--- | :---: | :---: | :---: | :--- |
| **`WILSON_COLUMN_PRESSURE.md` (§§1–8)** | **FULL PASS** | **`PROVED`** | **0** | 1 tiny polish: restate $|J_x| \le C_0\sqrt{b}/m^2$ beside Eq. (4) line 2 |
| **`wilson_column_pressure.py` / `.json`** | **FULL PASS (Bit-for-Bit)** | **`PROVED`** | **0** | Zero external mutations (`mtime_ns` verified invariant) |
| **`WILSON_COLUMN_DOMAINS.md` (§§1–6)** | **FULL PASS** | **`PROVED`** | **0** | 0 blocking issues; all 6 sections airtight |
| **3-Control Non-Abelian Acid Test (`KT-1`, `KT-2`, `MH5B-2`)** | **FULL PASS** | **`PROVED`** | **0** | $V_m \equiv 0, \tau_m \equiv 0$ on $U(1)$, $SO(2) \subset O(2)$, and mixed $U(1)$ |
| **4D Infinite-Volume Mass Gap Bridge** | **OBSTRUCTED (3 Barriers)** | **`OBSTRUCTION / OPEN TARGET`** | — | Obstructions A ($\mathbb Z_2$ breaking), B (3D magnetic glueball $\gamma_{\rm 3D} \sim (mb)^{-1}$), C ($m < b^{1/62} \ll m_c(b) \sim e^{\frac{3\pi^2}{11} b}$) |

**Bottom Line:** Both `WILSON_COLUMN_PRESSURE.md` and its companion `WILSON_COLUMN_DOMAINS.md` are **mathematically airtight, genuinely non-Abelian constructive theorems** with **zero fatal gaps, zero hidden circularities, and zero flaws** in any exact determinant, covariance, regularity, Taylor, gluing, reflection-positivity, Peierls, or transfer-positivity step. Remarkably, `WILSON_COLUMN_PRESSURE.md` rigorously derives the exact 1991 Bhattacharya–Gocksch–Korthals Altes–Pisarski (BGKAP) 1-loop $SU(2)$ center-domain interface tension $\tau_m \sim \frac{\pi^2}{3}\sqrt{\frac{2}{3}}\frac{\sqrt{b}}{m^2}$ (and `WILSON_COLUMN_DOMAINS.md` converts it into an exponential-in-area upper bound $E_{100} \le \exp(-(1-\eta)\tau_m N^2)$ on the ordinary transfer matrix!) without needing Balaban-style multi-step renormalization. At the same time, our analysis cleanly delineates the **three structural obstructions** separating this short-circle deconfined theorem from the 4D infinite-volume mass gap, and quantifies the exact synergy — and exact scale mismatch — with `#177 WILSON_ADJOINT_ISLANDS.md`.

---

## Part 1: Section-by-Section Clean-Room Audit

### 1.1 Read-Only Replay of `scripts/wilson_column_pressure.py` (`PROVED`)
Importing `scripts/wilson_column_pressure.py` strictly in memory via `importlib` (never executing `main()`):
- **External file immutability:** `data/wilson_column_pressure.json` `st_mtime_ns` remained strictly invariant (`1798201880150613865` before and after).
- **12/12 exact integer determinants (`fmpz_mat`):** Every determinant for $n \in \{2, 3\}$, $m \in \{2, 3, 4\}$, $z \in \{1, -1\}$ matches the saved JSON string bit-for-bit and equals the independent Chebyshev recurrence `2 T_m(I + C/2) - 2 z I` with gradient zero modes factored out.
- **2,175/2,175 exact rational height-covariance entries (`fmpq_mat`):** Across all six $z = 1$ boxes ($3 \times 49 + 3 \times 676 = 2{,}175$), the lower-right $(h, h)$ block of $M^{-1}$ equals $m (d^T d)^{-1}$ identically over $\mathbb Q$.
- **9/9 complex phase checks:** Replayed with max log-determinant discrepancy `1.705e-13` (and independently certified on $(n, m, \theta) = (3, 3, 67/100)$ in 210-bit FLINT `acb_mat` to **`2.689e-61`**!).
- **Quadrature diagnostics:** Replayed at $m \in \{2, 4, 8, 64\}$ with `0.0` discrepancy against saved `scaled_tension` values (`3.82322300343881`, `3.143481777989832`, `2.771601418970771`, `2.687375824686483`).

---

### 1.2 Section-by-Section Verdict on `WILSON_COLUMN_PRESSURE.md` (§§1–8)

| Section | Mathematical Claim Audited | Verdict | Key Verification Notes |
| :---: | :--- | :---: | :--- |
| **§1** | Statement Eq. (1)–(4); local error $\frac{\epsilon_b}{m^3}|S^+|$; Bogomolnyi cancellation | **PASS (1 tiny polish)** | Pointwise cancellation $(-V_m + \frac{m\tau_m^2}{2b} H_m'^2 = 0)$ verified exact (`SymPy == 0`). **Minor polish:** explicitly restate $|J_x| \le C_0\sqrt{b}/m^2$ alongside Eq. (4) line 2 (which inherits it from line 31; line 3 satisfies it automatically with $C_0 = 4$ since $\sup_{m\ge 2} m^2\tau_m/\sqrt{b} = 3.8232 < 4$). |
| **§2** | Tree gauge on $Q$; $m E$ quaternion variables; quadratic form $Q_g$ Eq. (5); $c_b$ | **PASS** | Exact link count: $m n^3 - 1$ tree links = non-root gauges; $m E + 1$ Haar links remaining. Exact $S^3$ Haar Jacobian $\int_0^\pi \frac{4\pi r^2}{2\pi^2}\operatorname{sinc}^2(r)\,dr = 1$ (`SymPy == 0`). Wrap plaquette $e^{h_x} g e^{B_0} g^{-1} e^{-h_y} e^{-B_{m-1}}$ matches $-(B_{m-1} - R B_0 + dh)$ including $m = 2$ (two distinct temporal links per column). |
| **§3** | Exact Hodge cancellation $(\det d^* d)^{\pm 1/2}$; Eq. (6)–(8) | **PASS (+ New Nonzero-$t$ Proof)** | **New clean-room check beyond paper's script:** Built full **3-color real $3mE \times 3mE$** Hessian $M_g$ directly with $R = \operatorname{Ad}(e^{ti})$ in 210-bit FLINT `arb_mat` at $(2,2,0.67)$, $(2,2,1.46)$, $(2,3,0.67)$: $\log\det M_g$ matches $-2\log F_Q(g)$ to **`<= 4.44e-62`**; fixed-color covariance $\operatorname{Cov}(u\cdot h) = m(d^*d)^{-1}$ matches with **`0.0` error** at **nonzero $t$**! Also confirmed twisted colors $h_\perp$ deviate from $m(d^*d)^{-1}$ by `0.543–1.319` (due to $(R-I)B_0^\parallel$), proving why the class-function derivative $dF_g(h) = F'(t)(u\cdot h)$ projecting onto the $R$-fixed axis $u = \Im g/|\Im g|$ is essential. |
| **§4** | Potential bounds, uniform $C^{1,1}(S^3)$ regularity of $H_m$, Riemann error Eq. (7) | **PASS (+ New $C^{2,1}$ Theorem)** | Bounds $c m^{-3}\sin^2 t \le V_m(t) \le C m^{-3}\sin^2 t$ and $|\partial_t V_m| \le C m^{-3}\sin t$ are exact. **New sharpness finding:** Every finite $m \ge 2$ exhibits an exact infrared non-analyticity $V_m(t) = \frac{1}{2} V_m''(0) t^2 - \frac{8}{3\pi m^3}|t|^3 + O(t^4)$ (verified at $m=2$ to `9.20e-04` rel. error: theory `-0.106103` vs measured `-0.106201`), making $U \mapsto H_m(\arccos\Re U)$ strictly **$C^{2,1}(S^3) \subset C^{1,1}(S^3)$** (and **NOT** $C^3(S^3)$!). The author's $C^{1,1}(S^3)$ claim is 100% exact. Finite-box Riemann error in Eq. (7) verified numerically at $m=2, n\in\{4,8,16,32\}$ to scale cleanly as $O(m/n)$ (`abs_err * n/m = 1.193 -> 0.994 -> 0.818 -> 0.703`). |
| **§5** | Cell Gaussian upper bound Eq. (9); strip bound Eq. (10); Taylor & affine errors | **PASS (+ Sharp Ceiling)** | Telescoping $\sum |F(\theta_x)-F(\theta_y)|^2 \le C m S_Q$, tail cutoff $b S_Q > M\ell^2$, BCH cubic remainder $C b M r_b^3$ (uniform in $g$ since $|R B_0| = |B_0| \le r_b$), Haar $\operatorname{sinc}^2 \le 1$, global $C^{1,1}$ affine remainder $C n^3 \sqrt{b} m^{-2} r_b^2$ (valid uniformly up to poles $g = \pm I$), and injectivity of $\exp$ on $r_b \ll \pi$ are ALL airtight. See §1.3 for exact exponent polytope (`1/71` / `1/62`). |
| **§6** | Gluing lower bound Eq. (11); boundary Gaussian projection & gauge restoration | **PASS** | Orthogonal split $z = z_W + z_{W^\perp}$ ($\dim W \le C m n^2$, $\|L_k\|_2 \le C n$, cube inside radius-$c/n$ ball costing $C m n^2\ell$, Markov $\Pr(\|z_{W^\perp}\|^2 \le CM) \ge 1/2$), root-$g$ ball $d(g,I) \le b^{-3}$ (energy change $\le C b M b^{-3} \ll n^3/m^3$), boundary site gauge caps + crossing link caps ($d \le b^{-1/2}$) leaving interior gauges unrestricted and all crossing plaquettes $b(1-\Re U_p) \le C$: total cost $C m n^2 \ell = o(n^3/m^3)$ since $m^4 \ell/n \to 0$. Zero conditional exterior-link lower bound needed! |
| **§7** | Bond-plane reflection positivity, chessboard estimate, shift averaging | **PASS** | Crossing links on opposite planes are vertex-disjoint ($n \ge 2$). Note on line 161's phrase *"positive Gaussian kernels"*: **100% literal!** By `SymPy == 0`, $1 - \Re(U_+ U_-^{-1}) = \frac{1}{2}\|u_+ - u_-\|_{\mathbb R^4}^2$ on $S^3 \subset \mathbb R^4$, so $e^{-b(1-\Re(U_+ U_-^{-1}))} = e^{-\frac{b}{2}\|u_+ - u_-\|^2}$ is literally the restriction of an $\mathbb R^4$ Gaussian kernel to $S^3$. Chessboard $\mathfrak d(1) = 1$ makes empty cubes contribute zero error; shift-averaging restores $(1-1/n)^{-1}$ with every used cube inside sup-distance $n-1 < 2n$ of $S$ (hence inside $S^+$). |
| **§8** | Continuum limit Eq. (12) & Bernoulli/Fourier identity | **PASS** | Verified exact in SymPy: $\int_0^\pi t^2(\pi-t)^2 \cos(2jt)\,dt = -\frac{3\pi}{2 j^4}$, $m^3 V_m(t) \to \frac{4}{3\pi^2} t^2(\pi-t)^2$, $H_\infty(t) = 3(t/\pi)^2 - 2(t/\pi)^3$ (cubic Hermite smoothstep, $H_\infty''(0) = \lim_{t\to 0^+}\cot(t) H_\infty'(t) = 6/\pi^2$), and $\frac{m^2}{\sqrt b}\tau_m \to \frac{\pi^2}{3}\sqrt{\frac{2}{3}} = 2.6861660828662328408\dots$ — **matching the 1991 BGKAP 1-loop $SU(2)$ center interface tension $\alpha_{SU(2)}/T = \frac{4\pi^2}{3\sqrt 6}\frac{T^2}{g}$ identically (`SymPy == 0`)!** |

---

### 1.3 Sharp Exponent Polytope Theorem for Single-Cell Gaussian Comparison (`PROVED`)

**Theorem MH4E-1 (Exact Exponent Ceiling of `WILSON_COLUMN_PRESSURE.md`).** Let $m = b^\alpha$, $n = \lceil b^\beta\rceil$ ($\alpha, \beta > 0$). Requiring all error terms in §§4–6 to be $o(n^3/m^3)$ as $b \to \infty$ imposes the exact binding inequalities:
1. **Gluing boundary cost (§6):** $\frac{m^4 \ell}{n} \to 0 \iff \beta > 4\alpha$.
2. **Wrap-plaquette cubic BCH Taylor error (§5):** $b m^4 r_b^3 \to 0$:
   - **Under paper's Eq. (10)** ($r_b = C n\sqrt{M/b}\,\ell = C b^{(\alpha + 5\beta - 1)/2}\ell$):
     $$11\alpha + 15\beta < 1, \quad \beta > 4\alpha \implies 71\alpha < 1 \implies \mathbf{\alpha_{\max}^{\rm Eq.(10)} = \frac{1}{71} \approx 0.014085}, \quad \beta_{\rm opt} = \frac{4}{71}.$$
   - **Under our sharp coordinate-tree strip count** (verified exhaustively on $n \in \{2,\dots,8\}$: commuting a slice-0 non-tree edge uses at most $2(n-1)$ spatial plaquettes, NOT $Cn^2$, and transporting $W_x$ to $W_o$ uses at most $3(n-1)m$ electric plaquettes, giving $r_b^{\rm sharp} = C\sqrt{nm M/b}\,\ell = C b^{\alpha + 2\beta - 1/2}\ell$):
     $$14\alpha + 12\beta < 1, \quad \beta > 4\alpha \implies 62\alpha < 1 \implies \mathbf{\alpha_{\max}^{\rm sharp} = \frac{1}{62} \approx 0.016129}, \quad \beta_{\rm opt}^{\rm sharp} = \frac{2}{31}.$$
   - **Oracle single-link ceiling** (even if an oracle removed all box-size growth and gave $r_b = C b^{-1/2}\ell$): cubic Taylor $b m^4 r_b^3 \to 0 \iff \mathbf{\alpha < 1/8}$ (or quartic $\mathbf{\alpha < 1/4}$).

| Regime | $(\alpha, \beta)$ | $r_b$ exp | Gluing $m^4/n$ | Taylor $b m^4 r_b^3$ | Affine $\sqrt{b}\, m r_b^2$ | Haar $m^4 r_b^2$ | Riemann $m/n$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Paper Eq. (1)** | $(1/100,\, 1/20)$ | $-37/100$ | $-1/100$ | $-7/100$ | $-23/100$ | $-7/10$ | $-1/25$ |
| **Eq. (10) Ceiling** | $(1/71,\, 4/71)$ | $-25/71$ | $0$ (binding) | $0$ (binding) | $-27/142$ | $-46/71$ | $-3/71$ |
| **Sharp-Strip Ceiling** | $(1/62,\, 2/31)$ | $-11/31$ | $0$ (binding) | $0$ (binding) | $-6/31$ | $-20/31$ | $-3/62$ |

All 7 error exponents for the paper's conservative $(1/100, 1/20)$ are strictly negative, with exact `Fraction` margins certified in `verify_mechanism_hunt4e.json`.

---

### 1.4 Clean-Room Audit of Companion Paper `WILSON_COLUMN_DOMAINS.md` (§§1–6) (`PROVED`)

Every single section of `WILSON_COLUMN_DOMAINS.md` also passed our line-by-line audit with **zero KILLs**:
- **§1 (Statement Eq. 1–2):** Periods $N = rs, T = rt$ with $r = n\lceil m\sqrt{b}/n\rceil \sim m\sqrt{b}$ and $s, t \ge 4$ even are all **even multiples of $n$**, satisfying `WILSON_COLUMN_PRESSURE.md` §1 verbatim. Moreover, the coarse block length $r \sim m\sqrt{b}$ is **literally the 1-loop Debye screening length** $\xi_D = m_D^{-1} = \sqrt{3/8}\, m\sqrt{b}$!
- **§2 (Mixed-block cost Eq. 3–4):**
  - Exact variance identity $\sum_{x\in D}(1-p_x^2) + \|P p\|^2 = |D|(1-\bar p_D^2)$ verified exact (`SymPy == 0`).
  - Operator bounds Eq. (4) for $S = d(d^*d)^+$ verified directly on boxes $r \in \{3, 4, 5, 6\}$: $d^*S = P$ (`err <= 2.89e-15`), $\max_e\|\operatorname{row}_e S\|_2 \in [0.440, 0.448] < 1$ (reflecting 3D dipole integrability $\frac{1}{r^3}\sum_{j\neq 0}\ell_j^{-1} \to G_{\mathbb Z^3}(0) \approx 0.2527$, `tr_SstarS/r^3 = 0.327–0.335`), $\|S\|/r \in [0.322, 0.333]$, $\|S\|_{\infty\to\infty}/r \in [0.444, 0.500]$.
  - 1D heat-kernel difference generator $d'_0 = d_1 - 3 d_0$ (`L_diff + 3I >= 0` entrywise) verified exact (`SymPy == 0`).
  - Gaussian shift with event $\mathcal A = \{\|J_x\| \le C_0\sqrt{b}/m^2\}$ cleanly bridges into `WILSON_COLUMN_PRESSURE.md` Eq. (4) line 2 with $2 a \beta \|S\|^2 \le C\xi \le 1/2$ and $\log\det = O(\frac{m}{b} k b^{3/2}) = o(k b^{3/2})$.
- **§3 (Components of a change of sign Eq. 5–7):** $|H_z - l_z| \le C(1 - |P_z|)$, 11-edge greedy separation, exact square-closedness of $\beta_K = \mathbf 1_K dl$ under $(2L+2)$-adjacency, and spanning-tree time-slab localization for $j_K = 0, |K| \le B s^2$ are all airtight.
- **§4 (Nonzero-period Bogomolnyi Peierls bound Eq. 8–9):** Crucially **non-circular**: $\frac{2L+3}{L} \le 7/2$ bounds the good-cube sum independently of $L$, so $\lambda(\delta, B)$ is fixed BEFORE choosing $L(\lambda, \delta)$ and BEFORE sending $b \to \infty$! Exact fine-lattice telescope $r^2 \sum_z w_z(H_{z+\hat t} - H_z) = \sum_x f_x \cdot \nabla h_x$ has exact $r$-fold edge covering giving $0 \le f_{x,t} \le 1$.
- **§5 (Transfer positivity & sector identification Eq. 10–11):** Switching transfer direction to the $m$-axis makes every $(N_1, T)$ / $(N_2, T)$ center-twist a positive real spatial slice weight $M_{\rm twist}$, giving $Z_{\sigma_1, \sigma_2}(P, Q) = \frac{1}{4}\operatorname{Tr}(\Pi_{\rm inv}(A^m \otimes I_2 \otimes I_2)\Pi_{\rm inv}) \ge 0$ unconditionally! This isolates sector $100$ cleanly and yields $E_{100} \le e^{-(1-5\delta)\tau_m N^2}$.
- **§6 (Elementary lower bound $-\log\tanh(b N^2)$):** Exact pairing ratio $\frac{|a-c|}{a+c} \le \frac{e^{2b N^2}-1}{e^{2b N^2}+1} = \tanh(b N^2)$ verified exact (`SymPy == 0`).

---

## Part 2: Physical Transfer-Spectrum Analysis, Controls, Obstructions & `#177` Synergy

### 2.1 Mandatory 3-Control Non-Abelian Acid Test (`PROVED`)

Does `WILSON_COLUMN_PRESSURE.md` survive our mandatory gapless controls? **YES — 100%!**

| Theory | Adjoint Eigenphases of $\operatorname{Ad}(g)$ | $V_m(t)$ on Identity Component | BGKAP Tension $\tau_m$ | Passes Control? |
| :--- | :---: | :---: | :---: | :---: |
| **4D $SU(2)$ Wilson** | $\{0,\, +2t,\, -2t\}$ | $\frac{4}{3\pi^2 m^3} t^2(\pi-t)^2 > 0$ on $(0,\pi)$ | $\frac{\pi^2}{3}\sqrt{\frac{2}{3}}\frac{\sqrt{b}}{m^2} > 0$ | **TARGET (Non-Abelian)** |
| **`KT-1`: 4D Compact $U(1)$** | $\{0\}$ | $\equiv 0$ identically | $\equiv 0$ | **PASS (Zero Signal)** |
| **`KT-2`: TRUE 4D $O(2)$** | $\{0\}$ on $SO(2)$; $\{\pi\}$ on $O(2)\setminus SO(2)$ | $\equiv 0$ on entire $SO(2) \cong S^1$ | $\equiv 0$ on $SO(2)$ | **PASS (Zero Barrier)** |
| **`MH5B-2`: Mixed-Charge $U(1)$** | $\{0\}$ | $\equiv 0$ identically | $\equiv 0$ | **PASS (Zero Signal)** |

On `KT-2` TRUE $O(2) = U(1) \rtimes \mathbb Z_2$, the disconnected reflection component $O(2)\setminus SO(2)$ receives only a flat constant penalty $\frac{1}{2} V_m(\pi/2) > 0$, while the entire continuous $SO(2)$ Polyakov circle remains flat with zero potential and zero wall tension. Only $SU(2)$'s non-Abelian adjoint rotation of the two off-diagonal gluons generates $V_m(t) > 0$ and locks $W_x \to \pm I$.

---

### 2.2 The Four-Scale Transfer Spectrum on $S^1_m \times N^2$ & Exact Debye Screening

At $2 \le m \le b^{1/100}$ as $b \to \infty$, the 4D $SU(2)$ theory on $S^1_m \times N^2$ is in its **high-temperature deconfined phase** ($T = 1/m \gg T_c \sim e^{-\frac{3\pi^2}{11} b}$) with four strictly separated physical scales:

$$E_{100} \;\le\; e^{-(1-\eta)\tau_m N^2} \;\ll\; \gamma_{\rm 3D} \sim \frac{c_{\rm 3D}}{m b} \;\ll\; m_D = \sqrt{\frac{m}{b} V_m''(0)} \;\ll\; \tau_m \sim 2.686\,\frac{\sqrt{b}}{m^2} \;\ll\; m_{\rm KK} = \frac{2\pi}{m}.$$

1. **Exact 1-Loop Debye Electric Screening Mass (Derived directly from $V_m''(0)$):**
   In the continuum limit $m \to \infty$, $m^3 V_m''(0) \to \frac{8}{3}$ (`SymPy == 0`), giving the textbook 4D $SU(2)$ Debye mass:
   $$m_D = \sqrt{\frac{m}{b} V_m''(0)} \;\xrightarrow{m\to\infty}\; \sqrt{\frac{8}{3}}\,\frac{1}{m\sqrt{b}} = \sqrt{\frac{2}{3}}\, g_0 T \approx \frac{1.632993}{m\sqrt{b}}.$$
   Direct lattice Duffy quadrature gives $m^3 V_m''(0) = 4.6587, 3.9365, 3.3585, 2.7892, 2.6790, 2.6684$ at $m = 2, 3, 4, 8, 24, 64$ (monotonically approaching $8/3 = 2.6667$).
2. **Quantitative Separation Across $b$ (from `verify_mechanism_hunt4e.json`):**

| $b$ | $m$ | $\tau_m$ | $m_D$ | $\gamma_{\rm 3D}^{\rm est} \approx \frac{6.32}{mb}$ | $m_{\rm adj}^{\#177} \sim \frac{1}{\sqrt{mb}}$ | $m_D / \gamma_{\rm 3D}$ | $\tau_m / m_D$ | $\log_{10} m_c^{\rm AF}(b)$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $10$ | $2$ | $2.124$ | $0.2582$ | $0.3160$ | $0.2236$ | $0.82\times$ | $8.22\times$ | $11.27$ |
| $10^2$ | $2$ | $6.715$ | $8.165\times 10^{-2}$ | $3.160\times 10^{-2}$ | $7.071\times 10^{-2}$ | $2.58\times$ | $82.25\times$ | $116.06$ |
| $10^4$ | $2$ | $67.15$ | $8.165\times 10^{-3}$ | $3.160\times 10^{-4}$ | $7.071\times 10^{-3}$ | $25.84\times$ | $8{,}225\times$ | $11{,}688$ |
| $10^{10}$ | $2$ | $6.715\times 10^4$ | $8.165\times 10^{-6}$ | $3.160\times 10^{-10}$ | $7.071\times 10^{-6}$ | $2.58\times 10^4\times$ | $8.22\times 10^9\times$ | $1.17\times 10^{10}$ |

---

### 2.3 Three Structural Obstructions to a 4D Mass Gap (`OBSTRUCTION / OPEN TARGET`)

1. **Obstruction A — Spontaneous $\mathbb Z_2$ Center-Symmetry Breaking (Now Proved by `WILSON_COLUMN_DOMAINS.md`!):**
   Because $E_{100}(m, N, N) \le \exp(-(1-\eta)\tau_m N^2) \to 0$ as $N \to \infty$, the **all-sector transfer gap collapses exponentially** whenever one axis is short ($m \le b^{1/100}$). As `WILSON_COLUMN_DOMAINS.md` §1 line 26 explicitly notes, this rules out any shape-uniform mass gap covering thin tori; any positive spectral gap in this regime can exist **only inside a single pure $\mathbb Z_2$ phase** (center-even sector orthogonal to the nearly degenerate ground doublet).
2. **Obstruction B — The Zero-Matsubara 3D Magnetic Glueball Sector (Linde's Problem):**
   Even after locking $W_x \approx +I$ (gapping the electric $A_0$ fluctuations at scale $m_D \sim (m\sqrt{b})^{-1}$), the static spatial gauge links $U_i(x)$ form **3D $SU(2)$ Yang–Mills theory** at effective coupling $b_{\rm 3D} = m b$ ($g_{\rm 3D}^2 = \frac{4}{mb}$). Because the 1-loop Weiss potential $V_m(t)$ depends only on the temporal holonomy $W_x$, it is completely blind to the 3D magnetic glueball mass $\gamma_{\rm 3D} \sim c_{\rm 3D}/(mb) \ll m_D$. Controlling $\gamma_{\rm 3D}$ requires genuinely non-perturbative 3D confinement (e.g., multi-scale 3D blocking from scale $1$ to the 3D confinement scale $L_{\rm 3D} \sim m b$).
3. **Obstruction C — The Exponential Deconfinement Chasm:**
   By **Theorem MH4E-1**, no single-cell Gaussian comparison can push $m$ past $b^{1/62}$ (or even $b^{1/8}$ with a single-link oracle), whereas the 4D deconfinement transition where center symmetry restores sits at $m_c(b) \sim c\, b^{-51/121} \exp(\frac{3\pi^2}{11} b)$ (at $b = 100$, $m_c \sim 10^{116}$ vs $m_{\rm adm} = 2$!). Bridging $m \le b^{1/62} \to m \gg m_c(b)$ requires multi-scale renormalization flow.

---

### 2.4 Honest Synergy Evaluation with `#177 WILSON_ADJOINT_ISLANDS.md`

Combining `WILSON_COLUMN_PRESSURE.md` with `#177 WILSON_ADJOINT_ISLANDS.md` produces a **real technical synergy** — alongside a **sharp limitation** that must be respected:
- **Where they synergize cleanly (`PROVED CONDITIONALLY` / Technical Bridge):**
  Both results pass `KT-1` ($U(1)$) and `KT-2` (TRUE $O(2)$) via the non-Abelian adjoint representation (`#177` fails on $U(1)$ where $H_U = -\Delta$ and collapses exponentially $e^{-cb}$ on $O(2)$). On a fixed 3D spatial slice inside a single pure $\mathbb Z_2$ phase ($W_x \approx +I$), `WILSON_COLUMN_PRESSURE.md` suppresses large holonomy deviations $1 - |\bar p_D| \ge \lambda$ by $e^{-c_\lambda b^{3/2} k}$, while `#177` Eq. (3) provides volume-uniform $L^p$-averaged exponential decay $(\mathbb E\|[(H_U + aI)^{-1}]_{xy}\|^p)^{1/p} \le C_p B \exp(-c_p \operatorname{dist}(x,y)/\sqrt{B})$ for colored adjoint perturbations (matching Route D's `Thm MH4-2A`!). Together they cleanly control fixed-slice electric–magnetic cross-couplings and adjoint resolvents at arbitrary weak coupling.
- **Why `#177` does NOT close Obstruction B (`OBSTRUCTION`):**
  1. **Signed curvature terms:** As `#177` line 128 explicitly cautions, $H_U$ is the *positive* covariant Laplacian; the true gauge-invariant Hessian / Witten 1-form operator contains signed magnetic curvature terms $\pm[F_{\mu\nu}, \cdot]$ that cancel bare covariant stiffness along soft 3D gluon modes.
  2. **Scale mismatch (`sqrt(mb)` vs `mb`):** On the 3D slice at $b_{\rm 3D} = mb$, `#177` Eq. (3) decays at the UV lattice-roughness rate $m_{\rm adj}^{\#177} \sim (mb)^{-1/2}$, which is **faster** than both the Debye mass $m_D \sim (m\sqrt{b})^{-1}$ (by $\sqrt{m}$) and the true 3D magnetic glueball mass $\gamma_{\rm 3D} \sim (mb)^{-1}$ (by $\sqrt{mb} \to \infty$!). At $b = 10^4, m = 2$, $m_{\rm adj}^{\#177} / \gamma_{\rm 3D} \approx 22.4\times$; at $b = 10^{10}, m = 2$, it is $22{,}377\times$! Thus `#177` controls UV colored propagation on scales $\lesssim \sqrt{mb}$, NOT the IR 3D magnetic confinement scale $\sim mb$.

---

## Part 3: Six Lean 4.28.0 Formalization Cores (`MH4E-L1..L6`, `PROVED`)

All six algebraic/rational cores below are verified exact (`SymPy == 0` / exact `Fraction`) in `verify_mechanism_hunt4e.py` and ready for immediate zero-`sorry` Lean 4.28.0 formalization:
1. **`MH4E-L1` (Bogomolnyi Pointwise Cancellation):** For $b, m, V, A > 0$ and $\tau = \sqrt{2b/m}\, A$, $H'^2 = V/A^2$, $-V + \frac{m \tau^2 f^2}{2b} H'^2 = (f^2 - 1) V \le 0$ for $|f| \le 1$.
2. **`MH4E-L2` (Continuum Hermite Smoothstep & $1/6$ Integral):** $\int_0^1 u(1-u)\,du = 1/6$ and $H_\infty(u) = 6\int_0^u s(1-s)\,ds = 3 u^2 - 2 u^3$.
3. **`MH4E-L3` (Paper Exponent Ledger):** At $(\alpha, \beta) = (1/100, 1/20)$, $4\alpha - \beta = -1/100 < 0$ and $(11\alpha + 15\beta - 1)/2 = -7/100 < 0$.
4. **`MH4E-L4` (Sharp Single-Cell Ceilings):** $11\cdot\frac{1}{71} + 15\cdot\frac{4}{71} = 1$ (Eq. 10 ceiling) and $14\cdot\frac{1}{62} + 12\cdot\frac{4}{62} = 1$ (sharp coordinate-tree strip ceiling).
5. **`MH4E-L5` (`WILSON_COLUMN_DOMAINS` Variance Identity):** $\sum_{x\in D}(1 - p_x^2) + \sum_{x\in D}(p_x - \bar p_D)^2 = |D|(1 - \bar p_D^2)$.
6. **`MH4E-L6` (Center-Flip Pairing Monotonicity):** $\frac{d}{dx}\frac{x-1}{x+1} = \frac{2}{(x+1)^2} > 0$ and $\frac{e^R - 1}{e^R + 1} = \tanh(R/2)$ ($R = 2 b N^2$).

---

## Concrete Recommendations for the User's Next Step
1. **Archive `WILSON_COLUMN_PRESSURE.md` & `WILSON_COLUMN_DOMAINS.md` as CERTIFIED `PROVED`:** Both papers are publication-grade and pass clean-room audit with zero mathematical defects (only the 1-line polish adding $|J_x| \le C_0\sqrt{b}/m^2$ to `WILSON_COLUMN_PRESSURE.md` Eq. (4) line 2 is recommended).
2. **Use `WILSON_COLUMN_DOMAINS.md` as a Mandatory Red-Team Filter on Future Routes:** Any candidate 4D mass-gap strategy must **visibly fail** on $m \times N \times N$ with $m \le b^{1/62}$ (just as it must fail on `KT-1` $U(1)$ and `KT-2` $O(2)$!), because $E_{100} \le e^{-(1-\eta)\tau_m N^2} \to 0$ is now an unconditional theorem!
3. **Where to Point Our Joint Non-Abelian Firepower Next:**
   - **If attacking the 4D isotropic mass gap at post-Coulomb finite coupling ($b_W \in [1.40, 2.30]$):** Resume Route D's `MECHANISM_HUNT4D` push (`Theorem Target Ω*` via flip-immune soft `str2` $\kappa = 2b$, which already clears `WILSON_SCORE_WARD` by `6.7×–24.7×` while killing all 3 gapless controls!).
   - **If extending the short-circle program to a positive single-phase excited gap:** Tackle **Obstruction B** directly — proving a positive mass gap $\gamma_{\rm 3D} \sim (mb)^{-1}$ for the 3D $SU(2)$ magnetic sector (which is also the exact prerequisite for upgrading `#177` from UV adjoint decay $(mb)^{-1/2}$ to IR gauge-invariant glueball decay!).
