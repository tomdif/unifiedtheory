# Wave 31 Red-Team Audit & Pillar-4 Probes: OpenAI `ROOT_POTENTIAL` / `TUBE_HALF` / `FINITE_AREA` / `NEUTRAL_TUBES` / `PAIRED_ROWS` + Center-Neutral Tube Analysis & Heat-Kernel vs Wilson Fisher Spectrum

**Date:** 24 December 2026  
**Agent:** Agent 5 — Route E (Adversarial Red-Team & Minimal Non-Abelian Axiom Isolator)  
**Clean-Room Replay & Probes (strictly inside `route_e_redteam/`):**
- Script: [`verify_audit_neutral_tubes_and_hk_fisher.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_neutral_tubes_and_hk_fisher.py) $\to$ [`audit_neutral_tubes_and_hk_fisher.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_neutral_tubes_and_hk_fisher.json) (**`exit 0` in `8.98s`**)
- Lean 4.28.0 Audit (read-only): `lake env lean scripts/CheckWilsonRootPotential.lean` (**`exit 0` in `14s`**, **`17 / 17`** theorems, zero `sorry`/`admit`/`native_decide`, strictly `[propext, Classical.choice, Quot.sound]`)
- Read-only Paired-Rows Replays: `python3 -B scripts/wilson_paired_rows.py` & `--orbit` (**both `exit 0`**, NO `--write`!)

---

## Executive Verdict Matrix

### Part I — Adversarial Audit of OpenAI's Five `01:30–01:44 AST` Papers + 36th Lean Module

| Target | Verdict | Headline Verification |
|---|---|---|
| [`WILSON_ROOT_POTENTIAL.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_ROOT_POTENTIAL.md) | **`FULL PASS`** | Riesz decomposition + cone-confined interior measure $\nu$ in $\mathcal C_\delta$; Green primitive error `1.44e-26`; exact $2(n+1)\delta \le 1/2$ interior divided-difference comparison (`9.848 <= 75.0`, positive real ray $\xi \ge D$ gives ratio `0.706 <= 1 <= v/d`); exact $(a C_a)'(w) \in [\frac{2\log 2}{\pi}, \frac{\log 5}{\pi}] = [0.4413, 0.5123]$; $P_a^*(w) \le 0.0044 \ll 0.1$ on $|w| \le a/100$ and $\ge 0.9905 \gg 0.9$ on $|w| \ge 100a$; $J(w)$ cone shrinking $\frac{1-|w/L|^2}{1+|w/L|^2} < 1$ exact; all odd-$n$ divided-difference signs and $A \le C\sqrt{M}(1+\log M)^{5/2}$ balance verified. |
| [`WilsonRootPotential.lean`](file:///Users/thomasdifiore/unifiedtheory/UnifiedTheory/Audit/WilsonRootPotential.lean) (`CheckWilsonRootPotential.lean`) | **`FULL PASS` (`17/17`)** | Compiles cleanly under `lake env lean` (`exit 0`), 17/17 finite algebraic/norm lemmas, zero warnings, strictly standard axioms `[propext, Classical.choice, Quot.sound]`. |
| [`WILSON_TUBE_HALF.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_TUBE_HALF.md) | **`FULL PASS`** | Exact exponent deduction from `WILSON_ROOT_POTENTIAL.md`: $P \le c_* Q^4/\ell_Q^5$ with $P \lesssim r^2$ forces $Q = K_0 r^{1/2}\ell_r^{5/4}$, $\gamma(r,r,sr) \ge K r^{-1/2}\ell_r^{5/4}$ on $1/4 \le s \le K r^{3/2}\ell_r^{-1/4}$, and any fixed $0 \le \alpha < 1/2$ cleanly follows. |
| [`WILSON_FINITE_AREA.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_FINITE_AREA.md) | **`FULL PASS`** | Zero uniformity or circularity flaws: strong Nullstellensatz ideal $J$ lives in the fixed finite starting-coefficient ring depending ONLY on $m \in \{1,\dots,8\}$; Lebesgue interpolation bound verified (`ratios <= 0.700`); $m$-step induction Eq. (4) for $0 \le j \le m, n > mj$ has fixed depth $m$ independent of $N$; parameter hierarchy $(I, R, m) \to (K, C_0\dots C_4) \to A \to K_1 \to C$ is strictly acyclic; root perturbation $e^{-c_5 N/m}$ airtight. |
| [`WILSON_NEUTRAL_TUBES.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_NEUTRAL_TUBES.md) (+ `N4` in [`center.md`](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md)) | **`FULL PASS`** | Exact `N4` constant $\kappa = 1 - 8/\pi^2 = 0.189430530861$ verified analytically & numerically; 8-interval pigeonhole $(\lambda, J\lambda]$ and all `GBR1186` 5-factor constants (`5.05 <= 6`, `0.01 - J/5 <= -J/6`, `0.01 - J/12 <= -J/16` for all $J \ge 2$) verified; exact §5 cube-growth telescoping $t_*[1 + (2t_*-1)(1 + 2t_* + 4t_*^2)] \equiv 8 t_*^4$; transverse positive sum $\frac{1}{4}\sum_{\tau=1}^4 Z_{{\rm pos},\tau}$ gives log-convexity and clean `N10/N5/N6` amplification. |
| [`WILSON_PAIRED_ROWS.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_PAIRED_ROWS.md) | **`FULL PASS`** | Both read-only replays match every published table number to all reported digits (`SU(2)` with orbit moves: `1.618` ordered / `1.575` random `<< 2.370` vs `U(1)` `8.188 / 7.462` and true `O(2)` `7.242` ordered / `19.290` random; `-3.733` with random-start signs; only `2/8` random `O(2)` chains stay in trivial determinant-line sector). §2 identifies a genuine topological ergodicity trap in true $O(2)$ MC. |

**Part I Tally: `6 / 6 FULL PASS`, `0` KILLs, `0` PATCHES.**

---

### Part II — Headline Discoveries from Our Two High-Leverage Pillar-4 Probes

1. **Probe A (`WILSON_NEUTRAL_TUBES` Center-Neutral Sector Analysis):**
   - **Thin-Tube Ashkin–Teller $\mathbb Z_2^2$ Collapse COMPLETELY VANISHES in $\gamma^0$!** All 3 degenerate $\mathbb Z_2^2$ tunneling states carry $(e_x, e_y) \neq (0, 0)$ (and the remaining 4 carry $e_z = 1$), so ALL 7 exponentially small tunneling splittings are projected OUT of $\gamma^0$. Exact diagonalization of the 1+1D reduced Ashkin–Teller EFT along our 4D $SU(2)$ self-dual ray ($\lambda_{\rm AT} = 0.17571$, $J = 1.0, h = 0.35$) confirms that as $L_z = 2 \to 5$, the charged tunneling gap collapses $70\times$ (`0.1027 -> 0.00148`) while $\gamma^0$ stays uniformly $O(1)$ (`4.829 -> 3.636`, ratio **`2,464×`** at $L_z = 5$!).
   - **NO Free Perturbative Weak-Coupling Bypass:** Although $\gamma^0_{\rm thin}(r, r, sr) \sim c_0^{\rm 2D} g(r)/r > 0$ remains strictly positive as $s \to \infty$ (with neutral kink-antikink pairs even higher at $2\sigma_{\rm dw} \sim 7.30/(g(r)r)$), its dimensionless width-scaled gap $r\gamma^0_{\rm thin} \sim c_0^{\rm 2D} g(r) \to 0$ as $r\Lambda_{\rm QCD} \to 0$ STILL fails `WILSON_NEUTRAL_TUBES` Eq. (2)'s $r\gamma^0 \ge Q_* \gg 1$. Clearing Eq. (1)–(2) still requires a non-perturbative thick tube $r \gtrsim Q_*/m_{0^{++}} = \Theta(\Lambda_{\rm QCD}^{-1})$ — **but with ZERO intermediate 2D $\mathbb Z_2^2$ gap-closing barrier between thin and thick tubes!**
   - **`KT-1` (`4D U(1)`) & `KT-2` (`4D O(2)`) Strictly Rejected by Two Full Powers of $r$:** Neutral 1-photon (`U(1)`: $\gamma^0 = 2\pi/(sr)$) and neutral $\mathcal C$-even 2-photon pair (`O(2)`: $\gamma^0 = 4\pi/(sr)$) give $\gamma^0/\text{thresh} = \Theta(r^{-2}\ell_r^{-1}) \to 0$ (`6.15e-9` and `1.23e-8` at $r = 10^4$).

2. **Probe B (`WILSON_FISHER_SPECTRUM` Stokes Obstruction + Heat-Kernel $K_b$ vs Wilson $W_b$ Complex Fisher Zeros):**
   - **Theorem E31-1 (Exact Stokes-Curve Obstruction on Unsigned $\zeta = (2\mu - \sigma)_+$):** At ANY bulk complex Stokes curve $\Gamma = \{\Re f_+ = \Re f_-\}$ between two gapped phases $\lambda_\pm = e^{V f_\pm}$ (with gaps $\gamma_\pm > 0$) entering the strip $\{|\Im z| < h_{\rm AF}\}$, the exterior-square measure $\sigma = \frac{1}{2\pi}\Delta\log\rho(\wedge^2 T)$ **VANISHES IDENTICALLY on $\Gamma$** (because $\lambda_+\lambda_- = e^{V(f_++f_-)}$ is harmonic across the corridor $-\Re\gamma_-/V < \Re(f_+ - f_-) < \Re\gamma_+/V$) and splits onto twin displaced curves $\Gamma_\pm$ at distance $\delta_\pm = \frac{\Re\gamma_\pm}{V|f_+'-f_-'|}$. Hence **$\mu \perp \sigma$ (mutually singular!)**, so taking the positive part $\zeta = (2\mu - \sigma)_+$ in `WILSON_FISHER_SPECTRUM` Eq. (1) **COMPLETELY DESTROYS bulk cancellation**, blowing up as $\int G\,d\zeta = \Theta(+V) \to +\infty$ (`5.69 -> 364.08` across $V = 20 \to 1280$)! By contrast, the **SIGNED** Green integral $\int G\,d(2\mu - \sigma)$ cancels the $\Theta(V)$ latent heat identically down to an $O(1)$ dipole residue $\frac{1}{2\pi}\int_\Gamma \Re(\gamma_- - \gamma_+)\,\partial_n G\,ds + O(1/V)$ (`-0.34948` vs theory `-0.34892` at $V=1280$; and exact $O(1/V) \to 0$ when $\gamma_+ = \gamma_-$: `V * signed = -1.0693` constant to 4 digits!).
   - **Theorem E31-2 (Exact Heat-Kernel $K_z$ Herglotz Boundary Atom on $\Omega_+ = \{\Re z > 0, |\Im z| < h\}$):** Replacing Wilson's entire operator (interior logarithmic pole $4 G(B, 0) \sim 8 e^{-\pi B/(2h)}$) by Heat-Kernel $K_z$ (holomorphic on $\Re z > 0$ with essential singularity $c_2^{\rm HK}(z)^4 = e^{-6/z}$ at $z = 0$) yields a strictly positive **Herglotz boundary atom** at $z = 0$:
     $$\gamma_{\rm HK}(B) \;\ge\; \frac{3\pi}{h\,\sinh(\pi B/(2h))} \;-\; \int_{\Omega_+} G_{\Omega_+}(B, z)\,d\zeta_{\rm HK}(z),$$
     whose asymptotic prefactor $\frac{6\pi}{h_{\rm AF}} = \frac{36\pi^2}{11} \approx 32.30$ is **`4.038×` larger** than Wilson's $8$ at the exact same $h_{\rm AF} = \frac{11}{6\pi} = 0.583568$ (verified via exact right-half-plane conformal pullback $w = \sinh\frac{\pi z}{2h}$ to rel. error `1.27e-4`)!
   - **Myth-Busting Finding E31-3 (4D SU(2) Continuum-Matched Complex Fisher Zeros — Why $K_z$ Alone Does NOT Clear $h_{\rm AF}$!):** On the exact 1-plaquette 4-link transfer operator $T(z)$, $K_z$ is indeed cleaner than Wilson (ZERO Stokes curves in $y \le 4.0$ vs Wilson's $y_W = 2.594$ at $B = 1.8$). **HOWEVER**, on the exact **4D $SU(2)$ Migdal–Kadanoff hierarchical lattice** at matched continuum coupling $z = 4/g_0^2$ (so all actions share identical $h_{\rm AF} = 0.583568$):
     - In `BM-first` ordering (step 4), **Heat-Kernel $K_z$ actually has a `24%` CLOSER Fisher zero** (`Im z_* = 0.3048 = 0.522 h_AF`, plus a step-1 essential-singularity zero at `0.4598 + 0.4849 i`) than Wilson (`0.4023 = 0.689 h_AF`)!
     - In `DEC-first` ordering (step 4), ALL FOUR continuum-matched actions (`Wilson`, `Heat-Kernel K_z`, `Manton`, `O(theta^4)-free FA(-1/3)`) converge to the **EXACT SAME universal AF asymptote** `Im z_* ≈ 1.19–1.23` (`2.04–2.11 * h_AF`), governed by the 1-loop RG invariance of $\Im z$!
     - **Exact Mechanism:** Fixing $f''(0) = -1$ (preserving $h_{\rm AF}$) while deepening the potential well at $\theta = \pi$ (`osc = pi^2/2 = 4.935` for $K_z$/Manton vs `2.000` for Wilson) accelerates complex phase oscillation by `2.47×` (and sharpens the real-axis crossover peak in MK: `max dc_2/db = 1.140` vs `0.951`), while at large $B$ universal AF scaling places an irreducible complex-mass branch boundary at $\Im z = h_{\rm AF} = \frac{11}{6\pi}$ (where $\arg \Lambda_{\rm QCD}(z) = \mp \pi/2$, rotating $m^2 \to -m^2$). Thus **no mere plaquette action deformation eliminates complex Fisher zeros near $h_{\rm AF}$** — exploiting the **SIGNED dipole cancellation of $(2\mu - \sigma)$** is structurally unavoidable for crossing the crossover strip!

---

## Part I — Detailed Adversarial Audit of the Five OpenAI Drops + `WilsonRootPotential.lean`

### 1.1 `WILSON_ROOT_POTENTIAL.md` & `WilsonRootPotential.lean` (`17 / 17 FULL PASS`)

Every link in the proof of Eq. (1) ($A \le C\sqrt{M}(1+\log M)^{5/2}$) was independently audited:

1. **Riesz Decomposition & Green Primitive (§2, Eqs. (2)–(4)):**
   - For $s = x + iy \in \mathcal C_\delta$ and $t \in (0, D)$, differentiating $\int_{-y}^y (x + ih - t)^{-1}\,dh$ in $t$ yields $i[(x - t + iy)^{-1} - (x - t - iy)^{-1}] = \frac{2y}{|s-t|^2}$, matching the inward normal derivative $\partial_{y_0} \log|(t+iy_0-\bar s)/(t+iy_0-s)|_{y_0=0}$ exactly (`green_primitive_err = 1.44e-26`).
   - Crucially, for the **real boundary Poisson measure $\mu$ on $\mathbb R \setminus (0, D)$**, we checked BOTH exterior rays when replacing $v$ by $d$ ($0 < d \le v < D$) with $n$ odd ($n+1$ even):
     - On $\xi \le 0$: all $n+1$ factors $(\xi - x_j)^{-1}$ are negative, product is positive, and ratio $\frac{v - \xi}{d - \xi} \le \frac{v}{d}$.
     - On $\xi \ge D$: all $n+1$ factors are positive, and ratio $\frac{\xi - v}{\xi - d} \le 1 \le \frac{v}{d}$ (`0.7056` at $\xi = 10, d = 0.08, v = 3$).
   - For the **interior cone measure $\nu$ on $\mathcal C_\delta$**: with $2(n+1)\delta \le 1/2$, every factor $q_j = x_j - x - ih$ has $\Re q_j \ge 0$ and $|q_j - |q_j|| \le 2|\Im q_j| \le 2\delta |q_j|$, so the product's real part lies in $[\frac{1}{2}, 1]$ times its modulus, giving the factor `2` in $0 \le f[d, t_1,\dots,t_n] \le 2(v/d) f[v, t_1,\dots,t_n]$ (`K_d / K_v = 9.8477 <= 75.0 = 2v/d` for $n=7$ at the worst-case boundary $\arg s = \pi - \delta$).
2. **Harmonic Selector $C_a(w)$ & Superharmonic Minimum $V(z)$ (§3, Eqs. (5)–(9)):**
   - Exact closed-form derivative $(a C_a)'(w) = \frac{1}{\pi}\log\frac{4a^2 - w^2}{a^2 - w^2}$ is strictly monotone increasing on $[0, a/2]$ from $\frac{2\log 2}{\pi} = 0.4412712$ to $\frac{\log 5}{\pi} = 0.5122999987$.
   - Imaginary part $P_a^*(w) = \Im C_a(w)$ lies in $(0, 1)$ on $\mathbb H$ (confirmed sign: $\arg\frac{ta + w}{ta - w} \in (0, \pi)$ for $\Im w > 0$, boundary value $0$ on $(-ta, ta)$ and $1$ on $|x| > ta$), with $\max_{|w|=a/100} P_a^* = 0.00440 \le 1/10$ and $\min_{|w|=100a} P_a^* = 0.99048 \ge 9/10$.
   - Taking $V(z) = a_0 \min_\lambda P_{a_0}^*(W(z, \lambda))$ over all roots plus the auxiliary value $0$ is continuous and superharmonic on the whole upper half-disc $|z| < LR$, and Eq. (8) guarantees that outside the cone $\arg z \ge \pi - \delta$ the unique small root $W_{\rm top}$ strictly wins the minimum (since $P_{a_0}^*(W_{\rm top}) \le 1/10 < 9/10 \le P_{a_0}^*(W_{\rm other})$), confining the Riesz interior measure $\nu$ strictly to $\mathcal C_\delta$.
3. **Conformal Map $J(w)$, Odd-Difference Sign Check & Parameter Balance (§§4–5):**
   - $J(w) = w/(1+(w/L)^2)$ strictly shrinks the tangent of the angle to the negative real axis by $\frac{1 - |w/L|^2}{1 + |w/L|^2} < 1$ (`max = 0.9950` at $|w|=0.05 L$), mapping $\mathcal C_\delta \cap \{|w|<L\}$ strictly into $\mathcal C_\delta$.
   - Sign check on Eq. (11): since $d < t_1 < \dots < t_n$ and $n$ is odd, the coefficient of $F(d)$ in $F[d, t_1,\dots,t_n]$ is $-c_d < 0$ ($c_d \ge 2^{-n}$), hence $F[d, t_1,\dots,t_n] = E[d, t_1,\dots,t_n] + c_d(E(d) - F(d)) - \sum_j \alpha_j(E(t_j)-F(t_j))$ puts the positive lower bound $+2^{-n} c\epsilon$ cleanly on the LHS of Eq. (2).
   - Parameter check: $b = 128 L C_5 n \asymp (n+1)$, $h = a_0^2 \asymp (n+1)^{-2}$, so $M b^3/A^2 \le c_1 h \iff A \ge C_6\sqrt{M}(n+1)^{5/2} \asymp \sqrt{M}(1+\log M)^{5/2}$.
4. **Lean 4 Verification (`UnifiedTheory/Audit/WilsonRootPotential.lean`):**
   - `lake env lean scripts/CheckWilsonRootPotential.lean` exited `0` (`14s`), certifying all **17/17** theorems (`single_factor`, `product_error`, `product_real`, `inverse_real`, `norm_shift`, `factor_cone`, `kernel_real`, `node_ratio`, `factor_pos`, `kernel_norm_ratio`, `interior_kernel`, `cdiff_congr`, `complex_cauchy`, `odd_kernel`, `vertical_cone`, `green_primitive`, `log_budget`) with strictly `[propext, Classical.choice, Quot.sound]`.

### 1.2 `WILSON_TUBE_HALF.md` (`FULL PASS`)

- With $M = 1 + 16 P/Q^2$ and $A = Q/8$, the contradiction $Q/8 \le C\sqrt{M}(1+\log M)^{5/2}$ requires $\frac{\sqrt{P}}{Q}\ell_Q^{5/2} \ll Q \iff P \le c_* Q^4/\ell_Q^5$.
- Substituting $P \le 1 + \frac{35}{4} C_0 r^2$ (`WILSON_BULK_TRACE.md`) gives $Q = K_0 r^{1/2}\ell_r^{5/4}$ ($P/(Q^4/\ell_Q^5) \in [0.189, 0.875]$ across $r \in [10^2, 10^8]$), yielding $\gamma(r,r,sr) \ge K r^{-1/2}\ell_r^{5/4}$ on $1/4 \le s \le 11B \asymp r^{3/2}\ell_r^{-1/4}$ ($B / (r^{3/2}\ell_r^{-1/4}) \in [1.028, 1.283]$), and immediately $Q = K_0 r^{1-\alpha}$ for any fixed $0 \le \alpha < 1/2$. Zero gaps.

### 1.3 `WILSON_FINITE_AREA.md` (`FULL PASS`)

We specifically stress-tested this paper for **uniformity traps in the strong Nullstellensatz** and **circularity among $(A, K_1, C)$**:
- **Zero Nullstellensatz Uniformity Trap:** The polynomial ring of starting coefficients of $p_1(X), \dots, p_m(X)$ (degrees $\le mj$, zero constant term) has fixed dimension $\sum_{j=1}^m m j = m^2(m+1)/2$, depending **ONLY on $m$** (and in `WILSON_NEUTRAL_TUBES`, $m \in \{1, \dots, 8\}$ is bounded!). Hence the finitely many Nullstellensatz witness identities $u^k = \sum_{\text{finite}} g_{j,n} ([X^j]p_n/n! - [X^n]p_j/j!)$ and their maximum index $n_{\max}(m)$ are fixed BEFORE $L$ is chosen.
- **Strictly Acyclic Parameter Hierarchy:** Fix $(I = [1,b], R > 2b+2, m) \implies$ fix Lebesgue constant $K$ (numerically verified: actual sup norm / paper bound $= 0.700, 0.491, 0.345$ for $N = 4, 8, 12$ on $I = [1,3], R = 9$) $\implies$ fix $C_0 = b + 2\log K + \log m + 1$ valid uniformly for ALL $K_1 \ge 1$ $\implies$ fix $C_1, C_2, C_3, C_4$ independent of $A, K_1$ $\implies$ choose $A$ large enough to beat $C_4 + m C_3 + \log b + 2\log K$ $\implies$ choose $K_1 \ge 1$ so $(eRL/(N+1))^{N+1}(1+K^N) \ll e^{-AN}$ $\implies$ choose $C > (A + 2\log K)K_1 + 1$.
- **Finite-Depth Induction Eq. (4):** For $0 \le j \le m$ and $n > mj$: base $j=0$ follows from $q_0 - m$ symmetry; step $j \ge 1$ uses $n - i > mj - m = m(j-1) \ge m(j-k)$ for every $1 \le k \le j$ and $1 \le i \le m$, terminating in $\le m$ steps regardless of $N$.
- **Root Perturbation (§5):** Since the two monic degree-$m$ polynomials differ by $O(e^{-c_5 N})$ in coefficients, evaluating one at any root of the other gives $|Q(r)| \le e^{-c_5 N}$, forcing at least one root within $e^{-c_5 N/m}$. Completely airtight.

### 1.4 `WILSON_NEUTRAL_TUBES.md` (`FULL PASS`)

We verified every step including `N4` in [`center.md`](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md):
- **`N4` Ninth-Level Constant $\kappa = 1 - 8/\pi^2$:** For any orthonormal real pair $(f, h)$ in a single electric sector, $|f\cos t + h\sin t|$ is strictly neutral, and its angular average $\frac{1}{2\pi}\int_0^{2\pi} |f\cos t + h\sin t|\,dt = \frac{2}{\pi}\sqrt{f^2 + h^2}$ has exact $L^2$-norm squared $\frac{4}{\pi^2}(\|f\|^2 + \|h\|^2) = \frac{8}{\pi^2} = 0.810569469139$. Hence some $t$ has squared overlap with the neutral ground state $\le 8/\pi^2$, putting $\ge 1 - 8/\pi^2 = 0.189430530861 = \kappa$ of its norm into the neutral excited subspace! Verified numerically to `1.52e-9`.
- **8-Interval Pigeonhole & `GBR1186` Constants (§3):** With $b_0 = \kappa/4$, $\lambda \ge b_0 J^{-8}$, and $\varepsilon_1 \le b_0 J^{-8}/100 \le \lambda/100$, we checked every fraction for all $J \ge 2$:
  - Retained ($i \le m \le 8$): $0 \le H_* - a_i(x) \le 5(H_* - a_i(1)) \le 5.05\lambda D_* \implies |a_i(x)| \le 5.05\lambda D_* \le 6\lambda D_*$.
  - Discarded ($i > m$): $a_i(x) \le H_* - \frac{1}{5}J\lambda D_* \le (\frac{1}{100} - \frac{J}{5})\lambda D_* \le -J\lambda D_*/6$ (since $0.195 J > 0.1667 J$).
  - Discarded tail at $t \in [1, 3]$: splitting $e^{t a_i} = e^{\frac{1}{2} a_i} e^{(t-\frac{1}{2}) a_i}$ uses $t - \frac{1}{2} \ge \frac{1}{2}$ and $\sum e^{\frac{1}{2}a_i} = e^{D(Bx, B/2)}$, giving $\exp(D(Bx, B/2) - J\lambda D_*/12) \le \exp((\frac{1}{100} - \frac{J}{12})\lambda D_*) \le \exp(-J\lambda D_*/16)$ (since $0.0783 J > 0.0625 J$).
- **§5 Cube Growth Telescoping:** Using transverse positivity $Z^0 = \frac{1}{4}\sum_{\tau=1}^4 Z_{{\rm pos},\tau}$ (log-convex in each spatial side) and bounding forward secants by $p_3(1, 1, 1)$, growing $(1,1,1) \to (2t_*, 2t_*, 2t_*)$ at clock $t_* = 1 + 2P/Q$ has exact coefficient $t_*[1 + (2t_*-1)(1 + 2t_* + 4t_*^2)] \equiv 8 t_*^4$, and unit-cube exponent $P - Q(t_* - \frac{1}{8}) = -P - \frac{7}{8}Q < -P - \frac{1}{2}Q = -\frac{1}{2}Qt_*$ holds with $\frac{3}{8}Q$ slack.

### 1.5 `WILSON_PAIRED_ROWS.md` (`FULL PASS`)

Both read-only replays (`python3 -B scripts/wilson_paired_rows.py` and `--orbit`) exited `0` and matched every table entry:
- **With orbit moves (ordered-trained signs):**
  - `SU(2)`: ordered `S_c = 1.618 ± 0.098`, random `S_c = 1.575 ± 0.092` (cleanly agreed across starts and well below `2.370`, noting honestly that fixed-sign linear tests are lower bounds, not upper certificates).
  - `U(1)`: ordered `8.188 ± 0.221`, random `7.462 ± 0.188` (`> 3.1×` above `2.370`).
  - True `O(2)`: ordered `7.242 ± 0.259`, random `19.290 ± 8.894` (and `-3.733 ± 5.099` if trained on random-start signs).
- **§2 Topological Ergodicity Lesson for True $O(2)$ MC:** Only `2/8` random-start `O(2)` chains with orbit moves sit in the trivial determinant-line sector (e.g., run 3 stays locked in line-product sector $(+1, +1, -1, -1)$ throughout). Because vertex gauge moves, $-I$ center cuts ($\det(-I) = +1$ in $O(2)$!), and $SO(2)$ flux proposals all preserve every noncontractible straight-line product $\prod \det U$, ONLY single-link moves can tunnel between the 16 $\mathbb Z_2^4$ determinant-winding sectors — proving why short-run signed-row measurements on disconnected $O(2)$ require global determinant-cut updates to equilibrate sector weights.

---

## Part II — Two High-Leverage Pillar-4 Analytic & Quantitative Probes

### 2.1 Probe A: Does `WILSON_NEUTRAL_TUBES` Unlock a New Pillar-4 Analytic Lever?

#### Exact Electric-Sector Decomposition on Thin Square Tubes $(r, r, sr)$

On a thin tube $r\Lambda_{\rm QCD} \ll 1$ with long axis $sr \gg r$, dimensional reduction on $\mathbb T_r^2 \times \mathbb T_{sr} \times \mathbb R_t$ produces 2D $SU(2)$ Yang–Mills coupled to two compact adjoint Polyakov-loop scalars $(P_x, P_y)$ with 1-loop effective potential breaking $\mathbb Z_2^2$ spontaneously into four minima $|\pm, \pm\rangle$ separated by our Wave 27 2D log-cusp domain walls ($S_{{\rm 2D}, 1} = 3.6476776866$, $S_{{\rm 2D}, 2} = 6.2050830446$, self-dual Ashkin–Teller ray $\lambda_{\rm AT} = 0.17571$).

Decomposing the 4 thin-tube vacua into the 8 electric-flux sectors $e = (e_x, e_y, e_z) \in \mathbb Z_2^3$:
- **Neutral sector $(0, 0, 0)$:** contains ONLY the symmetric combination $|0,0,0\rangle = \frac{1}{2}(|+,+\rangle + |+,-\rangle + |-,+\rangle + |-,-\rangle)$.
- **Charged transverse sectors $(1,0,0), (0,1,0), (1,1,0)$:** carry ALL THREE exponentially small Ashkin–Teller domain-wall tunneling splittings $E_{1,0,0} = E_{0,1,0} \sim A e^{-\sigma_{\rm dw}(r) sr}$, $E_{1,1,0} \sim A' e^{-2\sigma_{\rm dw}(r) sr}$.
- **Charged longitudinal sectors $(e_x, e_y, 1)$:** carry electric flux along the long tube axis $z$.

**Consequence #1 (Exact Elimination of the 2D Ashkin–Teller Thin-Tube Collapse):** Exact block-diagonalization of the 1+1D $\mathbb Z_2^2$ Ashkin–Teller quantum chain along the 4D $SU(2)$ self-dual ray ($\lambda_{\rm AT} = 0.17571$, $J = 1.0, h = 0.35$) directly confirms the massive decoupling:

| $L_z$ | Neutral Gap $\gamma^0$ | Charged $\gamma_{1,0} = \gamma_{0,1}$ | Charged $\gamma_{1,1}$ | Ratio $\gamma^0 / \gamma_{1,0}$ |
|---:|---:|---:|---:|---:|
| `2` | `4.82911` | `0.102694` | `0.204675` | **`47.0×`** |
| `3` | `4.13147` | `0.022832` | `0.045565` | **`181.0×`** |
| `4` | `3.80701` | `0.005659` | `0.011307` | **`672.8×`** |
| `5` | `3.63564` | `0.001475` | `0.002950` | **`2,464.3×`** |

**Consequence #2 (Exact Scaling Table & Why There Is NO Free Perturbative Bypass):**
In the thin-tube limit $r\Lambda_{\rm QCD} \ll 1$, the remaining 2D $SU(2)$ Yang–Mills + 2 adjoint scalars has 2D gauge coupling $g_{\rm 2D} = g(r)/r$ (mass dimension 1) and is confining/gapped in the neutral sector with $\gamma^0_{\rm thin}(r, r, sr) = c_0^{\rm 2D} g(r)/r > 0$ uniformly as $s \to \infty$ (while neutral kink-antikink pairs sit higher at $2\sigma_{\rm dw}(r) \approx 7.2954/(g(r)r)$ and Kaluza–Klein modes sit at $2\pi/r$). However:
$$r\,\gamma^0_{\rm thin}(r, r, sr) \;=\; c_0^{\rm 2D}\,g(r) \;=\; \frac{c_0^{\rm 2D}}{\sqrt{\frac{11}{12\pi^2}\log(1/(r\Lambda_{\rm QCD}))}} \;\longrightarrow\; 0 \qquad (r\Lambda_{\rm QCD} \to 0).$$
Because `WILSON_NEUTRAL_TUBES` Eq. (2) demands $r\gamma^0 \ge Q \ge Q_* \gg 1$ (and Eq. (1) demands $r\gamma^0 \ge K r^{1/2}\ell_r^{5/4}$), **weak-coupling thin tubes CANNOT satisfy Eq. (1)–(2)**! One still needs a non-perturbative thick tube $r \gtrsim Q_*/m_{0^{++}} = \Theta(\Lambda_{\rm QCD}^{-1})$ where $\gamma^0(r,r,sr) \approx m_{0^{++}}$. What `WILSON_NEUTRAL_TUBES` *does* buy for Pillar 4 is **enormous conceptually**: it completely removes the intermediate 2D $\mathbb Z_2^2$ deconfinement/gap-closing wall between thin tubes and thick tubes — $\gamma^0(r, r, sr)$ is strictly positive for ALL $r > 0$ and ALL $s > 0$!

**Consequence #3 (`KT-1` 4D $U(1)$ & `KT-2` 4D $O(2)$ Acid Test):**
Both gapless controls have strictly neutral massless excitations on $(r, r, sr)$:
- **4D $U(1)$:** single transverse photon $\vec p = (0, 0, \frac{2\pi}{sr})$ is center-neutral $\implies \gamma^0_{U(1)}(r,r,sr) = \frac{2\pi}{sr}$.
- **4D $O(2)$:** single photon is $\mathcal C$-odd, but the zero-momentum two-photon state $|+\vec p, -\vec p\rangle$ is gauge-invariant, $\mathcal C$-even, and center-neutral $\implies \gamma^0_{O(2)}(r,r,sr) = \frac{4\pi}{sr}$.

At the required aspect length $s_{\max} = K r^{3/2}\ell_r^{-1/4}$ (comparing $K = 1, m_{0^{++}} = 1$):

| Width $r$ | $s_{\max}$ | Eq. (1) Threshold $r^{-1/2}\ell_r^{5/4}$ | 4D $SU(2)$ $\gamma^0 / \text{thresh}$ | 4D $U(1)$ $\gamma^0 / \text{thresh}$ | 4D $O(2)$ $\gamma^0 / \text{thresh}$ |
|---:|---:|---:|---:|---:|---:|
| `10` | `23.46` | `1.4079` | `0.710` | `1.90e-2` | `3.81e-2` |
| `100` | `649.9` | `0.8625` | **`1.159`** | `1.12e-4` | `2.24e-4` |
| `1,000` | `18,858` | `0.4193` | **`2.385`** | `7.95e-7` | `1.59e-6` |
| `10,000` | `559,423` | `0.1825` | **`5.479`** | **`6.15e-9`** | **`1.23e-8`** |

Both `KT-1` and `KT-2` fail Eq. (1) by **two full powers of $r$** ($\Theta(r^{-2}\ell_r^{-1})$).

---

### 2.2 Probe B: `WILSON_FISHER_SPECTRUM` on Heat-Kernel $K_b$ vs Wilson $W_b$ & Exact Stokes-Curve Obstruction

#### B1. Theorem E31-1 (`PROVED`): Exact Stokes-Curve Obstruction for Unsigned $\zeta = (2\mu - \sigma)_+$

Suppose a transfer family $T(z)$ has two competing gapped bulk phases $\lambda_\pm(z) = e^{V f_\pm(z)}$ (with gaps $\gamma_\pm(z) > 0$, so next eigenvalues are $e^{V f_\pm - \gamma_\pm}$) meeting along a smooth complex Stokes curve $\Gamma = \{z : \phi(z) := \Re(f_+(z) - f_-(z)) = 0\}$ inside the strip $\Omega = \{|\Im z| < h_{\rm AF}\}$. Then:
1. $u = \log\rho(T) = V\max(\Re f_+, \Re f_-)$ puts $\mu|_\Gamma = \frac{V}{2\pi}|f_+' - f_-'|\,ds_\Gamma \propto +V$ directly on $\Gamma$.
2. $v = \log\rho(\wedge^2 T) = \max(2V\Re f_+ - \Re\gamma_+,\; V\Re(f_+ + f_-),\; 2V\Re f_- - \Re\gamma_-)$ equals the **harmonic function $V\Re(f_+ + f_-)$** throughout the open Stokes corridor $-\Re\gamma_-/V < \phi(z) < \Re\gamma_+/V$ containing $\Gamma$! Hence **$\sigma|_\Gamma \equiv 0$**, while $\sigma$ splits onto the **twin displaced curves** $\Gamma_\pm = \{\phi(z) = \pm\Re\gamma_\pm(z)/V\}$ at normal distance $\delta_\pm = \frac{\Re\gamma_\pm}{V|f_+' - f_-'|}$, each carrying density $\frac{V}{2\pi}|f_+' - f_-'|\,ds + O(1)$.
3. **Mutually Singular Blowup of $\zeta = (2\mu - \sigma)_+$:** Because $\Gamma \cap (\Gamma_+ \cup \Gamma_-) = \emptyset$, $\mu \perp \sigma$, so `WILSON_FISHER_SPECTRUM` Eq. (1)'s positive part loses ALL cancellation from $\sigma$:
   $$\int_\Omega G(B, z)\,d\zeta(z) \;=\; 2\int_\Gamma G(B, z)\,d\mu(z) \;=\; \frac{V}{\pi}\int_\Gamma G(B, z)|f_+' - f_-'|\,ds \;=\; \Theta(+V) \;\longrightarrow\; +\infty!$$
4. **Exact Dipole Cancellation in the SIGNED Green Integral:** Before taking $(\cdot)_+$, Taylor-expanding $2G(z_0) - G(z_0 + \delta_+\hat n) - G(z_0 - \delta_-\hat n) = (\delta_- - \delta_+)\partial_n G(z_0) + O(V^{-2})$ cancels the $\Theta(V)$ latent heat **identically**:
   $$\int_\Omega G(B, z)\,d(2\mu - \sigma)(z) \;=\; \frac{1}{2\pi}\int_\Gamma \Re(\gamma_- - \gamma_+)\,\partial_n G(B, z)\,ds \;+\; O\!\left(\frac{1}{V}\right).$$

**Exact Numerical Verification** on the real-axis-free complex-crossover model $f_+(z) = 0$, $f_-(z) = -((z - 2.25)^2 + 0.25^2)$ (phase $+$ strictly dominates along all $\mathbb R$; Stokes tip sits at $z_* = 2.25 \pm 0.25 i$ strictly inside $h_{\rm AF} = 0.583568$; evaluated at $B = 2.25$):

| Volume $V$ | Unsigned $\int G\,d\zeta$ ($\Theta(V)$ blowup!) | Signed $\int G\,d(2\mu-\sigma)$ ($\gamma_+ = 1.2, \gamma_- = 0.7$; theory `-0.348922`) | Signed $\int G\,d(2\mu-\sigma)$ ($\gamma_+ = \gamma_- = 1.2$) | $V \times \text{Signed}_{\rm eq}$ |
|---:|---:|---:|---:|---:|
| `20` | `5.69` | `-0.383220` | `-0.053883` | `-1.0777` |
| `80` | `22.75` | `-0.357774` | `-0.013373` | `-1.0698` |
| `320` | `91.02` | `-0.351155` | `-0.003342` | `-1.0693` |
| `1,280` | **`364.08`** | **`-0.349482`** (err `5.6e-4`) | **`-0.000835`** | **`-1.0693`** |

#### B2. Theorem E31-2 (`PROVED`): Exact Heat-Kernel $K_z$ Herglotz Boundary Atom (`4.038×` Stronger Prefactor)

Because $c_d^{\rm HK}(z) = e^{-(d^2-1)/(2z)}$ has an essential singularity at $z = 0$ and is holomorphic trace-class on the right half-plane $\Re z > 0$, we apply Green's formula on the **half-strip** $\Omega_+ = \{\Re z > 0, |\Im z| < h\}$, conformally mapped onto $\{\Re w > 0\}$ by $w(z) = \sinh\frac{\pi z}{2h}$. Near $z = 0$ in $\Omega_+$, minimal 4-link loops give $\wedge^2 T_{\rm HK}(z) \sim e^{-6/z}$, so $2u - v \sim \Re(6/z) \sim \frac{3\pi}{h}\Re(1/w)$ — a positive Herglotz boundary atom at $w = 0$! Hence for all $B > 0$:
$$\gamma_{\rm HK}(B) \;\ge\; \frac{3\pi}{h\,\sinh\!\left(\frac{\pi B}{2h}\right)} \;-\; \int_{\Omega_+} G_{\Omega_+}(B, z)\,d\zeta_{\rm HK}(z).$$
As $B \to \infty$ at $h = h_{\rm AF} = \frac{11}{6\pi}$, the boundary minorant behaves as $\frac{6\pi}{h_{\rm AF}} e^{-\frac{3\pi^2}{11} B} = \frac{36\pi^2}{11} e^{-\frac{3\pi^2}{11} B} \approx 32.3005\,e^{-\frac{3\pi^2}{11} B}$, strictly **`4.038×` larger** than Wilson's $4 G(B, 0) \sim 8 e^{-\frac{3\pi^2}{11} B}$ (at $B = 2.0$: `0.148330` vs numerical boundary-atom Poisson integral `0.148311`, rel. err `1.27e-4`, vs Wilson `0.036737`).

#### B3. Myth-Busting Quantitative Comparison: Complex Fisher Zeros of Heat-Kernel $K_z$ vs Wilson $W_z$

1. **Exact 1-Plaquette / 4-Temporal-Link Gauge-Invariant Transfer Matrix $T(z) = K_z^{(4)} M_z$:**
   - Pure single-plaquette dynamics (no 4D bulk crossover): Wilson already exhibits a complex Stokes curve $|\lambda_1(z)| = |\lambda_0(z)|$ at $y_W = 3.212$ ($B = 1.2$) and $y_W = 2.594$ ($B = 1.8$), while **Heat-Kernel $K_z$ has ZERO Stokes curves anywhere in $y \le 4.0$** (`> 6.85 h_AF`) across $B \in [0.8, 3.0]$.
2. **Exact 4D $SU(2)$ Migdal–Kadanoff Hierarchical Lattice RG (Continuum-Matched $z = 4/g_0^2$, Identical $h_{\rm AF} = 0.583568$):**
   We tested FOUR actions all normalized to the exact same tree-level expansion $S(\theta) = \text{const} - \frac{z}{2}\theta^2 + O(\theta^4)$: pure Wilson ($\alpha_A = 0$), Heat-Kernel $K_z$ (exact character projection at $b = 2.0$: $\beta_A^{\rm eff}/\beta_F^{\rm eff} = -0.2568$), Manton $-\frac{z}{2}\theta^2$ ($\beta_A^{\rm eff}/\beta_F^{\rm eff} = -0.3164$), and $O(\theta^4)$-free fundamental-adjoint ($\alpha_A = -1/3$, $S = z(\frac{4}{3}\cos\theta - \frac{1}{24}(4\cos^2\theta - 1))$):

| 4D $SU(2)$ Action (all matched to $S = -\frac{z}{2}\theta^2 + \dots$) | $\operatorname{osc}(f)$ | BM-first Step 1–4 Closest $\Im z_*$ ($\Im z_*/h_{\rm AF}$) | DEC-first Step 1–4 Closest $\Im z_*$ ($\Im z_*/h_{\rm AF}$) |
|---|---:|---|---|
| **Wilson $W_z$ ($\alpha_A = 0$)** | `2.000` | step 2: `0.546` (`0.936`), step 3: `0.391` (`0.671`), **step 4: `0.402` (`0.689`)** | step 1: `2.185`, step 2: `1.566`, step 3: `1.274`, **step 4: `1.232` (`2.112`)** |
| **Heat-Kernel $K_z$** | `4.935` | **step 1: `0.485` (`0.831`)**, step 2: `0.343` (`0.589`), step 3: `0.356` (`0.610`), **step 4: `0.305` (`0.522`)** | step 1: `1.940`, step 2: `1.374`, step 3: `1.266`, **step 4: `1.219` (`2.090`)** |
| **Manton $-\frac{z}{2}\theta^2$** | `4.935` | step 2: `0.493` (`0.845`), step 3: `0.351` (`0.601`), **step 4: `0.360` (`0.617`)** | step 1: `1.973`, step 2: `1.402`, step 3: `1.281`, **step 4: `1.227` (`2.103`)** |
| **$O(\theta^4)$-free FA ($\alpha_A = -1/3$)** | `2.667` | step 2: `0.479` (`0.821`), step 3: `0.373` (`0.640`), **step 4: `0.343` (`0.588`)** | step 1: `1.917`, step 2: `1.381`, step 3: `1.224`, **step 4: `1.189` (`2.038`)** |

**Decisive Architectural Conclusion for the Swarm:**
1. **Busting the Heat-Kernel Fisher-Zero Myth:** Even though $K_z$ carries negative effective adjoint coupling ($\beta_A^{\rm eff}/\beta_F^{\rm eff} = -0.257$ at $b = 2$), moving away from the real 4D Bhanot–Creutz $\beta_A > 0$ critical endpoint, at matched continuum coupling $z = 4/g_0^2$ its **`2.47×` wider phase bandwidth** ($\operatorname{osc} = \pi^2/2 = 4.935$ vs Wilson $2.000$) and $z = 0$ essential singularity pull **4D MK Fisher zeros `24%` CLOSER** (`0.305` vs `0.402` in BM-first) and produce a slightly sharper real crossover (`max dc_2/db = 1.140` vs `0.951`), matching the classic Lang–Rebbi–Salomonson–Skagerstam (1981) observation that Manton/HK has a taller specific-heat peak than Wilson!
2. **Universal AF Complex-Mass Wall:** In `DEC-first` (and in continuum 4D Yang–Mills), $\Im z$ is a **1-loop RG invariant** ($\frac{dz}{d\log\mu} = \frac{11}{3\pi^2} + O(z^{-1})$), and $\arg \Lambda_{\rm QCD}(z) = -\frac{3\pi^2}{11}\Im z$ rotates $m^2 \to -m^2$ at the **action-independent** critical half-width $\Im z = h_{\rm AF} = \frac{11}{6\pi} = 0.583568$. Thus **ALL continuum-matched actions** converge to the same universal Fisher-zero horizontal asymptote at large $B$ (`~1.22` in DEC-first MK; $h_{\rm AF}$ in continuum 4D YM).
3. **Sharp Prescription for Any Future Fisher-Zero Pillar-4 Attack:** Do **NOT** rely on single-plaquette action tweaks ($K_z$, Manton, negative $\beta_A$) to make $\zeta = (2\mu - \sigma)_+$ vanish across the crossover strip! Instead, any Fisher-spectrum route past $B \approx 2.25$ MUST replace unsigned $\zeta = (2\mu - \sigma)_+$ in `WILSON_FISHER_SPECTRUM` Eq. (1) by a **SIGNED dipole control** of $\int G\,d(2\mu - \sigma)$ across complex Stokes curves (capturing the exact $\Theta(V) \to O(1)$ cancellation between $\Gamma$ and $\Gamma_\pm$ proved in Theorem E31-1!).
