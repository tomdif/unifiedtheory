# Wave 1.5 Red-Team Adversarial Audit of Route B (Agent 2)

**Auditor:** Agent 5 (Route E: Adversarial Red-Team & Minimal Non-Abelian Axiom Isolator)  
**Target Report:** [route_b_affinity/REPORT.md](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/REPORT.md)  
**Verification Script:** [verify_audit_route_b.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_route_b.py) $\to$ [audit_route_b.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_route_b.json)  
**Date:** 21 December 2026

---

## Executive Verdict Table (Route B)

| Theorem | Summary | Verdict | Lean 4 / Wave 2 Readiness |
|---|---|---|---|
| **Thm 1A** | Unconditional Single-Cut Bhattacharyya Bound $G_\mu \le G_\mu^{\rm diag} \le Y(2r)$ & triple separation | **PASS** | **100% airtight & ready for Lean 4.** |
| **Thm 1B** | Exact Schatten-Bridge Correspondence $\Psi_m/m = \mathcal C_m(\nu_0) - \mathcal C_m(\nu)$ & tightened sandwich | **PASS** | **100% airtight & ready for Lean 4.** |
| **Thm 1C** | Exact finite-$s$ Conditional Variance Identity $\mathbb E_{\mu^2}[\operatorname{Var}_{L_u}(k_x)] = \operatorname{Tr}(K_{2r}(I - \widetilde L_u^2))$ | **PASS** | **100% airtight & ready for Lean 4.** |
| **Thm 1D** | Infinitesimal-Step Bound & Universal Diffusion Fisher Identity $\partial_u G_\mu|_{0^+} = 2\partial_u J|_{0^+}$ | **PASS WITH PATCHES (Commentary & Hypotheses)** | Core math **PASS** (Part 1 even tightens to $J(qD, M u_0) \le M J(qD, u_0)$ with ZERO $+M\delta_{u_0}$ error and no $M\mid D$ divisibility needed!). **PATCH commentary:** fails "loses at most factor 2 to $j(q)$" on massive 4D scalar (ratio is $\frac{4m}{1-e^{-2m}} \to 4m \gg 2$!); flag discrete-time Wilson jump ratio $> 2$ & non-commuting $s\to\infty$ vs $u\downarrow 0$ limits. |
| **Thm 1E** | Exact 1D Harmonic Oscillator closed forms & 4D Field Benchmarks | **PASS** | **100% verified** (including independent verification of all 4 entries in the Half-Integer 2-State Gas row, whose jump ratio $g/j = 2.1135 > 2$ illustrates Thm 1D). |
| **Obs 1F** | $d$-State Uniform Reset Obstruction, Unbiased Hidden-Bit Sharpness, Non-Concavity | **PASS** | **100% verified** up to $d = 10^7$. |
| **Thm 2A** | Signed-Mark Equivalence Lemma for $\Xi_0(A)$ | **PASS** | **100% airtight & ready for Lean 4.** |
| **Thm 2B** | Quantitative Audit of 5 Gauge-Invariant Strip Detectors & $M_{P,D}(\lambda P^3, q)$ | **PASS WITH 1 LABEL DOWNGRADE** | Items 1, 2, 4, 5 **PASS** (especially exact 10.453% / 50.000% Maxwell drops, Cauchy–Schwarz tail bound, and non-ergodic mixture obstruction). **PATCH Item 3:** downgrade "PROVED $O(D^{-4})\to 0$" to **HEURISTIC / PERTURBATIVE SCALING** (mean shift $|\mathbb E_\nu S - \mathbb E_\mu S| \asymp q^{-3} P^3$ is not proved in `WILSON_THRESHOLD_INSERTION.md` / `WILSON_PLAQUETTE_LIMIT.md`; for total action it even carries an extra $b\sim\log D$ factor). |
| **Thm 3A** | Exact 4-Cut Ring Identity (Lemma 3A.1) & Sharpened `WILSON_SOURCE_FURTHER.md` Tail Bound | **PASS** | **100% airtight** (confirmed $2M p_1(2M) = O(1/M)\to 0$ holds unconditionally under A6 via `WILSON_PRESSURE_DYNAMICS.md` eq. (4)). Lemma 3A.1 **ready for Lean 4.** |
| **Thm 3B** | **Main New Theorem:** Single-Clock Exclusion of $c_F v^2$ and $\mathcal S F=0$ Quartic $c_4 v^4$ via $q^4 j(q)$ | **PASS WITH CRITICAL DIMENSIONAL PATCH** | **Genuinely solid frontier breakthrough!** Core proof (exact finite-$P,D$ factorization, finite-$P,D$ Minkowski, sub-Gaussian truncation, no order-of-limits error) **100% PASS**. **MUST PATCH:** dimensional bug $u = 1/(8b_0) \to u = 1/8$ (breaks $\Phi_L \ge c_2 L^4$ completely for small cubes $a < 1/4$!) + add momentum bump $\psi(\mathbf p)$ & outer band $[0.9 u/q, 2.1 u/q]$ in Step 3. |
| **Thm 3C** | Scaling-Dimension Exclusion ($\Delta < 25/8$) on Scheduled Reference Cubes | **PASS WITH POLISH + $O(2)$ CAVEAT** | Math **PASS** after adding 1-line $Y_N = Y_{N,+} + Y_{N,-}$ reflection split (needed to link unreflected $\mathrm{Cov}$ to reflected $\nu_Y$) & noting $P_p$-independence of $a^4 C^2$ after $D_N\to\infty$. **Red-Team Caveat:** separates $SU(2)$ from $U(1)$ ($\Delta=2$), **but NOT from gapless 4D $O(2)$** (lowest gauge-invariant operator $F^2$ has $\Delta=4 > 25/8$!). |

---

## 1. Deep Audit of Theorem 3B (Main New Theorem: Single-Clock $c_F v^2$ and $c_4 v^4$ Exclusion via $q^4 j(q)$)

### 1.1 Verification of the Core Proof Architecture: **PASS**
We audited every single analytic and upstream-hypothesis step of Theorem 3B directly against [WILSON_SOURCE_LIMIT.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_SOURCE_LIMIT.md), [WILSON_BAND_RIGIDITY.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_BAND_RIGIDITY.md), [WILSON_REFLECTED_INCREMENT.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_REFLECTED_INCREMENT.md), [WILSON_MOMENTUM_UPPER.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_MOMENTUM_UPPER.md), and [loss.md](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md):

1. **Unrestricted $h \in \mathbb R$ validity in Step 1:** Verified in `WILSON_SOURCE_LIMIT.md` lines 11, 38, 148: for large $|h_z| \ge h_0$, the one-cell log cost is bounded by $|h_z| \le h_0^{-1} h_z^2$, so `WILSON_SOURCE_LIMIT.md` eq. (1) legitimately holds for **all** fixed $h \in \mathbb R$ (including large $\lambda = M/(2C)$) with $C$ independent of $I$ and $L$.
2. **Exact order of limits:** $q$, $L = \lfloor q/b_0 \rfloor$, $I = \{0,\dots,L-1\}^4$, $M = M(\gamma_q)$, and $\lambda = M/(2C)$ are all held **strictly fixed** while taking $\limsup_P \limsup_D$; $q \to \infty$ is taken strictly last. Zero order-of-limits errors!
3. **Exact finite-$P,D$ reflected measure factorization & Minkowski inequality (Steps 3–4):**  
   On a finite periodic ring of $s = PD$ ticks with simultaneous eigenbasis $(|m\rangle, \lambda_m = e^{-E_m/D}, \mathbf p_m)$ of $K$ and spatial shifts, for any slab observable $H$ on $[0, W]$ ($2W < s$):
   $$\nu_H^{(P,D)}(S) = \sum_{(m,n):\, E_m - E_n \in S} \frac{\lambda_n^{s - 2W}}{Z_s} |\langle m | M_H | n \rangle|^2 = \|\Pi_S \Phi(H)\|_{\ell^2}^2,$$
   which is strictly linear in $H$, satisfies $\nu_H^{(P,D)}(\mathbb R) = \mathbb E_{P,D}[(\theta H) H] \le \mathbb E_{P,D}[H^2]$ by Cauchy–Schwarz + time-reflection invariance, and satisfies the **exact** factorization $\nu_{X_L}^{(P,D)} = \Phi_{L,D}\, d\nu_G^{(P,D)}$ with zero ring-wrapping error!  
   *Verified numerically in `verify_audit_route_b.py` (`audit_route_b.json`) on a $1+1$D translation-invariant positive symmetric transfer ($P_x=6, s=24$):*
   - Max factorization error across all $(m, n)$ pairs: **`1.665e-16`** (machine precision!).
   - Nontrivial Minkowski check on $I = [0.01, 5.0]$ for nonlinearly clipped $M Y_q = \operatorname{clip}(X_L, -0.5, 0.5)$: $\nu_{X_L}(I) = 0.017362$, $\nu_{MY_q}(I) = 0.008689$, $\nu_{\rm diff}(I) = 0.001493 \le \nu_{\rm diff}(\mathbb R) = 0.003476 \le \mathbb E[(X_L - MY_q)^2] = 0.009828$, Minkowski slack $= +0.060588 > 0$.
   - Explicit truncation constant: $K_0 = 7 C$ ensures RHS of $(\star) \le 0.2058 \cdot (\gamma_q/4) < \gamma_q/4$ for all $\gamma_q > 0$.
4. **Step 5 (First time difference $G = (F_+ - \tau_{2d} F_+)/2$):** Verified strictly odd under time reflection about $t = a$ (so $\mathcal S G = 0$), with $d\nu_G = \frac{1}{4}(1 - e^{-2dE})^2 d\nu_{F_+}$, and $\nu_{F_-}(0<E\le v) = O(v^4)$ ensures $\nu_{F_+}(0<E\le v) = c_F v^2 + o(v^2)$.
5. **Dyadic summation & monotonicity (Part 2):** Verified that $2^{4k} j(2^k) \to 0 \implies q^4 j(q) \to 0$ (via monotonicity $q^4 j(q) \le 16 \cdot 2^{4k} j(2^k)$) $\implies w_q \to 0$ uniformly $\implies \nu_F(0 < E \le v) \le \frac{32}{15} C_u \sup_{q \ge u/(2v)} w_q \cdot v^4 = o(v^4)$.
6. **4D $O(2)$ & $U(1)$ Consistency Check:** In both 4D $U(1)$ Maxwell and gapless 4D $O(2) = U(1)\rtimes\mathbb Z_2$, $q^4 j(q) \to \frac{\pi^2}{240} > 0$, confirming Theorem 3B is completely consistent with all gapless controls and identifies $\liminf_{q\to\infty} q^4 j(q) = 0$ as a **genuine non-abelian target** that fails in both $U(1)$ and $O(2)$!

### 1.2 Three Required Patches for Theorem 3B

1. **PATCH 3B-1 (CRITICAL DIMENSIONAL BUG FIX — Breaks Proof for All Small Cubes $a < 1/4$!):**  
   In Route B lines 265 & 284, Agent 2 sets $u := \frac{1}{8 b_0}$ (and $u = \frac{1}{16 a}$ in Part 2) and writes "$[u/q, 2u/q] \subset \left[\frac{1}{8 b_0 L}, \frac{1}{4 b_0 L}\right]$" so that "$b_0 L E \le 1/4$".  
   **This is dimensionally inconsistent!** Since $L = \lfloor q/b_0 \rfloor$, we have $b_0 L \approx q$ (units of length!), NOT $q/b_0$! Thus $\frac{1}{8 b_0 L} \approx \frac{1}{8 q}$, which requires the **dimensionless** choice
   $$\boxed{u := \frac{1}{8}} \qquad \text{(NOT } u = \frac{1}{8 b_0}\text{!)}$$
   When $b_0 < 1$ (e.g. a small cube $a < 1/4$ in Step 5 or $a < 1/2$ in Part 2), Agent 2's $u = \frac{1}{8 b_0}$ pushes $b_0 L E$ up to $\frac{1}{4 b_0} \gg \frac{1}{4}$, causing the spatial cosine factor $\cos(b_0 d p_\ell)$ to oscillate through zero and **completely collapse $\Phi_L / L^4 \to 0$**! Verified in `audit_route_b.json`:

   | Cube side $a$ | $b_0 = 4a$ | Max $b_0 L E$ (Buggy $u=\frac{1}{8b_0}$) | $\min \Phi_L / L^4$ (Buggy) | Violates $c_2 = 0.5018$? | Max $b_0 L E$ (Patched $u=\frac{1}{8}$) | $\min \Phi_L / L^4$ (Patched) |
   |---:|---:|---:|---:|:---:|---:|---:|
   | $0.005$ | $0.02$ | $11.868$ | **`0.000000`** | **YES (KILL)** | $0.2498$ | **$0.770973$** |
   | $0.01$ | $0.04$ | $5.930$ | **`0.000000`** | **YES (KILL)** | $0.2497$ | **$0.771224$** |
   | $0.05$ | $0.20$ | $1.180$ | **`0.244096`** | **YES (KILL)** | $0.2484$ | **$0.773235$** |
   | $0.25$ | $1.00$ | $0.2375$ | $0.784117$ | No | $0.2500$ | **$0.773741$** |
   | $1.00$ | $4.00$ | $0.0594$ | $0.942674$ | No | $0.2500$ | **$0.773741$** |

   *Bonus Strengthening:* Setting $u = 1/8$ not only fixes the bug for all $a > 0$, it makes the `WILSON_REFLECTED_INCREMENT.md` (2) constant $C_{1, 1/8, 1/4}$ **universal (independent of $a$)**, and makes $\gamma_q \ge \text{const} \cdot (c_F / a^2)$ dimensionally exact (matching $c_F \le 64 U a^2$ from `WILSON_BAND_UPPER.md`)!

2. **PATCH 3B-2 (Joint Energy–Momentum Bump & Outer Band Width in Step 3):**  
   - In Part (2), to bound $w_q = q^4 \nu_F([u/q, 2u/q])$ (rather than $[1.1 u/q, 1.9 u/q]$), apply `WILSON_REFLECTED_INCREMENT.md` (2) on the slightly wider outer band $[0.9 u/q, 2.1 u/q]$ (still having $b_0 L E \le 0.2625$ and $c_2' = e^{-0.525}\cos^6(0.2625) > 0.47$).
   - Replace the energy-only bump $\chi(E) \in C_c((0.9 u/q, 2.1 u/q))$ with a **joint compactly supported bump** $\chi(E)\psi(\mathbf p) \in C_c((0.9 u/q, 2.1 u/q)\times (-2.2 u/q, 2.2 u/q)^3)$ with $\chi = 1$ on $[u/q, 2u/q]$ and $\psi = 1$ on $[-2.1 u/q, 2.1 u/q]^3$. Because $\Phi_{L,D} \ge 0$ everywhere and $\chi\psi\Phi_{L,D} \to \chi\psi\Phi_L$ uniformly on compact support, vague convergence $\nu_G^{(P,D)} \to \nu_G$ transfers the momentum cone $|\mathbf p|_\infty \le E$ of the limiting measure $\nu_G$ cleanly without assuming the cone holds at finite $P, D$.

3. **PATCH 3B-3 (1-Tick Inward Shift Convention):**  
   If $G$ reads spatial links on $t = 0$, shift $X_L$ by 1 tick into strictly positive time (multiplying $\nu_{X_L}^{(P,D)}$ by $e^{-2E/D} \to 1$ uniformly on $[0.9u/q, 2.1u/q]$) to strictly satisfy `WILSON_REFLECTED_INCREMENT.md` line 14.

---

## 2. Deep Audit of Theorem 1D (Small-Step Bound & Universal Diffusion Fisher Identity)

### 2.1 Part (1) Small-Step Bound: **PASS (and Strictly Tightenable!)**
- Agent 2 proves $J(qD, D) \le M J(qD, u_0) + M\delta_{u_0}$ when $D = M u_0$.
- **Free Red-Team Tightening (Verified on 200 Random Transfers in `audit_route_b.json`):**
  1. **Zero $+M\delta_{u_0}$ error:** Because $H_j$ is convex on $1 \le j \le s$, its decrements $H_j - H_{j+u_0}$ are nonincreasing, so
     $$\delta_D = H_{s-D} - H_s = \sum_{m=0}^{M-1}\left(H_{s-(m+1)u_0} - H_{s-m u_0}\right) \ge M(H_{s-u_0} - H_s) = M\delta_{u_0}!$$
     Hence $-\delta_D + M\delta_{u_0} \le 0$, giving the **exact subadditivity inequality** with zero $\delta_{u_0}$ remainder:
     $$J(qD, M u_0) \le M J(qD, u_0) \le M G_{\rm m}(qD, u_0) + 2M\Delta_{qD + u_0}.$$
  2. **No $M \mid D$ divisibility needed:** For $r + 2u < s - 1$, $J(r, u+1) - J(r, u) = J(r+u, 1) \ge 0$, so $u \mapsto J(r, u)$ is nondecreasing! Taking $u_0 = \lceil D/M \rceil$ gives $J(qD, D) \le J(qD, M u_0) \le M J(qD, u_0)$ for **every** $M \ge 1$ and **every** $D$ without divisibility constraints!

### 2.2 Part (2) Universal Diffusion Fisher Identity: **PASS WITH TWO REQUIRED PATCHES**
- The algebraic derivation $-\mathcal E_\mu(f^{-1}, f^2) \ge 2\mathcal E_\mu(f, \log f)$ via $\frac{2\sinh\theta}{\theta} \ge 2$ (with exact equality for pure diffusions via $\Gamma(f^{-1}, f^2) = -2\Gamma(f,f)/f$) is **100% correct** on finite state spaces and smooth compact Riemannian manifolds (like $SU(2)^{|E|}$ with smooth strictly positive heat kernel $k_x \ge c_r > 0$; add an explicit compactness / domain-regularity hypothesis to justify differentiation under the integral sign and integration by parts).
- **PATCH 1D-1 (REFUTATION OF COMMENTARY CLAIM "LOSES AT MOST A FACTOR OF $2$ TO $j(q)$" — Lines 21, 122, 333):**  
  Agent 2's commentary states that passing from unit-step $j(q)$ to $\liminf_{\tau\downarrow 0} \tau^{-1} g_\mu(q, \tau)$ "loses at most a factor of $2$ to $j(q)$". **This is FALSE for massive theories!**  
  Theorem 1D(2) proves $\partial_u G_\mu|_{0^+} = 2\,\partial_u J|_{0^+} = 2 j_{\rm inst}(q)$, comparing $\tau^{-1} g_\mu(q, \tau)$ to the **infinitesimal** rate $j_{\rm inst}(q) = \partial_u J(q, 0^+)$, NOT to the unit-step increment $j(q) = J(q, 1)$! For a **4D massive free scalar of mass $m > 0$**, exact integration at $q = 10$ (`audit_route_b.json`) gives:

  | Mass $m$ | $\frac{\partial_u g_\mu(q, 0^+)}{j_{\rm inst}(q)}$ | $\frac{\partial_u g_\mu(q, 0^+)}{j(q)}$ at $q=10$ | Asymptotic $\frac{4m}{1 - e^{-2m}}$ |
  |---:|---:|---:|---:|
  | $0.1$ | $2.000000$ | $2.500$ | $2.207$ |
  | $1.0$ | $2.000000$ | $4.886$ | $4.626$ |
  | $2.0$ | $2.000000$ | $8.443$ | $8.149$ |
  | $5.0$ | $2.000000$ | $20.305$ | $20.001$ |
  | $10.0$ | $2.000000$ | **$40.302$** | **$40.000$** |

  Because $u \mapsto J(q, u)$ is concave in $u$, $\partial_u g_\mu(q, 0^+)$ exceeds unit-step $j(q)$ by $\frac{4m}{1-e^{-2m}} \sim 4m \gg 2$ for heavy masses (though still preserving the exact exponential rate $e^{-2mq}$!). Patch lines 21, 122, 333 to say "factor of $2$ relative to the infinitesimal rate $j_{\rm inst}(q) = \partial_u J(q, 0^+)$ (and the same exponential decay rate $e^{-2mq}$ relative to $j(q)$)".

- **PATCH 1D-2 (Discrete-Time Jump Ratio & Non-Commuting Order of Limits):**  
  Explicitly note two structural gaps between Part (1) (isotropic lattice Wilson) and Part (2) (Kogut–Susskind diffusion):
  1. At finite lattice spacing $D$, the isotropic Wilson transfer $K$ is a **discrete-time jump/convolution kernel**, NOT a diffusion! Its associated jump generator $\mathcal L = I - K_1$ on $U(1)$ (`audit_route_b.json`) has infinitesimal ratio $\partial_u G_\mu / \partial_u J = 2.696$ at $(\beta=2, r=2)$ and **$33.527$** at $(\beta=8, r=1)$ (diverging exponentially with $\beta$), while at finite step $u=1$ the ratio $G_\mu(r,1)/J(r,1) = 1.820 < 2$ due to concavity of $\log(1+2x)$!
  2. Part (2) takes $s \to \infty$ **before** $u \downarrow 0$ (at finite $s$, $G_\mu^{(s)}(r, 0) = 2\log M_0 < 0$, e.g. $-0.0001936$ in `audit_route_b.json`, rather than $0$!), whereas Part (1) takes $D \to \infty$, then $P \to \infty$, and only then $\tau \downarrow 0$. Establishing commutation of $D \to \infty$ and $\tau \downarrow 0$ for interacting 4D $SU(2)$ Yang–Mills remains an open analytic step.

---

## 3. Audit of Remaining Route B Theorems (1A, 1B, 1C, 1E, 1F, 2A, 2B, 3A, 3C)

- **Theorem 1A (Single-Cut Bhattacharyya Bound): PASS — Ready for Lean 4.**  
  Cauchy–Schwarz in $z$, raw normalization scaling ($c^{s/2+r}$ cancellation), additivity, data processing, and the triple separation on `WILSON_RECORD_UPPER.md` §6 ($Y(2q)/P^3 \sim \frac{\pi^2}{24q}$, $g_{\rm op}(q,1) \sim \frac{\pi^2}{24q^2}$, $g_\mu^{\rm diag}(q) = \log(1+e^{-2mq})$) are all 100% verified.
- **Theorem 1B (Schatten-Bridge Correspondence & Tightened Sandwich): PASS — Ready for Lean 4.**  
  Both identities and the sharpened continuum remainder $2a\, p_1(2ma)$ (saving $1/m^3$ in 4D over $2a\,p_1(2a)/m$) are 100% exact.
- **Theorem 1C (Finite-$s$ Conditional Variance Identity): PASS — Ready for Lean 4.**  
  Schur product PSD of $\widetilde L_u$, exact trace identity $\operatorname{Tr}(K_{2r}(I - \widetilde L_u^2))$, and $A - B \le \sqrt{A^2 - B^2}$ are 100% airtight.
- **Theorem 1E (Exact 1D OU & 4D Field Benchmarks): PASS.**  
  All formulas match our independent Wave 1 Red-Team calculations, and our script independently verified all four entries of the Half-Integer 2-State Gas row (`Y(2q)/P^3 = 7 pi^2 / 5760 q^{-3} = 0.01199431 q^{-3}`, `j(q) = 0.01945712 q^{-4}`, `g_bullet(q,1) = pi^2 / 240 q^{-4} = 0.04112335 q^{-4}`, with jump ratio `g/j = 2.113538 > 2`).
- **Obstruction 1F ($d$-State Uniform Reset & Unbiased Hidden-Bit Sharpness): PASS.**  
  Verified up to $d = 10^7$ ($\alpha = 0.5$): $Y(2r)-Y(2r+2u) = 6.32\times 10^{-4}\to 0$ and $J = 7.96\times 10^{-3}\to 0$, while $G_{\rm m} = G_\mu = G_{\rm op} = 8.094 \sim (1-\alpha)\log d = 8.059$.
- **Theorem 2A (Signed-Mark Equivalence Lemma): PASS — Ready for Lean 4.**  
  Every inequality is elementary and exact ($2p_0 \le |\mathbb E_\mu A| \le p_0 + \mu(E)$ and $\Xi_0(A) \ge p_0^2 e^{\mathcal F_q}\nu(E)$).
- **Theorem 2B (Audit of 5 Strip Detectors & $M_{P,D}$): PASS WITH 1 LABEL DOWNGRADE.**  
  Items 1 (adjoint rough-cluster filter, verified against `WILSON_ADJOINT_PRESSURE.md` (1) with $b/\log D \to 11/(3\pi^2)$), 2 (center windings), 4 (Maxwell $10.453\%$ single-cut vs $50.000\%$ two-cut KL), and 5 (exact $\psi$-convexity Cauchy–Schwarz tail bound $\sqrt{\mathbb P(I_q/P^3 \le a)} \ge M_{P,D}(\lambda P^3, q) - e^{-\lambda a P^3}$ and non-ergodic mixture obstruction) all **PASS**.  
  **Patch Item 3 (line 206):** Downgrade "PROVED $O(D^{-4})\to 0$ UV SUPPRESSION" to **HEURISTIC / PERTURBATIVE SCALING**. While $\operatorname{Var}(S) \asymp q P^3 D^4$ is rigorously established in `WILSON_PLAQUETTE_LIMIT.md` (1) and `WILSON_STENCIL_SUMS.md` (1), the thermal mean shift $|\mathbb E_\nu S - \mathbb E_\mu S| \asymp q^{-3} P^3$ (between period $2q$ and period $P$) is an OPE/Karsch scaling heuristic, not proved in those files (and for the total scaled action $S = b\sum (1-W_f)$, differentiating $\mathcal F_q/P^3$ wrt bare $b$ picks up an extra factor of $b \sim \log D$, giving $O((\log D)/D^2) \to 0$ rather than $O(D^{-2})$).
- **Theorem 3A (Exact 4-Cut Ring Identity & Sharpened `WILSON_SOURCE_FURTHER.md`): PASS — Lemma 3A.1 Ready for Lean 4.**  
  Verified Lemma 3A.1(1)–(2) algebraically (confirmed $I(X_0; X_{v+u}\mid X_v) = J(s-v-u, u)$ under reflection at $X_0$), verified fixed $T = 2b L_k + 2a$ support enclosure in `WILSON_SOURCE_FURTHER.md` §3–4, and verified that $i_{\rm pair}(M) \le 2M p_1(2M) = O(1/M)\to 0$ holds unconditionally under A6 via `WILSON_PRESSURE_DYNAMICS.md` eq. (4) ($F_1' \le 0$).
- **Theorem 3C (Scaling-Dimension Exclusion $\Delta < 25/8$): PASS WITH POLISH + 4D $O(2)$ CAVEAT.**  
  Verified against `WILSON_THRESHOLD_INSERTION.md` eq. (10) and `WILSON_STENCIL_SUMS.md` §3. Two required notes:
  1. **1-Line Proof Polish:** General $Y_N = \sum_{x\in Q_a} w_x (A_x - \mathbb E A_x)$ need not be time-reflection-even, so $\operatorname{Cov}(Y_N, \tau_{t e_0} Y_N)$ is not directly $\int e^{-tE} d\nu_Y$. Split $Y_N = Y_{N,+} + Y_{N,-}$ under time reflection about the center of $Q_a$ (preserving $\|w_\pm\|_2 \le \|w\|_2$); apply Part (1) to each parity piece and combine via $\nu_Y \le 2(\nu_{Y_+} + \nu_{Y_-})$. Also state explicitly that $\exp(C_p Q^{22}) ((t-a)D_N)^{\alpha - 25/4} \to 0$ as $D_N\to\infty$ at each fixed $P_p$ eliminates the $P_p$-dependent constant $C_p$, leaving the $P_p$-independent bound $|R_Y^{(P_p)}(t,0)| \le a^4 C^2 (t-a)^{-\alpha}$ for $2a < t < P_p/2$ before $P_p \to \infty$.
  2. **Red-Team 4D $O(2)$ Caveat:** Like Route D's Theorem 2A, Theorem 3C relies only on the absence of $k=1$ linear gauge invariants ($\mathfrak g^G = \{0\}$). It separates $SU(2)$ from $U(1)$ Maxwell ($\Delta(F_{\mu\nu}) = 2 < 25/8$), **but does NOT separate $SU(2)$ from gapless non-abelian 4D $O(2) = U(1)\rtimes\mathbb Z_2$**, whose lowest gauge-invariant local operator is $F_{\mu\nu}^2$ ($\Delta = 4 > 25/8$).
