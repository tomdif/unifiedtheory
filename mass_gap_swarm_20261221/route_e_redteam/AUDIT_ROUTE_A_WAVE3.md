# Wave 4 Adversarial Red-Team Audit of Agent 1 (Route A) Wave 3

**Auditor:** Agent 5 (Route E: Adversarial Red-Team & Minimal Non-Abelian Axiom Isolator)  
**Target Audited:** [`route_a_pressure/WAVE3_ATTACK.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/WAVE3_ATTACK.md), [`wave3_certificates.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/wave3_certificates.py), [`wave3_adjoint_crossing.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/wave3_adjoint_crossing.py)  
**Independent Verification Script & Record (exit code 0):**  
- [`verify_audit_route_a_wave3.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_route_a_wave3.py) $\to$ [`audit_route_a_wave3.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_route_a_wave3.json)

---

## Executive Verdict Table

| Theorem / Target | Verdict | Lean 4 Ready? | Summary |
|---|---|---|---|
| **Theorem 1.1** (Convex-Duality Multi-Cell Swap Coupling + Table 1.1 + Eq. (11) §1.3) | **PASS** | **YES** | 5-line tangent duality proof is 100% airtight (even on straddling Arb intervals); all Table 1.1 certified budgets match exact primal optima to $10^{-16}$. |
| **Theorem 1.2** (Hilbert–Schmidt Ceiling on $s$) | **PATCH** *(Eq. (1.2) & Part 2 PASS; Part 1 broken by explicit $8\times 8$ counterexample — headline $s < 0.60$ at Cert B3 SURVIVES!)* | **YES (after 1-line patch)** | Dropping $+4\sqrt{ab}+2\sqrt{bc}$ in Part 1 ("unconditional pure-$\mathcal P_n$ ceiling") is strictly violated by an explicit pointwise-positive, cubic-symmetric, $\mathbb Z_2^3$-invariant $8\times 8$ transfer kernel $K$: at $\mathcal P_n = 0.955$, $s = \mathbf{0.587581} > 0.586267$; at $\mathcal P_n = 0.93680$, $s = \mathbf{0.604264} > 0.602066$. Our 160-bit Arb 4D branch-and-bound certifies the **true** unconditional 8-sector ceilings: **$s \le \mathbf{0.587601} < 0.600$** at $\mathcal P_n = 0.955$ and **$s \le \mathbf{0.604284}$** at $\mathcal P_n = 0.93680$. Part 2 (Nambu–Goto $s \le 0.589108$ at $L\sqrt\sigma = 3.30$) is **PASS** and simultaneously realized on $L^2(\mathbb F_2^3)$. |
| **Theorem 2.1** (Lemma 2.1 Hierarchy + $R_2$-Cut + Lemma 2.2 Slope Monotonicity + 3-Stage Nested Log-Convexity: **+37.44% to `0.624447`**) | **PASS** *(1 hygiene fix on `arb_pow_safe(0,0)`)* | **YES** (Lemmas 2.1 & 2.2) | **Major frontier breakthrough fully certified!** Every step of Lemma 2.1, all 6 constraints, all 4 slope lower bounds, and Lemma 2.2 verified analytically and on a new **non-homogeneous log-periodic admissible §4 family** (strictly beating $\log 2$ to `0.693210`). Clean-room 160-bit Arb replay with `0^0 = 1` fix reproduces **`I_*(2) <= 1.125995`**, **`j*Delta_j < 0.624448`** (floored `0.624447`), **6,346 boxes**, and confirms **0** `0^0` hits. |
| **Theorem 2.2** (General-$r$ Long-Clock & Shorter-Clock Eq. (14): **+42.67% to `0.472062` at $r=7/5$** & Exact $M(1+\varepsilon)$) | **PASS** *(1 tiny 4th-decimal typo on line 195)* | **YES (prime Lean 4 target!)** | All general-$r$ derivations, $M(r)$ values, $2/\sqrt{3} = 1.154701$ asymptotic, and $\alpha_{\rm ceil} = 1$ mechanism ceiling verified. Line 195 finite-$T$ counterexample at $x=1$ equals **`-0.385591`** (`-0.3856`), not `-0.3854` (still $<0$). |
| **Theorem 3.1** (4D $U(1)$ Maxwell $Z^*_{U(1)}(\beta) \equiv Z_{0,U(1)}(\beta/4)$ & Permanent $B=9$ Rejection) | **PASS** | **YES** | Verified to 50 digits: EM duality `err = 0.00e+00`, double-well min $Y^*_{U(1)} = \mathbf{5.532708}$ ($\beta = 1.186893$), strict monotonicity of $\Theta^*_{U(1)}(\beta) \downarrow \frac{3}{2}\log(4/3) + \Theta_{\rm osc} = \mathbf{1.364951}$ as $\beta\to\infty$. |
| **Theorem 3.2** (4D $O(2)$ 8-Flat-Twist $Z^*$ Formula & Permanent $B=9$ Rejection) + Table 3.1 ($SU(2)$ $B=9$) | **PASS** *(with exact Koszul monopole + Villain sharpening)* | **YES** (cohomology lemma) | Exhaustive $16\times 64$ check confirms 1 flat twist at $w=0$, **exactly 8** at every $w\ne 0$ (canceling $1/8$), and **Koszul exactness** ($\omega\notin w\wedge\mathbb F_2^4 \iff w\wedge\omega \ne 0 \in \Lambda^3\mathbb F_2^4$) proves **all 56 non-flat twists** force a Dirac monopole worldline of action $\ge c_{\rm mon}(L/a)\beta \to \infty$. Exact $\beta$-independent Gaussian Villain $w\ne 0$ term agrees with Eq. (3.4) to $2.95\times 10^{-6}$ at $\beta=1.5$ and $0.0$ at $\beta\ge 5$. |

---

## 1. Target 1: Theorems 1.1 & 1.2 (Swap Coupling & Explicit Counterexample to Part 1 Pure-$\mathcal P_n$ Ceiling)

### 1.1 Theorem 1.1 & Eq. (11) Budgets — **PASS**
- **Proof check:** Conditional Jensen + convexity of $t \mapsto e^{-t/2}$ around $x_k = \max(c_k, \lambda)$ gives $e^{-L_k/2} \ge e^{-x_k/2} - \frac{1}{2}e^{-\lambda/2}(L_k - x_k)$ unconditionally for all $\lambda \in \mathbb R$. Subtle Arb edge case in `wave3_certificates.py` line 136 (`x = c if (c > lam) else lam`): if an Arb ball `c` straddles `lam`, `c > lam` returns `False`, selecting $x_k = \lambda$; because the tangent at $\lambda$ requires no sign condition on $L_k - \lambda$, this fallback is **100% sound**.
- **Cubic collapse & primal match:** Collapsing 8 cells to 4 Hamming classes $(Q_k = \binom{3}{k}/8)$ is exact with zero loss since $c(v) = \log(P_k/Q_k)$ is constant on each class. Independent checks in `audit_route_a_wave3.json` match Table 1.1 (`0.061953`, `0.045422`, `0.068509`, `0.040288`) and exact primal optima to $10^{-16}$.
- **Ring length & Eq. (11):** Cross-checked against `WILSON_SWAP_COUPLING.md` lines 7 & 123–128: $q$ lives on $(n, 2n, 2n, 2n)$ with antipodal cuts separated by $n/2 = L/4$, $B(q) = \mathcal P_n$, and total output links across both cuts of both replicas is $4 \times 3(2n)^3 = 96 n^3$. All §1.3 chord budgets verified.

### 1.2 Theorem 1.2 — **PATCH** (Genuine Counterexample to Part 1's Dropped-Sector Ceiling)
- **Eq. (1.2) & Part 2 (Nambu–Goto) — PASS:** On the short ring $(n, 2n^3)$, $\mathbb E_q[\sigma_1(X)\sigma_1(Y)] = \operatorname{Tr}(\sigma_1 T^{n/2}\sigma_1 T^{n/2})/\operatorname{Tr}(T^n) \le \frac{1}{z(n)}\sum_{e\in\mathbb F_2^3}\sqrt{z_e(n) z_{e+e_1}(n)}$. By cubic symmetry ($z_0 = 1+d$, $z_{e_i} = a$, $z_{e_{ij}} = b$, $z_{e_{123}} = c$), this expands to:
  $$2s - 1 \;\le\; \frac{2\sqrt{(1+d)a} + 4\sqrt{ab} + 2\sqrt{bc}}{1 + d + 3a + 3b + c}. \tag{A.1}$$
  At $L\sqrt\sigma = 3.30$, `ng_torelon_ceiling` retains all three numerator terms, giving $s \le \mathbf{0.589108} < 0.600$. Moreover, our script verifies that the diagonal Walsh–Hadamard $8\times 8$ kernel $K_{\rm NG}|e\rangle = \sqrt{z_e}|e\rangle$ is strictly pointwise positive ($K_{\min} = 0.10087 > 0$) and **simultaneously saturates** $(c_1, c_2, c_3) = (0.178216, 0.067898, 0.033425)$ with valid Hamming probabilities $(0.2215, 0.4038, 0.2952, 0.0795)$.
- **GENUINE BUG IN PART 1 (`WAVE3_ATTACK.md` lines 79–82 & `wave3_certificates.py` line 297):**
  Agent 1 set $b = c = 0$ by hand in `universal_s_ceiling` ($2s - 1 \le 2\sqrt{a}/(1+3a)$), claiming $s \le 0.586267$ ($\mathcal P_n \ge 0.955$) and $s \le 0.602066$ ($\mathcal P_n \ge 0.93680$) **unconditionally**. This is **FALSE**: setting $a = S\cos^2\phi$, $b = S\sin^2\phi$ at fixed $a + b = S$ gives
  $$\left.\frac{\partial}{\partial\phi}\Big(2\sqrt{S}\cos\phi + 2S\sin 2\phi\Big)\right|_{\phi = 0^+} \;=\; +4S \;>\; 0,$$
  so nonzero weight-2 ($b \approx 4a^2$) and weight-3 ($c \approx 4b^2/a$) electric-flux sectors **strictly increase** the right-hand side of (A.1) at fixed $\mathcal P_n$!
- **Explicit Reflection-Positive Counterexamples (`audit_route_a_wave3.json`):**
  Construct $K = T^{n/2} = H_8 \operatorname{diag}(1, \sqrt{a}, \sqrt{a}, \sqrt{a}, \sqrt{b}, \sqrt{b}, \sqrt{b}, \sqrt{c}) H_8^\top$ on $L^2(\{\pm 1\}^3)$ (where $H_8$ is the orthonormal $8\times 8$ Walsh–Hadamard matrix) with fair center-odd observable $\sigma_1(x) = (-1)^{x_1}$. Then $K$ is symmetric, positive-definite, **pointwise strictly positive** ($K(x, y) > 0.093$), exact cubic- and $\mathbb Z_2^3$-invariant, and saturates (A.1) with equality:

| Purity $\mathcal P_n$ | Agent 1 Claimed ($b=c=0$) | Explicit $8\times 8$ Counterexample $(a, b, c)$ | Explicit $s$ Achieved | Violates Agent 1? | **True Certified 8-Sector Ceiling (160-bit Arb 4D B&B)** |
|---:|---:|---|---:|---|---:|
| **$0.955$ (Cert B3)** | $0.586267$ | $(0.007566,\, 0.000222,\, 1.41\times 10^{-5})$ | **$0.587581$** | **YES ($+0.001314$)** | **$\mathbf{0.587601} < 0.600$** *(7,161 boxes)* |
| **$0.93680$ (Cert A1a)** | $0.602066$ | $(0.010671,\, 0.000436,\, 3.78\times 10^{-5})$ | **$0.604264$** | **YES ($+0.002198$)** | **$\mathbf{0.604284}$** *(22,333 boxes)* |

- **Exact 1-Line Patch:** Because $\mathcal P_n \ge 0.9$ already implies $z(n) \le 1/\mathcal P_n < 1.112$ (hence $d, a, b, c < 0.12 < 1$, ensuring $\sum_j r_{e,j}^2 \le z_e(n)^2$ in every sector and strict monotonicity $\partial \mathcal P / \partial x_i < 0$ in all four variables $d, a, b, c$), the 160-bit Arb 4D branch-and-bound over all $(d, a, b, c) \ge 0$ certifies the **exact unconditional pure-$\mathcal P_n$ ceilings**: **$s \le 0.587601 < 0.600$** at Cert B3 ($\mathcal P_n \ge 0.955$) and **$s \le 0.604284$** at Cert A1a ($\mathcal P_n \ge 0.93680$). **Agent 1's qualitative headline — that $s \ge 0.60$ is unconditionally incompatible with Cert B3 — SURVIVES!** *(Also update stale docstring lines 13–14 in `wave3_certificates.py`.)*

---

## 2. Target 2: Theorems 2.1 & 2.2 (+37.44% Fixed-$r=2$ Dyadic Transport & +42.67% Shorter-Clock Eq. (14))

### 2.1 Theorem 2.1 — **PASS** (100% Certified + Latent `arb_pow_safe(0,0)` Hygiene Note)
Every link in Theorem 2.1's chain was independently audited and passed with zero mathematical gaps:
1. **Lemma 2.1 (Dimensional-Reduction Hierarchy $H \to h_\infty \to \gamma_\infty \to 0$):**
   - Monotonicity of $H/(xyz) \ge 0$ guarantees existence of finite nonnegative limits $h_\infty(y, z) = \inf_x H(x,y,z)/x$, $\gamma_\infty(z) = \inf_y h_\infty(y,z)/y$, and $\delta_\infty = \inf_z \gamma_\infty(z)/z$.
   - Exact scaling gives $\delta_\infty = r^{-4}\delta_\infty \implies \delta_\infty \equiv 0$.
   - Pointwise limits preserve separate convexity in $y^{-2}, z^{-2}$, so $\phi(v) = h_\infty(v^{-1/2}, z)/v^{-1/2}$ is convex on $[0, \infty)$ with $\phi(0^+) = \gamma_\infty(z)$, making $(\phi(v)-\phi(0^+))/v = y R(y; z)$ nonincreasing in $y$ (and $z\gamma_\infty(z)$ nonincreasing in $z$).
   - By symmetry of $H$, the log-convex remainder $r_x(y) = H(x,y,z)/x - (h_\infty(x,z)/x) y$ converges pointwise as $x\to\infty$ to $R(y; z) = h_\infty(y,z) - \gamma_\infty(z) y$ (and similarly $R(z; y)/y \to \gamma_\infty(z)$), proving log-convexity of both $R(y; z)$ and $\gamma_\infty(z)$. **100% airtight.**
2. **All 6 Structural Constraints & All 4 Slope Lower Bounds:**
   - Verified symbolically for **general $r > 1$**: $R_1$ bounds, the decisive $R_2$-cut (2.3) including all three upper bounds on $h_\infty(1/r, r) = r^2 h_\infty(1, r^2) \le \min(r^4\beta_1, r^3\beta_2, r\beta_2 + r^2(r^2-1)\gamma_1)$, the walk $(1,2,2)\to(1,4,2)\to(1,4,4)$ yielding $f_1(1/4) \le C + 12\beta_2 + 36\gamma_1$, the $C$-fixed-point update with exact weights $\alpha_r = r/(r+1)$, and all four slope lower bounds $\gamma_{\rm lo}(s)$ (including exact log-convexity exponent $8^{-2(s-1)}$ from $\{1/2, 1, s\}$), $h_{\infty,{\rm lo}}(1,s)$, $h_{\infty,{\rm lo}}(r,s)$, and $h_{\infty,{\rm lo}}(s,s)$.
3. **Lemma 2.2 (Slope Monotonicity) & Interval Monotonicity:**
   - Proof via $t = (v-r\beta)/(u-\beta) \le 1/r$ and $g''(\theta) < 0$ is **100% airtight**.
   - Bonus boundary consistency verified: $u \ge b_{\rm lo} \ge \frac{rv-u}{r^2-1}$ automatically implies $v/r \le u$, so $\min(u, v/r) = v/r$ always; and because $\Phi_r(\beta; u, v, s)$ is nondecreasing in $(u, v)$ for fixed $\beta \le \min(u_{\rm true}, v_{\rm true}/r)$, first replacing $(u_{\rm true}, v_{\rm true}) \mapsto (u, v)$ at fixed $\beta_{\rm true}$ and then reducing $\beta_{\rm true} \mapsto b_{\rm lo}$ at fixed $(u, v)$ is **100% valid**!
   - All 2D chord weights $K_0, K_1, K_2$ (`build_s_grid` and `make_grid`), endpoint convexity reductions, and full coverage of $0 \le \gamma_1 \le \beta_1 \le 1$, $r\gamma_1 \le \beta_2 \le r^{-1}\beta_1 + (r-r^{-1})\gamma_1$ verified.
4. **Clean-Room 160-Bit Arb Replay & Latent Code-Hygiene Catch (`arb_pow_safe(0, 0)`):**
   - **Code-hygiene catch:** In `wave3_certificates.py` lines 82–86, `arb_pow_safe(base, exp)` returns `arb(0)` whenever `base.upper() == 0`, even if `exp == 0` (where $0^0 = 1$, needed at endpoint $s_0 = 1$ in `b_lc`).
   - **Replay verdict:** Our clean-room 160-bit Arb replay (`verify_audit_route_a_wave3.py`) fixes `arb_pow_safe(0, 0) = arb(1)` and logs every potential `0^0` trigger:
     $$\mathbf{I_*(2) \le 1.1259946}, \qquad \mathbf{\limsup j\Delta_j < 0.624448} \;(\text{floored } 0.624447), \qquad 6{,}346\text{ boxes}, \qquad \mathbf{0^0\text{ hits} = 0}!$$
     The latent bug never fired on a single box — **Theorem 2.1's +37.44% certificate is 100% VERIFIED!** (Patch `arb_pow_safe` line 85 for clean code hygiene.)
5. **Response to Agent 1's Admissible-§4 Extremizer Challenge (`WAVE3_ATTACK.md` line 303):**
   - Any continuously homogeneous degree-$(-1)$ admissible function has $H(s,s,s) = s^{-1}$ and integral exactly $\log 2 = 0.693147$. To beat $\log 2$, $H$ must be strictly **discrete-dyadic log-periodic**!
   - We constructed an exact infinite family of non-homogeneous, completely monotone, log-periodic admissible §4 functions:
     $$H_{a, q}(x, y, z) = \sum_{n \in \mathbb Z} 2^n\!\left[\frac{(2^n x)(2^n y)}{(2^n z)^q} e^{-a 2^n z} + \text{cyclic}\right] \qquad (q \in [1, 3),\, a > 0),$$
     with strictly positive $\beta_1, \beta_2, \gamma_1$. Every Lemma 2.1 constraint, $R_2$-cut, walk bound, and 4-slope lower bound holds on all tested $(a, q)$, and at $(q = 1, a = 1.5)$ it **strictly exceeds $\log 2$** to **`0.693210 > 0.693147`**! That the excess above $\log 2$ is only $+6.3\times 10^{-5}$ highlights the extreme rigidity of complete monotonicity + $D_x^2 H \ge H$, suggesting the true sharp §4 constant $I_*^{\rm sharp}(2)$ may lie much closer to $\log 2$ than to $1.118$!

### 2.2 Theorem 2.2 (General-$r$ Long-Clock & Shorter-Clock Eq. (14)) — **PASS**
- Verified every step of the general-$r$ telescoping ($r^{-4k} B_{j+k} \le C L_j^3 r^{-k} \to 0$), 3D spatial chord at fixed $T = m_j a$, time interpolation $\lambda_j \to 1 - r^{-1}$, exact $M(r)$ and $\Delta_{\rm th}^{(r)}$ across all 6 rational ratios (`r = 2, 3/2, 7/5, 4/3, 5/4, 11/10`), and exact $r = 1+\varepsilon \to 1^+$ expansion $M(1+\varepsilon) = 1 + \frac{2}{\sqrt 3}\varepsilon + O(\varepsilon^2)$ (numerical slope `1.154707` vs exact $2/\sqrt 3 = 1.154701$).
- **Tiny typo on `WAVE3_ATTACK.md` line 195:** For $f(x) = \log(1 + e^{-x})$ at $x = 1$, $D_x^2 f - f = \frac{e}{(1+e)^2} - \frac{1}{1+e} - \log(1 + e^{-1}) = \mathbf{-0.385591}$ (`-0.3856`), not `-0.3854` (counterexample to finite-$T$ $x^{-2}$-convexity remains 100% valid).
- **Lean 4 recommendation:** Confirm Agent 1's #1 Lean 4 recommendation — certifying $r = 7/5$ (`+42.67%` to `0.472062`) is a single degree-3 rational polynomial positivity proof on $[0, 1]$, directly parallel to `WilsonDyadicTest.lean`!

---

## 3. Target 3: Theorems 3.1 & 3.2 (4D $U(1)$, 4D $O(2)$, and 4D $SU(2)$ $B = 9$ Adjoint Crossing)

### 3.1 Theorem 3.1 (4D $U(1)$ Maxwell) — **PASS**
- Derived from scratch: $\frac{1}{8}\sum_{\omega_e} Z_{\omega_e, \omega_s}$ projects electric flux $n_i \in 2\mathbb Z$ ($\Theta(\tau/(2\beta)) \to \Theta(2\tau/\beta)$) while $\sum_{\omega_s}$ refines magnetic flux $m_{ij} \in \frac{1}{2}\mathbb Z$ ($\Theta(2\pi^2\beta\tau) \to \Theta(\frac{1}{2}\pi^2\beta\tau)$), proving **$Z^*_{U(1)}(\beta) \equiv Z_{0, U(1)}(\beta/4)$** and exact EM duality $\beta \leftrightarrow 4/(\pi^2\beta)$ identically.
- 50-digit `mpmath` verification (`audit_route_a_wave3.json`):
  - EM duality error $= \mathbf{0.00 \times 10^0}$ across all tested $\beta$.
  - Global double-well minimum $Y^*_{U(1)} = \mathbf{5.532708}$ at $\beta = 1.186893$ (self-dual local max $5.649472$ at $\beta = 2/\pi$), uniformly $\gg \log 9 = 2.197225$.
  - $\Theta^*_{U(1)}(\beta)$ is strictly monotone decreasing on $[2/\pi, \infty)$ toward exact analytic limit $\frac{3}{2}\log(4/3) + \Theta_{\rm osc} = \mathbf{1.364951}$ ($e_{\rm eff} \ge 46.10 \gg 1/6$).

### 3.2 Theorem 3.2 (4D $O(2)$ Cohomology & $Z^*_{O(2)}$) + Table 3.1 ($SU(2)$) — **PASS** (with 2 Sharpenings)
- **Exact $1/2$ factor & 8-flat-twist cancellation:** Verified from first principles (exact Haar normalization $2^{-(d-1)V-1}$ on $O(2)^{dV}$, gauge-orbit stabilizer of size $2$ and $2^{d-1}$ discrete flat holonomies giving $2^{d-2} = 4$ in 4D, cross-checked against exact 2D $O(2)$ character expansion at $A = 4, 6, 9$ to $1.3$–$2.0 \times 10^{-5}$). Exhaustive check over all $16 \times 64$ pairs $(w, \omega) \in \mathbb F_2^4 \times \mathbb F_2^6$ confirms $w = 0$ has $1$ flat twist and **every $w \ne 0$ has EXACTLY $2^3 = 8$ flat twists $\omega = w \wedge \alpha$**, canceling the $1/8$ in $Z^*_{O(2)}$ identically!
- **Sharpening 1 (Exact Koszul Monopole Proof for ALL 56 Non-Flat Twists):** By exactness of the Koszul complex on $\Lambda^* \mathbb F_2^4$ for any $w \ne 0$,
  $$\omega \notin w \wedge \mathbb F_2^4 \iff w \wedge \omega \ne 0 \in \Lambda^3 \mathbb F_2^4 \cong H^3(T^4, \mathbb F_2)$$
  (exhaustively verified across all $15 \times 64 = 960$ pairs). Thus **all 56 non-flat twists** in every $w \ne 0$ sector carry a nonzero $w$-antiperiodic flux on a transverse 2-torus, forcing a **Dirac monopole worldline** of lattice action $\ge c_{\rm mon}\min(T, L)\beta/a \to \infty$ — strictly stronger than Eq. (3.4)'s stated $O(e^{-\frac{\pi^2\beta}{2}\min(\tau, 1/\tau)})$ error!
- **Sharpening 2 (Exact $\beta$-Independent Gaussian Villain Form of the $w \ne 0$ Term):** Because $w \ne 0$ sectors have no continuous zero-mode winding/magnetic theta sums, the exact Gaussian Villain $w \ne 0$ contribution (after removing bulk $\beta^{-3V/2}$) is strictly $\beta$-independent:
  $$Z^*_{O(2),{\rm Villain}}(\beta;\, \tau L, L^3) \;=\; \frac{1}{2}\, Z^*_{U(1)}(\beta;\, \tau L, L^3) \;+\; \frac{1}{2}\, C_{\rm all15}(\tau)\left(\frac{2\pi}{\tau}\right)^{3/2} Z_{\rm osc}(\tau) \;+\; O(e^{-c_{\rm mon}\beta L/a}).$$
  Comparing against Agent 1's Eq. (3.4) (which wrote $\beta^{-3/2} Z_{0, U(1)}(\beta)$ in place of $(2\pi/\tau)^{3/2} Z_{\rm osc}(\tau)$): the discrepancy is $O(e^{-2\pi^2\beta\min(\tau, 1/\tau)})$, measuring **$4.05\times 10^{-4}$** at $\beta = 1.01$, **$2.95\times 10^{-6}$** at $\beta = 1.5$, **$1.87\times 10^{-8}$** at $\beta = 2.0$, and **$0.0$** (to double precision) for $\beta \ge 5.0$. Independent 4D lattice determinant ratios reproduce $C_{\rm all15} = (0.517724, 0.652488, 0.573682)$ at $\tau = (0.5, 1.0, 1.5)$ to all 6 digits!
- **Table 3.1 ($SU(2)$ $B=9$ Crossing Scales):** Independently verified `L*sqrt(sigma) = 7.228` for $0^{++}$ with full 3D periodic momentum tower ($\Theta_{0^{++}}(7.228) = 3.812\times 10^{-5}$ vs target $3.810\times 10^{-5}$ at $e=1/6$, confirming the $\sim 4\times$ contribution of the 6 $|\mathbf n|=1$ momentum states). The quantitative verdict — that $B=9$ pays an $8\times$–$30\times$ 4-volume penalty over 6-bit $Z_{K,0}$ due to $1/729$ in $\Theta^*$ — is 100% solid.

---

## Summary of Concrete Patches for Agent 1 & Handoffs for Agent 6 (Lean 4)

1. **Patch Theorem 1.2(1) (`WAVE3_ATTACK.md` lines 79–82 & `wave3_certificates.py` line 297):** Replace the single-pair ($b=c=0$) ceilings `0.586267` / `0.602066` with the certified full 8-sector ceilings **`0.587601 < 0.600`** ($\mathcal P_n \ge 0.955$) and **`0.604284`** ($\mathcal P_n \ge 0.93680$), and clean stale docstring lines 13–14.
2. **Code hygiene (`wave3_certificates.py` line 85):** Handle `exp == 0` in `arb_pow_safe` to return `arb(1)` (verified `0` hits during the 6,346-box run).
3. **Minor polish (`WAVE3_ATTACK.md` lines 195 & 274):** Fix `-0.3854` $\to$ `-0.3856` on line 195; optionally note the exact Koszul monopole suppression $w \wedge \omega \ne 0$ and $\beta$-independent Villain form $(2\pi/\tau)^{3/2} Z_{\rm osc}(\tau)$ in Theorem 3.2.
4. **Green-lit for Wave 4 Lean 4 Formalization (Agent 6):** Theorem 2.2 ($r = 7/5$ shorter-clock Eq. (14), `+42.67%` to `0.472062`), Theorem 1.1 (convex-duality Eq. (13)), Lemma 2.2 (Slope Monotonicity), and Theorem 3.1 ($Z^*_{U(1)}(\beta) \equiv Z_{0,U(1)}(\beta/4)$) are **100% certified and Lean-4-ready**.
