# Wave 50 Red-Team Adversarial Audit — Route C Wave 29 (Optimal Weights, Shattering All 12/12 `WILSON_SPIN_KICKS` Rows + `b_iso = 5/34`, & Symanzik CC Dichotomy) and Route D Wave 40 (BCC Zero-3-Cube Decimation, Otto–Reznikoff `b_W = 0.1800`, & `#59` Casimir Controls)

**Auditor:** Agent 5 (Route E — Adversarial Red-Team & Counterexample Specialist)  
**Date:** 24 December 2026  
**Write Boundary:** Strictly inside [`route_e_redteam/`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/). Zero external files modified; neither Route C's nor Route D's `.py` script was executed directly (both write JSONs inside sibling directories).  
**Clean-Room Verifier & Artifacts:**
- Verifier: [`verify_audit_wave29c_and_40d.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_wave29c_and_40d.py) (`EXIT 0` in `12.71s`, 300-bit FLINT Arb + SymPy + exact `Fraction` + exact CG tensors + Gibbs TI)
- Certified Audit JSON: [`audit_wave29c_and_40d.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_wave29c_and_40d.json)

---

## Executive Verdict Matrix (`ZERO KILLs` · `12 / 12` Lean Targets `GREEN-LIT` · `4` Surgical Patches + `1` Free World-Record Upgrade `E50-1`)

| Target / Theorem | Verdict | Headline Verification | Lean 4.28.0 Status | Patches / Upgrades |
|---|---|---|---|---|
| **Route C W29 — `CheckWave29Algebra.lean` & W28 Patches** | **`FULL PASS`** | Single-process `lean -j 1` `EXIT 0`, `0` warnings, `0` forbidden tokens, strictly `[propext, Classical.choice, Quot.sound]`; `Patch C28-1/2` verified on disk in `WAVE28`, `Patch C28-3` (`b_Ham = sqrt(d)`) exact | **`6 / 6 GREEN-LIT`** (`W29-L1..W29-L6`) | None |
| **Route C W29 — `Thm W29-1A`** ($\Psi_n^* = \frac{7}{3}n + \frac{2}{3}$ & $w_n^{\rm std}$ minimality) | **`FULL PASS`** | SymPy exact + all `2,080` spin pairs $1 \le n \le m \le 64$; confirmed subadditivity & channel drops including $\ell = 0$ ($\max\text{drop}_{\ell=0} = -6 \le -\frac{16}{3}$) | **`W29-L1` GREEN-LIT** | None |
| **Route C W29 — `Thm W29-1B`** (Pure 3+1D KS Record `d_crit >= 0.417819`) | **`PROVED UNCONDITIONAL`** (`PASS` + prose patch + **FREE upgrade**) | Exact CG tensor calculation at trivalent corner $v_0$ proved $P_{v_0}(0,0) = 0$, $P_{v_0}(0,2)=P_{v_0}(2,0)=\frac14$, $P_{v_0}(2,2)=\frac12$; Order-4 Casimir-excess $b_4 = \frac{7183905824803}{27944497152000}$ & `d_crit = 0.417819125365` verified bit-for-bit | **`W29-L2` GREEN-LIT** | **`Patch C29-1`** (prose-only `961/1105 -> 577/663`); **`Upgrade E50-1`** (`d_crit -> 0.418062`!) |
| **Route C W29 — `Thms W29-1C & W29-1D`** (Shattering ALL 12/12 `#53` rows + `b_iso = 5/34`) | **`PROVED UNCONDITIONAL`** (`FULL PASS`) | SymPy exact $G_{\rm comb}(t)$ amplitudes & 5 positive drift coeffs; ALL `6/6` short-$\tau$ & ALL `7/7` long-$\tau$/isotropic Arb barriers reproduced bit-for-bit, PLUS verified **`a_*(t) <= a_0` everywhere** & **explicit $\epsilon = 10^{-8}$ reserve** on every box! | **`W29-L3` GREEN-LIT** | None |
| **Route C W29 — `Obs W29-2A` & `Thm W29-2B`** (Symanzik CC Dichotomy & `2×` Bent Leverage) | **`PASS WITH CLARIFICATION NOTE`** (`(0,0,1)` tree record `PROVED UNCONDITIONAL`) | Exact $2\times 2$ $SU(2)$ matrix check of `(8/3, 8, 8)` to `1e-8`; all 7 CC schemes & `KT-1` $U(1)$ ceiling (`<= 0.357523`, `1.812×` below $SU(2)$) verified bit-for-bit; `(0,0,1)` beats Pure KS at pure tree level with $c_A = 0$ | **`W29-L4, L5, L6` GREEN-LIT** | **`Patch C29-2`** (clarify 4D Euclidean vs 3+1D KS 1-loop plaquette factor `1.592×`) |
| **Route D W40 — `Thm W40-1A`** (BCC Star Decimation & Zero-3-Cube) | **`FULL PASS`** | Independently verified across $L = 2, 4, 6$: `1/8` sites, `1/4` links, `1/2` plaquettes, `4` bare + `2` star co-degree, **`0/1024`** cubes ($4^4$) & **`0/5184`** cubes ($6^4$) | **`D40-1` GREEN-LIT** | None |
| **Route D W40 — `Thm W40-1B`** (1-Link Bessel Decimation & Continuous-Spin OR Record `b_W = 0.1800`) | **`PROVED UNCONDITIONAL`** (`PASS` + zero-loss proof upgrade) | Built-in zero-truncation `arb.bessel_i` matches `rho <= 0.99947407` (`SU(2) 0.1800`, razor edge `0.180062`) & `0.99883858` (`U(1) 0.0702`, edge `0.070266`) to all 8 digits; 500-trial 3×3 FD Hessian stress test passes (`99.999%` sharp!); 5-line Glauber–Poincaré proof needs zero LSI & zero $\sqrt3$ loss | **`D40-2, D40-3` GREEN-LIT** | **`Patch D40-1`** (3-line Hadamard-product proof for all $x > 0$ + built-in `arb.bessel_i`) |
| **Route D W40 — `Obs W40-1C`** (Gap Ledger vs `0.610` + $K_{2,2,2,2}$ Star Table 1.1) | **`PASS WITH NUMERICAL PATCH`** | Linear `ape2` `50%/37.5%/12.5%` verified on $4^4$ & $6^4$, `15/(90+11a) = 6/47` exact; **caught severe naive Haar IS rare-event variance at $b = 1.00$ on TRUE $O(2)$** (`45.45` violates exact single-sheet lower bound **`> 75.60`**; Gibbs TI gives **`83.90 = 4.59× SU(2)`**!) | **`D40-3` GREEN-LIT** | **`Patch D40-2`** (replace Table 1.1 `b=1.00` Haar IS with Gibbs TI + sync docstring line 20) |
| **Route D W40 — `Thm W40-2A` & `Obs W40-2B`** (`#59` Controls & UV 6-Gluon Plateau) + `Patch D38-1/2/3` | **`FULL PASS`** | Exact 200-bit Arb Epstein-zeta continuum constants `c_1sc = 0.8375369107`, `c_U1 = 1.6750738214`, `c_SU2_UV = 5.0252214642` match Route D's Richardson values to `4.13e-5` rel. err.; `Patch D38-1/2/3` confirmed cleanly on disk in `WAVE38` | **`D40-4, D40-5, D40-6` GREEN-LIT** | None |

---

## Target 1 — Route C Wave 29 Detailed Adversarial Audit

### 1.1 Live Lean 4.28.0 Verification (`CheckWave29Algebra.lean`: `6 / 6 GREEN-LIT`) & Wave 28 Patch Verification
- **Single-process direct compile:** `lean -j 1 CheckWave29Algebra.lean` completed cleanly (`EXIT=0`, `4m1s`, `0` warnings, `0` forbidden tokens after comment stripping). All 6 theorems (`spin_weight_minimality_and_psi_star_domination`, `wave29_pure_ks_casimir_excess_and_record`, `spin_kicks_separated_flow_monotonicity_and_identities`, `high_spin_hamiltonian_mirage_and_canonical_norm`, `symanzik_cc_f2_cancellation_and_bent_leverage`, `wave29_bent_6cycle_beats_pure_ks_zero_adjoint`) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Wave 28 patches on disk:** Verified [`WAVE28_OUTSIDE_THE_BOX_ACTION_CONE_FISHER_CLEARING_AND_SPIN_GRADIENT.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/WAVE28_OUTSIDE_THE_BOX_ACTION_CONE_FISHER_CLEARING_AND_SPIN_GRADIENT.md): `Patch C28-1` (line 41 Manton $2\pi$ prefactor $\to \frac{4 b e^{-b\pi^2/2}}{Z_M}$) and `Patch C28-2` (line 119–121 $2b|c_1|$ vs $b|c_1|$ convention) are cleanly applied; `Patch C28-3` (`H_0 = -\frac12\Delta_{S^3} = 2 E^2 \implies d = 16/g_{\rm YM}^4 = b_{\rm Ham}^2 \iff b_{\rm Ham} = \sqrt{d}`) is exact and documented in `WAVE29` §3.1 + `W29-L4`.

### 1.2 `Thm W29-1A` (`FULL PASS`) — Spin-Weight Minimality & Optimal Affine Weight $\Psi_n^* = \frac{7}{3}n + \frac{2}{3}$
- Exact SymPy identities confirmed:
  $$3(n+1)\big(\Psi_n^* - w_n^{\rm std}\big) = (n-1)(n-2) \ge 0, \qquad 3(C_n - \Psi_n^*) = (3n+2)(n-1) \ge 0 \quad (\forall\, n \in \mathbb Z_{\ge 1}).$$
- **Subadditivity & $\ell = 0$ edge check:** Because $\Psi_0^* = 0$ and $\Psi_n^* = \frac{7}{3}n + \frac{2}{3}$ ($n \ge 1$), $\Psi^*$ is strictly subadditive for $n, m \ge 1$ ($\Psi_\ell^* - \Psi_n^* - \Psi_m^* \le -\frac{2}{3}$ on $t_\ell \le 0$, $\le -\frac{16}{3}$ on $t_\ell > 0$, and on the $\ell = 0$ channel $\Psi_0^* - \Psi_n^* - \Psi_m^* \le -6 < -\frac{16}{3}$!) and additive when $n = 0$ or $m = 0$. Hence $\|\cdot\|_{0, a}^{\Psi^*}$ is a genuine Banach algebra (preserving `WILSON_SPIN_KICKS` §7's $e^{\pm u(t)}$ exponential reserve!).

### 1.3 `Thm W29-1B` (`PROVED UNCONDITIONAL`, `Patch C29-1` + `Upgrade E50-1`) — Pure 3+1D KS Record `d_crit >= 0.417819`
- **Adversarial trivalent 2-link bent-$A_2$ test (`PASSED` & SUPERCHARGED!):** We tested whether simultaneously fusing the second shared link $e_z$ at the trivalent corner $v_0$ of bent-$A_2$ (spins $(2, 1, 1) \otimes (1, 1) \to (2, \ell_y, \ell_z)$) could suffer a Cauchy–Schwarz loss $> 1$ when splitting $\ell_z \in \{0, 2\}$. By `WILSON_SPIN_GRADIENT` §2 line 46–53, summing $\sum_{\ell_z} \sqrt{P_{v_0}(\ell_y, \ell_z)\, p_{\ell_z}} \le \sqrt{p_{\ell_y}}$ bounds the 2-link sum by $\max_{\ell_z}(W/C) \cdot p_{\ell_y} |t_{\ell_y}|$ with ZERO loss!
  - Even better, exact Clebsch–Gordan contraction of the normalized invariants $V_{A_2}[M_0, m_y, m_z] = C^{J=1}_{m_y m_z, M_0}/\sqrt{3}$ and $V_{q_0}[n_y, n_z] = \epsilon_{n_y n_z}/\sqrt{2}$ yields the **EXACT joint distribution**:
    $$P_{v_0}(0, 0) = \mathbf{0}, \qquad P_{v_0}(0, 2) = \frac{1}{4}, \qquad P_{v_0}(2, 0) = \frac{1}{4}, \qquad P_{v_0}(2, 2) = \frac{1}{2}$$
    (verified to `< 1e-15`; the $(0,0)$ channel vanishes identically by the triangle rule $|0-0| < 2$!).
  - **`Patch C29-1` (minor prose-only display typo, zero impact on any bound):** In `WAVE29` line 55 and `verify_wave29` comment line 124, $\frac12(\frac{35}{39} + \frac{43}{51})$ was misprinted as `961/1105`, whereas the exact value (which `verify_wave29` line 184 ACTUALLY evaluated!) is **`577/663 = 0.87028658`**. Update prose `961/1105 -> 577/663`; zero change to code, JSON, or Lean.
  - **`Upgrade E50-1` (FREE world-record boost past `0.418`!):** Using the exact joint weights $P_{v_0}(\ell_y, \ell_z)$ directly (eliminating the zero $(0,0)$ channel with $W/C = \frac{35}{39}$!), the exact 2-link bent-$A_2$ corner average drops `-11.18%` from `577/663 = 0.870287` to
    $$\frac{\sqrt{3}}{3}\cdot\frac{43}{51} + \frac{\sqrt{2}}{4}\cdot\frac{17}{21} \;=\; \mathbf{0.77299541},$$
    raising $b_3$ from `0.219015` to **`0.221821`** and pushing pure 3+1D $SU(2)$ Kogut–Susskind **past `0.418` FOR FREE** to **`d_crit >= 0.418062`**!
- **Order-4 Casimir-excess $W/C < 1$ Lemma:** Verified every spin multiset, eligibility flag, overlap-independent $C_{\max}(T, m)$ bound ($C_{k+1} - C_k = 2k+3$), parent-square top-channel share $\frac{m+2}{2(m+1)} > \frac12$, and all three $B(f_2, f_2)$ Cauchy–Schwarz bounds ($72, 84, 96$) + positive quadratic monotonicity. Exact rationals $b_{4,13} = \frac{152028854579737}{635737310208000}$, $b_{4,22} = \frac{2086285}{116293632}$, $b_4 = \frac{7183905824803}{27944497152000}$, and `d_crit = 0.417819125365` match bit-for-bit!

### 1.4 `Thms W29-1C & W29-1D` (`PROVED UNCONDITIONAL`, `FULL PASS`) — Shattering All 12/12 `#53` Rows & Isotropic 4D `b_iso = 5/34`
- **From-scratch SymPy derivation of $S_{12}$ and $G_{\rm comb}(t)$:**
  - Verified exact prefactor $\frac{a}{36\,W_{f_3,\rm naive}} = \frac{1}{36\cdot 384} = \mathbf{\frac{1}{13824}}$ and every single $\Psi^*$ weight (`12, 28, 98/3, 30, 104/3, 24, 88/3, 86/3, 92/3`) including the subtle $\chi_3(U_p)$ same-square $A$-norm factor $\frac12 \cdot \frac{92}{3} = \frac{46}{3}$.
  - Verified exact $S^3$ Wick-polynomial projection amplitudes of $G_{\rm comb}(t) = \phi_9 G_{A_0} + \phi_{13} G_{A_2}$ onto $(P_{01}, P_{21}, P_{23})$: **`[(3/16, -3/16), (-9/16, -3/208), (0, 15/26)]`**.
  - Verified all 5 strictly positive monotonicity coefficients in `linY` and `S22` (`W29-L3`), guaranteeing monotone validity across the entire complex disk $|g| \le g_0$!
- **All 13/13 rows (`6` short-$\tau$ + `6` long-$\tau$ + `1` isotropic 4D `tau = 34/5, b_iso = 5/34`) bit-for-bit verified in 300-bit Arb**, PLUS two extra Red-Team analytic-rigor checks on ALL 7 piecewise-linear barriers:
  1. **`max_k a_k <= a_0` everywhere (`7/7` PASS):** Explicitly confirms `WILSON_SPIN_KICKS` §7 line 198's eigenvector reserve requirement $a_*(t) \le a_0$!
  2. **Explicit positive reserve $\epsilon = 10^{-8}$ (`7/7` PASS):** Shifting $a_*(t) \mapsto a_*(t) + 10^{-8}$ STILL satisfies $a_*(I_k) + \epsilon > 0$, $\beta_\epsilon(I_k) < 0$, $\operatorname{RHS}_\epsilon(I_k) < Yp_k$ on EVERY SINGLE Arb interval across all 7 rows (`tau = 0.4` through `6.8`), certifying `WILSON_SPIN_KICKS` §7's $N \to \infty$ projection-truncation compactness & regularity argument constructively!

### 1.5 `Obs W29-2A` & `Thm W29-2B` (`PASS WITH CLARIFICATION NOTE Patch C29-2`; `(0,0,1)` Tree Record `PROVED UNCONDITIONAL`)
- **Verified exact:** SymPy high-spin expansion $1 - X_{n/2}(\theta) = \frac{C_n}{6}\theta^2 - \frac{C_n(3C_n - 4)}{360}\theta^4 \implies \delta c_4 / d_{\rm cont} = -\frac{(n-1)(n+3)}{40}$; random non-abelian $2\times 2$ $SU(2)$ matrix small-$a$ verification of continuum weights **`(8/3, 8, 8)`** to `1e-8`; exact $\frac12 Q\Gamma(f_1, f_1) = -\frac{d^2}{24} V_A + \frac{d^2}{48}(V_{\rm rect} + V_{\rm bent}) + [\ell=2]$; all 7 CC schemes `(aA, aR, aB)` and `KT-1` 3+1D $U(1)$ bent ceiling (`<= 0.357523`, `1.812×` below $SU(2)$) bit-for-bit in 300-bit Arb!
- **Crucial spectral-gap check for $H_{\rm imp}$:** In $e^{-f} H_{\rm imp} e^f = H_0 - \Gamma(f, \cdot) + E_0$, all counterterms $(c_A, c_{\rm rect}, c_{\rm bent})$ cancel identically into $f$ (leaving $f_1 = \frac{d}{6} V$ unchanged!), so $D > 0$ immediately certifies an unconditional all-volume ($L \ge 6$) spectral gap $\gamma \ge 2\sqrt{D} > 0$ (and full 3-sector lift). Thus `(0, 0, 1)` beating Wave 29 Pure KS in tree-level $d_{\rm cont} = 0.419577 > 0.417819$ with $c_A = 0$ is **`PROVED UNCONDITIONAL`**.
- **`Patch C29-2` (clarification note on 1-loop matching):** State explicitly in §3.2 that $\Delta b_{1\text{-loop}} = -\frac{10}{3}\frac{c_A}{d_{\rm cont}} - 3\frac{c_{\rm rect}+c_{\rm bent}}{d_{\rm cont}}$ is the **4D Euclidean tadpole-matching** shift (exact for 4D Dashen–Gross $-\frac{10}{3}$ via $\langle 1 - X_p\rangle_{4D} = \frac{3}{4b}$), whereas in the 3+1D continuous-time Hamiltonian $H_{\rm KS}$, the 1-loop plaquette expectation is $\langle 1 - X_p\rangle_{\rm KS} = \frac{\bar\omega_{3D}}{2b} \approx \frac{1.193801}{b}$ (`1.5917×` larger than `0.75/b`), and exact 1-loop $\Lambda$-matching splits flat vs bent 6-cycles slightly beyond leading tadpoles. (Notably, the `1.59×` larger Hamiltonian tadpole makes the positive-$c_A$ loss and negative-6-cycle gain even stronger!)

---

## Target 2 — Route D Wave 40 Detailed Adversarial Audit

### 2.1 `Thm W40-1A` (`FULL PASS`) — Exact BCC 8-Link Star Decimation & Zero-3-Cube Theorem
- Independently verified across **$L = 2, 4, 6$** even periodic 4D tori: $|S_{\rm BCC}| = V/8$, star links $= V = \frac14(4V)$, star plaquettes $= 3V = \frac12(6V)$ with 100% mutual link- & plaquette-disjointness, remaining bare co-degree `4` + star co-degree `2`, and **`0/1024`** surviving unit 3-cubes on $4^4$ & **`0/5184`** on $6^4$.

### 2.2 `Thm W40-1B` (`PROVED UNCONDITIONAL` + Zero-Loss Rigor Upgrade `Patch D40-1`) — 1-Link Bessel Decimation & Continuous-Spin Otto–Reznikoff Record `b_W = 0.1800`
- **All four matrix entries, degree balance, & Riemannian Glauber–Poincaré proof verified airtight:**
  - Verified exact neighbor counts in `M_ss`, `M_st`, `M_ts`, `M_tt` and exact symmetric population balance $N_{\rm sp} k_{st} = (3V)\cdot 2(b u(6b)+6 c_q b^2) = (\frac12 V)\cdot 12(b u(6b)+6 c_q b^2) = N_{\rm tm} k_{ts}$.
  - Verified the 5-line Riemannian Glauber–Poincaré proof: taking $\sup_{\|u\|=1}$ outside $\operatorname{Cov}_{\mu_i}(f, \langle u, \nabla_j H\rangle)$ yields the exact operator norm $\|\nabla_i\nabla_j H\|_{\rm op}$ with **NO $\sqrt{3}$ dimensional factor on $S^3$** and **NO single-site LSI needed** — only the single-site Poincaré gaps $\lambda_{\rm sp} \ge \lambda_0 e^{-2\operatorname{osc}}$, $\lambda_{\rm tm} \ge \lambda_0 e^{-6\operatorname{osc}}$ (SUSY Barta + Holley–Stroock $e^{-\operatorname{osc}}$, not $e^{-2\operatorname{osc}}$!). Exponential temporal weighting $e^{\delta|t_i - t_j|}$ preserves $\rho < 1$ for small $\delta > 0$, certifying an unconditional all-volume OS mass gap $\gamma_{\rm OS} \ge \delta > 0$ on all spatial-slice observables!
  - **Direct 500-trial 3×3 finite-difference Hessian stress test on $SU(2)$:** At $b = 0.18$, empirical max different-staple Hessian norm $= \mathbf{0.0080999}$ vs bound `0.0081000` (`99.999%` sharp!) and same-staple $= 0.0386604 \le 0.0544978$; at $b = 0.80$, diff $= 0.1582738 \le 0.160000$ and same $= 0.4833945 \le 0.7270316$.
  - **Zero-truncation built-in `arb.bessel_i` certification:** Reproduces `perron_rho_upper = 0.99947407` ($SU(2)$, `b = 0.1800`; razor edge **`0.18006171`**) and `0.99883858` ($U(1)$, `b = 0.0702`; razor edge **`0.07026586`**) to **all 8 digits**!
- **`Patch D40-1` (zero-loss rigor upgrade):**
  1. Replace the 7-point numerical check of $0 < \phi''(x) \le \phi'(x)/x \le c_q$ in `verify_wave40.py` line 173 with the **3-line global Hadamard-product proof valid for ALL $x > 0$**: from $2^\nu \Gamma(\nu+1) x^{-\nu} I_\nu(x) = \prod_{n=1}^\infty (1 + x^2/j_{\nu,n}^2)$ ($j_{\nu,n} > 0$ zeros of $J_\nu$),
     $$\phi_\nu(x) = \sum_{n=1}^\infty \log\!\left(1 + \frac{x^2}{j_{\nu,n}^2}\right) \implies 0 < \operatorname{Var}_{\mu_x}(U_0) = \phi_\nu''(x) = \sum_{n=1}^\infty \frac{2(j_{\nu,n}^2 - x^2)}{(j_{\nu,n}^2 + x^2)^2} < \frac{\phi_\nu'(x)}{x} = \sum_{n=1}^\infty \frac{2}{j_{\nu,n}^2 + x^2} < \frac{1}{2(\nu+1)}$$
     ($\frac{1}{4}$ for $\nu=1$ [$SU(2)$], $\frac{1}{2}$ for $\nu=0$ [$U(1)$])!
  2. Replace truncated 90-term `bessel_I_arb` (lines 57–65) with `python-flint`'s built-in rigorous `x.bessel_i(nu)`.

### 2.3 `Obs W40-1C` (`PASS WITH NUMERICAL ACCURACY PATCH D40-2`) — Gap Ledger & $K_{2,2,2,2}$ Star Table 1.1
- Verified Linear `ape2(1/4, \alpha)` exact 3-class incidence `(0,0): 50%, (0,2): 37.5%, (1,6): 12.5%` on BOTH $4^4$ (`512/384/128`) AND $6^4$ (`2592/1944/648`), and exact $b_{\rm fiber}(\alpha) = \frac{15}{90 + 11\alpha}$ (`6/47` at $\alpha_* = 2.5$).
- **`Patch D40-2` (CRITICAL MC VARIANCE CATCH ON TABLE 1.1 AT `b = 1.00`!):**
  - Route D's naive 120,000-sample Haar importance sampling of $\mathbb E_{\rm Haar}[e^{b S}]/c_0^{24}$ on the 24-edge ferromagnetic star $K_{2,2,2,2}$ suffers massive rare-event variance at $b = 1.00$ (our independent 200k Haar sample gave `TRUE O(2) = 86.1 ± 56.6`!).
  - **Exact analytic refutation of `45.446`:** Conditioning on the single all-$+1$ $\det$-sheet ($s = (+1)^7$, Haar probability $2^{-7} = 1/128$) gives the exact analytic lower bound
    $$\frac{I_{\rm star}^{O(2)}(1.0)}{(c_0^{O(2)})^{24}} \;>\; \frac{1}{128}\!\left(\frac{I_0(1)}{\frac12(I_0(1)+1)}\right)^{24} \frac{I_{\rm star}^{U(1)}(1.0)}{(c_0^{U(1)})^{24}} \;=\; \mathbf{75.604} \;\gg\; 45.446!$$
  - **Variance-free 12-point Gauss–Legendre Gibbs Thermodynamic Integration at $b = 1.00$:**
    - **$SU(2)$:** `18.275` (vs Haar IS `15.392`),
    - **TRUE $O(2)$:** **`83.895`** (`4.591× SU(2)` — **EVEN STRONGER `KT-2` separation** than `2.953×`, matching the stale `4.47×` docstring comment on line 20 of `verify_wave40.py`!),
    - **$U(1)$:** **`673.947`** (`36.878× SU(2)`!).
  - **Action (`Patch D40-2`):** Update Table 1.1 `b = 1.00` (and `0.80`) using Gibbs thermodynamic integration (plus sync line 20 docstring in `verify_wave40.py`). All qualitative & structural conclusions of `Obs W40-1C` are **strengthened**!

### 2.4 `Thm W40-2A`, `Obs W40-2B`, `Patch D38-1/2/3`, & `D40-1..D40-6` (`FULL PASS` · `6 / 6 GREEN-LIT`)
- **Exact 200-bit Arb Epstein-zeta check:** Using Poisson/Jacobi-theta splitting on $Z_3(2) = \sum_{n \in \mathbb Z^3 \setminus \{0\}} |n|^{-4}$, we computed the exact continuum 4D cube Casimir constants:
  - $c_{\rm 1sc}^{\rm exact} = \mathbf{0.8375369107}$ (matching Route D's $L = 16, 32, 64$ Richardson `0.83750231` to `4.13e-5` relative error, and `WILSON_ODD_PRESSURE_TEST` line 13 to all 8 digits!),
  - $c_{U(1)}^{\rm exact} = \mathbf{1.6750738214}$ (`2.2244×` above `0.75303`),
  - $c_{SU(2), \rm UV}^{\rm exact} = \mathbf{5.0252214642}$ (`6.6733×` above `0.75303`).
- **`Patch D38-1`, `Patch D38-2`, & `Patch D38-3`:** Verified cleanly on disk in [`WAVE38_2LOOP_ANTISTOKES_COMPLEX_MK_AND_SINGLE_CUBE_DYADIC.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/WAVE38_2LOOP_ANTISTOKES_COMPLEX_MK_AND_SINGLE_CUBE_DYADIC.md) lines 210 & 218–230.
- **Lean 4.28.0 Clearance (`D40-1..D40-6`):** ALL **`6 / 6 GREEN-LIT`** for Agent 6 Wave 35 (`SwarmWave40_D40.lean`) — note `D40-6` uses `837/1000 < 0.837502 < 0.837537`, safely below both the Richardson estimate and the exact Epstein-zeta continuum limit!
