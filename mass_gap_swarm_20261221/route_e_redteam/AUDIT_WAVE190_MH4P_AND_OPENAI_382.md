# WAVE 190 NUCLEAR ADVERSARIAL RED-TEAM AUDIT
## Route D `MECHANISM_HUNT4P` (`CheckMech4P.lean` `8/8`) + OpenAI `#382` (`WILSON_CUBE_CHANNELS.md`) & `wilson_one_cube_seed.py`

**Date:** 2026-12-27 · **Agent 5 (Route E — Adversarial Red-Team & Counterexample Specialist)**
**Verifier:** [`verify_audit_wave190.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_wave190.py) · **JSON Certificate:** [`audit_wave190.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_wave190.json)
**Runtime:** `161.862 s` (`EXIT 0`) · **External Read-Only Locks:** **`11 / 11` INTACT** (`mtime_ns`, `size`, `sha256` identical before & after; zero external writes)

---

## 0. Executive Verdict & Cumulative Ledgers

| Target | Verdict | Lean `4.28.0` | Bugs / Catches | Zero-Loss Rescue / Clarification |
|---|---|---|---|---|
| **Target A — Route D `MECHANISM_HUNT4P`** ([`MECHANISM_HUNT4P_...md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4P_NONLINEAR_BALABAN_CHAIR3D_AND_6BRANCH_WIGHTMAN.md)) | **PASS WITH ZERO-LOSS MICRO-PATCH `Patch MH4P-1A`** (Blocks 1B, 2A, 2B, 3 `0` bugs!) | **`CheckMech4P.lean`: `8 / 8` PASS** (`130.737 s`, `0` warn, `0` `sorry`, `1` ZERO-AX `mh4p_L5`) | **`Counterexample E190-1`:** `mh4p_flint.cpp:464` uses `kp_eff` instead of `kp_iso / s_min` for `\|D_V G_V(\phi)\|_{\ell^\infty}` at $\phi \neq 0$ (`12.000000153965 > 12.0`, excess `+1.540e-7`) | **`Patch MH4P-1A`** (`kp_eff -> kp_iso / s_min`): `+2.74e-7` relative lift on `C_sens` (`350.495161 -> 350.495257`), **ZERO loss** to `q_0, q_{0.25}, r_out, c_nl`, or **`m_nl = 0.25`!** Plus `Clarifications MH4P-1B / 2B`. |
| **Target B — OpenAI `#382`** ([`WILSON_CUBE_CHANNELS.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_CUBE_CHANNELS.md)) + [`wilson_one_cube_seed.py`](file:///Users/thomasdifiore/unifiedtheory/scripts/wilson_one_cube_seed.py) | **`100% FULL PASS`** | N/A (`#382` analytic + `#381` Arb replay byte-exact) | **`0` bugs, `0` patches** | `KT-1` 4D massless $U(1)$ photon trapped inside $(0, K(\log 2P)^8/P^2]$ by **`348,624×` at $P=256$**; `#382` joins `#381` at Tier **#1A** in the 8-way Wall A ranking! |

**Updated Cumulative Verified Ledgers:**
- **Lean `4.28.0` Theorems:** **`5,178` verified on-disk / `5,209` total cleared** (`+8` fresh-source from `CheckMech4P.lean`, `0` warnings, `0` `sorry`, clean standard axioms).
- **OpenAI Notes Audited:** **`382 / 382` (`100.0%` zero-backlog `FULL PASS`, `0` KILLs)**.

---

## 1. Target A — Nuclear Adversarial Audit of Route D `MECHANISM_HUNT4P`

### 1.1 Fresh-Source Standalone Lean `4.28.0` & Binary Replays (`[A1]–[A2]`)
1. **`CheckMech4P.lean` (`8 / 8` PASS in `130.737 s`):** Compiled from an isolated `mktemp -d` copy with `LEAN_PATH=""` (`lean -j 1`, zero Mathlib). Confirmed `0` warnings, `0` `sorry`, `0` `axiom` declarations, and clean axiom audit across all 8 theorems:
   - **ZERO-AX (`[]`):** `Mech4P.mh4p_L5_s6_ir_stiffness_and_overshoot_cancellation`
   - **`[propext, Quot.sound]` (`3` theorems):** `mh4p_L1_neumann_banach_and_coercivity`, `mh4p_L3_af_dominance_monotone`, `mh4p_L8_branch_G_376_sparse_rate_positivity`
   - **`[propext, Classical.choice, Quot.sound]` (`4` theorems):** `mh4p_L2_savvidy_and_abelian_separation`, `mh4p_L4_chair3d_null_and_sym79_moments`, `mh4p_L6_branch_D_to_E_346_359_bridge`, `mh4p_L7_branch_F_parseval_affinity_bridge`
2. **Read-Only Binary Replays:**
   - `mh4p_cert_ubsan`: `EXIT 0`, `MH4P_UBSAN_OK=1` (`bloch_err = 7.80e-15`, `sym_err = 0.00e+00`, `abel_n2 = 0.00e+00`, `abel_c3 = 0.00e+00`, `collin = 6.93e-14`).
   - `mh4p_flint 160 mh4p_arb_inputs.txt` & `mh4p_flint 256 mh4p_arb_inputs.txt`: `all_ok = true`, **exact JSON equality** against [`verify_mechanism_hunt4p.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_mechanism_hunt4p.json), with 256-bit 3D-chair collinearity residual `<= 5.8272390e-74` containing exact zero across all 69 $B_4$ orbits.

### 1.2 Block 1A (`Thm MH4P-1A`) — Analytical Stress-Tests, `Counterexample E190-1`, & `Patch MH4P-1A` (`[A3]`)
1. **Exact Zero-Roundoff Analytical Stress-Tests (ALL PASS):**
   - **Exact `SYM79_ISO4D` Combinatorics:** Independently built all 79 paths per coarse link and confirmed `E[m] = 5`, `E[m^2] = 28`, `E[m^3] = 170`, per-fine-link maxima `max_f W_1 = 1.0`, `max_f |Q^T|_1 = 1.0`, `max_f W_len = 5.0`, `max_f (W_len - W_1) = 4.0`, `max_f W_len2 = 28.0`, AND exact coarse-cell support diameter **`max_cell_dist = 1`** (so every off-diagonal entry of $\Delta H(\phi)$ connects cells at $\ell^\infty$ distance $\le 1$, validating the $e^{0.25}$ factor in $q_{0.25}$ and zero truncation in `QTQ_int` shifts!).
   - **Fine Wilson Plaquette Hessian `L_W(r)` (`600` analytical trials, ZERO FD roundoff):** Using exact closed-form analytical $\gamma(x), D\gamma(x), D^2\gamma(x)$ on $S^3$:
     - At `r = 0.05` (`300` trials): `max_diag_ratio = 0.873151`, `max_off_ratio = 0.924183`, `max ||gamma''[u,v]||_2 = 0.998920 <= 1`, `max |Im gamma''|/r = 0.968243 <= 1`.
     - At `r = 1.4e-4` (`300` trials): `max_diag_ratio = 0.918005`, `max_off_ratio = 0.999694` (razor-sharp!), `max ||gamma''[u,v]||_2 = 0.997380 <= 1`, `max |Im gamma''|/r = 0.961067 <= 1`.
   - **`REGPOLAR(0.05)` Hessian & Gradient Bounds (`300` random `(M, V)` trials):**
     - `II`: `0.653493 <= 1`, `0I`: `0.983475 <= 1`, `00`: `0.162028 <= 1`, `g_im`: `0.974794 <= 1`, `g_re`: `0.963284 <= 1`.
     - Also independently verified `r_out = M_Q(0) sin(dV) / (1 - q_0)` (at $\phi = 0$, $M(0) = I$, $s(I) = s_0$, and $\operatorname{Re} M'(0) = 0$ eliminates the radial gradient component identically!) and 256-bit Arb `M_0(0), M_0(0.25), M_Q(0)` from `mh4p_arb_inputs.txt`.

2. **GENUINE MICRO-CATCH — `Counterexample E190-1` on `C_sens` (`mh4p_flint.cpp:464`):**
   - Line 464 of [`mh4p_flint.cpp`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/mh4p_flint.cpp#L464) computes the uniform $W_4(0.25)$ Jacobian bound $\|(D_V \phi_*)(V)\|_{W_4(0.25)} \le C_{\rm sens}$ as:
     $$C_{\rm sens}^{\rm orig} = \frac{M_0(0.25)\, e^{0.25}\, \kappa_{\rm eff}}{1 - q_{0.25}}, \qquad \kappa_{\rm eff} = \frac{\kappa_{\rm iso}}{\sqrt{1 + \eta^2}},$$
     citing `source norm of dG/dV is <= kp_eff * ||Q^T||_inf = kp_eff * 1`.
   - **Why this strictly fails at $\phi = \phi_*(V) \neq 0$:** Differentiating $G_V(\phi)_f = \nabla_{\phi_f}\mathcal F_V(\phi)$ with respect to $V_{e_c} \in S^3$ gives:
     $$D_{V_{e_c}} G_V(\phi)_f[\delta V] = -\frac{\kappa_{\rm iso}}{s(M_{e_c}(\phi))}\, (M'_{e_c, f}(\phi))^T \left(I_4 - \frac{M_{e_c}(\phi) M_{e_c}(\phi)^T}{s(M_{e_c}(\phi))^2}\right) \delta V, \qquad s(M) = \sqrt{\|M\|^2 + \eta^2}.$$
     At $\phi \neq 0$ inside $\|\phi\|_\infty \le r$, $\|M_{e_c}(\phi)\| < 1 \implies s(M_{e_c}) < s_0 = \sqrt{1+\eta^2} \implies \kappa_{\rm iso}/s(M_{e_c}) > \kappa_{\rm eff}$.
   - **Explicit Constructive Witness (`Counterexample E190-1`):** Fix $f = ((0,0,0,0), 0)$, $\kappa_{\rm eff} = 12$, $\eta = 0.05$, $r = 1.4\times 10^{-4}$. Keep $\phi \equiv 0$ on every fine link belonging to any path through $f$ (so $M'_{e_c, f}(\phi) = Q_{e_c, f}(0, I_3)$ remains **exact** on all 7 coarse links touching $f$!), while setting $\phi = \pm r e_1$ symmetrically on disjoint paths (the 78 non-straight paths of $e_c = (0,0)$, weight $7/8$, and the $d_0 = -1$ paths of the 6 transverse coarse links, weight $1/4$ each). Then $M_{{\rm vec}, e_c} = 0$ identically, $I_4 - M M^T/s^2$ acts as exact $I_3$ on $\operatorname{Im}\mathbb R^4$, and $u_{\rm long} = \frac{1}{8} + \frac{7}{8}\cos(2r) < 1$, $u_{\rm tr} = 1 - \frac{1}{4}(1 - \cos(2r)) < 1$. The exact row sum is:
     $$\sum_{e_c \ni f} \|D_{V_{e_c}} G_V(\phi)_f\|_{\rm op} = \frac{1}{8}\frac{\kappa_{\rm iso}}{s_{\rm long}} + \frac{7}{8}\frac{\kappa_{\rm iso}}{s_{\rm tr}} = \mathbf{12.00000015396509 > 12.00000000000000}$$
     (`excess = +1.53965e-7 > 0`, verified in 256-bit Arb!).

3. **EXACT 1-LINE ZERO-LOSS RESCUE — `Patch MH4P-1A`:**
   - Because $A(M) := I_4 - \frac{M M^T}{\|M\|^2 + \eta^2}$ has eigenvalues $\frac{\eta^2}{\|M\|^2+\eta^2} \in (0,1)$ (along $M$) and $1$ (orthogonal to $M$), we have the exact contraction $0 \prec A(M) \preceq I_4$, hence $\|s(M)^{-1} A(M)\|_{2\to 2} = s(M)^{-1} \le s_{\min}^{-1}$ universally on $\|\phi\|_\infty \le r$ (verified to `1.000000` across 300 trials!), where $s_{\min} = \sqrt{(1 - 14 r^2)^2 + \eta^2}$.
   - Replacing `kp_eff` with `kp_iso / s_min` on line 464 of `mh4p_flint.cpp` makes the full Jacobian bound $\|(D_V \phi_*)(V)\|_{W_4(0.25)} \le C_{\rm sens}^{\rm patch}$ **100% unconditional** with **ZERO loss** to `q_0`, `q_{0.25}`, `r_out`, `c_nl`, or **`m_nl = 0.25`**:

| Case | $s_0 / s_{\min}$ | Relative Lift | `C_sens` (orig) | **`C_sens` (`Patch MH4P-1A`, 256-bit Arb)** | Impact on `m_nl = 0.25` |
|---|---|---|---|---|---|
| **`su2_kp12`** ($r = 1.4\times 10^{-4}$) | `1.0000002737` | `+2.74e-7` | `350.49516099605` | **`350.49525693211`** | **ZERO** |
| **`su2_kp20`** ($r = 4.8\times 10^{-5}$) | `1.0000000322` | `+3.22e-8` | `759.51832949619` | **`759.51835393412`** | **ZERO** |
| **`abel_kp12`** ($r = 2.0\times 10^{-3}$) | `1.0000558635` | `+5.59e-5` | `178.93074295656` | **`178.940738648`** | **ZERO** |

### 1.3 Blocks 1B, 2A, 2B, & 3 — Full Verification & Transparent Scope Clarifications (`[A4]–[A6]`)
- **Block 1B (`Thm MH4P-1B`, AF Dominance Ladder):** Verified exact 4D $SU(2)$ ($b = 4/g^2$) blocking coefficients $\beta_0 = \frac{11}{3\pi^2}\ln 2$, $\beta_1 = \frac{17}{3\pi^4}\ln 2$, all 5 rungs (`margin_lb` from `0.240082` to `0.257415 > 0.20`), and exact monotonicity $b > 8/(c_P r_{\rm sf}^2)$ on every rung (`2.5e10 > 8.16e8`, `1.5e9 > 5.35e7`, `3.2e6 > 1.60e5`, `1.05e5 > 6400`, `9600 > 711.11`).
  - **`Clarification MH4P-1B`:** Log transparently that `Thm MH4P-1B` is an exact conditional algebraic dominance certificate **given** the small/large-field envelope inputs $(C_{\rm sf} = 1, C_{\rm lf} = 100, c_P = 0.5)$ — discharging $(C_{\rm sf}, C_{\rm lf})$ from the full non-Gaussian $SU(2)$ functional integral remains the next Balaban fluctuation step.
- **Block 2A & 2B (`Thms MH4P-2A & 2B`, 3D-Chair & Cubic Gradients):**
  - Independent SymPy 4-variable Laurent-polynomial proof confirmed $K_{\rm 3D\text{-}chair}(k) \equiv K_{\rm L\text{-}bent}(k) - 8 K_{1\times 1}(k)$ identically in all 16 entries.
  - Independent SymPy proofs confirmed **every single sign and factor** in `mh4p_cert.cpp`: `grad_wilson_cubic` (all 4 links), `grad_pin_cubic` (all links + $A_c$), exact $\eta$-independent $O(\epsilon^3)$ `REGPOLAR` expansion $S_{\rm pin}^{(3)} = \kappa_{\rm eff}(Q a - A_c)\cdot\Psi_2$, and left-invariant connection `conn = -(Ac x K1_Ac)` (`2.82e-10` numerical match).
  - **`Clarification MH4P-2B`:** The Abelian collinearity (`2A`), exact cubic/Stein/$\eta$-independence identities, and exact `0.000000` Abelian $U(1)/O(2)$ vanishing are 100% deterministic; the finite-sample $SU(2)$ numerical coupling `c4_tree/b0` on $L_c = 4, 8$ (`+0.02581 +/- 0.00014`, `~184 sigma` at $\kappa=12.015, L_c=8$) is an exact zero-variance Gaussian Monte Carlo estimator (appropriately labeled as MC with jackknife SE).
- **Block 3 (`Thm MH4P-3`, 8-Branch Wightman Arithmetic):** `9 / 9` exact 256-bit Arb matches (`rho_star = 0.471405`, `m346_k4 = 0.734951`, `C359_k4 = 1.621311`, `g369_a2 = 0.014384`, `At(0.5) = 0.213552`, `At(1.0) = 0.580026`, `m376(10) = 0.004854`, `m376(1000) = 4.9985e-5`, `m379(1/2, 6) = 0.343170`).

---

## 2. Target B — Nuclear Adversarial Audit of OpenAI `#382` (`WILSON_CUBE_CHANNELS.md`) & `wilson_one_cube_seed.py`

**Verdict: `100% FULL PASS` (`0` bugs, `0` patches, `382 / 382` OpenAI `100.0%` zero-backlog!).**

1. **Strictly Read-Only Replay of [`scripts/wilson_one_cube_seed.py`](file:///Users/thomasdifiore/unifiedtheory/scripts/wilson_one_cube_seed.py) (`[B1]`):**
   - Executed `python3 -B scripts/wilson_one_cube_seed.py` (ZERO `--write`!).
   - `EXIT 0`, verified `160 == 256`-bit FLINT Arb equality, and **byte-exact equality** against [`data/wilson_one_cube_seed.json`](file:///Users/thomasdifiore/unifiedtheory/data/wilson_one_cube_seed.json) (`purity_threshold = 0.065178726024`, `next_list_J_ceiling = 0.063046393556 < 0.065`, `single_J_ceiling = 0.064007151131 < 0.065`).
2. **§2 Eq. (4) Affinity TV Perturbation (`3\sqrt{2\epsilon}`, `[B2]`):**
   - Proof via Hellinger $L^2$-metric $H_2(\mu, \tilde\mu) = \|\sqrt\mu - \sqrt{\tilde\mu}\|_2 \le \sqrt{2\epsilon}$ + marginal contraction + product triangle inequality $H_2(\mu_1\otimes\mu_2, \tilde\mu_1\otimes\tilde\mu_2) \le 2\sqrt{2\epsilon}$ gives $|a(\mu, \mu_1\otimes\mu_2) - a(\tilde\mu, \tilde\mu_1\otimes\tilde\mu_2)| \le 3\sqrt{2\epsilon}$ (even sharper: $(1+\sqrt 2)\sqrt{2\epsilon}$).
   - `200` random joint-law trials: `max_ratio = 0.051855 <= 1` (`0.064437` vs sharper $(1+\sqrt 2)\sqrt{2\epsilon}$). Even on Wave 189's adversarial $K=100$ diagonal counterexample (`Counterexample E189-1`), affinity ratio is `0.006549 <= 1`!
3. **§2 Eq. (5) Chain Rule & §3 Eq. (6) Hilbert–Schmidt Conditional Correlation (`[B3]`):**
   - `100` random 3-variable joint laws for Eq. (5) ($I(Y_A; Y_C) \le M \sum_{j \in A} \|g_j\|_2^2$ via $\log u \le u - 1$): `max_ratio = 0.459533 <= 1` (exact factor $M$, zero missing factor of 2!).
   - `100` random 3-variable joint laws for Eq. (6) ($\mathbb E\rho_{ik}^2 \le M \mathbb E\|f_i - E_W f_i\|_{\mathcal H}^2$): `max_ratio = 0.625252 <= 1`.
4. **§4 Eq. (7)–(8) Negative Cross-Term Two-Projection Bound (`[B4]`):**
   - Crucial Halmos structure check: on the pure interaction subspace $(I - P_i) \wedge (I - P_k)$, $\langle D_i h, D_k h\rangle = +\|h\|^2 > 0$ (strictly exceeding $+\frac{\rho}{2}(\|D_i h\|^2 + \|D_k h\|^2)$, which HELPS because Eq. (7) has a minus sign!). On the **negative** side, across `600` tests (random + adversarial Halmos principal modes $f_{\rm adv} \pm g_{\rm adv}$):
     $$\max_{\langle D_i h, D_k h\rangle < 0} \frac{-\operatorname{Re}\langle D_i h, D_k h\rangle}{\frac{1}{2}\rho_{ik}(\|D_i h\|_2^2 + \|D_k h\|_2^2)} = \mathbf{1.00000000}$$
     (exact sharpness on $h = f_{\rm adv} + g_{\rm adv}$, ZERO violations!).
5. **§1, §4, §5 Exponent Arithmetic & `KT-1` 4D Massless $U(1)$ Acid Test (`[B5]`):**
   - **Eq. (3) $\to$ `#381` seed:** In 256-bit Arb, $1 - e^{-Y/2} \le 0.002/L^3 \implies Y/L^3 \le -2\log(1 - 0.002) = \mathbf{0.00400401 < 0.0049}$ (uniformly for all $L \ge 1$).
   - **Eq. (8)–(9) Gronwall & cutoff:** With $\theta = 256\ell/P$, $t = c P^2/\ell^7$, $c C_2 \le 1$, $W(s) \le C P^5$, the integral in Eq. (9) scales as $P^{2 + 2.5 - 256/3 + 2} = \mathbf{P^{-78.8333}} \ll P^{-55}$ (`+23.8333` powers of $P$ slack!). For $c K \ge 30$, $e^{-2t\lambda} = (2P)^{-2 c K} \le P^{-60}$, giving total error $O(P^{-30}) \ll O(P^{-20})$.
   - **`KT-1` 4D Massless $U(1)$ Acid Test (PASS!):** On $(\mathbb Z/P)^4$, the exact lowest nonzero transverse photon Glauber eigenvalue of $L = \sum_e (I - P_e)$ is $\lambda_1^{\rm U(1)}(P) = \frac{4\sin^2(\pi/P)}{6} = \frac{2}{3}\sin^2(\pi/P) \sim \frac{2\pi^2}{3 P^2}$. Even at $K = 1$, `#382`'s spectral window $(0, K(\log 2P)^8 / P^2]$ traps the massless photon deep inside by a diverging factor $\Theta((\log 2P)^8)$:
     - $P = 16$: $\lambda_1^{\rm U(1)} = 0.02537$ vs $\lambda_{382}(K=1) = 81.31$ (**`3,204×`** inside cutoff!)
     - $P = 64$: $\lambda_1^{\rm U(1)} = 0.001605$ vs $\lambda_{382}(K=1) = 74.99$ (**`46,723×`** inside cutoff!)
     - $P = 256$: $\lambda_1^{\rm U(1)} = 1.004\times 10^{-4}$ vs $\lambda_{382}(K=1) = 35.00$ (**`348,624×`** inside cutoff!)
     - $P = 1024$: $\lambda_1^{\rm U(1)} = 6.275\times 10^{-6}$ vs $\lambda_{382}(K=1) = 10.89$ (**`1,735,953×`** inside cutoff!)
     Thus `#382` **cleanly rejects `KT-1` 4D $U(1)$** (and `KT-2` ordered $O(2)$ Goldstone/photon modes), while any $O(1)$ mass gap sits $\Theta(P^2/(\log 2P)^8) \to \infty$ ABOVE $\lambda$!

---

## 3. Updated 8-Way Wall A Chokepoint Ranking (Post-`#382` & `MH4P`)

1. **Tier #1A (Coarse-RG Fixed-Cube Chokepoint — Zero Coarse RP, Zero Coarse LSI, Zero $P\to\infty$ Obstruction):**
   - **`#382` (`WILSON_CUBE_CHANNELS`) + `#381` (`WILSON_ONE_CUBE_SEED`) + Wave 189 `Thm E189-1`:** `#382` strictly upgrades `#381` by replacing an explicit thermal trace bound on a single fixed $P^4$ cube with a **vanishing** single-link conditional Poincaré / slow-mode spectral-weight bound $\lambda = K (\log 2P)^8 / P^2 \to 0$ (or stationary autocorrelation at $t = c P^2/\ell^7$, or exceptional-fiber probability $\sum_j \eta_j \le 0.004/(M^3 C_*^3 P^6)$) under V14/V17/C782!
2. **Tier #1B (Finite-Range Conditional Transfer Chokepoint):** `#346` $k=2$ conditional bridge $\to$ `#359` (`rho < \sqrt 2 / 3`).
3. **Tier #2 (Balaban UV/IR Constructive RG Backbone — Newly Fortified by `MH4P`):** `MH4P-1A` (`m_nl = 0.25` unconditional deterministic nonlinear contraction, patched via `Patch MH4P-1A`) + `MH4P-2A/2B` (non-Abelian 3D-chair & $S_6$ sign alternation) — next decisive step is discharging $(C_{\rm sf}, C_{\rm lf})$ of `MH4P-1B` from the non-Gaussian fluctuation integral to drive `b` across `[1.455, 4.39]` into the `b <= 1.02028` / `b_HK <= 0.971` unconditional gap zones!
4. **Tier #3–#7:** `#378–#379` invariant cuts (beats `#376` on positive-density droplets), `#376` sparse dynamics (blocked on extensive slow-mode tensor products by `Obstruction E186-1`), `#369` Green capacity, `#371–#372` translation affinity (downstream polynomial amplifier per `Thm E184-2`), and bare-defect percolation (`[1.455, 4.39]`).
