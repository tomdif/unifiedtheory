# Wave 12 Red-Team Adversarial Audit (Part 1 — Routes A & C)

**Auditor:** Agent 5 (Route E: Adversarial Red-Team & Minimal Non-Abelian Axiom Isolator)  
**Date:** 2026-12-22  
**Verification Script:** [`verify_audit_wave12_ac.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_wave12_ac.py) (`2.184s`, exit code `0`, 160-bit `flint.arb` + SymPy + 128-pt Gauss–Chebyshev quadrature + `100,000+` adversarial tests)  
**Machine Record:** [`audit_wave12_ac.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_wave12_ac.json)  
**Independent Lean 4 Audits:**
- `lake env lean mass_gap_swarm_20261221/route_c_crossover/CheckWilsonStrongB0820Tight.lean` $\to$ **PASS** (exit `0`, zero warnings, zero `sorry`, `[propext, Classical.choice, Quot.sound]`)
- `lake env lean mass_gap_swarm_20261221/route_c_crossover/CheckWave12Algebra.lean` $\to$ **PASS** (exit `0`, 6/6 theorems, zero warnings, zero `sorry`, `[propext, Classical.choice, Quot.sound]`)

---

## Executive Verdict Matrix (**0 KILLS, 2 SURGICAL PATCHES, 1 CONSTRUCTIVE UPGRADE**)

| Route & Target | Theorem / Artifact | Verdict | Key Finding / Required Patch |
|---|---|---|---|
| **Route A W12** | **Thm 12A** (Master Small-Field RG-to-Exit Bridge) | **PASS WITH PATCH (`Patch A12-1` + `Patch A1`)** | **10,500/10,500** non-PSD odd-$m$ Eq. (12.1) tests pass (`0` violations) & all 6 `WILSON_PURITY_ANGLE` rows exact. **Caught 3 items:** (1) For `(20,45)[4,9]` ($s=5L$) & `(20,40)[2,4]` ($s=10L$), $Z_p^G$ is **NOT** 1-coarse-tick translation invariant, ONLY **$s_{\rm coarse}\mathbb Z$ slab-translation invariant** — we prove both cancellation (`8.88e-16`) and the cylinder tail survive verbatim (`Patch A12-1`), AND give **`Upgrade A12*`**: switching `(20,45)` to `(p,m)=(20,45)` ($s=L$, genuine 1-coarse-tick periodicity, $\epsilon/5$) **DOUBLES (`2.0203x`)** the sharp margin at $\epsilon=0.05$ (`0.016212 -> 0.032753`)! (2) Eq. (12.2) still needs Wave 11 `Patch A1` ($\lceil(t-R_{\rm int}+1)/R_{\rm int}\rceil$) for $R_{\rm int}\ge 2$ (tables use $R_{\rm int}=1$, unaffected); (3) require `$L_0 L$ even` in Hyp. (1). |
| **Route A W12** | **Sec. 1.4** (`WILSON_DILATION_RESPONSE` Audit) | **FULL PASS** | Exact 2-loop sign $\frac{51}{121}\xi > 0$ & crossover-dip diagnostic ($c_{\rm eff}\approx 0.305\text{--}0.312 < \xi = 0.371511$) confirmed. |
| **Route A W12** | **Lem 12.1 & Thm 12B** (Hölder Clock-Jump & Optimal-Aspect Cut-Info `0.047649`) | **FULL PASS** | **63,503/63,503** adversarial spectra pass (`max_ratio = 0.99999942`); explicit counterexample (`p=1.5, q=1.6, u=0.9`) confirms Eq. (12.5) is sharp/necessary; **3,000/3,000** checks confirm `WILSON_CUT_INFORMATION` Eq. (1) is aspect-independent; `J44` tail constants `3.06/3.003` certified. |
| **Route A W12** | **Thm 12C** (Zero-Pressure OS Reconstruction & Glueball Bracket) | **FULL PASS** | Verified with nontrivial $\mathcal H_\infty = \ker U(a_0)$: exact kernel independence, unique $2^r$-th root strong continuity with **zero** prior time-continuity, `(UGap-T)/(UGap-C)` spectral gap, and **20,000/20,000** glueball bracket checks (even at 99.5% $\mathcal H_\infty$ mass!). |
| **Route C W11** | **`b = 0.820` Tight Sectors** (`U <= 301409/10^8`, `gap >= 11/200`) + `CheckWilsonStrongB0820Tight.lean` | **FULL PASS** | Exact rational replay confirms `301409/10^8` (`-40.03` millionths vs `305412`), exact Lean startup inequality, and standard-axiom Lean compilation. |
| **Route C W11** | **Thm W11-1** (Forest-Peeling, $m_{\min}=6$, `79` 6-Cube Cages & Residual) | **FULL PASS** | Independently verified `19` plaq-touching, `60` edge-only, `max_sh_e = 1`, `max_clique_in_60 = 3`, `k4_in_60 = 0`, `79` cages meeting strictly on $E_{\rm void}$, and exact Eq. (2.1) $\sum_{j\ge 1}\alpha_j^6/(j+1)^4$. |
| **Route C W11/12** | **Thm W11-2 & Thm W12-1** ($O(2)$ Expansion, Shearer `1.9335`, & `1.5756` Plaq-Quotient FP) | **PASS WITH PATCH (`Patch C1`)** | Exact $O(2)$ character expansion, `1941` independent pairs, and Shearer upper bound `r_0(N[C_0]) = 0.02268535` (`b <= 1.933526`) are **100% AIRTIGHT**. **NEW RED-TEAM CATCH `C1`:** Forest-peeling FAILS at $m = 2, A_{\rm tot} = 10 + 6 = 16$! Any straight or bent domino $D$ ($A=10$) and an orthogonal 3-cube $C_3$ ($A=6$) placed on $D$'s deleted internal face $p_*$ are **100% plaquette-disjoint** yet share the **4-cycle** $\partial p_*$, with exact non-factorizing residual $W(D\cup C_3) - W(D)W(C_3) = \sum_{j\ge 1}\alpha_j\beta_j = \mathbf{1.0838\times W_{10} W_6}$ at $b=1.454$ (`5.29e-22` quadrature match!). Must label `1.5756` explicitly as a **truncated $A\le 14$ diagnostic** and note deleted-face 4-cycle locks enter at $A=16$. |
| **Route C W12** | **Thm W12-2** (Fund-Adj Stiffness $\beta_{\rm eff} = \beta_F + \frac{8}{3}\beta_A$) | **FULL PASS** | SymPy & Lean confirm exact $\frac{8}{3}$ Casimir ratio and negative-adjoint stiffness obstruction. |
| **Route C W12** | **Thm W12-3** (Exact $\alpha=4$ 4D MK Separation & $-\frac{1}{4}$ Curved-$S^3$ Drift) | **FULL PASS** | SymPy confirms $3\log(\theta/\sin\theta) = \frac{1}{2}\theta^2 + \frac{1}{60}\theta^4 + O(\theta^6) \implies \beta_{\rm HK}' = \beta_{\rm HK} - \frac{1}{4} + O(1/\beta)$ (`-0.250274` independently measured at $b_0=60$); exact separation of $SU(2)$ from $U(1)$ and $O(2)$ verified. |
| **Route C W12** | **Thm W12-4** (Two-Horn Tomboulis RP-Decimation Obstruction) | **FULL PASS** | Horn 1 verified (`j1 = 0.781185` at $b=2.25$; moreover we verify full-theory large-$b$ bulk mismatch diverges as $+\frac{63}{32}\log b \cdot L^4 > 0$!). Horn 2 independently verified on $O(2)$ at $b=5.0$: $\alpha=4 \implies u_1=0.90295$, whereas $\alpha=3.95$ (`185` steps) & $\alpha=3.98$ (`433` steps) drive $u_1 \to 0$ while locking $c_{0-} \to 1$ (false center-odd confinement!). |

---

## Section 1: Detailed Audit of Route A Wave 12 (`WAVE12_RG_EXIT_AND_CONTINUUM_OS.md`)

### 1.1 Theorem 12A — Three Surgical Catches (`Patch A12-1`, `Patch A1`, Parity) + Constructive `Upgrade A12*`
1. **Slab-Periodicity vs. 1-Coarse-Tick Periodicity (`Patch A12-1`):**
   - In `WILSON_SLAB_TRUNCATION.md` §1 & §3.1, $Z_p^G = \operatorname{Tr}(G_s^p)$ and $Z_m^G = \operatorname{Tr}(G_s^m)$ impose the connected-cluster cutoff $\sum_{p\in F} d_p \le H + \frac{C}{b}|F|$ **separately inside each slab** of thickness $s = a L / p$, excluding spatial plaquettes on the slab walls $t \in s\mathbb Z$.
   - In Theorem 12A's table:
     - `(3,7)[6,14]` ($s/L = 1/2$), `(4,9)[4,9]` ($s/L = 1$), and `(9,20)[18,40]` ($s/L = 1/2$) preserve 1-coarse-tick periodicity.
     - **HOWEVER**, `(20,45)[4,9]` ($s/L = 5$), `(4,8)[2,4]` ($s/L = 2$), `(10,20)[2,4]` ($s/L = 5$), and `(20,40)[2,4]` ($s/L = 10$) have **$s_{\rm coarse} := a/p > 1$**! Thus $Z_p^G$ and $Z_m^G$ are **NOT** 1-coarse-tick translation invariant — shifting by $L$ moves the excluded slab walls!
   - **Exact Rescue (`Patch A12-1`):** Replace "translation-invariant" in Hypothesis (2) by **$s_{\rm coarse}\mathbb Z$-slab-translation invariant** (shifts by $s_{\rm coarse} = a/p$ coarse ticks, i.e. $\mathbb Z/p\mathbb Z$ on $B_a$ and $\mathbb Z/m\mathbb Z$ on $B_{L_0}$). Because $s_0(\widetilde\Gamma) < a - R_{\rm int} \implies s_0(\widetilde\Gamma) \le a - 2$, every non-wrapping cylinder cluster still has trivial $s_{\rm coarse}\mathbb Z$-stabilizer, sees identical relative slab-wall positions on $B_a$ and $B_{L_0}$, and contributes $p\,\Phi_{\rm cyl}(\widetilde\Gamma)$ vs. $m\,\Phi_{\rm cyl}(\widetilde\Gamma)$ — canceling identically in $\frac{m}{p}\log Z_p^G - \log Z_m^G$ (verified to `8.88e-16` even with $10\times$ wall-vs-interior asymmetry!). Furthermore, indexing cylinder orbits by $\min \pi_0(\widetilde\Gamma) \in \{0, \dots, s_{\rm coarse}-1\}$ and summing over base sites in $\{0, \dots, s_{\rm coarse}-1\}\times\mathbb T_{L_0}^3$ hits every cluster **exactly** $|\widetilde\Gamma|$ times (`slab_tail_exact_hit_ratio = 1.0`), yielding the **exact same** prefactor $p\cdot s_{\rm coarse} L_0^3 = a L_0^3$!
   - *(Note on locality of the slab cutoff: imposing Eq. (1) of `WILSON_SLAB_TRUNCATION.md` globally inside each slab can couple slices up to distance $s_{\rm coarse}$; in practice, either apply Theorem 12A to a local range-$R_{\rm int}$ cutoff per `WILSON_SLAB_TRUNCATION.md` §4, OR choose $s_{\rm coarse} \le 1$ via Upgrade A12\* below!)*
2. **Wave 11 `Patch A1` Still Required in Eq. (12.2) for $R_{\rm int} \ge 2$:**
   - Eq. (12.2) writes denominator $a - R_{\rm int} + 1$ for general $1 \le R_{\rm int} < a$. For $a = 6, R_{\rm int} = 2$, the range-2 connected cluster $\{0, 2, 4\} \subset \mathbb Z/6\mathbb Z$ has span $s_0 = 4 = a - R_{\rm int}$ yet only **$3 < 5$** distinct slices! Replace $t - R_{\rm int} + 1$ by $\lceil(t - R_{\rm int} + 1)/R_{\rm int}\rceil$ (all tables use $R_{\rm int} = 1$, where both agree identically).
3. **Even Spatial Side Parity Condition:** `WILSON_SLAB_TRUNCATION.md` §1 requires spatial cube side $n = L_0 L$ to be **even**. For odd $L_0 \in \{7, 9, 45\}$ (`(3,7)`, `(4,9)`, `(20,45)`), add explicit requirement `$L_0 L$ even` (forcing $L = 2^k \ge 2$).
4. **Constructive `Upgrade A12*` for `(20, 45)` ($b_{\rm eff} = 2.75$):**
   - At fixed physical slab-violation rate (`WILSON_SLAB_TRUNCATION.md` Eq. (5) scales linearly with $s$, so $\epsilon \propto 1/p$), switching `(20, 45)` from `(p, m) = (4, 9)` ($s = 5L$, error $\epsilon$) to **`(p, m) = (20, 45)` ($s = L$, genuinely 1-coarse-tick periodic, error $\epsilon / 5$!)** gives a **STRICTLY LARGER** sharp margin (because $p\epsilon$ is invariant while $S(p) = (1 - q^{4/9})^{1/p}$ strictly increases with $p$!):
     - At $\epsilon = 0.005$ ($\to 0.001$): margin rises from `0.050111` to **`0.052124`** (`+4.02%`),
     - At $\epsilon = 0.05$ ($\to 0.01$): margin **DOUBLES (`2.0203x`)** from `0.016212` to **`0.032753`**!
5. **Non-PSD Odd-$m$ Verification of Eq. (12.1):** Tested **`10,500`** random non-commuting pairs $(A, G)$ with $A \succeq 0$, **indefinite** symmetric $G$ ($0 \le G \le A$ entrywise), and odd $m \in \{5, 7, 9\}$: **`0 / 10,500` violations**.

### 1.2 Lemma 12.1 & Theorem 12B — **FULL PASS**
- **Lemma 12.1:** 6-line Hölder + monotonicity proof verified line by line; **`0 / 63,503` violations** across single-atom, extreme-skewed, 1000-dust-atom, Dirichlet, and bimodal spectra (`max_H_over_H_bin = 0.99999942`). Explicit counterexample `(p = 1.5, q = 1.6, u = 0.9)` (`lhs = 0.5754 < rhs = 1.1874`) gives `H_two = 0.060806 > H_one = 0.045989`, proving Eq. (12.5) is genuinely necessary.
- **Aspect Independence of `WILSON_CUT_INFORMATION` Eq. (1):** Verified algebraically (affinity of $P$ with $Q_X \otimes Q_Y$ never invokes $n = 4s$) and across **`3,000 / 3,000`** random dominated kernel pairs (`0` violations).
- **Zero-Compactness `J44` Tail Checks:** Both `(z >= 10, c = 3.06, t >= 25)` (`log_eps_margin = 0.667`) and `(z >= 15.5, c = 3.003, t >= 25)` (`log_eps_margin = 1.564`) pass in 160-bit Arb; `Cut_v225_16_36` floor `0.047649` (`eps = 0.005`) confirmed (`exact >= 0.047650`).

### 1.3 Theorem 12C — **FULL PASS**
- Audited carefully for nontrivial $\mathcal H_\infty := \ker U(a_0) \neq \{0\}$:
  - Self-adjoint nonnegativity + $U(m 2^{-r} a_0)^{2^r} = U(a_0)^m \implies \ker U(t) = \ker U(a_0)$ for all $t \in \mathbb D_+$.
  - On $\mathcal H_0 = \mathcal H_\infty^\perp$, injectivity of $A_0 = U(a_0)|_{\mathcal H_0}$ makes $H_{\rm OS} = -a_0^{-1}\log A_0 \ge 0$ densely defined, self-adjoint, with unique positive $2^r$-th root $e^{-t H_{\rm OS}} = U(t)|_{\mathcal H_0}$ and strong continuity on $[0, \infty)$ via dominated convergence (ZERO prior time-continuity!).
  - Under `(UGap-T)`, continuity of $\langle\psi, U(t)\psi\rangle \le e^{-m_{\rm phys} t}\|\psi\|^2$ on $\{\Omega\}^\perp$ restricts cleanly to $\{\Omega\}^\perp \cap \mathcal H_0$; under `(UGap-C)`, $\Theta F$ and $T_t F$ are separated by $\Delta t = t + 2 t_1 > t$, and Markov's inequality kills $\nu_{\psi_0}([0, m_{\rm phys}))$ on the dense projected subspace $P_{\mathcal H_0}(\{\Omega\}^\perp) = \mathcal H_0 \cap \{\Omega\}^\perp$.
  - Under Part 4, $\|\psi_0\|_{\rm OS}^2 \le \|\psi\|_{\rm OS}^2 \le M^2$ still gives exact contradiction; **`0 / 20,000` violations** even when `99.5%` of $\|\psi\|^2$ sits inside $\mathcal H_\infty$!

---

## Section 2: Detailed Audit of Route C Wave 11 Closeout & Wave 12

### 2.1 Hardened `b = 0.820` Tight Sectors & Lean 4 Audits — **FULL PASS**
- Independent rational replay of `wilson_b0820_tight_sectors_result.json` + `wilson_b0820_certified_result.json` confirms exact `u4_tight_1e8 == 301409` (`-40.03` millionths below `305412`), exact `11/200 + (3003/1000)/1799 <= z_1800 / 1800` startup condition, and clean independent `lake env lean` verification of BOTH `CheckWilsonStrongB0820Tight.lean` and `CheckWave12Algebra.lean` on `[propext, Classical.choice, Quot.sound]` only.

### 2.2 Theorem W11-1 (`FULL PASS`) & **NEW RED-TEAM CATCH `C1`** on Theorems W11-2 / W12-1 (`PASS WITH PATCH`)
- **Theorem W11-1 (Forest-Peeling + 3-Cube $m_{\min} = 6$ + 79 Cages):** **100% AIRTIGHT.** Independently verified from scratch on $\mathbb Z^4$: `19` plaquette-touching cubes, `60` edge-only cubes, `max_shared_edges = 1` (any 2 edges of a 3-cube either span a face or determine all 3 axes!), `max_clique_in_60 = 3`, `k4_in_60 = 0` (ruling out all $m \le 5$ 2-cores), exact bijection between $P_{\rm full}^{\rm plaq}[6] = 79$ and the `79` cages around $C_{\rm void}$ meeting strictly on $E_{\rm void}$ with multiplicity 2, and exact residual $W(\text{cage}) - W_6^6 = \sum_{j \ge 1} \alpha_j(b)^6 / (j+1)^4$.
- **NEW RED-TEAM CATCH `C1` — Failure of Forest-Peeling at $m = 2$, $A_{\rm tot} = 10 + 6 = 16$:**
  - Take ANY **domino** $D$ ($A = 10$), formed by taking the symmetric difference of two face-sharing 3-cubes $C_1, C_2$ and deleting their shared internal face $p_*$ (works for **BOTH** straight dominoes, e.g. $C_1 = ((0,0,0,0),(0,1,2)), C_2 = ((1,0,0,0),(0,1,2))$ with orthogonal cube $C_3 = ((1,0,0,0),(1,2,3))$, **AND** 4D bent dominoes, e.g. $C_1 = ((0,0,0,0),(0,1,2)), C_2 = ((0,0,0,0),(0,1,3))$ with $C_3 = ((0,0,-1,0),(0,1,2))$!).
  - Because $p_* \notin P(D)$, we have **$P(D) \cap P(C_3) = \emptyset$ (100% plaquette-disjoint!)**, YET **$E(D) \cap E(C_3) = \partial p_*$ is a 4-CYCLE (NOT a forest!)**.
  - Integrating out all exterior edges gives exact non-factorizing residual:
    $$W(D \cup C_3) - W(D)W(C_3) \;=\; \sum_{j=1}^\infty \alpha_j(b)\,\beta_j(b) \;>\; 0, \qquad \beta_j := \sum_{k_1,k_2\ge 1} N_{k_1 k_2 j} d_{k_1} d_{k_2} c_{k_1}^5 c_{k_2}^5.$$
  - At $b = 1.454$ in 4D $SU(2)$ (verified to **`5.29e-22`** against direct 128-point Gauss–Chebyshev Haar integration over $U_{p_*}$!):
    $$W_{10} W_6 = 4.0636\times 10^{-7}, \qquad W(D\cup C_3) - W_{10} W_6 = \mathbf{4.4040\times 10^{-7}} \;=\; \mathbf{1.0838 \times W_{10} W_6}!!$$
  - **Required Scope Patch (`Patch C1`):** Up to total area $A_{\rm tot} \le 14$, two surfaces of area $\ge 6$ can only be $6 + 6 = 12$ (which forest-peel), so `W11-1`'s $m_{\min} = 6$ and $O(c_1^{12})$ signed cancellation remain **100% exact**. However, `plaq_pinned_fp_A14` (`1.5756` for $SU(2)$, `0.8511` for $U(1)$, `1.4318` for $O(2)$) MUST be explicitly labeled a **truncated $A \le 14$ plaquette-pinned FP diagnostic** — extending the plaquette-quotient polymer gas to $A \ge 10$ surfaces requires adding deleted-face 4-cycle incompatibility (or composite $A=16$ $(D_{10}, C_6)$ polymers with $>100\%$ non-factorization residual!).
- **Shearer Obstruction & $O(2)$ Expansion (Thm W12-1):** Independently confirmed `indep_pairs_79 == 1941`, 160-bit Arb root `r_0(N[C_0]) = 0.02268535`, and unconditional Shearer upper bound `b <= 1.933526` for $SU(2)$ on $G_{\rm cube}^{\rm edge}$, plus exact $O(2)$ character expansion and fusion rules.

### 2.3 Theorems W12-2, W12-3, W12-4 — **ALL FULL PASS**
- **Theorem W12-2:** SymPy independently confirms $\beta_F \cos\theta + \beta_A \frac{\sin(3\theta)}{3\sin\theta} = (\beta_F + \beta_A) - (\beta_F + \frac{8}{3}\beta_A)\frac{\theta^2}{2} + O(\theta^4)$; negative $\beta_A$ lowers $\beta_{\rm eff}$ away from continuum limit.
- **Theorem W12-3:** SymPy confirms $3\log(\theta/\sin\theta) = \frac{1}{2}\theta^2 + \frac{1}{60}\theta^4 + O(\theta^6)$, proving exact curved-$S^3$ Weyl-Jacobian shift $(4\beta - 1)/4 = \beta - \frac{1}{4} + O(1/\beta)$; independent quadrature at $b_0 = 60$ confirms diffs `-0.250130, -0.250274`, and $\alpha = 4$ cleanly separates $SU(2)$ (no fixed point) from BOTH $U(1)$ and $O(2)$ (`u1 = 0.90295257, c0m = 1.0` at $b = 5.0$).
- **Theorem W12-4 (Two-Horn Obstruction):**
  - **Horn 1:** Verified 1-plaquette Jensen excess `j1 = 0.781185` at $b = 2.25$ (`+46,871` on $10^4$). Moreover, we note that even in the **full** 4D theory (including Bianchi constraints, where $f_{\rm true} \sim 6b - \frac{9}{2}\log b$ and $f_{\rm MK} \sim 6b - \frac{81}{32}\log b$), the true bulk mismatch STILL diverges as $+\frac{63}{32}\log b \cdot L^4 \to +\infty$, confirming Horn 1 is completely structural.
  - **Horn 2:** Independently verified on gapless 4D $O(2)$ at $b = 5.0 \gg \beta_c^{O(2)} \approx 1.504$: at $\alpha = 3.95$, $u_1 \to 0.0$ in `185` steps while $c_{0-} \to 1.0$; even at $\alpha = 3.98$, $u_1 \to 7\times 10^{-8}$ in `433` steps while $c_{0-} \to 1.0$, proving ANY fixed $\alpha < 4$ falsely confines the $\mathbb Z_2$-center-odd sector of gapless $O(2)$!

---

## Section 3: Green-Lit Lean 4 Targets for `SwarmWave12.lean` (Agent 6)

All **11** pure-algebraic / spectral lemmas below are **100% GREEN-LIT** (zero `sorry` blockers):
- **From Route A (`WAVE12_RG_EXIT_AND_CONTINUUM_OS.md` §5):**
  1. `holder_binary_trace_jump` (Lemma 12.1 — **STAR TARGET**, 6-line proof, 100% airtight!)
  2. `master_rg_exit_combination` (Thm 12A scalar core — apply `Patch A1` denominator $\lceil(t-R_{\rm int}+1)/R_{\rm int}\rceil$ if formalizing general $R_{\rm int} \ge 2$!)
  3. `cut_info_quadratic_penalty_v94` (Thm 12B scalar core at $v=2$ and $v=9/4$)
  4. `glueball_upper_energy_bracket` (Thm 12C Part 4 — 1-line spectral gem!)
  5. `markov_covariance_to_spectral_gap` (Thm 12C Part 3)
- **From Route C (`CheckWave12Algebra.lean` — ALREADY COMPILED & STANDARD-AXIOM VERIFIED!):**
  6. `signed_o12_cancellation`
  7. `plaquette_quotient_and_6cube_cage_identities`
  8. `o2_character_reconstruction`
  9. `mk_alpha4_curvature_drift`
  10. `tomboulis_ivt_alpha_lt4_contraction`
  11. `fund_adj_bare_stiffness`
