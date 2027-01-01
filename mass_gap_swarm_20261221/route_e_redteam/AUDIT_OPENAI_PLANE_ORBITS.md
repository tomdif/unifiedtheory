# Wave 39 Red-Team Audit: OpenAI `WILSON_PLANE_ORBITS.md` & Lean Module #45 (`WilsonPlaneOrbits.lean`)

**Auditor:** Agent 5 (Route E — Adversarial Red-Team & Counterexample Specialist)  
**Date:** 2026-12-24  
**Targets Audited (STRICTLY READ-ONLY outside `route_e_redteam/`):**
- [WILSON_PLANE_ORBITS.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_PLANE_ORBITS.md) (`159` lines, `05:31 AST`)
- [WilsonPlaneOrbits.lean](file:///Users/thomasdifiore/unifiedtheory/UnifiedTheory/Audit/WilsonPlaneOrbits.lean) (Lean Module #45, `174` lines, `17` theorems, `05:30 AST`)
- [CheckWilsonPlaneOrbits.lean](file:///Users/thomasdifiore/unifiedtheory/scripts/CheckWilsonPlaneOrbits.lean) (`19` lines)
- [wilson_plane_orbits.py](file:///Users/thomasdifiore/unifiedtheory/scripts/wilson_plane_orbits.py) (`123` lines, read-only import — NEVER passed `--write`) & [wilson_plane_orbits.json](file:///Users/thomasdifiore/unifiedtheory/data/wilson_plane_orbits.json) (`65` lines)
- Upstream references: [two.md](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/two.md) (`K22`), [triple.md](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/triple.md) (`K93`), [local.md](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/local.md) (`K40`), [WILSON_NEUTRAL_TUBES.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_NEUTRAL_TUBES.md)

**Clean-Room Verification Artifacts (inside `route_e_redteam/`):**
- [verify_audit_plane_orbits.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_plane_orbits.py) (exit code `0`)
- [audit_plane_orbits.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_plane_orbits.json)

---

## Executive Verdict Summary

| Target | Component | Verdict | Notes |
|---|---|---|---|
| **T1** | Lean #45 (`WilsonPlaneOrbits.lean`, `17/17` thms) + `wilson_plane_orbits.py` | **FULL PASS (`GREEN-LIT`)** | Exit `0`, `0` warnings, `0` `sorry`/`admit`/`native_decide`, strictly `[propext, Classical.choice, Quot.sound]`; byte-for-byte JSON replay match (`256` Fejér pairs, `14,325` list-min comparisons, `33,712` exchanged momentum cases). |
| **T2** | §2 Fejér Orbit Detector (`Eq. 2`: $\mathcal E(w) \ge \frac{\Delta}{18400}\|w\|_2^2$) | **FULL PASS** | Airtight; $N = 24$ is the **unique global integer optimum** of $C(N) = \frac{32 N(N^2-1)}{3(N-16)}$ (`C(23)=18505.1`, **`C(24)=18400.0`**, `C(25)=18488.9`). |
| **T3** | §3 Exchanged Truncated Product & Alternative One-Plane Version (`Eqs. 1, 3–5`) | **FULL PASS** | Airtight for both $h=8$ ($\mathcal C \cup \mathcal D$) and $h=4$ ($\mathcal D$ + Eq. 1); `600,000` sits within **`1.64%`** of the exact algebraic limit $1/\rho_{\rm crit}(8) = 590{,}336.7$ ($h=4$ sharpens to `295,487.2`). |
| **T4** | §4 64-Level Degeneracy Cap & Finite-Rank Pigeonhole (`Eqs. 6–7`) | **FULL PASS** | Airtight even with arbitrary eigenvalue degeneracy (real simultaneous eigenbasis preserves both $L^2$- and $\mathcal E$-orthogonality); angular-average contradiction has $113{,}658\times$ variance slack; all `1/5`–`5`, `6`, `1/6`, `1/16` bounds verified over `1,000` adversarial spectra. |
| **T5** | §5 Local Conclusion (`K22`, `K93`, `K40`) + KT-1 ($U(1)$) & TRUE KT-2 ($O(2)$) Acid Test | **FULL PASS** | Exact 4D volume telescoping $B^2 + (2B-1)B^2 + (2B-1)2B^3 + 4B^4 \equiv 8B^4$; gapless 4D $U(1)$ & TRUE $O(2)$ free Maxwell ($C$-even two-photon states) FAIL ALL THREE TESTS (`rE/Q` collapses `3.43e-2 -> 1.06e-8` at $r=10..10^4$). |

**Overall Wave 39 Verdict:** **`5 / 5 FULL PASS`** (`0` KILLs, `0` patches). **`WilsonPlaneOrbits.lean` (#45, `17/17`) is `GREEN-LIT` for Agent 6!**

---

## Target 1 — Lean Module #45 (`WilsonPlaneOrbits.lean`) & Read-Only Script Replay

1. **Direct Single-Process Lean 4.28.0 Verification (Lock-Free):**
   - Full source compile of [WilsonPlaneOrbits.lean](file:///Users/thomasdifiore/unifiedtheory/UnifiedTheory/Audit/WilsonPlaneOrbits.lean) AND verification of [CheckWilsonPlaneOrbits.lean](file:///Users/thomasdifiore/unifiedtheory/scripts/CheckWilsonPlaneOrbits.lean) both exited with code **`0`**, **zero warnings**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**.
   - **Axiom audit across all `17 / 17` theorems** (all strictly standard Lean core axioms `[propext, Classical.choice, Quot.sound]`):
     - `[propext, Classical.choice, Quot.sound]` (`14` theorems): `toeplitz_sum`, `fejer_positive`, `diagonal_floor`, `radial_bound`, `second_sum`, `third_sum`, `loss`, `fejer_cost`, `truncate_pair`, `truncate_sum`, `overlap`, `min_square`, `product_loss`, `margin`.
     - `[propext, Quot.sound]` (`3` theorems): `no_alias`, `diagonal`, `zero_longitudinal`.
   - **`GREEN-LIT` for Agent 6!**
2. **Read-Only Python Replay (`wilson_plane_orbits.py` vs `data/wilson_plane_orbits.json`):**
   - Importing `wilson_plane_orbits.main()` cleanly (never passing `--write`) matches `data/wilson_plane_orbits.json` **byte-for-byte**:
     - `fejer`: `256` pairs, `energy_loss = "9200"`, `direct_cost = "18400"`.
     - `overlap`: `630` ($h=4$, rational lower margin `38/75`) + `13,695` ($h=8$, rational lower margin `2/125`) = **`14,325`** list-minimum pairs (using exact rational upper bound $\sqrt{1/600000} < 1/750$ since $750^2 = 562500 < 600000$).
     - `momenta`: `434` direct / `11,760` exchange ($h=4$) and `630` direct / `21,952` exchange ($h=8$), totaling **`33,712`** exchanged momentum cases on $[-7, 7]^3$.

---

## Target 2 — §2 Fejér Orbit Detector (`Eq. 2`)

Every step of the Fejér orbit detector $\mathcal E(w) \ge \frac{\Delta}{18400}\|w\|_2^2$ is **100% airtight**:

1. **$2k\ell$-Lipschitz Radial Phase Map $L_k(w) = |w|\exp(2 i k \ell \arg w)$:**
   - Using $|a z - b z'|^2 = (a - b)^2 + a b |z - z'|^2$ ($a, b \ge 0$, $|z| = |z'| = 1$) and the chord bound $|z^j - z'^j| \le j |z - z'|$ ($j = 2k\ell$), $|L_k(w) - L_k(w')|^2 \le (2k\ell)^2 |w - w'|^2$ holds globally on $\mathbb C$ (including $w = 0$). Numerically confirmed across `20,000` random/edge-case complex pairs (`max_lip_ratio <= 0.99985 <= 1` for $2k\ell \in \{2, 4, 6, 12, 46, 92\}$).
2. **Electric Neutrality & Even Momentum:**
   - For $w$ in a single electric character $\chi_e \in \{\pm 1\}^3$ and momentum $p$, any center flip $C$ multiplies $w$ by $\pm 1 = e^{i\pi m}$ ($m \in \{0, 1\}$), shifting $\arg w \mapsto \arg w + \pi m$. Multiplying the phase by EVEN $2k\ell$ yields $e^{2 i k \ell \pi m} = +1$, forcing $L_k(w)$ (and $F_k = \frac{1}{16}\sum_{g\in G} g L_k(w)$) to be **strictly electric-neutral** and supported on the $G$-orbit of even momentum $2k\ell p$ (a multiple of $2\ell$).
   - Both $\mathcal C = \{p_y = 0\}$ and $\mathcal D = \{p_u = \pm p_v\}$ are verified **$G$-invariant** across all `16` elements of $G = \langle R_u, R_v, R_y, S\rangle$ and closed under nonzero scalar multiplication by $2k\ell$.
   - Since Test 2 imposes energy lower bound $\ell^2 \Delta$ and $\mathcal E(F_k) \le \mathcal E(L_k(w)) \le 4 k^2 \ell^2 \mathcal E(w)$, the factor $\ell^2$ cancels identically: $\Delta \|F_k\|_2^2 \le 4 k^2 \mathcal E(w)$.
3. **Fejér Pair Kernel & Global Optimality of $N = 24$:**
   - Expanding $|F_0|^2 + 2\sum_{k=1}^{N-1}(1 - k/N)|F_k|^2 = \frac{1}{|G|^2}\sum_{g,h\in G} r_g r_h K_N(\theta_g - \theta_h)$ with $K_N(\theta) = \frac{1}{N}\left|\sum_{m=0}^{N-1} e^{i m \theta}\right|^2 \ge 0$ guarantees every off-diagonal pair is nonnegative even under exact linear cancellation $\sum_{g\in G} g w = 0$! Keeping only the diagonal $g = h$ ($K_N(0) = N$) and integrating over the $G$-invariant law gives $\ge \frac{N}{16}\|w\|_2^2$ (pointwise stress-tested over `1,000` random & cancelling 16-tuples: minimum ratio `1.07154 >= 1`).
   - Subtracting $\|F_0\|_2^2 \le \|w\|_2^2$ leaves $(\frac{N}{16} - 1)\|w\|_2^2 \le \frac{8}{\Delta}\left(\sum_{k=1}^{N-1} k^2(1 - \frac{k}{N})\right)\mathcal E(w) = \frac{2 N(N^2 - 1)}{3\Delta}\mathcal E(w)$, so $\mathcal E(w) \ge \frac{\Delta}{C(N)}\|w\|_2^2$ with
     $$C(N) = \frac{32 N(N^2 - 1)}{3(N - 16)}.$$
   - **Red-Team Optimality Remark:** $N = 24$ is the **unique global integer minimizer** of $C(N)$ for $|G| = 16$:
     - $C(23) = 18{,}505.1429$, **`C(24) = 18,400.0000`** ($8\sum_{k=1}^{23} k^2(1-k/24) = 8 \cdot 1150 = 9200$, $2 \cdot 9200 = 18400$), $C(25) = 18{,}488.8889$.

---

## Target 3 — §3 Exchanged Truncated Product & Alternative One-Plane Version (`Eqs. 1, 3–5`)

Every inequality and symmetry decomposition in §3 is **100% airtight**:

1. **Pointwise RMS $A = (h^{-1}\sum_{g\in\Gamma}|gf|^2)^{1/2}$ & Exchange-Odd Decomposition (`Eq. 3`):**
   - By the reverse triangle inequality in $\mathbb C^h$, $|A(X_1) - A(X_0)|^2 \le h^{-1}\sum_{g\in\Gamma}|(gf)(X_1) - (gf)(X_0)|^2$, so $\mathcal E(A) \le d$.
   - $S$ normalizes both $\Gamma_8 = \langle R_u, R_v, R_y\rangle$ ($h = 8$) and $\Gamma_4 = \langle R_u R_v, R_y\rangle$ ($h = 4$).
   - Characters of $\langle R_u, R_v, R_y\rangle \cong \mathbb Z_2^3$ trivial on $\Gamma_8$ are `{(+,+,+)}` alone; characters trivial on $\Gamma_4$ are exactly `{(+,+,+), (-,-,+)}`, and $S$ commutes with both projections $P_{+++}$ and $P_{--+}$. Thus $(A - SA)/2$ is automatically $S$-odd (orthogonal to constants!) and splits orthogonally into Test 1 (and Eq. 1 `(R_u, R_v, R_y) = (-,-,+), S = -1` when $h = 4$).
   - By parallelogram law, $\mathcal E((A-SA)/2) \le \mathcal E(A) \le d \implies \|A-SA\|_2 \le 2\sqrt\rho$. Then $\|\min(A, SA)\|_2^2 = 1 - \frac12\int |A^2 - (SA)^2| \ge 1 - \frac12\|A-SA\|_2\|A+SA\|_2 \ge 1 - 2\sqrt\rho$ (in fact $\ge 1 - 2\sqrt{\rho(1-\rho)}$).
2. **List-Minimum Inequality & Overlap (`Eq. 4`):**
   - $\sum_{i,j} \min(x_i, y_j) \ge \min(\sum_i x_i, \sum_j y_j)$ (verified across `5,000` random 8-tuples, min ratio `2.0877 >= 1`, and machine-checked in `WilsonPlaneOrbits.lean: truncate_sum`). Averaging over $h^2$ pairs with $S\Gamma S = \Gamma$ yields $J = gS$ ($g\in\Gamma$) with $\|\min(|f|, |Jf|)\|_2^2 \ge (1 - 2\sqrt\rho)/h$.
3. **1-Lipschitz Truncated Phase Product $w = \min(|f|, |v|)\exp(i\arg f + i\arg v)$:**
   - For fixed $z_2 \neq 0$, $\Phi(z_1, z_2) = e^{i\arg z_2}\,\Pi_{\overline{D(0, |z_2|)}}(z_1)$ is nearest-point projection onto a closed convex disk followed by a unitary rotation, hence globally **1-Lipschitz in each variable separately** (including at $z_1 = 0$ or $z_2 = 0$!). Numerically confirmed over `30,000` adversarial complex pairs: `max_lip_var1 = 1.000000000000`, `max_lip_var2 = 1.000000000000`, `max_joint_sq_ratio = 0.824025 <= 1`, hence $\mathcal E(w) \le 2\mathcal E(f) + 2\mathcal E(v) = 4d$.
4. **Momentum, Electric Character, Alias Elimination, & Sharp Margin (`Eq. 5`):**
   - With $p = (a, b, c)$ outside the tested set:
     - Main version ($h=8$, tested set $\mathcal C \cup \mathcal D$): $c \neq 0$ and $a \neq \pm b$.
     - Alternative version ($h=4$, tested set $\mathcal D$): $a \neq \pm b$ (and $\alpha = \beta$ for all $g \in \Gamma_4$).
   - Setting $v = Jf$ if $\eta = -1$ and $v = \overline{Jf}$ if $\eta = +1$ produces exact momentum $p_w = (a - \eta\alpha b, \, b - \eta\beta a, \, 0)$: strictly nonzero (since $a \neq \pm b$), always in $\mathcal C$, and for $h=4$ ($\alpha = \beta$) always in $\mathcal D$ as well! Verified exhaustively over all `21,952` ($h=8$) + `11,760` ($h=4$) = `33,712` grid cases on $[-7, 7]^3$.
   - Electric character of $w$ is $(\chi_{e,u}\chi_{e,v}, \chi_{e,u}\chi_{e,v}, +1)$ (a single real character, neutralized by $L_k$).
   - Finite-mesh alias elimination (line 109) follows rigorously from bounded centered integer momentum (`A182` / `GBR1249-50`) at fixed $B$ and $\ell$ on sufficiently fine meshes.
   - **Sharp Margin Analysis:** Eq. (2) gives $4 \cdot 18400 h \rho \ge 1 - 2\sqrt\rho$, contradicted for $\rho < \rho_{\rm crit}(h)$:
     - **$h = 8$:** $1/\rho_{\rm crit}(8) = \mathbf{590{,}336.7} < 600{,}000$ (at $\rho = 1/600000$, LHS $= 0.981333 < 0.997418 =$ RHS, slack `0.016085`; OpenAI's `600,000` is within **`1.64%`** of the exact algebraic limit!).
     - **$h = 4$:** $1/\rho_{\rm crit}(4) = \mathbf{295{,}487.2}$ (at $\rho = 1/600000$, LHS $= 0.490667 < 0.997418 =$ RHS, slack `0.506751`).

---

## Target 4 — §4 64-Level Degeneracy Cap & Finite-Rank Pigeonhole (`Eqs. 6–7`)

1. **64-Level Degeneracy Cap (Line 122) — Completely Immune to Eigenvalue Degeneracy:**
   - By Eq. (5), every ordinary level below $Q/600000$ has momentum $p = 0$.
   - On the $p = 0$ subspace, $P_{\rm M}$, all three center flips $C_i$, and all three reflections $R_i$ commute with complex conjugation and have real eigenvalues $\pm 1$. Hence each of the $8 \times 8 = 64$ simultaneous character spaces $\mathcal V_{\chi_e, \chi_r}$ is closed under complex conjugation and decomposes into an orthonormal basis of **real** eigenvectors of $P_{\rm M}$.
   - Crucially, even if two orthogonal real eigenvectors $f_1, f_2 \in \mathcal V_{\chi_e, \chi_r}^{\mathbb R}$ share a **degenerate** eigenvalue $\lambda$, they are simultaneously $L^2$-orthogonal AND $\mathcal E$-orthogonal ($\langle f_1, (I - P_{\rm M}) f_2\rangle = (1 - \lambda)\langle f_1, f_2\rangle = 0$).
   - Thus every real unit combination $u_\theta = \cos\theta\,f_1 + \sin\theta\,f_2$ has $\mathcal E(|u_\theta|) \le \mathcal E(u_\theta) < \Delta/600000$. Since $|u_\theta| - \mathbb E|u_\theta|$ lies in Test 1, $\operatorname{Var}(|u_\theta|) < 1/600000 \ll 1/100$, forcing
     $$\mathbb E|u_\theta| > \sqrt{1 - 1/600000} = 0.99999917 > \sqrt{0.99} = 0.99498744.$$
   - Averaging over $\theta \in [0, 2\pi]$ via Fubini + Cauchy–Schwarz yields the exact contradiction
     $$\frac{1}{2\pi}\int_0^{2\pi} \mathbb E|u_\theta|\,d\theta = \frac{2}{\pi}\mathbb E\sqrt{f_1^2 + f_2^2} \le \frac{2\sqrt 2}{\pi} = 0.90031632 < 0.99498744.$$
     (The critical variance threshold is $1 - 8/\pi^2 = 0.189431$, giving **`113,658×` slack** at $\rho = 1/600000$!)
   - Therefore at most 1 level sits in each of the 64 character pairs (including the vacuum in $(0, +++)$) $\implies$ **at most 64 ordinary levels (counting multiplicities)** below $Q/600000$.
2. **64-Interval Pigeonhole & `1/5`–`5` Slope Transfer (`Eqs. 6–7`):**
   - With $a_1(1) \ge 0$ and $-a_{65}(1)/D_* > b_0 = 1/(4 \cdot 600000)$, at most $63$ values $\{-a_i(1)/D_*\}_{i=2}^{64}$ fall in the $64$ disjoint intervals $(b_0 J^{-j}, b_0 J^{1-j}]$ ($j = 1, \dots, 64$), guaranteeing an empty gap $(\lambda, J\lambda]$ with $\lambda \ge b_0 J^{-64}$ and $1 \le m \le 64$ retained levels.
   - Under `1/5`–`5` slope transfer from $\beta_0 = B h(B/2) \le \lambda D_*/100$ (`swap_branch.md` §3):
     - Retained ($1 \le i \le m$): $|a_i(x)| \le (5 \cdot 1.01 + 0.01)\lambda D_* = 5.06 \lambda D_* < 6 \lambda D_*$.
     - Discarded ($i > m$): $a_i(x) \le (\frac{1}{100} - \frac{J}{5})\lambda D_* < -\frac{J}{6}\lambda D_*$.
     - Tail at clocks $B t$ ($1 \le t \le 3$) via clock $B/2$: $\le \exp((-\frac{J}{12} + \frac{1}{100})\lambda D_*) \le e^{-J\lambda D_*/16}$.
   - Stress-tested over `1,000` adversarial random spectra in `verify_audit_plane_orbits.py`: all bounds hold with strict slack (`max_ret/lam = 5.000 < 6`, `max_disc/Jlam = -0.200 <= -1/6`, `max_tail/Jlam = -0.100 <= -1/16`), feeding directly into `WILSON_FINITE_AREA` ($1 \le m \le 64$), `WILSON_INVARIANT_TUBES`, `WILSON_ROOT_POTENTIAL`, `WILSON_VACUUM_TAIL`, and `WILSON_SQUARE_GAP` $\implies p_3(1,1,1) \le e^{-cQ}$ (Eq. 7).

---

## Target 5 — §5 Local Conclusion (`K22`, `K93`, `K40`) & KT-1/KT-2 Free-Maxwell Reality Check

1. **Exact §5 Volume Telescoping & Compatibility with `K22` / `K93` / `K40`:**
   - By [K22](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/two.md#L87-L109), $V^{0,+++}(L_1, L_2, L_3; B)$ is a nonnegative weighted sum of exponentials in each spatial length separately (on even integers, hence log-convex in the continuum limit) and satisfies $V^{0,+++} \le Z$. Therefore each coordinate slope of its bulk-subtracted log is bounded above by the limiting ordinary slope $\le (\prod_{j\neq i} L_j) p_3(1,1,1)$ (as every length $\ge 1$).
   - Growing $(1, 1, B; B) \to (2B, 1, B; B) \to (2B, 2B, B; B) \to (2B, 2B, 2B; B)$ plus the initial vacuum contribution $\le B^2 p_3(1,1,1)$ telescopes **identically** to
     $$\big[B^2 + (2B-1)B^2 + (2B-1)(2B^3) + 4B^4\big]\,p_3(1,1,1) = 8 B^4\,p_3(1,1,1),$$
     and subtracting the nonnegative final bulk-subtracted vacuum log yields $U^{0,+++}(rB; 2rB, 2rB, 2rB) \le e^{-c_2 Q}$.
   - On fine original meshes this directly satisfies the single-geometry hypothesis of [K93](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/triple.md#L256-L278) ($\operatorname{Tr}(P_0 \prod_{i\neq x}\frac{1+R_i}{2}(T_x/\Lambda_x)^s)_{(2s,2s,2s)} \le 1 + \epsilon$), outputting $\gamma_b^{0,+++}(n) \ge (\log 2)/(As)$ and $\operatorname{Tr}(T_x/\Lambda_x)^{n/2} \le 72$ for all even $n \ge 2As$, which feeds directly into [K40](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/local.md) for bounded local gauge-invariant cylinders.

2. **KT-1 (4D $U(1)$) & TRUE KT-2 (4D $O(2)$ with $C$-Conjugation $A \mapsto -A$) Reality Check:**
   - Every **two-photon** state on the spatial torus $(r, r, rB)$ is strictly **$C$-even** ($A_\mu A_\nu \mapsto (-A_\mu)(-A_\nu) = +A_\mu A_\nu$, hence present in **both** 4D $U(1)$ AND TRUE 4D $O(2)$!) and strictly **electric-neutral** (zero electric flux).
   - Explicit $C$-even, electric-neutral two-photon excitations violate **ALL THREE TESTS** (and Eq. 1) as $r$ grows ($Q \sim \sqrt r (1 + \log r)^{5/4}$, $B \sim (P/Q)\log(P/Q)$):
     - **Test 1 ($p = 0, +++, S = \pm 1$):** $|(0,0,1),\epsilon_u\rangle|(0,0,-1),\epsilon_u\rangle \pm |(0,0,1),\epsilon_v\rangle|(0,0,-1),\epsilon_v\rangle$ gives $r E = 4\pi/B \to 0$.
     - **Test 2 in $\mathcal D$ ($p = (0,0,2)$, $G$-invariant):** two photons $k_1 = k_2 = (0,0,1)$ with $\epsilon_u^2 + \epsilon_v^2$, symmetrized over $G$, gives $r E = 4\pi/B \to 0$.
     - **Test 2 in $\mathcal C$ ($p = (2,0,0)$, $G$-invariant):** two photons $k_1 = k_2 = (1,0,0)$, $G$-symmetrized, gives $r E = 4\pi = O(1) \ll Q$.
     - **Test 3 ($G^{\rm inv}(s)$):** gives $r E = 4\pi/s$ ($4\pi$ at $s=1$, $4\pi/B \to 0$ at $s=B$).
     - **Eq. (1) ($p=0, (-,-,+), S=-1$):** two transverse photons $k = \pm(1,0,1)$ antisymmetrized gives $r E = 4\pi\sqrt{1+B^{-2}} = O(1) \ll Q$.

   | $r$ | $Q(r)$ | $B(r)$ | Test 1 ($rE/Q$) | Test 2 $\mathcal D$ ($rE/Q$) | Test 2 $\mathcal C$ ($rE/Q$) | All Tests Fail? |
   |---:|---:|---:|---:|---:|---:|:---:|
   | `10` | `14.08` | `26` | `3.433e-02` | `3.433e-02` | `8.926e-01` | **YES** |
   | `100` | `86.25` | `674` | `2.162e-04` | `2.162e-04` | `1.457e-01` | **YES** |
   | `1,000` | `419.34` | `20,940` | `1.431e-06` | `1.431e-06` | `2.997e-02` | **YES** |
   | `10,000` | `1,825.16` | `652,629` | `1.055e-08` | `1.055e-08` | `6.885e-03` | **YES** |

   No false positive on either gapless 4D $U(1)$ or TRUE 4D $O(2)$!

---

## Final Strategic Note for Pillar 4

`WILSON_PLANE_ORBITS.md` cleanly eliminates the last remaining reflection-odd input ($e^{-\sigma Q}$ from `WILSON_SIGNED_CLOCKS.md`), reducing the entire continuum local mass-gap trigger to **purely electric-neutral, reflection-even** long-tube gaps (zero-momentum `+++` + $G$-invariant even-momentum planes $\mathcal C \cup \mathcal D$, or $\mathcal D$ plus one $(-,-,+), S=-1$ test). As OpenAI candidly states in lines 36 & 152, proving these dynamical spectral gap inputs in the Pillar-4 non-perturbative chasm remains the sole Clay core open problem.
