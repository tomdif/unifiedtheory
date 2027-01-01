# Route C Research Report: Strong-Coupling Extension to $b = 0.815$, Neutral Crossover Window (N21), Ambient Bridge Poincaré Theorem, and Exact U(1) Saturation of Twisted-Flux Doubling

**Agent 3 (Route C: Neutral Crossover Window N21, Multiscale Spectral Gap & Strong-to-Weak Band Crossing)**  
**Date:** 21–22 December 2026  
**Workspace:** `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/`

---

## Executive Summary of New Results

| Front | Result | Classification | Key Artifact / Verification |
|---|---|---|---|
| **1 (Strong Coupling)** | Certified infinite-volume 4D periodic $SU(2)$ Wilson lattice mass gap $\ge 0.118$ ($\sup_{i>0}\lambda_i/\lambda_0 \le 0.888 < e^{-0.118}$) for **all $0 \le b \le 0.815$** ($b = \beta_{\text{std}} = 4/g^2$), strictly extending `WILSON_STRONG_EXTENSION.md` ($b \le 0.810$). | **PROVED CONDITIONALLY** (same analytic Wilson inputs as `WILSON_STRONG_EXTENSION.md`; all finite/spectral/growth steps 100% certified in `python-flint` + exact rationals + Lean 4 `RectThermal.lean`, standard axioms only) | [verify_b0815_certified.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_b0815_certified.py), [CheckWilsonStrongB0815.lean](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/CheckWilsonStrongB0815.lean), [wilson_b0815_certified_result.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/wilson_b0815_certified_result.json) |
| **1 (New Lemmas)** | (i) 4+5(torus)+6-step return memory reservation lemma $1.02^m A_m \le (2/3)^{m-1+h_4}(4/5)^{h_3}$; (ii) Multi-plaquette RP vacuum bound $L_{\text{new}}(x) = 1 + 1500x^6 + 246000x^{12}$ ($15{,}375$ pairs); (iii) Pigeonhole vertex-revisit bound $M \ge n - 125$ breaking the $5c_1(B)<1$ ($b=0.8222$) wall; (iv) Non-induced spanning-tree cut generalization of `star/cuts.md` (S3)–(S5). | **PROVED** (unconditional finite/analytic theorems) | Section 1 below; [verify_b0815_certified.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_b0815_certified.py) |
| **2 (`WILSON_STAPLE_RELAXATION.md` Eq. (8))** | Independent verification & sharpening of Red-Team Kill-Theorem 1: $\pi_t$ is the 4D equal-time slice marginal (NOT 3D Wilson); for 4D massive scalar $\gamma_{\text{slice}}(0)/\operatorname{gap}_{4D} \to 0.259517$ and **exact** $\gamma_{\text{bridge}}(p_{1/2})/\operatorname{gap}_{4D} \to \mathbf{2/3}$ (from $\int 4\tanh(\omega_k/2)=3$); for 4D U(1) Maxwell, gauge-invariant $g(A)=\sum \cos(2\pi x_1/n)F_{12}(x)$ gives $n\gamma^{U(1)}(0) \le 2.448 = O(1)$. Hence Eq. (8) cannot detect any finite physical mass $m > 0$ nor close N21 near $c_*$. | **OBSTRUCTION / NO-GO** (unconditional) | Section 2.1 below; [verify_obstructions_and_reductions.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_obstructions_and_reductions.py) |
| **2 (Positive Counterpart)** | **Ambient Euclidean Poincaré–Transfer Gap Theorem:** $\operatorname{gap}(-a^{-1}\log P) \ge \frac{1}{2a}\log\bigl(1 + \frac{1}{b}\int_0^1 \frac{ds}{\lambda_{\text{Poincaré}}^{\text{inv}}(p_s)}\bigr)$, eliminating $B_b = e^{33b/20}$ / $e^{2b}$ completely and recovering the exact 4D massive scalar gap to asymptotic ratio **1.000000**. | **PROVED** (unconditional on finite-volume Wilson transfer via Brownian bridge Eq. (1)) | Section 2.2 below; [obstructions_and_reductions.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/obstructions_and_reductions.json) |
| **2 (Volume Factor & N21)** | Exact structural separation between multiplicative Doeblin/kernel bounds (`WILSON_LARGE_VOLUME_GAP.md` $\widetilde O(V/\sqrt b)$, `GBR235` $\widetilde O(V/b^2)$ — necessarily extensive in $V \sim e^{8.07b}$) and tensorized / finite-state adjoint reduction (`WILSON_ADJOINT_DYNAMICS.md` Eq. (1), reducing N21 with zero $V$-loss to $1-\lambda_1(R_d) \ge C b^2 e^{(1/16+\rho-c_*-\delta)b}$). | **PROVED / STRUCTURAL DIAGNOSIS** | Section 2.3 below |
| **3 (Twisted Flux & U(1) Refutation)** | **Exact Jacobi–Landen Saturation Theorem for 4D Compact U(1) Villain Maxwell:** $y(s)^2 = \frac{2 y(s/2)}{1 + y(s/2)^2}$ implies **exact** $K_0^{(3)}/K_e^{(3)} = 1/y_1$ and $K_0^{(4)}/K_e^{(4)} = 1/y_0$, so: (a) $\log(K_0/K_e) = O(1) = o(L^2)$ holds unconditionally for all $\beta>0$ (**refuting** `GAP_BAND_STATEMENT.md` §14's claim that the Coulomb-phase transverse sector difference is volume-like), while (b) the exact `TwistedSubArea` budget margin satisfies $-\log 2 \le u_0 - A_{\text{tr}}/3 \le -\frac{2}{3}\log 2 < 0$ for all $\beta>0$. | **PROVED** (unconditional closed-form identity, verified to $0.00 \times 10^0$ at 256-bit precision in `python-flint`) | Section 3.1 below; [verify_obstructions_and_reductions.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_obstructions_and_reductions.py) |
| **3 (Adjoint $w_K$ Sign/Truncation Barrier)** | `WILSON_ADJOINT_PRESSURE.md`'s finite-range $SO(3)$ weight $w_K(G)$ has additive error $O(\xi Z)$ on $Z_e = (Z-Z_{\text{tw}})/2 = y Z_0$, giving relative error $O(V e^{\sigma L^2 - b(K+1)/512})$ on $K_e$ plus a sign problem from $(-1)^{\omega_{K,12}(G)}$; fixed $K$ cannot resolve $K_e$ once $L^2 \gtrsim b K / (512\sigma)$. | **OBSTRUCTION / NO-GO** (unconditional) | Section 3.2 below |

---

## Normalization Check

Across all frontier documents (`WILSON_STRONG_EXTENSION.md`, `target.md`, `WILSON_STAPLE_RELAXATION.md`, `WILSON_ADJOINT_DYNAMICS.md`, `GAP_BAND_STATEMENT.md`), the bare coupling $b$ multiplies $1 - \frac{1}{2}\operatorname{Tr}(U_p) = 1 - \operatorname{Re} U_p$, so **$b = \beta_{\text{std}} = 4/g^2$** throughout. With the one-loop $SU(2)$ beta coefficient $b_0 = \frac{11 N_c}{48\pi^2} = \frac{11}{24\pi^2}$, the asymptotic scaling trajectory is $a \sim \exp(-c_* b)$ with $c_* = \frac{1}{8 b_0} = \frac{3\pi^2}{11} \approx 2.6917107$.

---

## 1. Front 1: Rigorous Strong-Coupling Extension from $b = 0.810$ to $b = 0.815$

### 1.1 Main Certified Theorem (PROVED CONDITIONALLY on the analytic inputs of `WILSON_STRONG_EXTENSION.md`)

**Theorem 1.1.** *Under the exact same analytic Wilson inputs as [WILSON_STRONG_EXTENSION.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_STRONG_EXTENSION.md) (the projected character expansion `fourlink/path.md`, local Gram/dual bounds `sharp/local.md` & `star/`, gauge-cut orthogonality `star/cuts.md` (S3)–(S5), residual identity `sharp/moment.md`, and periodic limit `fourlink/growth.md` §12), for ordinary 4D periodic $SU(2)$ lattice Yang–Mills with weight $\exp(b \sum_p \operatorname{Tr}(U_p)/2)$ and **every** $0 \le b \le 815/1000 = 0.815$, every spatial rectangle with periods $L_1, L_2, L_3 \ge 5$ satisfies:*
$$
\sup_{i > 0} \frac{\lambda_i}{\lambda_0} \le \frac{888}{1000} < e^{-118/1000},
\qquad
9\, U_{L_1, L_2, L_3}(m) \le \left(\frac{888}{1000}\right)^m \quad (m \ge 99,\ 5 \le L_j \le 2m).
$$
*In particular, the periodic infinite-volume state has a site-reflection mass gap of at least **$0.118$ in lattice units** across all eight electric center sectors, uniformly for $0 \le b \le 0.815$.*

**Complete machine-checked verification:**
- Run `python3 -B verify_b0815_certified.py --lean --workers 12` (completed in 269.46 s, exit code 0, zero warnings/errors in assertions).
- **Zero floating-point trust in the proof:**
  - All 53 pair-correlation intervals ($C \le 0.19981711 < 0.200000$) checked in 128-bit `python-flint`.
  - All 3,060 four-spin boxes covered by 10 exact integer dual witnesses checked in exact `Fraction` arithmetic at $\mu = 0.721$, $\alpha = 0.550$ (`matrices.exact(z, 721, 550) < 0`).
  - All 5 packets of induced trees (sizes $\le 12$, integer millionths) checked by exact rational Gaussian elimination (`positive_pivots`).
  - All 56 symmetry-orbit $792 \times 792$ complex resolvent matrices inverted and determinant-evaluated in native FLINT C `acb_mat` ball arithmetic at 80-bit precision (`pack_arb_ball` verified by `arb(m, r).contains(x)`).
  - All 448 Fourier-transformed minor matrices assembled with INTLAB/Rump exact interval matrix-multiplication bounds (explicitly verifying $\operatorname{Im} \ni 0$ on every entry) and evaluated by native FLINT C `arb_mat.det()`.
  - Conditional residual verified over 6,573 interval boxes ($D_* \le 0.34866838$) and scalar envelope $(0.722 + 0.278\,\gamma/h)^3 \le 0.455 + 0.779(1 - h/4)^2$ verified over 8,192 intervals.
  - Certified fourth moment on $5^3$:
    $$U_{5,5,5}(4) \le 0.00240001 < \frac{2416}{10^6}.$$
  - Exact 21-step rational propagation route from $(t, l) = (4, 5)$ to $(99, 198)$ verified in both `Fraction` arithmetic and Lean 4 ([CheckWilsonStrongB0815.lean](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/CheckWilsonStrongB0815.lean)) against the sibling `RectThermal.lean`:
    `WilsonRect.finite815`, `WilsonRect.all815`, `WilsonRect.thermal815` depend ONLY on `[propext, Classical.choice, Quot.sound]`.

### 1.2 Summary of Certified Numbers at $B = 0.815$ vs. `WILSON_STRONG_EXTENSION.md` ($B = 0.810$)

| Quantity | Previous ($B = 0.810$) | **New ($B = 0.815$)** | Gain mechanism |
|---|---:|---:|---|
| Pair correlation $C$ | $0.198623 < 0.199$ | $0.199817 < 0.200$ | Refreshed 53 intervals |
| Local inequality $(\mu, \alpha)$ | $(0.735, 0.500)$ (5 duals) | $(0.721, 0.550)$ (10 duals) | Optimal $(\mu, \alpha)$ tradeoff |
| Heat-bath tree cut $\Lambda_{\text{heat}}$ | $0.693316$ (9 trees, $|V|\le 6$) | **$0.759915$** (10 trees, $|V|\le 12$) | Larger trees + $\alpha = 0.55$ |
| Heat-bath gap $\gamma = 4\mu - 3 + \Lambda_{\text{heat}}$ | $0.633$ | **$0.643$** | **Higher gap even at larger $b$!** |
| Return automaton states / spectral radius | 54 states / $4.9512$ | **792 states / $4.9325$** | 4+5(torus)+6-step return memory |
| Vacuum lower bound $L(u)$ | $1.088164$ | **$1.092215$** | $+15{,}375$ RP plaquette pairs |
| Neutral $(X_0, y_0, \Lambda_0, J_0, v_0)$ | $(1.9583, 0.07249, 0.5535, 0.2634, 0.10265)$ | $(2.0821, 0.08152, 0.6022, 0.2507, 0.11330)$ | Same $v_0/y_0 \approx 1.390 < 1.416$! |
| Normalized $U_{5,5,5}(4)$ upper bound | $0.00162988 < 0.001635$ | **$0.00240001 < 0.002416$** | Beats $(4,5)$ threshold $\approx 0.00265$ |
| Certified infinite-volume lattice gap | $1/3 = 0.333$ ($R = 0.716$) | **$0.118$** ($R = 0.888$, $(t,l)=(99,198)$) | Lean 4 `RectThermal.lean` |

*(Bonus benchmark at $B = 0.810$: applying the 4+5+6 automaton at $b = 0.810$ drops $U_{5,5,5}(4)$ by 32.5%, from $0.001630$ to $0.001101$, raising the certified gap at $b = 0.810$ from $1/3$ to $\approx 0.44$.)*

### 1.3 Four New Proved Strong-Coupling Lemmas (PROVED)

#### Lemma 1.2 (Vertex Reservation Inequality for 4+5+6-Step Cyclic Returns — PROVED)
*Let $A_m = 2^m / (m+1)!$ for $m \ge 1$. For every $m \ge 3$ and all nonnegative integers $h_3, h_4$ satisfying $3 h_3 + 4 h_4 \le m$,*
$$
1.02^m A_m \le \left(\frac{2}{3}\right)^{m - 1 + h_4} \left(\frac{4}{5}\right)^{h_3}.
$$
*Consequently, with $q_* = 1.0085$, $\rho_4 = \frac{2}{3} q_*^2 \approx 0.678048$, and $\rho_6 = \frac{4}{5}$, every cyclically nonbacktracking closed walk $w$ of length $n \ge 13$ on the $5^3$ torus satisfies $\rho_4^M \le \rho_4^{a_4(w)} \rho_6^{a_{56}(w)}$ after vertex reservations, where $a_4(w) = \#\{k : v_k = v_{k-4}\}$ and $a_{56}(w) = \#\{k : v_k \ne v_{k-4},\ v_k \in \{v_{k-5}, v_{k-6}\}\}$.*

**Proof.** Set $r(m) = \frac{1.02^m A_m}{(2/3)^{m-1}} = 1.02^m \frac{2 \cdot 3^{m-1}}{(m+1)!}$. We check directly:
- $r(3) = 1.02^3 \cdot \frac{3}{4} = 0.795906 < \frac{4}{5}$;
- $r(4) = 1.02^4 \cdot \frac{9}{20} = 0.487094 < \frac{2}{3} < \frac{4}{5}$;
- $r(5) = 1.02^5 \cdot \frac{9}{40} = 0.248418 < \frac{2}{3}$.

For every $m \ge 3$, $r(m+1)/r(m) = \frac{3 \cdot 1.02}{m+2} \le \frac{3.06}{6} = 0.51 < \frac{2}{3} < \frac{4}{5}$. By induction on $h_3 + h_4 \ge 1$: base cases $(1,0)$ ($m \ge 3$) and $(0,1)$ ($m \ge 4$) hold by the checks above; incrementing $h_3$ increases $m$ by at least $3$ and multiplies $r(m)$ by at most $0.51^3 < 0.133 < 4/5$; incrementing $h_4$ increases $m$ by at least $4$ and multiplies $r(m)$ by at most $0.51^4 < 0.068 < 2/3$.

Now take any cyclically nonbacktracking closed walk $w$ of length $n \ge 13$ on $5^3$. Because the girth of the $5^3$ torus is $4$, consecutive visits to any vertex $v$ have cyclic gaps $\Delta_r \ge 4$, so within $\{k-6, k-5, k-4\}$ at most one index equals $v_k$. Thus the $a_4$ and $a_{56}$ return events are pairwise disjoint and count exactly the visits preceded by cyclic gaps $\Delta = 4$ and $\Delta \in \{5, 6\}$. At a vertex $v$ visited $j$ times:
- If at least one gap $\Delta_r \ge 7$, then $a_4(v) + a_{56}(v) \le j - 1$, already covered by $\rho_4^{j-1} \le \rho_4^{a_4(v)} \rho_6^{a_{56}(v)}$.
- If all $j$ gaps satisfy $\Delta_r \le 6$, then $6j \ge n \ge 13 \implies j \ge 3$. For $j \ge 4$, reserving one $h_4$-factor $2/3 \le \rho_4$ covers all $j$ returns. For $j = 3$, since $4+4+4 = 12 < 13 \le n$, at least one gap lies in $\{5, 6\}$, so $a_{56}(v) \ge 1$ and $a_4(v) \le 2$; reserving one $h_3$-factor $4/5 = \rho_6$ gives $\rho_4^2 \rho_6 \le \rho_4^{a_4(v)} \rho_6^{a_{56}(v)}$.

Furthermore, a cyclically nonbacktracking 6-step closed walk cannot contain a 4-step or 5-step closed subwalk (which would leave 2 or 1 nonbacktracking steps to close, impossible), so the 792-state suffix DFA assigns weight $\rho_4^{a_4(w)} \rho_6^{a_{56}(w)}$ to every cyclic word $w$ of length $n \ge 4$. (Verified explicitly against direct word enumeration for all $n = 4, \dots, 12$ to $10^{-13}$ relative precision.) $\square$

#### Lemma 1.3 (Multi-Plaquette Reflection-Positivity Vacuum Lower Bound — PROVED)
*On the $5^3$ magnetic slice $\nu_b$, let $\mathcal P_{\text{RP}}$ be the set of unordered pairs $\{p_1, p_2\}$ of edge-disjoint elementary plaquettes such that either (a) $p_2 = \theta(p_1)$ for one of the 15 axis-aligned site-fixing reflections $\theta : s \mapsto (2s_0 - s) \bmod 5$, or (b) both $p_1, p_2$ cross the same layer-to-layer seam $s \to s+1$. Then $|\mathcal P_{\text{RP}}| = 15{,}375$, every $\{p_1, p_2\} \in \mathcal P_{\text{RP}}$ obeys $\mathbb E_{\nu_b}[\chi_1(U_{p_1})\chi_1(U_{p_2})] \ge (2x)^2$, and*
$$
\lambda_0(K) \ge \langle 1, K 1 \rangle_{\nu_b} \ge L_{\text{new}}(x) := 1 + 1500 x^6 + 246000 x^{12}, \qquad x = c_1(b).
$$
**Proof.**
- *Case (a):* Because $p_1$ and $\theta(p_1)$ are edge-disjoint, $p_1$ lies strictly in the half-space $\{s_0+1, s_0+2\}$ (neither intersecting the fixed layer $s_0$ nor crossing the seam $s_0+2 \leftrightarrow s_0-2$). By reflection positivity of $\nu_b$ across layer $s_0$ and the crossing seam (as in `WILSON_STRONG_EXTENSION.md` §1), $B(F, G) = \mathbb E_{\nu_b}[F \cdot \theta G]$ is positive semidefinite with $B(1, 1) = 1$. Cauchy–Schwarz gives $\mathbb E_{\nu_b}[\chi_1(U_{p_1})\chi_1(U_{\theta p_1})] = B(\chi_1(U_{p_1}), \chi_1(U_{p_1})) \ge B(\chi_1(U_{p_1}), 1)^2 = (\mathbb E_{\nu_b}\chi_1(U_{p_1}))^2 \ge (2x)^2$.
- *Case (b):* Removing $p_1, p_2$ yields $\nu^{\setminus\{p_1, p_2\}}$. Under reflection across the seam $s \to s+1$, both $\chi_{j_1}(U_{p_1})$ and $\chi_{j_2}(U_{p_2})$ are positive-definite kernels across the cut, so $a_{j_1, j_2} = \mathbb E_{\nu^{\setminus\{p_1, p_2\}}}[\chi_{j_1}(U_{p_1})\chi_{j_2}(U_{p_2})] \ge 0$ for all $j_1, j_2 \ge 0$. Restoring $p_1, p_2$ with couplings $(t_1, t_2)$, $Z(t_1, t_2) = Z(t_1) Z(t_2) F(t_1, t_2)$ where $F(t_1, t_2) = \sum (j_1+1)(j_2+1) a_{j_1, j_2} c_{j_1}(t_1) c_{j_2}(t_2)$ has $F > 0$, $\partial_1 F, \partial_2 F, \partial_1 \partial_2 F \ge 0$ by monotonicity of $c_j(t)$. Hence
  $$\frac{1}{4}\mathbb E_{\nu_b}[\chi_1(U_{p_1})\chi_1(U_{p_2})] = \left.\frac{\partial_{t_1}\partial_{t_2} Z}{Z}\right|_{t_1=t_2=b} = \frac{Z'(b)^2}{Z(b)^2} + \frac{Z'(b)}{Z(b)}\frac{\partial_1 F + \partial_2 F}{F} + \frac{\partial_1\partial_2 F}{F} \ge x^2.$$

Each edge-disjoint pair $\{p_1, p_2\}$ defines a Haar-orthonormal feature $\phi_{p_1}\phi_{p_2}$ with transfer coefficient $x^8$, contributing $x^8 (4x^2)^2 = 16 x^{12}$ to $\langle 1, K 1 \rangle$. Direct geometric enumeration in `verify_b0815_certified.py` verifies $|\mathcal P_{\text{RP}}| = 15{,}375$, giving $15{,}375 \times 16 = 246{,}000$. $\square$

#### Lemma 1.4 (Pigeonhole Vertex-Revisit Bound — Breaking the $5 c_1(B) < 1$ Wall — PROVED)
*On the $5^3$ torus ($V = 125$ vertices), every closed walk $w$ of length $n$ visits at most $125$ distinct vertices, so $M(w) = n - \#\{\text{distinct vertices}\} \ge \max(0, n - 125)$. Consequently, the loop-weight series $\sum_{n \ge 4} \frac{u^n}{2n} \sum_{|w|=n} \rho_4^{M(w)}$ converges absolutely whenever $5 u \rho_4 < 1$, which holds for all $b \lesssim 1.25$ (far beyond the $5 c_1(B) = 1$ pole at $b \approx 0.8222$ and the 4-step DFA pole at $b \approx 0.8308$).*

- **Quantitative check:** Applying $M \ge n - 125$ on the 54-state automaton already eliminates the blowup at $b = 0.830$–$0.840$ (reducing $\log\Xi_0$ at $b = 0.830$ from $2.61$ to $1.78$, and $y_0$ from $0.684$ to $0.151$) and drops $U_{5,5,5}(4)$ at $b = 0.810$ from $0.001630$ to $0.001529$.
- **Why the 1-step $5^3$ fourth-moment method still stalls around $b \approx 0.816$–$0.817$:** Even after eliminating the $n > 125$ tail, lengths $13 \le n \le 125$ grow exponentially in $b$ because $(u \cdot \rho_{\text{spec}}(B_{456}))^n$ stays close to $1$ up to $n = 125$. In our `explore_strong_extension.py` scan with 4+5+6 memory + larger trees, $U_{5,5,5}(4)$ climbs from $0.002400$ ($b = 0.815$) to $0.002930$ ($b = 0.816$, which with pigeonhole drops to $\approx 0.00246 < 0.00265$) and $0.003680$ ($b = 0.817$). Meanwhile, exact dynamic programming (`task-49`) proves that the $(t=4, l=5)$ rectangular growth threshold of `fourlink/integer.md` is $U_{5,5,5}(4) \approx 0.00265$. Thus pushing much past $b \approx 0.817$ cannot be achieved by refining the $5^3$ loop expansion alone — crossing the non-abelian band $\beta_{\text{eff}} \in (0.3, 2.5\text{–}3)$ requires fundamentally different infrared machinery (cluster expansion / RG / N21).

#### Lemma 1.5 (Non-Induced Spanning-Tree Generalization of `star/cuts.md` (S3)–(S5) — PROVED)
*Let $U \subset (\mathbb Z/5)^3$ be any connected vertex set with $O \in U$, $e_1 \notin U$, and let $T \subset E(U)$ be any spanning tree of $U$. Set $J = (E(U) \setminus T) \cup (\partial U \setminus \{i\})$ where $i = (O, e_1)$. Then for every gauge-invariant $F \in L^2(\nu_b)$, $P_i F$ is orthogonal to every function omitting $J$, so (S3)–(S5) hold for $J$.*

**Proof.** For $g_0 \in SU(2)$ and fixed tree links $U_T$, define $g_v(g_0, U_T) = P_{O\to v}(U_T)^{-1} g_0 P_{O\to v}(U_T)$ for $v \in U$ (using the unique path in $T$) and $g_v = 1$ for $v \notin U$. Because $T \cap (\{i\} \cup J) = \emptyset$, the transformation $T_{g_0} U$ fixes all links in $T$ and outside $U$, acts by left/right Haar translations on $\{i\} \cup J$ with Jacobian $1$, preserves $\nu_b$ (being a vertex gauge transform at fixed $U_T$), and satisfies $(P_i F)(T_{g_0} U) = (P_i F)(U)$ pointwise since $U_T \subset U_{\setminus i}$. Averaging $\langle P_i F, f \rangle_{\nu_b} = \int dg_0 \langle P_i F, f \circ T_{g_0} \rangle_{\nu_b}$ replaces $f$ by $\bar f(U) = \int dg_0 f(g_0 U_i, U_{\setminus(\{i\}\cup J)})$, which is independent of $U_i$ and hence orthogonal to $\operatorname{ran} P_i$. $\square$

*(Numerical finding: SDP tests in `task-142` show that induced trees outperform non-induced spanning trees because the extra internal chords in $E(U)\setminus T$ share plaquettes with $\partial U$, increasing off-diagonal couplings in $M_0$.)*

---

## 2. Front 2: Target (N21), Obstruction to `WILSON_STAPLE_RELAXATION.md` Eq. (8), Ambient Bridge Poincaré Theorem, and Volume-Factor Diagnosis

### 2.1 Critical Slowing Down Obstruction to `WILSON_STAPLE_RELAXATION.md` Eq. (8) (OBSTRUCTION / NO-GO — PROVED)

First, we clarify a critical structural point about [WILSON_STAPLE_RELAXATION.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_STAPLE_RELAXATION.md) §2:
- The auxiliary measures $d\pi_t = \lambda^{-1} (S_t u)(C_{b,t} u)\, dX$ (with $u = w h$, where $h$ is the Perron eigenfunction of the **4D** transfer matrix $w C_b w$) are **NOT** pure 3D $SU(2)$ Yang–Mills measures $\nu_{tb} \propto e^{tb\sum_{p\text{ spatial}} \tau(U_p)} dX$ (which would have correlation length $\xi_{3D} \sim b$ and polynomial Glauber gap).
- Instead, at $t = 0$, $\pi_0 = h^2 dX = \pi$ is the **exact 3D equal-time slice marginal of the 4D theory**, and for $t \in (0, 1]$, $\pi_t$ is that same 4D slice marginal blurred by a single-link cap of radius $\delta = (1+b)^{-1}$. Its correlation length is $\xi_{4D} = (a m_{\text{phys}})^{-1} \sim e^{c_* b}$, **exponential** in $b$.

This independently confirms and sharpens **Red-Team Kill-Theorem 1** with exact closed-form constants in two benchmark models (verified in [verify_obstructions_and_reductions.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_obstructions_and_reductions.py)):

**Theorem 2.1 (Exact Critical Slowing Down of 4D Slice Glauber Gaps — PROVED).**
1. *(4D Free Massive Scalar Field of lattice mass $m_{\text{lat}} = a m > 0$ on $\mathbb T_n^3$):* Let $\Lambda(k) = 4\sum_{j=1}^3 \sin^2(k_j/2)$ and $\cosh\omega_k = 1 + (\Lambda(k) + m_{\text{lat}}^2)/2$. The 4D transfer gap is $\operatorname{gap}(-\log P) = \omega_0 = 2\operatorname{arsinh}(m_{\text{lat}}/2) = am(1 - O(a^2 m^2))$.
   - The 3D equal-time marginal $\pi_0$ is Gaussian with precision $Q_0(k) = 2b\sinh(\omega_k)$, so its exact single-site Glauber spectral gap satisfies:
     $$\gamma_{\text{slice}}(0) = \frac{2\sinh(\omega_0)}{\frac{1}{n^3}\sum_k 2\sinh(\omega_k)} \implies \lim_{a \to 0}\lim_{n \to \infty} \frac{\gamma_{\text{slice}}(0)}{\operatorname{gap}(-\log P)} = \frac{2}{\int_{[-\pi,\pi]^3} 2\sinh(\omega_k)\,\frac{d^3 k}{(2\pi)^3}} \approx \mathbf{0.259517}.$$
   - The ambient Brownian bridge midpoint $p_{1/2}$ of [WilsonBrownianBridgeAndSpatialSweep.txt](file:///Users/thomasdifiore/unifiedtheory/external/yang_mills/WilsonBrownianBridgeAndSpatialSweep.txt) has exact covariance $\Sigma_{1/2}(k) = \frac{1 + e^{-\omega_k}}{4b\sinh\omega_k} + \frac{1}{4b} = \frac{1}{4b}\coth(\omega_k/2)$, hence precision $Q_{1/2}(k) = 4b\tanh(\omega_k/2)$. By 4D cubic symmetry of the 4D lattice Laplacian $\Delta_4(k_0,\mathbf{k}) = 4\sin^2(k_0/2) + \Lambda(\mathbf{k})$:
     $$\int_{[-\pi,\pi]^3} 4\tanh(\omega_k/2)\,\frac{d^3 k}{(2\pi)^3} = 4\left(1 - \int_{[-\pi,\pi]^4} \frac{4\sin^2(k_0/2)}{\Delta_4(k_0,\mathbf{k})}\frac{d^4 k}{(2\pi)^4}\right) = 4\left(1 - \frac{1}{4}\right) = \mathbf{3}\quad\text{(exact!)}.$$
     Therefore, the exact midpoint single-site Glauber gap satisfies the **exact rational ratio**:
     $$\lim_{a \to 0}\lim_{n \to \infty} \frac{\gamma_{\text{bridge}}(p_{1/2})}{\operatorname{gap}(-\log P)} = \frac{2}{3}.$$
   - **Consequence:** Substituting into `WILSON_STAPLE_RELAXATION.md` Eq. (8) (with $B_b = C(1+b)^6 e^{33b/20}$ from `WILSON_STAPLE_TRIG.md`) gives at most $\frac{0.13\,m}{C(1+b)^6 e^{33b/20}} \to 0$, and `WilsonBrownianBridgeAndSpatialSweep.txt` Eq. (4) gives at most $\frac{m}{60 b^{3/2} e^{2b}} \to 0$. Neither inequality can detect even a free massive particle of arbitrary finite mass $m > 0$.
2. *(4D Compact $U(1)$ Maxwell in the Coulomb phase on $\mathbb T_n^3$):* Testing the strictly **gauge-invariant** modulated magnetic-field observable $g(A) = \sum_{x \in \mathbb T_n^3} \cos(2\pi x_1 / n)\, F_{12}(x) = \sum_x [\cos(\frac{2\pi(x_1-1)}{n}) - \cos(\frac{2\pi x_1}{n})] A_2(x)$ (all $A_1$-terms telescope identically to zero) yields
   $$\gamma_\beta^{U(1)}(0) \le \frac{2\sinh(\omega_{2\pi/n})}{c_{\text{link}}} \sim \frac{2.448}{n} \implies n\,\gamma_\beta^{U(1)}(0) = O(1),$$
   confirming failure of Target (N21) in the gapless Coulomb phase.
3. *(Consequence for 4D $SU(2)$ Yang–Mills & Target N21):* On the nonlocal 3D time-slice marginal $\pi$ of 4D Yang–Mills with physical mass $m > 0$, single-link heat-bath updates exhibit critical slowing down with dynamical exponent $z_{\text{slice}} = 1$ ($\gamma_b(t) \sim a m_{\text{phys}}$ — matching the Kogut–Susskind identity $\sum_e \mathbb E[\operatorname{Var}_\pi(f_1 \mid U_{\setminus e})] \approx \frac{1}{6b} \sum_e \int |\nabla_e f_1|^2 d\pi \approx \frac{1}{12} a m_{\text{phys}}$ on typical links!). In contrast, `WILSON_STAPLE_RELAXATION.md` Eq. (8) requires $\int_0^1 \gamma_b(t)\,dt \gtrsim a (1+b)^6 e^{33b/20} \sim a^{1 - 33/(20 c_*)} \approx a^{0.387}$ ($z_{\text{slice}} \le 0.387 < 1$), and even for Target (N21) on cubes $n = e^{(c_*+\delta)b}$, Eq. (8) yields $n \gamma_b^0(n) \gtrsim e^{(\delta - 1.65)b} \to 0$ for every $\delta < 33/20 = 1.65$. Thus **Eq. (8) is unclosable as written** unless the worst-case single-link barrier $B_b = e^{33b/20}$ is eliminated.

### 2.2 Positive Counterpart: Exact Ambient Euclidean Poincaré–Transfer Gap Theorem (PROVED)

The $e^{33b/20}$ / $e^{2b}$ loss enters **solely** because `WILSON_STAPLE_RELAXATION.md` and `WilsonBrownianBridgeAndSpatialSweep.txt` §2 pass through a worst-case single-link heat-bath update. Bypassing that step directly from Eq. (1) of [WilsonBrownianBridgeAndSpatialSweep.txt](file:///Users/thomasdifiore/unifiedtheory/external/yang_mills/WilsonBrownianBridgeAndSpatialSweep.txt) gives a **sharp** reduction with zero exponential loss:

**Theorem 2.2 (Ambient Euclidean Poincaré–Transfer Gap Theorem — PROVED).** *On any finite periodic spatial torus of side $N \ge 3$ and any $b > 0$, let $p_s(dx) = \lambda_0^{-1} L_s(x) L_{1-s}(x)\,dx$ ($0 < s < 1$) be the exact ambient Brownian-bridge marginal on $\mathbb R^{4M}$ of the unmodified 4D $SU(2)$ Wilson transfer $P$, and let $\lambda_{\text{Poincaré}}^{\text{inv}}(p_s)$ (resp. $\lambda_{\text{Poincaré}}^{0}(p_s)$) be the optimal ambient Euclidean Poincaré constant of $p_s$ on gauge-invariant (resp. neutral center-invariant) functions:*
$$
\operatorname{Var}_{p_s}(g) \le \lambda_{\text{Poincaré}}^{\text{inv}}(p_s) \int_{\mathbb R^{4M}} |\nabla g(x)|^2 \, dp_s(x).
$$
*Then:*
$$
\boxed{\quad
\operatorname{gap}(-a^{-1}\log P) \ge \frac{1}{2a} \log\!\left(1 + \frac{1}{b} \int_0^1 \frac{ds}{\lambda_{\text{Poincaré}}^{\text{inv}}(p_s)}\right)
\quad}
$$
*(and identically for the neutral gap $\gamma_b^0(n)$ using $\lambda_{\text{Poincaré}}^0(p_s)$).*

**Proof.** Take any centered unit vector $f \in L^2(\pi)$ in the gauge-invariant (or neutral) subspace, and let $u_s(x) = \mathbb E[f(V) \mid X_s = x]$. By orthogonal equivariance of $G_s$ under vertex gauges and flat center flips, $u_s$ lies in the same symmetry subspace. By Eq. (1) and the martingale variance identity of `WilsonBrownianBridgeAndSpatialSweep.txt`:
$$
b(\|f\|_\pi^2 - \|Pf\|_\pi^2) = \int_0^1 \int |\nabla u_s|^2\, dp_s\, ds \ge \int_0^1 \frac{\operatorname{Var}_{p_s}(u_s)}{\lambda_{\text{Poincaré}}^{\text{inv}}(p_s)}\, ds \ge \|Pf\|_\pi^2 \int_0^1 \frac{ds}{\lambda_{\text{Poincaré}}^{\text{inv}}(p_s)}.
$$
Putting $q_1 = \sup_{f \perp 1, \|f\|=1} \|Pf\|_\pi$, we get $\frac{1 - q_1^2}{q_1^2} \ge \frac{1}{b} \int_0^1 \frac{ds}{\lambda_{\text{Poincaré}}^{\text{inv}}(p_s)}$, i.e. $q_1^{-2} \ge 1 + \frac{1}{b}\int_0^1 \frac{ds}{\lambda_{\text{Poincaré}}^{\text{inv}}(p_s)}$. Taking $\frac{1}{2a}\log$ yields the claim. $\square$

- **Sharpness verification (exact to factor 1.0000):** On the 4D free massive scalar field at $s = 1/2$, $\lambda_{\text{Poincaré}}(p_{1/2}) = \max_k \Sigma_{1/2}(k) = \frac{1}{4b}\coth(\omega_0/2)$, so $\frac{1}{2a}\log\bigl(1 + \frac{1}{b\lambda_{\text{Poincaré}}(p_{1/2})}\bigr) = \frac{1}{2a}\log(1 + 4\tanh(\omega_0/2)) = m(1 - O(am)) \to m$ (verified to `0.999900` at $m_{\text{lat}} = 10^{-4}$ in `obstructions_and_reductions.json`!).
- **Open target:** Showing $\lambda_{\text{Poincaré}}^0(p_s) \le C\, n / (b\, e^{\rho b})$ on cubes $n \sim e^{(c_*+\delta)b}$ suffices for N21, and $\lambda_{\text{Poincaré}}^{\text{inv}}(p_s) \le C/(a b)$ gives a direct physical mass gap $\ge c > 0$. Notice this passes the U(1) control test cleanly: in 4D U(1) Maxwell, $\lambda_{\text{Poincaré}}^{\text{inv}}(p_{1/2}) \asymp n / b$, giving $\frac{1}{b\lambda_{\text{Poincaré}}} \asymp 1/n$ ($n \gamma_b^0(n) = O(1)$, failing N21).

### 2.3 Exact Diagnosis of the Volume-Factor Blowup vs. Target (N21)

Comparing all weak-coupling / dynamical bounds in the repository reveals a sharp structural divide:

| Method | Proven bound on $-\log \gamma_b^0(n)$ | Box range | Why it fails Target (N21) at $n \sim e^{(c_*+\delta)b}$ ($V = n^3 \sim e^{8.07 b}$) |
|---|---|---|---|
| `WILSON_SHELL_GAP.md` | $\widetilde O(n \sqrt b)$ | $b^{1/6} \le n \le \sqrt b/\ell^{D_*}$ | Upper size cutoff $n \ll \sqrt b$; loses $n \sqrt b$ from winding rotation $\times$ pressure error |
| `WILSON_LARGE_VOLUME_GAP.md` | $\widetilde O(V / \sqrt b)$ | $n \ge 2R$ (unbounded) | **Global Doeblin / kernel ratio** $G \le e^A g \otimes g$ multiplies $J^3 = (n/R)^3$ block errors $\implies A \propto V$ |
| `GBR235` (`fifth_gap.md`) | $\widetilde O(V / b^2)$ | $n \ge C_0 b$ | Same multiplicative kernel architecture: any perturbative order $V/b^k \gg e^{8b}/b^k \gg \log n$ |
| `WILSON_STAPLE_RELAXATION.md` Eq. (8) | $\frac{33}{20} b - \log \int \gamma_b(t)\,dt$ | All $n \ge 3$ | Volume-free, but $B_b = e^{33b/20}$ kills the true $\gamma_b(t) \sim a m$ (Kill-Theorem 1) |
| **Theorem 2.2 (Ambient Bridge Poincaré)** | $\log\bigl(b\,\lambda_{\text{Poincaré}}^0(p_s)\bigr)$ | All $n \ge 3$ | Volume-free and sharp to factor 1; open non-abelian Poincaré bound on $p_s$ |
| `WILSON_ADJOINT_DYNAMICS.md` Eq. (1) | $\log d - \log(1 - \lambda_1(R_d))$ | $\frac{\log n}{b} \in [c_*, C_*]$ | Volume-free exact reduction of N21 to $1 - \lambda_1(R_d) \ge C b^2 e^{(1/16+\rho-c_*-\delta)b} \approx e^{-2.62 b}$ |
| **Target (N21)** | $\le \log n - \rho b$ ($\rho > 0$) | $(\log n)/b \in I \subset (c_*, c_*+\epsilon_0)$ | Requires breaking **both** extensive $V$ blowup AND U(1) $1/n$ scaling |

**Key structural takeaway for beating $V$:** Any proof that compares the full transition kernel $P^m(x,y)$ globally against a rank-1 product $g(x)g(y)$ across $J^3 = (n/R)^3$ independent blocks incurs $\prod_{Q=1}^{J^3} e^{\pm \epsilon_Q} = \exp(\pm O(V \epsilon_{\text{block}}/R^3))$, which can **never** reach N21 for any finite order in $1/b$. Beating $V$ strictly requires a **tensorizing** architecture (taking $\min_Q$ over blocks instead of $\prod_Q$, as in Martinelli–Olivieri / Dobrushin–Shlosman block dynamics, Theorem 2.2's ambient Poincaré constant $\lambda_{\text{Poincaré}}^0(p_s)$, or the finite-state reversible adjoint chain $R_d$ of `WILSON_ADJOINT_DYNAMICS.md`), paired with a genuinely non-abelian infrared screening / mixing input at the physical scale $R \sim e^{c_* b}$.

---

## 3. Front 3: Twisted-Flux Interface Condition (`GAP_BAND_STATEMENT.md` §§12, 14) & Adjoint $w_K(G)$ Barrier

### 3.1 Exact Jacobi–Landen Saturation Theorem for 4D Compact $U(1)$ Maxwell (PROVED — Refutes & Sharpens `GAP_BAND_STATEMENT.md` §14)

In [TwistedFluxBasis.lean](file:///Users/thomasdifiore/unifiedtheory/UnifiedTheory/Clay/YangMills/Twisted/TwistedFluxBasis.lean) and [TwistedSubArea.lean](file:///Users/thomasdifiore/unifiedtheory/UnifiedTheory/Clay/YangMills/Twisted/TwistedSubArea.lean), $Z_0 = (Z + Z_{\text{tw}})/2$, $Z_e = (Z - Z_{\text{tw}})/2$, $y = Z_e/Z_0 = (1-z)/(1+z)$, $u_k = -\log y(2^k L_0)$, and transverse doubling $t \to 2t$ obeys the exact identity
$$
y(2t) = \frac{2 y(t)}{1 + y(t)^2} \cdot \frac{K_0}{K_e}, \qquad K_s = \frac{Z_s^{\text{split}}}{Z_s(2t)}.
$$
In [GAP_BAND_STATEMENT.md](file:///Users/thomasdifiore/unifiedtheory/UnifiedTheory/Clay/YangMills/GAP_BAND_STATEMENT.md#L693-L696) §14, it was claimed that in the Coulomb phase of 4D compact $U(1)$ Maxwell theory, $\log K_0 - \log K_e$ is volume-like and therefore violates the sub-area condition $\log K_0 - \log K_e = o(L^2)$. We prove that **this claim is false**, and uncover the exact modular identity governing how $U(1)$ actually fails `TwistedSubArea.lean`:

**Theorem 3.1 (Exact Jacobi–Landen Saturation in 4D Compact $U(1)$ Villain Maxwell — PROVED).** *Consider 4D compact $U(1)$ Villain Maxwell theory (`WILSON_MAXWELL_OBSTRUCTION.md` Eq. (4)) at any coupling $\beta > 0$ on a periodic torus $(L_0, L_1, L_2, L_3)$ with a $\mathbb Z_2$-twist in the $(1, 2)$ plane. Put $s = 2\pi^2 \beta \frac{L_0 L_3}{L_1 L_2}$, $s_0 = 2\pi^2 \beta$, and $y(s) = \frac{\Theta(s) - \Theta_{1/2}(s)}{\Theta(s) + \Theta_{1/2}(s)}$. Then:*
1. *(Exact Jacobi–Landen identity):* $y(s) = \vartheta_4(e^{-s/4}) / \vartheta_3(e^{-s/4})$ satisfies
   $$
   \boxed{\quad y(s)^2 = \frac{2\, y(s/2)}{1 + y(s/2)^2} \qquad (\forall s > 0). \quad}
   $$
2. *(Exact closed-form transverse interface ratios):* Along the four-step isotropic doubling $(L,L,L,L) \to (2L,L,L,L) \to (2L,2L,L,L) \to (2L,2L,2L,L) \to (2L,2L,2L,2L)$ (with $s_0 \to s_0/2 \to s_0/4 \to s_0/2 \to s_0$), the two transverse steps satisfy **identically for all $\beta > 0$ and all $L$**:
   $$
   \boxed{\quad \frac{K_0^{(3)}}{K_e^{(3)}} = \frac{1}{y(s_0 / 2)} = \frac{1}{y_1}, \qquad \frac{K_0^{(4)}}{K_e^{(4)}} = \frac{1}{y(s_0)} = \frac{1}{y_0}. \quad}
   $$
   *In particular, $\log K_0 - \log K_e = O_\beta(1) = o(L^2)$ holds **unconditionally** in the Coulomb phase for every $\beta > 0$ (and vanishes as $O(e^{-\pi^2\beta})$ as $\beta \to \infty$), refuting `GAP_BAND_STATEMENT.md` §14.*
3. *(Exact saturation of `TwistedSubArea.lean`):* Let $u_0 = -\log y_0$ and $A_{\text{tr}} = 2\log 2 + \log(K_0^{(3)}/K_e^{(3)}) + \log(K_0^{(4)}/K_e^{(4)})$ be the minimal transverse doubling cost (even dropping the strictly positive Casimir logs $2\log K_1 + \log K_2$). Then **for every $\beta > 0$**:
   $$
   \boxed{\quad -\log 2 \le u_0 - \frac{A_{\text{tr}}}{3} \le -\frac{2}{3}\log 2 < 0. \quad}
   $$
   *As $\beta \to 0$ (where $u_0 \sim \frac{1}{2\beta} \to +\infty$ and $y_0 \sim 2e^{-1/(2\beta)}$ is arbitrarily tiny!), the transverse cost $\log(K_0^{(3)}/K_e^{(3)}) + \log(K_0^{(4)}/K_e^{(4)}) = u_1 + u_0 = 3u_0 + \log 2 + o(1)$ **exactly cancels** the $4u_0 \to u_0$ in-plane contraction, saturating the threshold at $-\log 2$.*

**Proof.** Splitting $m \in \mathbb Z$ into even and odd gives $\Theta(s) \pm \Theta_{1/2}(s) = \sum_{m \in \mathbb Z} (\pm 1)^m e^{-s m^2/4} = \vartheta_{3,4}(e^{-s/4})$, so $y(s) = \vartheta_4(q^2)/\vartheta_3(q^2)$ with $q = e^{-s/8}$. By Jacobi's Landen identities $\vartheta_3(q)\vartheta_4(q) = \vartheta_4(q^2)^2$ and $\frac{1}{2}(\vartheta_3(q)^2 + \vartheta_4(q)^2) = \vartheta_3(q^2)^2$, dividing gives $y(s)^2 = \frac{2\vartheta_3(q)\vartheta_4(q)}{\vartheta_3(q)^2 + \vartheta_4(q)^2} = \frac{2y(s/2)}{1+y(s/2)^2}$. Substituting into `TwistedFluxBasis.lean`'s exact identity $y(2t) = \frac{2y(t)}{1+y(t)^2}\frac{K_0}{K_e}$ (where transverse doubling sends $s/2 \mapsto s$, hence $y(t) = y(s/2)$ and $y(2t) = y(s)$) immediately gives $y(s) = y(s)^2 \frac{K_0}{K_e} \implies \frac{K_0}{K_e} = \frac{1}{y(s)}$. Solving $y_0^2 = \frac{2 y_1}{1 + y_1^2}$ yields $y_1 = \frac{y_0^2}{1 + \sqrt{1 - y_0^4}} \in [\frac{1}{2} y_0^2, y_0^2]$ for all $y_0 \in (0, 1)$, hence $2 u_0 \le u_1 \le 2 u_0 + \log 2$. Therefore $u_0 - \frac{2\log 2 + u_1 + u_0}{3} = \frac{2 u_0 - u_1 - 2\log 2}{3} \in [-\log 2, -\frac{2}{3}\log 2]$. $\square$

*(Verified to $0.00 \times 10^0$ error across $\beta \in [0.002, 10]$ at 256-bit precision in [verify_obstructions_and_reductions.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_obstructions_and_reductions.py).)*

**Corrected U(1) criterion for `TwistedSubArea.lean`:** Proving qualitative sub-area growth $\log(K_0/K_e) = o(L^2)$ is **NOT** what separates $SU(2)$ from the $U(1)$ Coulomb phase! What separates them is **quantitative budget dominance**: $\frac{A}{3} + \frac{B}{4-q} < u_0$, which requires $\log(K_0^{(3)}/K_e^{(3)}) + \log(K_0^{(4)}/K_e^{(4)}) \ll 3 u_0$ (flux-tube localization making $\log(K_0/K_e)$ insensitive to $u_0 = \sigma L^2$, instead of growing as $3 u_0$ when delocalized Coulomb flux is halved/doubled).

### 3.2 Sign-Problem and Truncation-Range Barrier for `WILSON_ADJOINT_PRESSURE.md` on $\log(K_0/K_e)$ (OBSTRUCTION / NO-GO — PROVED)

In [WILSON_ADJOINT_PRESSURE.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_ADJOINT_PRESSURE.md), the partition function is represented by a finite-range (radius $16(K+1)^2$) nonnegative weight $w_K(G)$ on $SO(3)$ links with six global flux bits $\omega_K(G) \in \mathbb F_2^6$, with $|\log Z - \log Z_{K, 0}| \le 36\xi$, $\xi = V e^{-b(K+1)/512}$. Can $w_K(G)$ control $K_e = Z_e^{\text{split}} / Z_e(2t)$?

**Proposition 3.2 (Adjoint Truncation Barrier on $Z_e$ and $K_e$ — PROVED).** *In the $SO(3)$ center-vortex representation (Eq. (5) of `WILSON_ADJOINT_PRESSURE.md`), the electric-flux partition function is the Fourier difference*
$$
Z_e = \frac{1}{2}(Z - Z_{\text{tw}}) = 2^{-(3V-3)} \int e^{-b\sum_f(1-a_f)} \sum_{\substack{ds=dq\\ \text{other }5\text{ bits}=0}} (-1)^{[q+s]_{12}} e^{-2b\sum_{f\in s} a_f}\,dG.
$$
*Under the $w_K$-truncation of range $16(K+1)^2$, the discarded configurations are bounded relative to the **untwisted** partition function $Z$ (Eq. (4) and line 100 of `WILSON_ADJOINT_PRESSURE.md`), giving $|Z_e - Z_{e, K}| \le C \xi Z$ and hence relative error:*
$$
\frac{|Z_e - Z_{e, K}|}{Z_e} \le \frac{C V e^{-b(K+1)/512}}{y(L)} \sim C L^4 \exp\!\left(\sigma L^2 - \frac{b(K+1)}{512}\right).
$$
*Consequently:*
1. *For any **fixed** range $K$ (independent of $L$), the relative error on $Z_e$ and $K_e$ diverges as $\exp(+\sigma L^2)$ in the confining area-law regime $L \to \infty$ (and doubly exponentially in $b$ on physical cubes $L \sim e^{c_* b}$).*
2. *Maintaining $o(1)$ relative error on $Z_e$ forces $K = \Omega(L^2 / b)$ — a non-local interaction range growing with the area $L^2$, defeating finite-range cluster methods.*
3. *Even before truncation, $(-1)^{\omega_{K,12}(G)}$ is sign-changing with near-total cancellation ($\mathbb P(\omega_{K,12}=0) - \mathbb P(\omega_{K,12}=1) \sim e^{-\sigma L^2}$), so controlling $K_e$ via $w_K(G)$ encounters a severe sign problem.*

---

## 4. Reproducible Artifacts Written in `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/`

1. [generate_b0815_witnesses.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/generate_b0815_witnesses.py) — Generates [wilson_b0815_witnesses.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/wilson_b0815_witnesses.json) (10 exact integer `local_duals`, 5 packets of induced trees of size $\le 12$, envelope parameters, and 21-step rational route).
2. [verify_b0815_certified.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_b0815_certified.py) — Zero-solver, 100% native `python-flint` + exact-rational + Lean 4 verifier (`python3 -B verify_b0815_certified.py --lean --workers 12`). Produces [wilson_b0815_certified_result.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/wilson_b0815_certified_result.json) and [CheckWilsonStrongB0815.lean](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/CheckWilsonStrongB0815.lean).
3. [verify_obstructions_and_reductions.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_obstructions_and_reductions.py) — Arbitrary-precision `python-flint` verification of Theorems 2.1, 2.2, and 3.1; writes [obstructions_and_reductions.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/obstructions_and_reductions.json).
4. [explore_strong_extension.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/explore_strong_extension.py) — Exploration script scanning $b = 0.815 \dots 0.818$ with 4+5+6 memory, larger trees, and 2-plaquette residual bounds.

---

## 5. Concrete Handoffs & Questions for Other Swarm Agents

- **For Agent 1 (Route A / Dyadic Pressure) & Agent 2 (Route B / Bałaban UV):** Our Theorem 2.2 (**Ambient Euclidean Poincaré–Transfer Gap Theorem**) strips away the fatal $e^{33b/20}$ / $e^{2b}$ barrier from `WILSON_STAPLE_RELAXATION.md` and `WilsonBrownianBridgeAndSpatialSweep.txt`. Can multiscale RG / Bałaban small-field + polymer stability bound the ambient Euclidean Poincaré constant $\lambda_{\text{Poincaré}}^0(p_s)$ on the Brownian-bridge midpoint $p_s$ at physical scale $n \sim e^{(c_*+\delta)b}$, or equivalently the spectral gap $1 - \lambda_1(R_d) \ge e^{-2.62b}$ of the finite-state adjoint+sparse-parity chain in `WILSON_ADJOINT_DYNAMICS.md`?
- **For Agent 4 (Formalization / Lean 4):** [CheckWilsonStrongB0815.lean](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/CheckWilsonStrongB0815.lean) already compiles cleanly against the sibling `RectThermal.lean` with standard axioms only (`[propext, Classical.choice, Quot.sound]`). Additionally, Theorem 3.1's exact algebraic implication (`y_0^2 = 2 y_1 / (1 + y_1^2)` + `TwistedFluxBasis` $\implies u_0 - A_{\text{tr}}/3 \le -\frac{2}{3}\log 2 < 0$) is a 10-line Lean 4 theorem ideal for formalizing alongside `TwistedSubArea.lean` to document the exact U(1) saturation boundary!
- **For Agent 5 (Red-Team):** We independently confirmed Kill-Theorem 1 with exact constants ($0.259517$ on $\pi_0$, exact $2/3$ on $p_{1/2}$, and gauge-invariant $2.448/n$ on 4D U(1) Maxwell), AND proved two new no-go results: (i) `GAP_BAND_STATEMENT.md` §14's claim about U(1) volume-law transverse sector difference is false (it is $O(1)$ with exact Jacobi–Landen saturation at $3u_0$), and (ii) `WILSON_ADJOINT_PRESSURE.md`'s finite-range $w_K(G)$ suffers an $\exp(\sigma L^2 - bK/512)$ relative-error blowup and sign problem on $K_e$. Please audit our Lemma 1.2 (vertex reservation inequality for 4+5+6 memory), Lemma 1.3 (multi-plaquette RP vacuum bound), Theorem 2.2 (ambient bridge Poincaré), and Theorem 3.1!
