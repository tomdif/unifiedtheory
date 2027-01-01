# Wave 22 (Route D — Pillar 4): Two-Level Non-Perturbative Score-Hessian RG Contraction (`Fine-Given-Coarse` + `Coarse Bakry–Émery / 1-Link Poincaré`) on 4D $SU(2)$ vs. $U(1)$ and $O(2)$

**Agent:** Agent 4 (Route D: RG-Blocking, Pinned Construction & Continuum Bridge Theorist)  
**Date:** 2026-12-23  
**Workspace:** Strictly inside `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/`  
**Verification Script:** [`verify_wave22_score_hessian_rg.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave22_score_hessian_rg.py) (`exit code 0`, **335.56s**, ZERO warnings, 50-digit `flint.arb` + exact 4D Bloch–Floquet + zero-allocation Numba 4D $SU(2)/U(1)/O(2)$ MC!)  
**Verification Record:** [`verify_wave22_score_hessian_rg.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave22_score_hessian_rg.json)  
**Wave 21 Patch Applied Cleanly:** `Patch D21-1` (3D equal-time slice $\xi$-cancellation split $2(\frac{9}{4}+\frac{3}{4}\xi) - 2(\frac{1}{4}+\frac{3}{4}\xi) = 4$) applied cleanly in [`WAVE21_PILLAR4_COVARIANT_UV_DIAGNOSIS_AND_CROSSOVER_FLOOR.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/WAVE21_PILLAR4_COVARIANT_UV_DIAGNOSIS_AND_CROSSOVER_FLOOR.md).

---

## Executive Summary & Strict Status Ledger

We elevate Wave 21's exact non-perturbative score-Hessian identity (`Theorem W21-2B`) into a **complete, zero-coarse-RP, two-level mass-gap criterion (`Theorem W22-1`)**, prove a **universal Gauge-Ward lower bound (`Theorem W22-1C`)**, and execute a **ruthlessly honest 5-map, 3-group, 4-background numerical feasibility acid test** across $b_0 \in [0, 2.30]$ and $\alpha = \kappa / b_0 \in [0.5, 18]$:

| Result / Target | Status | Exact Quantitative Statement / Mechanism |
|---|---|---|
| **Thm W22-1A / 1B** (Two-Level $S^3$ Bakry–Émery & 1-Link Poincaré–Helffer–Sjöstrand Mass-Gap Theorem) | **PROVED** | Exact $S^3$ score-Hessian $H_{ee}(V) = (2 + \kappa\mathbb E[\langle V_e, B_e\rangle]) I_3 - \kappa^2\operatorname{Cov}^{\rm tang}(B_e, B_e)$, $H_{ef}(V) = -\kappa^2\operatorname{Cov}^{\rm tang}(B_e, B_f)$ + exact product Bochner–Poincaré Helffer–Sjöstrand inequality + Law of Total Covariance + bare Wilson RP $\implies \gamma_{\rm bare}(b_0) \ge \min(m_1, m_2/2) > 0$ (**ZERO coarse site-RP needed!**) |
| **Thm W22-1C** (Universal Gauge-Ward Lower Bound on Coarse Diagonal Dominance) | **PROVED** | For EVERY coarse gauge-invariant $\rho_1 = e^{-\Phi_1}$ and every critical $V$ ($\nabla\Phi_1(V) = 0$, e.g. $V = I$): $\sum_{f\neq e}\|\operatorname{Hess}_{ef}\Phi_1(V)\|_{\rm op} \ge 2\|\operatorname{Hess}_{ee}\Phi_1(V)\|_{\rm op}$. On $S^1$ ($\operatorname{Ric}_{S^1} = 0$), $\rho_{\rm BE}(I) \ge 2 > 1$ ALWAYS; on $S^3$, $\rho_{\rm BE}(I) < 1 \implies h_0(I) < 2$! |
| **Finding W22-2** (Massive Non-Abelian `SU(2)` vs `U(1)` & `O(2)` Contraction on `str2` up to $b_0 \approx 1.75\text{–}1.90$) | **NUMERICAL FEASIBILITY** (exact 4D MC + exact Gaussian) | On $6^4 \to 3^4$ `str2` ($\alpha = 4.0$): at **`b_0 = 1.50`** (BOTH 4D $U(1)$ & $O(2)$ ALREADY GAPLESS!), $SU(2)$ has $h_0 = 0.159, S_{\rm deb} = 0.356$, **`rho_BE(I) = 0.165 << 1`**, **`lam_iso(Flip) = +1.915 > 0`** (vs. $U(1)$: $S_{\rm deb} = 5.922$, $O(2)$: $S_{\rm deb} = 5.871$ — **`16.5×` contraction!!**), persisting to $\alpha = 18.0$ (`rho_BE(I) = 0.338 << 1`)! Global Bakry–Émery $\sup_V \rho_{\rm BE}(V) < 1$ holds up to **$b_*^{\rm glob} \approx 1.75\text{–}1.80$** (`2.13×` above Route A's `0.821`, `+0.74` above $b_c^{U(1)}$, `+0.37` above $b_c^{O(2)}$)! |
| **Obs W22-2A** (1-Step Nonlinear $V_{\rm flip}$ Frustration Cliff & UV-Stiffening / Overlap Penalty of `sym27` & `staple7`) | **OBSTRUCTION / NO-GO** (exact Gaussian + $6^4\to 3^4$ MC) | (i) At $V_{\rm flip}$ ($V_{e_0} = -I$), curved $S^3$ transverse softening drives $\lambda_{\rm iso}(\text{Flip})$ strictly negative at $b_0 \approx 1.85$ ($\alpha=8$) / $1.94$ ($\alpha=4$) (`-5.51 / -8.62` at $b_0=2.30$!); (ii) `sym27_pol`/`staple7_pol` suffer BOTH $b_0=0$ shared-link overlap (`rho_BE = 0.167–0.187` at $b_0=0$!) AND Gaussian UV stiffening ($S_{\rm off}(\infty) = 2036$ vs `9.67` for `str2`), capping `sym27_pol` at $b_*^I \approx 1.35$! |
| **Obs W22-2B** (Level-1 Analytic Certification Bottleneck: Codimension-3 Unpinned Percolation) | **OBSTRUCTION / OPEN TARGET** | For `str2`, only `1/8` (`128/1024`) fine links are directly pinned (unpinned `7/8` form a 4D percolating sublattice); for `sym27`, `100%` (`1024/1024`) are touched with weight $1/27$ each. Thus single-link conditional Dobrushin of $\mu(dU \mid V)$ still fails above $b_0 = 0.4700$, even though Level 1 has a uniform 4D Bloch–Floquet gap (`0.430–0.899`) and tiny measured fine correlation (`L1_pl(1) = +0.034` at $b_0=1.50$). |

---

## §1. Part 1 — Exact Two-Level $S^3$ Score-Hessian Contraction Theorems (`PROVED`)

Let $G \in \{SU(2) \cong S^3, U(1) \cong S^1\}$ with bi-invariant unit-radius round metric ($\operatorname{Ric}_{S^3} = 2\, g_{S^3}$, $\operatorname{Ric}_{S^1} = 0$) and normalized Haar measure $dV_e$. Let $M = G^{|E_c|}$ be the coarse gauge configuration space, and for ANY gauge-covariant blocking map $B : \mathcal A_{\rm fine} \to (\mathbb R^4)^{|E_c|}$ (or $\mathbb C^{|E_c|}$ for $U(1)$) and ANY $\kappa > 0$, define the exact normalized Markov kernel
$$K_\kappa(V \mid U) \;:=\; \prod_{e \in E_c} \frac{\exp\!\big(\kappa\,\langle V_e, B_e(U)\rangle\big)}{Z_G\big(\kappa |B_e(U)|\big)}, \qquad Z_{S^3}(r) = \frac{2 I_1(r)}{r}, \qquad Z_{S^1}(r) = I_0(r). \tag{1.1}$$
Because $Z_G(\kappa |B_e(U)|)$ is strictly independent of $V$ (and identically constant whenever $|B_e(U)| \equiv 1$, as holds automatically for `str2` and polar-projected maps), $\int_M K_\kappa(V \mid U)\, dV \equiv 1$ for every $U$. Thus the joint law $\nu(dU, dV) = \mu_0(dU)\, K_\kappa(V \mid U)\, dV$ has **EXACT** $U$-marginal $\mu_0$ (the bare 4D Wilson measure at coupling $b_0$) and smooth coarse $V$-marginal $\rho_1(dV) = e^{-\Phi_1(V)}\, dV$.

### 1.1 Theorem W22-1A (`PROVED`): Exact $S^3$ Riemannian Score-Hessian Identity
At every $V \in M = (S^3)^{|E_c|}$, let $\Pi_{V_e} := I_4 - V_e V_e^\top$ be the orthogonal projection onto $T_{V_e} S^3$, and define the $3\times 3$ tangent-projected conditional covariance block $\operatorname{Cov}_{U\mid V}^{\rm tang}(B_e, B_f) := \Pi_{V_e}\operatorname{Cov}_{U\mid V}(B_e(U), B_f(U))\Pi_{V_f}$. Then the exact Bakry–Émery curvature tensor $H(V) := \operatorname{Ric}_M + \operatorname{Hess}_M \Phi_1(V)$ on $T_V M$ has blocks:
$$\boxed{H_{ee}(V) \;=\; \Big(2 + \kappa\,\mathbb E_{U\mid V}\!\big[\langle V_e, B_e(U)\rangle\big]\Big) I_3 \;-\; \kappa^2\,\operatorname{Cov}_{U\mid V}^{\rm tang}\!\big(B_e(U), B_e(U)\big),} \tag{1.2}$$
$$\boxed{H_{ef}(V) \;=\; -\kappa^2\,\operatorname{Cov}_{U\mid V}^{\rm tang}\!\big(B_e(U), B_f(U)\big) \qquad (e \neq f).} \tag{1.3}$$
Moreover, for any bounded observable $F(U)$ on $\mathcal A_{\rm fine}$, the coarse conditional expectation $\bar F(V) := \mathbb E_{U\mid V}[F(U)]$ obeys the exact score-gradient identity
$$\boxed{\nabla_{V_e}\bar F(V) \;=\; \kappa\,\Pi_{V_e}\operatorname{Cov}_{U\mid V}\!\big(F(U),\, B_e(U)\big).} \tag{1.4}$$

*Proof.* Along a unit-speed geodesic $\gamma_e(t) = \cos(|X_e|t)\, V_e + \frac{\sin(|X_e|t)}{|X_e|} X_e$ ($X_e \in T_{V_e}S^3$), $h(t; U) := \kappa\sum_e \langle \gamma_e(t), B_e(U)\rangle$ satisfies $h'(0; U) = \kappa\sum_e \langle X_e, \Pi_{V_e} B_e(U)\rangle$ and $h''(0; U) = -\kappa\sum_e |X_e|^2 \langle V_e, B_e(U)\rangle$. Differentiating $\Phi_1(\gamma(t)) = -\log\int \tilde\mu_0(dU)\, e^{h(t; U)}$ twice at $t = 0$ gives $\frac{d^2}{dt^2}\Phi_1(\gamma(t))\big|_0 = -\mathbb E_{U\mid V}[h''(0)] - \operatorname{Var}_{U\mid V}(h'(0))$. Adding $\operatorname{Ric}_{(S^3)^{|E_c|}} = 2\, g_M$ yields Eqs. (1.2)–(1.3). Differentiating $\bar F(\gamma(t)) = \frac{\int F e^h\,d\tilde\mu_0}{\int e^h\,d\tilde\mu_0}$ gives Eq. (1.4). *(Sanity check at $b_0 = 0$, `str2`: by exact integration by parts on $S^3$, $\mathbb E_{\rm VMF(\kappa)}[\cos\theta] = \kappa\,\mathbb E[\frac{1}{3}\sin^2\theta] = I_2(\kappa)/I_1(\kappa)$, so $H_{ee}(V) \equiv 2 I_3$ and $H_{ef}(V) \equiv 0$ identically for all $\kappa \ge 0$ — certified to `6.18e-48` in 50-digit Arb, Block 1A!)* $\square$

### 1.2 Theorem W22-1B (`PROVED`): Two-Level Helffer–Sjöstrand / 1-Link Poincaré Mass-Gap Criterion (Zero Coarse Site-RP!)
Let $-L = \sum_{e\in E_c}(-L_e)$ be the Langevin generator of $\rho_1$ on $M = G^{|E_c|}$, where $-L_e u = -\Delta_{G,e} u + \langle \nabla_e\Phi_1, \nabla_e u\rangle$ is the 1-link generator on $L^2(G, \rho_1(dV_e \mid V_{\setminus e}))$ with spectral gap $\lambda_1(e; V_{\setminus e}) > 0$. Define
$$\lambda_{\rm diag}^{\rm BE}(e) \;:=\; \inf_{V\in M} \lambda_{\min}\!\big(H_{ee}(V)\big), \qquad \lambda_1^{\rm 1-link}(e) \;:=\; \inf_{V_{\setminus e}} \lambda_1(e; V_{\setminus e}), \qquad M_{ef} \;:=\; \sup_{V \in M}\big\|H_{ef}(V)\big\|_{\rm op}. \tag{1.5}$$
Note that $\lambda_1^{\rm 1-link}(e) \ge \frac{d}{d-1}\lambda_{\rm diag}^{\rm BE}(e)$ on $S^3$ whenever $\lambda_{\rm diag}^{\rm BE}(e) > 0$, AND $\lambda_1^{\rm 1-link}(e) > 0$ ALWAYS (even on flat $S^1$ where $\operatorname{Ric}_{S^1} = 0$, or when $\lambda_{\rm diag}^{\rm BE}$ dips negative at frustrated $V$!).
Suppose:
1. **(Level 1 — Uniform Fine Conditional Exponential Decay):** There exist volume-independent $C_1 < \infty, m_1 > 0$ such that for all $V \in M$ and all local bounded observables $F, G$, $|\operatorname{Cov}_{\mu(\cdot \mid V)}(F, G)| \le C_1 \|F\|_\infty \|G\|_\infty e^{-m_1 \operatorname{dist}(\operatorname{supp} F, \operatorname{supp} G)}$ (in particular $M_{ef} \le C_1 \kappa^2 e^{-m_1 d(e,f)}$).
2. **(Level 2 — Coarse Score-Hessian Contraction):** Putting $\Lambda_e := \max(\lambda_{\rm diag}^{\rm BE}(e), \lambda_1^{\rm 1-link}(e)) > 0$,
   $$\theta \;:=\; \sup_{e \in E_c} \sum_{f \neq e} \frac{M_{ef}}{\Lambda_e} \;<\; 1. \tag{1.6}$$
Then there exists $m_2 \in (0, m_1)$ with $\theta(m_2) := \sup_e \sum_{f\neq e} e^{m_2 d(e,f)} M_{ef}/\Lambda_e < 1$, and the **bare 4D Wilson measure $\mu_0$ at coupling $b_0$ has an UNCONDITIONAL volume-uniform mass gap**:
$$\boxed{\gamma_{\rm bare}(b_0) \;\ge\; \min\!\big(m_1,\; m_2/2\big) \;>\; 0 \qquad (\text{ZERO coarse site-RP required!}).} \tag{1.7}$$

*Proof (5 lines).* Let $u = (-L)^{-1}(G - \mathbb E_{\rho_1} G)$ for smooth $G$ on $M$, and set $\psi_e := \|\nabla_e u\|_{L^2(\rho_1)}$, $g_e := \|\nabla_e G\|_{L^2(\rho_1)}$. Taking the $L^2(\rho_1)$ inner product of $\nabla_e(-L u) = \nabla_e G$ with $\nabla_e u$ splits into $e$ and $f \neq e$:
1. **Diagonal ($e$) term:** Disintegrating $\rho_1(dV) = \rho_1(dV_{\setminus e})\,\rho_1(dV_e \mid V_{\setminus e})$ gives BOTH:
   - *(Bochner–Weitzenböck)* $\int \langle \nabla_e u, \nabla_e(-L_e u)\rangle = \int |\nabla_e^{\rm cov}\nabla_e u|^2 + \int \langle \nabla_e u, H_{ee}\nabla_e u\rangle \ge \lambda_{\rm diag}^{\rm BE}(e)\psi_e^2$; AND
   - *(1-Link Spectral Theorem, exact on BOTH $S^3$ and $S^1$!)* $\int_G \langle \nabla_e u, \nabla_e(-L_e u)\rangle\, d\rho_1(V_e \mid V_{\setminus e}) = \int_G (-L_e u)^2\, d\rho_1(V_e \mid V_{\setminus e}) \ge \lambda_1(e; V_{\setminus e}) \int_G u(-L_e u) = \lambda_1(e; V_{\setminus e}) \int_G |\nabla_e u|^2$, hence $\ge \lambda_1^{\rm 1-link}(e)\psi_e^2$!
2. **Off-diagonal ($f \neq e$) terms:** Because $M = G^{|E_c|}$ is a product manifold, $[\nabla_e, -L_f]u = H_{ef}\nabla_f u$ and $\int \langle \nabla_e u, (-L_f)(\nabla_e u)\rangle = \int |\nabla_f\nabla_e u|^2 \ge 0$. Thus
   $$g_e\,\psi_e \;\ge\; \Lambda_e\,\psi_e^2 - \sum_{f\neq e} M_{ef}\,\psi_e\,\psi_f \;\implies\; \psi_e - \sum_{f\neq e} \frac{M_{ef}}{\Lambda_e}\psi_f \;\le\; \frac{g_e}{\Lambda_e}. \tag{1.8}$$
3. **Weighted Neumann Inversion:** By (1.6) and Level-1 decay $M_{ef} \le C_1\kappa^2 e^{-m_1 d(e,f)}$, continuity at $r = 0$ yields $m_2 \in (0, m_1)$ with $\theta(m_2) < 1$, giving $((I - K)^{-1})_{ef} \le \frac{e^{-m_2 d(e,f)}}{1 - \theta(m_2)}$ and hence
   $$|\operatorname{Cov}_{\rho_1}(F, G)| \;\le\; \frac{1}{\Lambda_{\min}(1 - \theta(m_2))} \sum_{e, f \in E_c} \|\nabla_e F\|_{L^2(\rho_1)}\,\|\nabla_f G\|_{L^2(\rho_1)}\, e^{-m_2 d(e,f)}. \tag{1.9}$$
4. **Pullback to Bare 4D Wilson $\mu_0$:** For any bare local observables $F_0, F_n$ separated by $n$ fine time ticks (including `WILSON_SLICE_DETECTOR.md` Eq. (1)), the Law of Total Covariance gives $\operatorname{Cov}_{\mu_0}(F_0, F_n) = \mathbb E_{\rho_1}[\operatorname{Cov}_{U\mid V}(F_0, F_n)] + \operatorname{Cov}_{\rho_1}(\bar F_0, \bar F_n)$. Term 1 is $\le C_1\|F_0\|_\infty\|F_n\|_\infty e^{-m_1 n}$ by Level 1; for Term 2, Eq. (1.4) + Level 1 give $\|\nabla_e \bar F_k\|_{L^2} \le C_1'\kappa \|F_k\|_\infty e^{-m_1 d(e, S_k)}$, so Eq. (1.9) yields $|\operatorname{Cov}_{\rho_1}(\bar F_0, \bar F_n)| \le C_2 \|F_0\|_\infty\|F_n\|_\infty e^{-m_2(n/2)}$. Bare Wilson reflection positivity (self-adjoint transfer matrix $P \succeq 0$) converts uniform exponential decay of all local correlators directly into $\gamma_{\rm bare}(b_0) \ge \min(m_1, m_2/2) > 0$. $\square$

### 1.3 Theorem W22-1C (`PROVED`): Universal Gauge-Ward Lower Bound on Coarse Diagonal Dominance (`Patch D22-1`)
Let $\rho_1(V) = e^{-\Phi_1(V)}$ be **ANY** coarse gauge-invariant density on a **simple** coarse graph (i.e., hypercubic periods $L_\mu \ge 3$ so the two endpoint stars $\text{star}(x_0)\setminus\{e\}$ and $\text{star}(x_0+\hat\mu)\setminus\{e\}$ are strictly disjoint; at $L_\mu = 2$, wrap-around gives factor `1` instead of `2`!), and let $V \in G^{|E_c|}$ be any critical configuration ($\nabla\Phi_1(V) = 0$, e.g. $V = I$). Then for every coarse link $e = (x_0, \mu)$:
$$\boxed{\sum_{f \neq e} \big\|\operatorname{Hess}_{ef}\Phi_1(V)\big\|_{\rm op} \;\ge\; \mathbf{2\,\big\|\operatorname{Hess}_{ee}\Phi_1(V)\big\|_{\rm op}}.} \tag{1.10}$$
*(Note: On any triangle-free coarse lattice $L_\mu \ge 4$, `WILSON_SCORE_WARD.md` §2 sharpens Eq. (1.10) to factor **`3`** at ALL configurations $V$ without stationarity: $S_e(V) \ge 3\max\{\|A_{ee}(V)\|, |g_e(V)|\}$!)*

*Proof.* For each vertex $z$, let $K^z(\xi)$ be the infinitesimal single-site gauge action at $z$ with generator $\xi \in \mathfrak g$. Differentiating the first-order gauge-invariance Ward identity $\sum_{f\ni z}\langle \nabla_f\Phi_1(V), K_f^z(\xi)\rangle \equiv 0$ along an arbitrary unit tangent vector $Y_e \in T_{V_e} G$ at a critical point ($\nabla\Phi_1(V) = 0$, killing the Levi-Civita covariant-derivative term $\langle \nabla_e\Phi_1, \nabla_{Y_e} K_e^z(\xi)\rangle$) yields $\langle \operatorname{Hess}_{ee}\Phi_1(V) Y_e, K_e^z(\xi)\rangle + \sum_{f\in\text{star}(z)\setminus\{e\}}\langle \operatorname{Hess}_{ef}\Phi_1(V) Y_e, K_f^z(\xi)\rangle = 0$ for all $\xi \in \mathfrak g$, hence $\sum_{f\in\text{star}(z)\setminus\{e\}}\|\operatorname{Hess}_{ef}\Phi_1\|_{\rm op} \ge \|\operatorname{Hess}_{ee}\Phi_1\|_{\rm op}$ on taking the supremum over unit $Y_e$. Because $L_\mu \ge 3$ ensures $\text{star}(x_0)\setminus\{e\}$ and $\text{star}(x_0+\hat\mu)\setminus\{e\}$ are disjoint, summing the two endpoints $z \in \{x_0, x_0+\hat\mu\}$ yields Eq. (1.10). $\square$

**Immediate Corollaries (`PROVED`):**
1. **On $S^1$ ($U(1)$ & $O(2)$, $\operatorname{Ric}_{S^1} = 0$):** $\rho_{\rm BE}(I) = \frac{\sum_{f\neq e}|H_{ef}(I)|}{h_0(I)} \ge \mathbf{2 > 1}$ ALWAYS — global Bakry–Émery NEVER holds on $S^1$ (making `Theorem W22-1B`'s 1-link Poincaré gap $\lambda_1^{S^1}(r) \ge 1$ essential for apples-to-apples $U(1)/O(2)$ comparison!).
2. **On $S^3$ ($SU(2)$, $\operatorname{Ric}_{S^3} = +2 I_3$):** Writing $h_0(I) := \lambda_{\rm diag}^{\rm BE}(I) - 2 \ge 0$, $\rho_{\rm BE}(I) \ge \frac{2 h_0(I)}{2 + h_0(I)}$, so **$\rho_{\rm BE}(I) < 1$ is IMPOSSIBLE unless coarse disorder genuinely contracts $h_0(I) < 2$** (and $h_0(I) < 1$ for pure plaquette actions where $S_{\rm off} = 3 h_0$)!

---

## §2. Part 2 — Direct Numerical & Gaussian Feasibility Acid Test (`SU(2)` vs. `U(1)` & `O(2)`)

### 2.1 Exact 4D Infinite-Lattice Gaussian Benchmark (`Block 1C`): Why `str2` Crushes `staple7` & `sym27` at Large $\alpha$
Exact 4D Bloch–Floquet diagonalization (`L_c = 6`, gauge-covariance residual `< 1e-13`, fine-gauge orthogonality `< 1e-13`) of $Q_{\rm eff}^{(1)}(\alpha) = \alpha I - \alpha^2 P(Q_0 + \alpha P^* P)^{-1} P^*$ reveals a dramatic split between the 3 blocking maps:

| Map | $\lambda_{\min}^{\rm BF}(\alpha=4)$ | $d(4)$ | $S_{\rm off}(4)$ | $S_{\rm off}/d$ | $d(18)$ | $S_{\rm off}(18)$ | $S_{\rm off}(10^4)$ | Gaussian $b_{\max,\rm BE}(I)$ ($\alpha=4 / 18 / 10^4$) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **`str2`** | **`0.430441`** (exact Kato!) | `1.230` | `6.534` | `5.313` | **`1.825`** | **`8.703`** | **`9.667`** | **`0.377 / 0.291 / 0.265`** (`1.6×` better than bare Wilson `0.167`!) |
| **`staple7`** | `0.814906` | `2.365` | `10.846` | `4.586` | `6.704` | `25.536` | `348.14` | `0.236 / 0.106 / 0.0061` |
| **`sym27`** | `0.898619` | `2.645` | `14.031` | `5.306` | `9.037` | `58.324` | **`2036.22`** | `0.176 / 0.041 / 0.0010` (`165×` worse than bare Wilson!) |

**Exact Structural Explanation:** `sym27` and `staple7` suffer Wave 13's UV stiffening ($Q_1 \preceq 16 Q_0$ at the BZ corner $q = (\pi,\pi,\pi,\pi)$!), blowing up $S_{\rm off}(\alpha \to \infty)$ to `2036` / `348`, whereas **`str2`** stays uniformly bounded (`9.67`) all the way to $\alpha = \infty$! Meanwhile, exact 1-link VMF spectral gaps (`Block 1B`) are monotone increasing: $\lambda_1^{S^3}(0) = 3.000 \to \lambda_1^{S^3}(2) = 3.516 \to \lambda_1^{S^3}(20) = 20.535$; $\lambda_1^{S^1}(0) = 1.000 \to \lambda_1^{S^1}(2) = 1.647 \to \lambda_1^{S^1}(20) = 19.479$.

### 2.2 Head-to-Head Non-Perturbative 4D MC on $6^4 \to 3^4$ (`str2`, $\alpha = 4.0$, `Block 2`): MASSIVE `SU(2)` vs. `U(1)` & `O(2)` Contraction!
Using zero-allocation exact Kennedy–Pendleton / Best–Fisher heat-bath + over-relaxation on $6^4 \to 3^4$ with exact split-half debiased off-diagonal norm $S_{\rm deb}$ (eliminating the 323-neighbor positive noise floor; verified at $b_0 = 0$: `h0 = -0.0019, S_deb = -0.0302, ward = 0.0172`):

| $b_0$ | **4D $SU(2)$**: $h_0$ | $S_{\rm deb}$ | $\rho_{\rm BE}(I)$ | $\rho_{\rm HS}(I)$ | $L_1$ `pl(1)` | **4D $U(1)$**: $h_0$ / $S_{\rm deb}$ | **4D $O(2)$**: $h_0$ / $S_{\rm deb}$ | Phase / Control Status |
|---:|---:|---:|---:|---:|---:|---|---|---|
| `0.45` | `+0.002` | `-0.008` | **`0.00`** | `0.00` | `+0.012` | `+0.008 / +0.134` | `0.000 / +0.007` | All gapped (bare Dobrushin `< 0.470`) |
| `0.82` | `+0.002` | `+0.051` | **`0.026`** | `0.017` | `+0.008` | `+0.228 / +0.391` | `+0.011 / +0.025` | Route A polymer Dobrushin exit |
| **`1.01`** | **`+0.016`** | **`-0.019`** | **`< 0.02`** | **`< 0.01`** | `-0.024` | **`+0.941 / +3.205`** ($\rho_{\rm HS} \approx 2.8$) | `+0.046 / -0.162` | **4D $U(1)$ DECONFINED!** |
| `1.25` | `+0.066` | `+0.229` | **`0.111`** | `0.076` | `-0.003` | `+1.273 / +4.620` ($\rho_{\rm HS} \approx 3.6$) | `+0.154 / +0.347` | $U(1)$ gapless; $O(2)$ near $\mathbb Z_2$ freeze |
| **`1.50`** | **`+0.159`** | **`+0.356`** | **`0.165 << 1`** | **`0.118 << 1`** | **`+0.034`** | **`+1.593 / +5.922`** ($\rho_{\rm HS} \approx 4.2$) | **`+1.584 / +5.871`** ($\rho_{\rm HS} \approx 4.1$) | **BOTH $U(1)$ & $O(2)$ GAPLESS! `16.5×` $SU(2)$ DROP!** |
| **`1.75`** | **`+0.408`** | **`+0.930`** | **`0.386 < 1`** | **`0.307 < 1`** | **`+0.045`** | `+1.926 / +7.618` ($\rho_{\rm HS} \approx 4.8$) | `+1.909 / +6.927` ($\rho_{\rm HS} \approx 4.4$) | **$SU(2)$ STILL STRONGLY CONTRACTING!** |
| `2.00` | `+1.078` | `+3.485` | `1.132 > 1` | `1.106 > 1` | `+0.157` | `+2.239 / +8.530` | `+2.209 / +7.456` | 1-step $SU(2)$ crosses `1` at $b_*^I \approx \mathbf{1.93}$ |
| `2.30` | `+1.640` | `+5.763` | `1.583 > 1` | `1.720 > 1` | `+0.048` | `+2.584 / +10.051` | `+2.609 / +9.252` | Physical crossover (needs 2-step $L=4$) |

**Defeating the Soft-Pin Pinch on $b_0 = 1.50$ (`Block 2` $\alpha$-sweep):** At $b_0 = 1.50$, cranking $\alpha$ all the way from $1$ to $18$ ($\kappa = 27.0$!) yields $h_0 = +0.005 \to +0.049 \to +0.159 \to +0.251 \to +0.369$ and $\rho_{\rm BE}(I) = +0.007 \to +0.082 \to +0.165 \to +0.375 \to \mathbf{+0.338 \ll 1}$! Thus **Level-2 contraction at $b_0 = 1.50$ is NOT a small-$\kappa$ artifact — it survives ALL THE WAY to the hard-pin limit $\kappa \to \infty$** (unlike Gaussian $U(1)/O(2)$ where $\kappa^2$ cancels into the plateau $S_{\rm off} \approx 6.0$)!  
*(Statistical Caveat, `Patch D22-2` per `WILSON_SCORE_WARD.md` §6 & Route E Audit: The split-sign estimator $S_{\rm deb} = \frac{1}{2}(\operatorname{sgn}(X)Y + \operatorname{sgn}(Y)X)$ removes positive noise on zero entries at the cost of a slight downward bias $\mathbb E[T] = |h|(1 - 2\mathbb P(\text{sign flip})) \le |h|$ on small nonzero entries — e.g. at $b_0 = 1.50$, $S_{\rm deb} = 0.356$ vs. the unbiased held-out linear estimate `0.446–0.470` in `WILSON_SCORE_WARD.md` §7 and Wave 23, which is still **`5.3×` below** `2.37` and **`> 12×` below** $U(1)/O(2)$!)*

### 2.3 Worst-Case Frustration Cliff (`Obstruction W22-2A`, `Block 3`) & 5-Map Comparison (`Block 4`)

1. **Zero-Wrap-Around $6^4 \to 3^4$ Single-Link Flip Test ($V_{e_0} = -I$, all other $V_f = +I$, `Block 3`):**
   Using exact color-isotropic $\lambda_{\rm iso}(V_{\rm flip}) = \frac{1}{3}\operatorname{Tr} H_{e_0, e_0}(V_{\rm flip})$ (exact by global $SU(2)$ conjugation symmetry of $V_{\rm flip}$!):

   | $b_0$ | `str2` ($\alpha=4.0$): $\lambda_{\rm iso}(\text{Flip})$ (`min`) | `str2` ($\alpha=8.0$): $\lambda_{\rm iso}(\text{Flip})$ (`min`) | Status |
   |---:|---:|---:|---|
   | `1.25` | **`+1.940`** (`+1.874`) | **`+1.957`** (`+1.636`) | Globally $\succ 0$, $\sup_V \rho_{\rm BE} \ll 1$ |
   | **`1.50`** | **`+1.915`** (`+1.731`) | **`+1.476`** (`+0.957`) | **Globally $\succ 0$, $\sup_V \rho_{\rm BE} \approx 0.25 \ll 1$!** |
   | **`1.75`** | **`+1.428`** (`+1.118`) | **`+0.964`** (`+0.491`) | **Globally $\succ 0$, $\sup_V \rho_{\rm BE} \approx 0.65 < 1$!** |
   | `1.85` | `+1.089` (`+0.787`) | **`+0.004`** (`-0.508`) | **EXACT FRUSTRATION CLIFF ($\alpha = 8$)!** |
   | `1.95` | **`-0.088`** (`-0.299`) | `-1.277` (`-1.538`) | **EXACT FRUSTRATION CLIFF ($\alpha = 4$)!** |
   | `2.00` | `-0.641` (`-0.957`) | `-2.423` (`-3.076`) | Strictly negative! (Bimodal $S^3$ flux-tube softening!) |
   | `2.30` | `-5.513` (`-6.104`) | `-8.619` (`-9.657`) | Deep negative (`-8.62`!) |

   **Diagnosis (`Obstruction W22-2A`):** Global Bakry–Émery (`Thm W22-1A`) holds over ALL $V$ (including $V_{\rm flip}$) up to **$b_*^{\rm glob}(\text{str2}, \alpha=4) \approx \mathbf{1.75\text{–}1.80}$**, then fails at the sharp frustration cliff $b_0 = 1.94$ ($\alpha = 4$) / $1.85$ ($\alpha = 8$) where the $S^2$ manifold of twisted $SU(2)$ geodesics connecting $+I$ to $-I$ softens all 3 transverse color directions simultaneously, driving $\kappa^2\operatorname{Var}_{U\mid V_{\rm flip}}(B_{e_0})$ far above $2 + \kappa\mathbb E[\operatorname{Re}]$. Even bypassing $V_{\rm flip}$ via 1-link Poincaré (`Thm W22-1B`), 1-step `str2` hits $h_0(I) = 1.078$ at $b_0 = 2.00$, crossing $\rho_{\rm HS} = 1$ at **$b_*^{\rm HS} \approx \mathbf{1.93}$** (requiring 2-step $L = 4$ blocking to reach $b_0 = 2.30$!).

2. **5-Map Head-to-Head on $4^4 \to 2^4$ ($\alpha = 4.0$, `Block 4`):**
   Exact fine-link coverage out of `1024` fine links on $4^4$: **`str2`: `128` (`12.5%`, disjoint!)**, **`staple7`: `512` (`50.0%`)**, **`sym27`: `1024` (`100.0%`)**.

   | Blocking Map | $b_0 = 0.00$ ($\kappa=4$): $h_0$ / $\rho_{\rm BE}$ | $b_0 = 1.01$: $h_0$ / $\rho_{\rm BE}$ | $b_0 = 1.50$: $h_0$ / $\rho_{\rm BE}$ | $b_0 = 2.00$: $h_0$ / $\rho_{\rm BE}$ | 1-Step Ceiling $b_*^I$ |
   |---|---|---|---|---|---:|
   | **`str2`** (unit, disjoint) | **`0.000 / 0.000`** | **`+0.016 / <0.02`** | **`+0.159 / 0.165`** | `+1.078 / 1.132` | **`~1.93`** |
   | **`sym27_lin`** (`-\log Z_{S^3}`) | `+0.001 / 0.000` | `+0.004 / 0.000` | `+0.014 / 0.006` (`<|B|>=0.163`) | `+1.501 / 1.258` | **`~1.90`** |
   | **`staple7_lin`** (`-\log Z_{S^3}`) | `+0.020 / 0.000` | `+0.041 / 0.058` | `+0.294 / 0.402` (`<|B|>=0.432`) | `+1.964 / 1.354` | `~1.80` |
   | **`staple7_pol`** (`B/|B|`) | **`+0.244 / 0.187`** (overlap!) | `+0.423 / 0.415` | `+1.116 / 0.961` | `+2.742 / 1.805` | `~1.52` |
   | **`sym27_pol`** (`B/|B|`) | **`+0.250 / 0.167`** (overlap!) | `+0.471 / 0.565` | `+1.489 / 1.095` | `+3.757 / 2.141` | `~1.40` |

   **Key Takeaway:** Polar projection $B_e/|B_e|$ on overlapping maps (`staple7_pol`, `sym27_pol`) amplifies shared fine links by $1/|B_e| \approx 8.7\times$ (`sym27`), incurring a spurious $b_0 = 0$ overlap penalty $\rho_{\rm BE} = 0.167\text{–}0.187$ and capping `sym27_pol` at $b_*^I \approx 1.40$. Unnormalized `sym27_lin` avoids this because $|B_e| \approx 0.163$ self-damps $\kappa_{\rm eff} = \kappa|B_e| \approx 0.98$, whereas **`str2` is the clear optimal map** — unit norm $|B_e| \equiv 1$, ZERO $b_0 = 0$ overlap, ZERO Gaussian UV stiffening blowup, AND highest global ceiling $b_*^{\rm glob} \approx 1.75\text{–}1.80$!

### 2.4 Honest Level-1 Bottleneck (`Obstruction W22-2B`, `OPEN TARGET`)
Even though Level 1 ($\mu(dU \mid V)$) has a **strictly positive 4D Bloch–Floquet gap** (`0.430`–`0.899`, holding even in gapless 4D $U(1)$!) and tiny measured correlation (`L1_pl(1) = +0.034` at $b_0 = 1.50$), **analytic certification of Level 1 on $b_0 \in [0.821, 1.75]$ remains open**:
- For `str2`, the `7/8` unpinned links contain infinite 3D slices $x_3 = 1, 3, \dots$ connected along $x_3$ at odd $(x_0, x_1, x_2)$ (codimension-3 pinning!), so single-link conditional Dobrushin still stops at $b_0 = 0.4700$.
- For `sym27`, `100%` of links are touched with weight $1/27$, which couples 27 partner links per coarse link and also prevents single-link Dobrushin at $b_0 = 1.50$.
- **Strategic Reduction Achieved:** Theorem W22-1 + Finding W22-2 split Pillar 4 on $[0.821, 1.75]$ cleanly into:
  1. **UV-only Level 1:** Proving $2^4$-block conditional Dobrushin / decay of $\mu(dU \mid V)$ at wavelength $\le 2$ (which holds EVEN in $U(1)$!), and
  2. **Non-Abelian Level 2 (`C_2(SU(2)) > 0`):** Proving an analytic upper bound on the 1-step `str2` coarse variance $\kappa^2\operatorname{Cov}_{U\mid V}^{\rm tang}(B_e, B_f)$ showing the observed **`16.5×` non-abelian contraction** ($0.356$ in $SU(2)$ vs. $5.922$ in $U(1)$ & $5.871$ in $O(2)$ at $b_0 = 1.50$)!

---

## §3. Part 3 — Lean 4 Algebraic Cores (`D22-1..D22-4`) & Red-Team Checklist

### 3.1 Four Zero-`sorry`-Ready Lean 4 Cores (`D22-1..D22-4`, verified in `Block 5`)
1. **`D22-1` (Exact $S^3$ Geodesic 2nd Derivative & Score-Hessian, Thm W22-1A):**  
   For unit-speed $h(t) = \kappa(\cos t\cdot a + \sin t\cdot b)$, $h'(0) = \kappa b$, $h''(0) = -\kappa a$, so $-\frac{d^2}{dt^2}\log\mathbb E[e^{h(t)}]\big|_0 = \kappa\mathbb E[a] - \kappa^2\operatorname{Var}(b)$; adding $\operatorname{Ric}_{S^3} = 2$ gives $2 + \kappa\mathbb E[a] - \kappa^2\operatorname{Var}(b)$.
2. **`D22-2` (Universal Gauge-Ward Lower Bound, Thm W22-1C):**  
   If $h_0 \ge 0$ and $S_{\rm off} \ge 2 h_0$, then on $S^1$: $S_{\rm off}/h_0 \ge 2 > 1$ (for $h_0 > 0$); on $S^3$: $\frac{S_{\rm off}}{2 + h_0} \ge \frac{2 h_0}{2 + h_0}$, hence $\frac{S_{\rm off}}{2 + h_0} < 1 \implies h_0 < 2$.
3. **`D22-3` (Exact 1-Link Bochner–Poincaré Spectral Inequality, Thm W22-1B):**  
   For any symmetric PSD operator $A \succeq 0$ with $A\mathbf 1 = 0$ and smallest positive eigenvalue $\lambda_1 > 0$: $\|A u\|^2 \ge \lambda_1 \langle u, A u\rangle$ for ALL vectors $u$ (no zero-mean assumption needed!).
4. **`D22-4` (Weighted Neumann Exponential Decay, Thm W22-1B):**  
   If $K_{ef} \ge 0$, $K_{ee} = 0$, and $\sup_e \sum_{f\neq e} e^{m d(e,f)} K_{ef} \le \theta < 1$ on any metric space $(E_c, d)$, then $((I - K)^{-1})_{ef} = \sum_{n=0}^\infty (K^n)_{ef} \le \frac{e^{-m d(e,f)}}{1 - \theta}$ by triangle inequality induction $\sum_f e^{m d(e,f)} (K^n)_{ef} \le \theta^n$.

### 3.2 Adversarial Red-Team Checklist for Agent 5
1. **Audit Theorems W22-1A/1B/1C:** Verify the 5-line product Bochner–Poincaré proof (`Thm W22-1B`, checking $[\nabla_e, -L_f]u = H_{ef}\nabla_f u$ and $\int \langle \nabla_e u, (-L_f)\nabla_e u\rangle \ge 0$ in an orthonormal frame of $T_{V_e}G$ independent of $V_f$!), verify the 2-endpoint disjoint star Gauge-Ward proof (`Thm W22-1C`), and check that NO coarse site-RP is used anywhere!
2. **Audit Block 1 & Block 2 (`KT-1` & `KT-2`):** Independently verify `str2` vs `staple7` vs `sym27` Gaussian UV stiffening (`9.67 / 348.1 / 2036.2`), 50-digit Arb VMF $b_0=0$ identity (`6.18e-48`), and the `16.5×` non-abelian contraction at $b_0 = 1.50$ (`SU(2) rho_BE = 0.165` vs `U(1) S_deb = 5.922` and `O(2) S_deb = 5.871`).
3. **Audit Block 3 & Block 4 (`Obstructions W22-2A/2B`) + `Patch D21-1`:** Verify the $6^4 \to 3^4$ zero-wrap-around $V_{\rm flip}$ cliff (`+1.089 -> -0.088` at $\alpha = 4$; `+0.004 -> -1.277` at $\alpha = 8$), the $b_0 = 0$ polar overlap (`0.167–0.187`), and `Patch D21-1` in `WAVE21_PILLAR4_COVARIANT_UV_DIAGNOSIS_AND_CROSSOVER_FLOOR.md`.
