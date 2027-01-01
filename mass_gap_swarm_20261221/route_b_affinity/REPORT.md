# Route B Research Report: Conditional Affinity, Reflected Increments, Strip Detectors, and Low-Energy Band Exclusion

**Agent:** Agent 2 (Route B: Conditional Affinity, Reflected Increment & Low-Energy Band Theorist)  
**Date:** 21 December 2026  
**Workspace:** `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/`  
**Verification scripts:**  
- `verify_affinity_and_controls.py` $\to$ `verify_affinity_and_controls.json`  
- `verify_detectors_and_band_exclusion.py` $\to$ `verify_detectors_and_band_exclusion.json`

---

## Executive Summary & Status Table

Every result below is explicitly labeled as **PROVED** (unconditional finite/analytic theorem with complete proof), **PROVED CONDITIONALLY** (listing all hypotheses inherited from the repository's frontier documents), **OBSTRUCTION / NO-GO** (with explicit counterexample), or **CONJECTURE / OPEN TARGET**. All claims are checked against the four gapless controls: 4D compact $U(1)$ Maxwell (`WILSON_MAXWELL_OBSTRUCTION.md`), the 4D compact massless scalar (`WILSON_ODD_PRESSURE_TEST.md`), the half-integer heat sum (`WILSON_DYADIC_TEST.md` §4), and the 1-clock $E^{21/4}$ example (`WILSON_THRESHOLD_INSERTION.md` §12).

| ID | Result | Status | Frontier Impact |
|---|---|---|---|
| **Thm 1A** | Unconditional Single-Cut Bhattacharyya Bound: $G_{\rm m}(r,u) \le G_\mu(r,u) \le G_\mu^{\rm diag}(r) := Y(2r) - 2 D_{1/2}(\mu_{2r}\|\mu) \le Y(2r)$ | **PROVED** | Tensorizing, Perron-free upper bound strictly between $G_\mu$ and $Y(2r)$; breaks the $O(q^{-2})$ ceiling on the biased hidden-bit model of `WILSON_RECORD_UPPER.md` §6 (giving $e^{-2mq}$ while $g_{\rm op}\asymp q^{-2}$ and $Y(2q)/P^3 \asymp q^{-1}$). |
| **Thm 1B** | Exact Schatten-Bridge Correspondence & Tightened Sandwich: $\Psi_m/m = \mathcal C_m(\nu_0)-\mathcal C_m(\nu)$ and $G_{\rm op}(r,u)\le \Psi_m/m + Y(2mr)/m$ | **PROVED** | Directly links `WILSON_CONDITIONAL_AFFINITY.md` eq. (7) to `WILSON_COARSE_PRESSURE.md` eq. (1) and sharpens the upper remainder from $2a p_1(2a)/m$ to $2a p_1(2ma)$ (saving $1/m$ generally, $1/m^3$ in 4D). |
| **Thm 1C** | Exact Variance Identity: $\mathbb E_{\mu^2}[\operatorname{Var}_{L_u}(k_x)] = \operatorname{Tr}(K_{2r}(I - \widetilde L_u^2))$ and $e^{G_\mu/2} \le M_0 + \sqrt{\operatorname{Tr}(K_{2r}(I-\widetilde L_u^2))}$ | **PROVED** | Exact finite-$s$ operator identity with $\widetilde L_u = D_s^{-1/2}(K_u\circ K_{s-u})D_s^{-1/2}\succeq 0$, $\widetilde L_u \to K_u$ as $s\to\infty$. |
| **Thm 1D** | Infinitesimal-Step Bound $j(q)\le \liminf_{\tau\downarrow 0} \tau^{-1}g_\mu(q,\tau)$ & Universal Diffusion Fisher Identity $\left.\partial_u G_\mu(r,u)\right|_{0^+} = 2\left.\partial_u J(r,u)\right|_{0^+} = 2\mathbb E_\mu[I_{\rm Fisher}(Q_r\|\mu)]$ | **PROVED** | For every continuous-time reversible Markov chain $\partial_u G_\mu|_{0^+} \ge 2\partial_u J|_{0^+}$, with **exact equality** for every diffusion (including the Kogut–Susskind Hamiltonian of lattice $SU(2)$ YM!). Proves $g_\mu(q,\tau)/\tau$ loses at most a factor of $2$ to $j(q)$ as $\tau\downarrow 0$. |
| **Thm 1E** | Exact Closed-Form 1D Harmonic Oscillator Formulas ($J, G_{\rm m}, G_\mu, G_{\rm op}, G_\mu^{\rm diag}, M(\lambda)$) & Exact 4D Field Benchmarks | **PROVED** | Gives exact continuum constants for 4D massless scalar, 4D compact $U(1)$ Maxwell ($g_{\rm m}\sim g_\mu\sim g_{\rm op}\sim \frac{\pi^2}{120}q^{-4}=2j(q)$), 4D massive scalar ($g_\bullet\sim (1-e^{-2m})(m/(4\pi q))^{3/2}e^{-2mq}=2j(q)$), and 4D half-integer gas. |
| **Obs 1F** | $d$-State Uniform Reset Obstruction & Unbiased Hidden-Bit Sharpness | **OBSTRUCTION / NO-GO** | Proves: (i) **no** general operator bound $G_{\rm m}\le F(Y(2r), Y(2r)-Y(2r+2u))$ can beat $\log(Z_{2r}-Z_{2r+2u})$ (disproving both $C(Y(2r)-Y(2r+2u))$ and $C\sqrt{Y(2r)(Y(2r)-Y(2r+2u))}$); (ii) $p_1(t)=O(t^{-2})$ + positivity alone **cannot** break the $O(q^{-2})$ ceiling on $j(q)$ or $g_{\rm m}(q,1)$; (iii) $u\mapsto G_\mu(r,u)$ is not always concave (asymmetric double well). |
| **Thm 2A** | Signed-Mark Equivalence Lemma for $\Xi_0(A)$ (`WILSON_RECORD_UPPER.md` §4–5) | **PROVED** | Signed/complex strip marks $|A|\le 1$ with $|\mathbb E_\mu A|\ge 2p_0>0$ cannot improve the exponential rate of $P^{-3}\log\Xi_0(A)$ over plain endpoint indicator events $E=\{|g|\ge p_0\}$. |
| **Thm 2B** | Quantitative Audit of Five Explicit Gauge-Invariant Strip Detectors & Quantile Integral $M_{P,D}(\lambda P^3, q)$ | **PROVED / OBSTRUCTION** | Proves UV rough-cluster filters (`WILSON_ADJOINT_PRESSURE.md`), 3-bit center windings, and lattice plaquette/threshold counts (`WILSON_THRESHOLD_INSERTION.md`) all yield **zero** extensive drop $P^{-3}\log\nu(A)\to 0$ as $D\to\infty$; computes exact single-cut ($10.453\%$) vs two-cut ($50.000\%$) KL subtraction in 4D Maxwell; proves non-ergodic mixture obstruction for $M_{P,D}(P^3/2,q)$. |
| **Thm 3A** | Exact Four-Cut Ring Identity & Sharpened `WILSON_SOURCE_FURTHER.md` Tail Bound | **PROVED** (finite) / **PROVED CONDITIONALLY** (limit) | $I(X_{-T},X_0;X_q,X_{q+T}) = I(X_0;X_q)+(H_{s-q-2T}-H_{s-q})-2(H_{s-T}-H_s)\le I_q+\Delta_{q+2T}$. Upgrades $C_a q p_1(2q)$ in `WILSON_SOURCE_FURTHER.md` (1) to $C_a \min\{i_{\rm pair}(q), \sum_{m=q}^\infty j(m)\}$, retaining the entire KL subtraction $d_{\rm KL}(q)$. |
| **Thm 3B** | **Single-Clock Exclusion of Massless Scalar ($c_F v^2$) AND Massless Photon/Vector Quartic ($\mathcal S F=0$, $c_4 v^4$) Modes via $q^4 j(q)$** | **PROVED CONDITIONALLY** | **Main new theorem:** Using sub-Gaussian truncation of first-difference block sums (`WILSON_SOURCE_LIMIT.md` + `WILSON_BAND_RIGIDITY.md` + `WILSON_REFLECTED_INCREMENT.md` (2)), $\frac{c_F}{\log(2+C_a/c_F)} \le C'_a \liminf_{q\to\infty} q^2\sqrt{j(q)}$. Hence $\liminf_{q\to\infty} q^4 j(q)=0$ (even along one subsequence, or via $g_{\rm m}(q,1), g_\mu(q,1), g_{\rm op}(q,1)$) forces **$c_F = 0$ for EVERY fixed bounded local reading**, and $q^4 j(q)\to 0$ also forces $\nu_F(0<E\le v)=o(v^4)$ for **every $\mathcal S F=0$ reading** (including $F_{\mu\nu}$-type 1-, 2-, 3-odd readings). Matches 4D compact $U(1)$ Maxwell ($q^4 j(q)\to \pi^2/240 > 0$) to the exact power! |
| **Thm 3C** | Scaling-Dimension Exclusion ($\Delta < 25/8$) on Scheduled Reference Cubes (`WILSON_THRESHOLD_INSERTION.md` §§6–10) | **PROVED CONDITIONALLY** | Linear stencil sums $Y_N=\sum_{x\in Q_a}w_x(A_x-\mathbb E A_x)$ with $\|w\|_2=o(D_N^{9/8})$ (continuum dimension $\Delta < 25/8$) have vanishing separated physical covariance (and at $\Delta=25/8$ decay $\le (|x|-a)^{-\alpha}$ for all $\alpha<25/4$, forcing $c_Y=0$ and $o(v^6)$). Fails for $\Delta \ge 25/8$ (e.g. $\operatorname{tr} F^2$, $\Delta=4$) and nonlinear macroscopic loops. |

---

## Front 1: Operator Theory of Conditional Affinity $B(x,z)$, $G_{\rm m}, G_\mu, G_{\rm op}$, and the $O(q^{-2})$ Ceiling

Let $K$ be a symmetric, pointwise strictly positive, positive semidefinite transfer kernel in Perron units ($\|K\|_{2\to 2}=1$, unique positive Perron eigenfunction $\psi$, $\|\psi\|_2=1$, stationary measure $\pi=\psi^2$). On a ring of $s$ ticks with $r, u > 0$, $r+u < s$:
$$K_j = K^j, \quad D_j(x)=K_j(x,x), \quad Z_j=\operatorname{Tr} K_j, \quad Y(j)=\log Z_j, \quad \mu(x)=D_s(x)/Z_s,$$
$$L_u(y,z)=\frac{K_u(y,z)K_{s-u}(y,z)}{D_s(y)}, \quad B(x,z)=\left(\int K_r(x,y)^2 L_u(y,z)\,dy\right)^{1/2}, \quad \nu(x,z)=\frac{B(x,z)^2}{Z_{2r}}.$$
Recall from `WILSON_CONDITIONAL_AFFINITY.md` eqs. (1)–(2):
$$J(r,u)-2\Delta_{r+u} \le G_{\rm m}(r,u) \le G_\mu(r,u) \le G_{\rm op}(r,u) \le Y(2r),$$
where $G_\mu = 2\log\langle \sqrt\mu, B\sqrt\mu\rangle$ and $G_{\rm op} = 2\log\|B\|_{2\to 2}$.

### 1.1 Theorem 1A (PROVED): Unconditional Single-Cut Bhattacharyya Upper Bound

**Theorem 1A (PROVED).** *For every finite symmetric, pointwise positive, PSD transfer $K$ and all $r, u > 0$ with $r+u < s$, let $\mu_{2r}(x) := D_{2r}(x)/Z_{2r}$ be the single-cut marginal on the short $2r$-ring and $A(\mu_{2r}, \mu) = \int \sqrt{\mu_{2r}(x)\mu(x)}\,dx$ its Bhattacharyya affinity with the long-ring marginal $\mu$. Define*
$$G_\mu^{\rm diag}(r) := 2\log\int \sqrt{\mu(x) D_{2r}(x)}\,dx = Y(2r) + 2\log A(\mu_{2r},\mu) = Y(2r) - 2 D_{1/2}(\mu_{2r}\|\mu).$$
*Then:*
1. $G_\mu(r, u) \le G_\mu^{\rm diag}(r) \le Y(2r)$ *for all $u \in (0, s-r)$.*
2. $G_\mu^{\rm diag}(r)$ *is additive on tensor products $K = K^{(1)}\otimes K^{(2)}$, is computable without a Perron eigenfunction as*
   $$G_\mu^{\rm diag}(r) = 2\log\frac{\int \sqrt{D_s^{\rm raw}(x) D_{2r}^{\rm raw}(x)}\,dx}{(Z_s^{\rm raw})^{1/2 + r/s}} + \frac{2r}{s} Y(s),$$
   *and satisfies data processing $G_\mu^{\rm diag}(r) \le Y(2r) + 2\log A(\mu_{2r, T}, \mu_T)$ for any single-cut measurable statistic $T(X_0)$.*
3. *In the stationary limit $s\to\infty$, $G_\mu^{\rm diag}(r) = \lim_{u\to\infty} G_\mu(r, u)$.*

**Proof.** For each fixed $x$, apply Cauchy–Schwarz in $z$ to $\int \sqrt{\mu(z)} B(x,z)\,dz$:
$$\int \sqrt{\mu(z)} \left(\int K_r(x,y)^2 L_u(y,z)\,dy\right)^{1/2} dz \le \left(\int \mu(z)\,dz\right)^{1/2}\left(\iint K_r(x,y)^2 L_u(y,z)\,dy\,dz\right)^{1/2} = \sqrt{K_{2r}(x,x)} = \sqrt{D_{2r}(x)},$$
since $\int L_u(y,z)\,dz = 1$ for every $y$ and $\int K_r(x,y)^2\,dy = K_{2r}(x,x)$. Multiplying by $\sqrt{\mu(x)}$, integrating over $x$, and taking $2\log$ gives $G_\mu(r,u) \le G_\mu^{\rm diag}(r)$. Factoring $D_{2r} = Z_{2r}\mu_{2r}$ yields $G_\mu^{\rm diag}(r) = Y(2r) + 2\log A(\mu_{2r}, \mu) \le Y(2r)$ since $A(\mu_{2r},\mu)\le 1$. Additivity on tensor products follows because $\mu, D_{2r}$ factorize; raw normalization follows from multiplying $K$ by $c>0$, which scales $D_s$ by $c^s$, $D_{2r}$ by $c^{2r}$, and $Z_s^{1/2+r/s}$ by $c^{s/2+r}$. Finally, as $s\to\infty$ and $u\to\infty$, $L_u(y,z)\to \mu(z)$, so $B(x,z)\to\sqrt{D_{2r}(x)\mu(z)}$ and $\langle\sqrt\mu, B\sqrt\mu\rangle \to \int\sqrt{\mu D_{2r}}$. $\square$

**Why Theorem 1A matters (Triple Separation on `WILSON_RECORD_UPPER.md` §6):**  
On the biased hidden-bit model of `WILSON_RECORD_UPPER.md` §6 (active bit $(\frac{1}{2}, m)$, hidden bit $(P^{-6}, j/P)$ on list $j=1,\dots,P$), as $P\to\infty$ at fixed $q$:
- **Unrestricted log trace:** $\lim_P P^{-3} Y(2q) = \log(1+e^{-2mq}) + \int_0^1 \log(1+e^{-2qx})\,dx \sim \frac{\pi^2}{24}\, q^{-1}$.
- **Operator conditional affinity:** For every fixed $x = j/P > 0$, $e^{-Px} \ll P^{-6} \to 0$, so $L_1 \to Q_1(\alpha\to 0) = \begin{pmatrix}1 & 0 \\ 1-a & a\end{pmatrix}$ ($a=e^{-x}$) while $K_q \to \operatorname{diag}(1, e^{-qx})$. Hence $B \to \begin{pmatrix}1 & 0 \\ \sqrt{1-a}\,e^{-qx} & \sqrt{a}\,e^{-qx}\end{pmatrix}$, whose squared operator norm is $\frac{1+e^{-2qx}+\sqrt{(1-e^{-2qx})^2+4(1-a)e^{-2qx}}}{2}$. Integrating over $x\in[0,1]$ yields
  $$g_{\rm op}(q, 1) = G_{\rm op}^{\rm act}(q,1) + \int_0^1 \log\frac{1+e^{-2qx}+\sqrt{(1-e^{-2qx})^2+4(1-e^{-x})e^{-2qx}}}{2}\,dx \sim \frac{\pi^2}{24}\, q^{-2}.$$
- **Single-cut Bhattacharyya bound $g_\mu^{\rm diag}(q)$:** For lists $j > 6\log P$, $\mu(1) \le 2 P^{-6}$, so each such bit contributes $\le 2\sqrt{2}\,P^{-3}$ to $G_\mu^{\rm diag}$, and the $\le 6\log P$ low lists contribute $\le \frac{6\log P}{P}\log 2 \to 0$. Hence
  $$g_\mu(q, 1) \le g_\mu^{\rm diag}(q) = \log(1 + e^{-2mq}) \sim e^{-2mq}!$$
Thus Theorem 1A breaks BOTH the $O(q^{-1})$ trace ceiling AND the $O(q^{-2})$ operator-affinity ceiling on this model without needing any event selection! (Verified numerically in `verify_affinity_and_controls.py`.)

### 1.2 Theorem 1B (PROVED): Exact Schatten-Bridge Correspondence and Tightened Sandwich

Recall the Schatten-$2m$ cost $\mathcal C_m(q) := -2\log\|M_q\|_{2m}$ ($M_q(x,z)=\sqrt{q(x,z)}$) from `WILSON_COARSE_PRESSURE.md` eq. (1) and the bridge-defect pressure $\Psi_m(r,u) := \log\frac{\operatorname{Tr}((BB^*)^m)}{Z_{2mr}}$ from `WILSON_CONDITIONAL_AFFINITY.md` eq. (7).

**Theorem 1B (PROVED).** *Let $\nu_0(x,z) = K_r(x,z)^2/Z_{2r}$ be the antipodal pair law on the $2r$-ring and $\nu = (\mathrm{id}\otimes L_u)\nu_0 = B(x,z)^2/Z_{2r}$. Then for every integer $m \ge 1$:*
1. *(Exact Correspondence)*
   $$G_{\rm op}(r, u) = \mathcal C_\infty(\nu_0) - \mathcal C_\infty(\nu) = Y(2r) - \mathcal C_\infty(\nu),$$
   $$\frac{\Psi_m(r, u)}{m} = \mathcal C_m(\nu_0) - \mathcal C_m(\nu) = C_m(2r) - \mathcal C_m(\nu) \ge 0.$$
2. *(Tightened Bridge-Pressure Sandwich)*
   $$G_{\rm op}(r, u) \le \frac{\Psi_m(r, u)}{m} + \frac{Y(2mr)}{m}, \qquad \frac{\Psi_m(r, u)}{m} \le \frac{m-1}{m} G_{\rm op}(r, u) + \frac{Y(2r) - Y(2mr)}{m}.$$
   *In the ordered continuum limits ($D\to\infty$, then $P\to\infty$) at fixed integer $m\ge 1$,*
   $$g_{\rm op}(a, h) \le \frac{1}{m}\psi_m(a, h) + 2a\, p_1(2ma).$$

**Proof.** Since $M_\nu = B/\sqrt{Z_{2r}}$ and $M_{\nu_0} = K_r/\sqrt{Z_{2r}}$, we have $\|M_\nu\|_{2m}^{2m} = Z_{2r}^{-m}\operatorname{Tr}((BB^*)^m)$ and $\|M_{\nu_0}\|_{2m}^{2m} = Z_{2r}^{-m} Z_{2mr}$. Taking $-\frac{1}{m}\log$ gives $\mathcal C_m(\nu) = Y(2r) - \frac{1}{m}\log\operatorname{Tr}((BB^*)^m)$ and $\mathcal C_m(\nu_0) = Y(2r) - \frac{1}{m}Y(2mr) = C_m(2r)$; subtracting proves (1), and nonnegativity follows from channel monotonicity (`WILSON_COARSE_PRESSURE.md` §2). For (2), $C := BB^* \succeq 0$ has $\operatorname{Tr}(C) = \operatorname{Tr}(B^*B) = \iint B^2 = Z_{2r}$ and $\|C\|_{\rm op} = e^{G_{\rm op}}$, whence $\|C\|_{\rm op}^m \le \operatorname{Tr}(C^m) \le \|C\|_{\rm op}^{m-1}\operatorname{Tr}(C) = \|C\|_{\rm op}^{m-1} Z_{2r}$. Dividing by $Z_{2mr}$ and taking $\frac{1}{m}\log$ gives both inequalities of (2). Dividing by $P^3$ and using $Y(2maD)/P^3 \to (2ma)p_1(2ma)$ gives the continuum bound. $\square$

*Remark:* `WILSON_CONDITIONAL_AFFINITY.md` eq. (7) bounded the error symmetrically by $Y(2r)/m$, giving $2a p_1(2a)/m$ in the limit. Retaining $Y(2mr)/m$ yields $2a p_1(2ma)$, which saves an additional factor of $1/m$ under $p_1(t) = O(t^{-2})$ and $1/m^3$ in 4D where $p_1(t) = O(t^{-4})$.

### 1.3 Theorem 1C (PROVED): Exact Finite-$s$ Conditional Variance Identity

Define the symmetrized long-ring transition kernel
$$\widetilde L_u(y, z) := \sqrt{\mu(y)} L_u(y, z) \frac{1}{\sqrt{\mu(z)}} = \frac{K_u(y,z) K_{s-u}(y,z)}{\sqrt{D_s(y) D_s(z)}}.$$

**Theorem 1C (PROVED).** *For every finite symmetric, pointwise positive, PSD transfer $K$:*
1. *$\widetilde L_u$ is symmetric, entrywise positive, and positive semidefinite (by the Schur product theorem applied to $K_u\circ K_{s-u}$), with top eigenvalue $1$ and unique positive unit eigenvector $\sqrt\mu$. As $s\to\infty$ at fixed $u$, $\widetilde L_u(y,z) \to K_u(y,z)$.*
2. *With $k_x(y) := K_r(x,y)/\sqrt{\mu(x)\mu(y)}$ as in `WILSON_CONDITIONAL_AFFINITY.md` §4,*
   $$\mathbb E_{\mu^2}\!\left[\operatorname{Var}_{L_u(z,\cdot)}(k_x)\right] = Z_{2r} - \operatorname{Tr}\!\left(K_{2r} \widetilde L_u^2\right) = \operatorname{Tr}\!\left(K_{2r}(I - \widetilde L_u^2)\right).$$
3. *Consequently,*
   $$e^{G_\mu(r,u)/2} \le M_0 + \sqrt{\operatorname{Tr}\!\left(K_{2r}(I - \widetilde L_u^2)\right)} \le 1 + \sqrt{\operatorname{Tr}\!\left(K_{2r}(I - \widetilde L_u^2)\right)},$$
   *where $M_0 = \langle\sqrt\mu, K_r\sqrt\mu\rangle \in [e^{-\Delta_r}, 1]$. In the stationary limit $s\to\infty$, the trace term equals $Z_{2r} - Z_{2r+2u}$.*

**Proof.** (1) $K_u \succeq 0$ and $K_{s-u}\succeq 0$ imply $K_u\circ K_{s-u}\succeq 0$, so conjugating by $D_s^{-1/2}$ preserves PSD; $\sum_z \widetilde L_u(y,z)\sqrt{\mu(z)} = \sqrt{\mu(y)}\sum_z L_u(y,z) = \sqrt{\mu(y)}$. As $s\to\infty$, $K_{s-u}(y,z)\to\psi(y)\psi(z)$ and $D_s(y)\to\psi(y)^2$, so $\widetilde L_u \to K_u$.
(2) By $\mu$-invariance of $L_u$, $\mathbb E_{\mu^2}[L_u(k_x^2)(z)] = \iint \mu(x)\mu(y) k_x(y)^2 dx\,dy = \iint K_r(x,y)^2 dx\,dy = Z_{2r}$. Using $L_u(z,y)/\sqrt{\mu(y)} = \widetilde L_u(z,y)/\sqrt{\mu(z)}$,
$$\mathbb E_{\mu^2}[(L_u k_x(z))^2] = \iint \left(\int \widetilde L_u(z,y) K_r(x,y)\,dy\right)^2 dx\,dz = \operatorname{Tr}\big((K_r\widetilde L_u)(K_r\widetilde L_u)^*\big) = \operatorname{Tr}(K_{2r}\widetilde L_u^2).$$
(3) For all $A \ge B \ge 0$, $A - B \le \sqrt{A^2 - B^2}$ (since $(A-B)^2 = A^2 - 2AB + B^2 \le A^2 - B^2$). Applying this pointwise to $A=\sqrt{L_u(k_x^2)(z)}$ and $B=L_u(k_x)(z)$ and then Jensen's inequality gives $T = \mathbb E_{\mu^2}[A-B] \le \sqrt{\mathbb E_{\mu^2}[\operatorname{Var}_{L_u}(k_x)]}$. Since $e^{G_\mu/2} = M_0 + T$, (3) follows. $\square$

### 1.4 Theorem 1D (PROVED): Infinitesimal-Step Bound & Universal Diffusion Fisher Identity

**Theorem 1D (PROVED).**
1. *(Small-Step Extension of `WILSON_CONDITIONAL_AFFINITY.md` eq. (5)):* For every integer $M \ge 1$ and $u_0$ dividing $D$ with $D = M u_0$ (physical step $\tau = 1/M$), convexity of $H_j = \mathbb E_s \log K_j(X_0, X_j)$ yields the finite inequality
   $$J(qD, D) \le M J(qD, u_0) + M \delta_{u_0} \le M G_{\rm m}(qD, u_0) + 2M\Delta_{qD+u_0} + M\Delta_{u_0}.$$
   In the ordered limits ($D\to\infty$, then $P\to\infty$), for every rational $\tau = 1/M \in (0, 1]$,
   $$j(q) \le \frac{1}{\tau} g_{\rm m}(q, \tau) \le \frac{1}{\tau} g_\mu(q, \tau) \le \frac{1}{\tau} g_{\rm op}(q, \tau), \qquad\text{hence}\qquad j(q) \le \liminf_{\tau\downarrow 0} \frac{g_\mu(q, \tau)}{\tau}.$$
2. *(Universal Continuous-Time Derivative & Diffusion Fisher Identity):* Let $K_t = e^{-t H}$ ($t > 0$) be a symmetric, strictly positive continuous-time semigroup in Perron units ($H\psi = 0$, $H\succeq 0$, $\mu = \psi^2$), with stationary reversible Markov semigroup $Q_t = e^{-t\mathcal L}$ ($\mathcal L = \psi^{-1} H \psi$) and Dirichlet form $\mathcal E_\mu(f,g) = \langle f, \mathcal L g\rangle_\mu$. Then at fixed $r > 0$ (in the stationary limit $s\to\infty$):
   $$\left.\frac{\partial}{\partial u}\right|_{u=0^+} G_\mu(r, u) = -\mathbb E_\mu\!\left[\mathcal E_\mu(k_x^{-1}, k_x^2)\right] \ge 2\,\mathbb E_\mu\!\left[\mathcal E_\mu(k_x, \log k_x)\right] = -2\frac{d}{dr} I(X_0; X_r) = 2\left.\frac{\partial}{\partial u}\right|_{u=0^+} J(r, u).$$
   Moreover, whenever $\mathcal L$ is a **pure diffusion** (e.g. a second-order elliptic operator on a Riemannian manifold, including the **Kogut–Susskind continuous-time Hamiltonian of $SU(2)$ lattice Yang–Mills on $SU(2)^{|E|}$**), **exact equality holds**:
   $$\left.\frac{\partial}{\partial u}\right|_{u=0^+} G_\mu(r, u) = 2\left.\frac{\partial}{\partial u}\right|_{u=0^+} J(r, u) = 2\,\mathbb E_\mu\!\left[I_{\rm Fisher}(Q_r(X,\cdot)\|\mu)\right].$$

**Proof.** (1) By telescoping $H_{qD} - H_{(q+1)D} = \sum_{m=0}^{M-1}(H_{qD+mu_0} - H_{qD+(m+1)u_0})$ and convexity of $H_j$ (`WILSON_CONDITIONAL_AFFINITY.md` §3), each summand is at most $H_{qD} - H_{qD+u_0}$. Subtracting $\delta_D = H_{s-D}-H_s \ge 0$ gives
$$J(qD, D) = H_{qD}-H_{(q+1)D} - \delta_D \le M(H_{qD}-H_{qD+u_0}) = M J(qD, u_0) + M \delta_{u_0}.$$
Applying eq. (2) of `WILSON_CONDITIONAL_AFFINITY.md` to $J(qD, u_0)$ and dividing by $P^3$ proves (1).

(2) Write $\phi(u) := e^{G_\mu(r,u)/2} = \mathbb E_{\mu^2}[\sqrt{Q_u(k_x^2)(z)}]$. At $u=0$, $Q_0 = I$, so $\phi(0) = \mathbb E_{\mu^2}[k_x(z)] = 1$ and $G_\mu(r,0)=0$. Differentiating at $u=0^+$:
$$\left.\frac{\partial}{\partial u}\right|_{u=0^+} G_\mu(r,u) = 2\phi'(0^+) = \mathbb E_{\mu^2}\!\left[\frac{(-\mathcal L(k_x^2))(z)}{k_x(z)}\right] = -\mathbb E_\mu\!\left[\mathcal E_\mu(k_x^{-1}, k_x^2)\right].$$
By de Bruijn's identity, $-\frac{d}{dr} I(X_0; X_r) = -\frac{d}{dr}\mathbb E_{\mu^2}[k_x\log k_x] = \mathbb E_\mu[\mathcal E_\mu(k_x, \log k_x)]$. For any jump/discrete generator with symmetric conductance $c(y,z)\ge 0$, the integrand of $-\mathcal E_\mu(f^{-1}, f^2)$ is $-(f(y)^{-1}-f(z)^{-1})(f(y)^2-f(z)^2) = \frac{(f(y)-f(z))^2(f(y)+f(z))}{f(y)f(z)}$, whereas the integrand of $\mathcal E_\mu(f,\log f)$ is $(f(y)-f(z))(\log f(y)-\log f(z))$. Setting $t = f(y)/f(z) = e^\theta > 0$, their ratio is
$$\frac{(t-1)(t+1)}{t\log t} = \frac{2\sinh\theta}{\theta} \ge 2 \qquad (\forall \theta \in \mathbb R),$$
with equality as $\theta \to 0$. For a pure diffusion with carré du champ $\Gamma$, $\Gamma(f^{-1}, f^2) = (-f^{-2})(2f)\Gamma(f,f) = -2\frac{\Gamma(f,f)}{f}$ while $\Gamma(f, \log f) = \frac{\Gamma(f,f)}{f}$, yielding exact equality $-\mathcal E_\mu(f^{-1}, f^2) = 2\mathcal E_\mu(f,\log f) = 2 I_{\rm Fisher}(f\,d\mu\|\mu)$. $\square$

*Significance:* This theorem settles the tightness of $G_\mu$ relative to $J$ in the continuous-time diffusion regime: passing from $j(q)$ to $\liminf_{\tau\downarrow 0} \tau^{-1}g_\mu(q,\tau)$ incurs **at most an exact factor of $2$** with zero exponential or polynomial degradation! (Confirmed numerically on an asymmetric double-well diffusion in `verify_affinity_and_controls.py`: as grid spacing $dx = 0.2 \to 0.1 \to 0.05$, $\partial_u G_\mu|_{0^+}/\partial_u J|_{0^+} = 2.0658 \to 2.0162 \to 2.0040 \to 2$.)

### 1.5 Theorem 1E (PROVED): Exact Harmonic Oscillator Formulas & 4D Field Benchmarks

Consider a single 1D harmonic oscillator (Ornstein–Uhlenbeck process) of frequency $\omega > 0$ in the stationary limit $s\to\infty$, with $\rho = e^{-\omega r}$, $\alpha = e^{-\omega u}$, and $D := 1 + \rho^2(1 - 2\alpha^2)$.

**Theorem 1E (PROVED).** *For the 1D Ornstein–Uhlenbeck transfer kernel $K_t$ ($\mu = \mathcal N(0,1)$):*
1. *The kernel $B(x,z)$ is exact Gaussian:*
   $$B(x,z) = \frac{\sqrt{\mu(x)\mu(z)}}{((1-\rho^2)D)^{1/4}} \exp\!\left(\frac{\rho^2(1-2\alpha^2)x^2 + 2\rho\alpha xz - \rho^2\alpha^2 z^2}{2D}\right).$$
2. *All six quantities admit exact closed forms:*
   $$\begin{aligned}
   Y(2r) &= -\log(1-\rho^2), \qquad G_\mu^{\rm diag}(r) = \frac{1}{2}\log\frac{1+\rho^2}{1-\rho^2}, \\
   J(r,u) &= \frac{1}{2}\log\!\left(1 + \frac{\rho^2(1-\alpha^2)}{1-\rho^2}\right) = \frac{1}{2}\big(Y(2r) - Y(2r+2u)\big), \\
   G_\mu(r,u) &= \frac{1}{2}\log\!\left(1 + \frac{2\rho^2(1-\alpha^2)}{1-\rho^2}\right) \in [J(r,u),\, 2 J(r,u)], \\
   G_{\rm op}(r,u) &= \log\frac{2\sqrt{D}}{\sqrt{1-\rho^2}\left(\sqrt{(1+\rho^2)(1-\rho^2+2\rho^2\alpha^2)} + \sqrt{(1-\rho^2)D}\right)}, \\
   G_{\rm m}(r,u) &= G_\mu(r,u) - \left(\frac{-\rho^2 + 3\rho^2\alpha^2 - 2\rho\alpha c_*}{D} - \log\frac{1-c_*^2}{D}\right), \quad c_* = \frac{2\rho\alpha}{D + \sqrt{D^2 + 4\rho^2\alpha^2}}.
   \end{aligned}$$
3. *(Exact Two-Regime Expansions):*
   - *Small-step regime ($\epsilon = 1-\alpha^2 \to 0$ at fixed $\rho^2 \in (0,1)$):*
     $$\begin{aligned}
     J &= \frac{1}{2}\frac{\rho^2}{1-\rho^2}\epsilon - \frac{1}{4}\frac{\rho^4}{(1-\rho^2)^2}\epsilon^2 + O(\epsilon^3), \\
     G_{\rm m} &= \frac{\rho^2}{1-\rho^2}\epsilon - \frac{\rho^4(\rho^2+3)}{2(1-\rho^2)^2(1+\rho^2)}\epsilon^2 + O(\epsilon^3), \\
     G_\mu &= \frac{\rho^2}{1-\rho^2}\epsilon - \frac{\rho^4}{(1-\rho^2)^2}\epsilon^2 + O(\epsilon^3), \\
     G_{\rm op} &= \frac{\rho^2}{1-\rho^2}\epsilon - \frac{\rho^4}{2(1-\rho^2)^2}\epsilon^2 + O(\epsilon^3).
     \end{aligned}$$
   - *Massive regime ($\rho^2 \to 0$ at fixed $\alpha^2 \in (0,1)$):*
     $$J = \frac{1-\alpha^2}{2}\rho^2 + O(\rho^4), \quad G_{\rm m}, G_\mu, G_{\rm op} = (1-\alpha^2)\rho^2 + c_\bullet(\alpha^2)\rho^4 + O(\rho^6),$$
     with $c_{\rm m} = \frac{(1-\alpha^2)(3\alpha^2-1)}{2} < c_\mu = \alpha^2(1-\alpha^2) < c_{\rm op} = \frac{1-\alpha^4}{2}$.

**Proof.** Direct Gaussian integration of $L_u(k_x^2)(z)$ gives (1). For $G_\mu$, the precision matrix of $\tau(x,z) \propto B(x,z)\sqrt{\mu(x)\mu(z)}$ is $M = D^{-1}\begin{pmatrix} 1 & -\rho\alpha \\ -\rho\alpha & 1+\rho^2-\rho^2\alpha^2\end{pmatrix}$ with $\det M = 1/D$, immediately yielding $\langle\sqrt\mu, B\sqrt\mu\rangle = (D/(1-\rho^2))^{1/4}$. For $G_{\rm op}$, unitary rescaling $x=t\tilde x, z=t^{-1}\tilde z$ symmetrizes $B$ with $a_1 = \frac{1-\rho^2+2\rho^2\alpha^2}{2D}$, $c_1 = \frac{1+\rho^2}{2D}$, $b_1 = \frac{\rho\alpha}{D}$, $a_1 c_1 - b_1^2 = \frac{1-\rho^2}{4D}$, and Gaussian eigenfunction optimization yields $\|B\|_{2\to 2}^2 = 2\pi c_0^2 / (\sqrt{a_1 c_1} + \sqrt{a_1 c_1 - b_1^2})$. For $G_{\rm m}$, Sinkhorn scaling of the bivariate Gaussian $\tau$ produces a centered bivariate Gaussian $\sigma_{c_*}$ with unit marginal variances and correlation $c_*$ solving $\rho\alpha(1-c^2) = Dc$. All formulas match discretized OU matrices to $< 10^{-9}$ in `verify_affinity_and_controls.py`. $\square$

**Exact 4D Continuum Field Benchmarks (Integrating Theorem 1E over $\mathbb R^3$, $u=1$, $q\to\infty$):**  
(Note: in 4D compact $U(1)$ Maxwell (`WILSON_MAXWELL_OBSTRUCTION.md`) and 4D compact massless scalar (`WILSON_ODD_PRESSURE_TEST.md`), the 6 / 4 zero-mode $\Theta$-factors contribute $O(\log P) = o(P^3)$ per volume; the extensive density comes strictly from the $d_{\rm pol}$ independent harmonic oscillators at each nonzero momentum $\mathbf p$!)

| 4D Model | $Y(2q)/P^3 = 2q p_1(2q)$ | $i_{\rm pair}(q)$ | $g_\mu^{\rm diag}(q)$ | $j(q)$ | $g_{\rm m}(q,1) \sim g_\mu(q,1) \sim g_{\rm op}(q,1)$ |
|---|---|---|---|---|---|
| **Massless Compact Scalar** ($d_{\rm pol}=1$) | $\frac{\pi^2}{720} q^{-3}$ | $\frac{\pi^2}{1440} q^{-3}$ | $\frac{15}{16}\cdot\frac{\pi^2}{720} q^{-3}$ | $\frac{\pi^2}{480} q^{-4}$ | $\frac{\pi^2}{240} q^{-4} = 2 j(q)$ |
| **Compact $U(1)$ Maxwell** ($d_{\rm pol}=2$) | $\frac{\pi^2}{360} q^{-3}$ | $\frac{\pi^2}{720} q^{-3}$ | $\frac{15}{16}\cdot\frac{\pi^2}{360} q^{-3}$ | $\frac{\pi^2}{240} q^{-4}$ | $\frac{\pi^2}{120} q^{-4} = 2 j(q)$ |
| **Massive Free Scalar** ($m > 0$) | $\left(\frac{m}{4\pi q}\right)^{3/2} e^{-2mq}$ | $\frac{1}{2}\left(\frac{m}{4\pi q}\right)^{3/2} e^{-2mq}$ | $\left(\frac{m}{4\pi q}\right)^{3/2} e^{-2mq}$ | $\frac{1-e^{-2m}}{2}\left(\frac{m}{4\pi q}\right)^{3/2} e^{-2mq}$ | $(1-e^{-2m})\left(\frac{m}{4\pi q}\right)^{3/2} e^{-2mq} = 2 j(q)$ |
| **Half-Integer 2-State Gas** (`WILSON_DYADIC_TEST.md` §4) | $\frac{7\pi^2}{5760} q^{-3}$ | — | $\frac{7\pi^2}{5760} q^{-3}$ | $0.0194571\, q^{-4}$ | $\frac{\pi^2}{240} q^{-4}$ |

### 1.6 Obstruction 1F (OBSTRUCTION / NO-GO): Sharpness of General Operator Bounds & the $O(q^{-2})$ Ceiling

**Obstruction 1F (OBSTRUCTION / NO-GO).**
1. *(No general trace-difference bound beats $\log(Z_{2r}-Z_{2r+2u})$):* On the $d$-state uniform reset chain $K(t) = \frac{1}{d}\mathbf 1\mathbf 1^\top + e^{-\omega t}(I - \frac{1}{d}\mathbf 1\mathbf 1^\top)$ ($\rho=e^{-\omega r}$, $\gamma=e^{-\omega u}$), symmetry implies $\mu_{2r}=\mu=\mathrm{Unif}(d)$ and
   $$G_{\rm m}(r,u) = G_\mu(r,u) = G_{\rm op}(r,u) = 2\log\!\left(\frac{1}{d}\sqrt{\gamma(1+(d-1)\rho)^2+(1-\gamma)Z_{2r}} + \frac{d-1}{d}\sqrt{\gamma(1-\rho)^2+(1-\gamma)Z_{2r}}\right).$$
   Taking $\omega r = d^{-3/2}$ and $\omega u = d^{-\alpha}$ ($0 < \alpha < 1$) as $d\to\infty$:
   $$Y(2r) \sim \log d, \qquad Y(2r)-Y(2r+2u) \sim 2 d^{-\alpha} \to 0, \qquad J(r,u) \sim d^{-\alpha}\log d \to 0,$$
   yet $G_{\rm m} = G_\mu = G_{\rm op} \sim (1-\alpha)\log d \sim \log(Z_{2r} - Z_{2r+2u})$. Thus **neither** $G_{\rm m} \le C(Y(2r)-Y(2r+2u))$ **nor** $G_{\rm m} \le C\sqrt{Y(2r)(Y(2r)-Y(2r+2u))}$ holds for general positive symmetric transfers! Indeed, Theorem 1C's bound $e^{G_\mu/2} \le 1 + \sqrt{Z_{2r}-Z_{2r+2u}}$ is **asymptotically sharp** in general.
2. *(Sharpness of the $O(q^{-2})$ ceiling under $p_1(t) = O(t^{-2})$ alone):* On the unbiased hidden-bit chain of `WILSON_RECORD_UPPER.md` §6 ($\alpha = 1/2$, $\omega_j = j/P$), $Y(2a)/P^3 \to \int_0^1 \log(1+e^{-2ax})\,dx \sim \frac{\pi^2}{24 a}$ (so $p_1(t) \sim \frac{\pi^2}{12 t^2} = O(t^{-2})$), while $j(q) \asymp q^{-2}$ and $g_{\rm m}(q,1) = g_\mu(q,1) = g_{\rm op}(q,1) \sim \frac{\pi^2}{12} q^{-2}$. Therefore **no** purely general operator inequality using only transfer positivity and $p_1(t) = O(t^{-2})$ can prove $j(q) = o(q^{-2})$ or $g_{\rm m}(q,1) = o(q^{-2})$! Breaking $O(q^{-2})$ in 4D Wilson theory necessarily requires either sharper pressure decay $p_1(t) = o(t^{-2})$ (Route A) or non-abelian dynamical bounds on $G_\mu$ / $G_\mu^{\rm diag}$ / $\Psi_m$.
3. *(Non-concavity in $u$):* On the asymmetric double-well diffusion $V(x) = 15(x^2-1)^2 + 1.5 x$, numerical evaluation gives $\max_{r,u} G_\mu(r,u)/(u\,\partial_u G_\mu(r,0^+)) \ge 1.500 > 1$, so $u\mapsto G_\mu(r,u)$ is not universally concave in $u$.

---

## Front 2: Explicit Non-Abelian Strip Detectors $A$ and the Quantile Integral $M_{P,D}(t,q)$

Recall from `WILSON_RECORD_UPPER.md` §§4–5 that for any strip observable $|A|\le 1$ on $[0, r] \times \mathbb T_s^3$ ($r = qD$), $g(x,y) = \mathbb E[A\mid X_0=x, X_r=y]$, and $\Xi_0(A) = e^{\mathcal F_q}\mathbb E_\nu |g|^2$, achieving $\limsup_P\limsup_D |\mathbb E_\mu A| > 0$ and $\limsup_P\limsup_D P^{-3}\log\Xi_0(A) \le e^{-2m_* q + o(q)}$ along an unbounded sequence of clocks implies $E_H((0,m_*)) = 0$ (under the ergodic field hypotheses of `WILSON_REFLECTED_INCREMENT.md` §5).

### 2.1 Theorem 2A (PROVED): Signed-Mark Equivalence Lemma

**Theorem 2A (PROVED).** *Let $A$ be any complex (or signed/randomized) strip observable with $|A|\le 1$ and $|\mathbb E_\mu A| \ge 2p_0 > 0$. Define the plain endpoint indicator event $E := \{(x,y) : |g(x,y)| \ge p_0\}$. Then:*
1. $\mu(E) \ge p_0 > 0$, *and*
2. $p_0^2\, e^{\mathcal F_q} \nu(E) \le \Xi_0(A)$, *hence*
   $$\frac{1}{P^3}\log\!\big[e^{\mathcal F_q}\nu(E)\big] \le \frac{1}{P^3}\log\Xi_0(A) + \frac{2\log(1/p_0)}{P^3}.$$
*Conversely, for any endpoint event $E$, $A = \mathbf 1_E$ has $\Xi_0(A) = e^{\mathcal F_q}\nu(E)$. Hence in the ordered limits $D\to\infty$, $P\to\infty$, signed/complex strip cancellations cannot improve the asymptotic rate of $P^{-3}\log\Xi_0(A)$ beyond plain endpoint indicator events (nor below $a_{\rm pair}(q)$).*

**Proof.** Since $|g|\le 1$, $2p_0 \le |\mathbb E_\mu A| = |\mathbb E_\mu g| \le \mathbb E_\mu |g| \le p_0 \mu(E^c) + 1\cdot\mu(E) \le p_0 + \mu(E)$, so $\mu(E) \ge p_0$. Meanwhile $\Xi_0(A) = e^{\mathcal F_q}\mathbb E_\nu[|g|^2] \ge e^{\mathcal F_q}\mathbb E_\nu[|g|^2\mathbf 1_E] \ge p_0^2 e^{\mathcal F_q}\nu(E)$. Taking $P^{-3}\log$ completes the proof. $\square$

### 2.2 Theorem 2B (PROVED / OBSTRUCTION): Quantitative Audit of Five Gauge-Invariant Strip Detectors

Any detector $A$ achieving an extensive drop $P^{-3}\log(1/\nu(A)) = \Omega(1)$ must satisfy two necessary structural constraints:
- **Extensivity constraint:** By data processing, a statistic $T$ taking $N$ values has $D_{\rm KL}(\mu_T\|\nu_T) \le \log N$, so an extensive drop requires constraining $\Omega(P^3)$ spatial degrees of freedom.
- **IR survival constraint:** Because $D\to\infty$ is taken *before* $P\to\infty$ at fixed $q$, any detector sensitive primarily to lattice-scale UV variables is swamped by $O(D^4)$ UV fluctuations.

We evaluate five concrete gauge-invariant $SU(2)$ detectors quantitatively:

1. **Adjoint Rough-Cluster Filter $A_{\rm adj}(K)$ (`WILSON_ADJOINT_PRESSURE.md` §3) — PROVED ZERO DROP:**  
   Restricting the strip to configurations where every distance-$R$ component of rough faces $D=\{1-a_f\ge 1/32\}$ and every component of negative faces $s$ has size $\le K$ (with $K+1 > 2048\cdot 3\pi^2/11$ so $b(K+1)/512 > 4\log D$): by `WILSON_ADJOINT_PRESSURE.md` §3 eq. (1), $\mu(A_{\rm adj}(K)^c) \le 12 (PD)^4 e^{-b(K+1)/512} \to 0$ **AND** $\nu(A_{\rm adj}(K)^c) \le 12 (2q P^3 D^4) e^{-b(K+1)/512} \to 0$ as $D\to\infty$! Thus
   $$\lim_{D\to\infty} P^{-3}\log\nu(A_{\rm adj}(K)) = 0.$$
   *Lesson:* Thermal/short-ring excitations at fixed physical $q$ live entirely in smooth ($1-a_f = O(1/b)$) configurations, not lattice-scale rough clusters.

2. **Global Spatial Center-Winding Neutrality $A_{\rm wind} = \{H(\sigma)=0\}$ (`WILSON_INCREMENT_DYNAMICS.md` §2) — PROVED ZERO DROP PER VOLUME:**  
   By exact $\mathbb Z_2^3$ spatial center symmetry of the periodic torus, the 3 winding bits are equidistributed in both rings ($\mu(A_{\rm wind}) = \nu(A_{\rm wind}) = 1/8$), so $P^{-3}\log(1/\nu(A_{\rm wind})) = (\log 8)/P^3 \to 0$. Similarly, even an electric-flux domain wall in a deconfined short ring ($2q < 1/T_c$) costs only surface area $O(P^2)$, giving $O(P^{-1}) \to 0$ per 3-volume.

3. **Plaquette-Action Anisotropy & Threshold-Bit Count Detectors (`WILSON_THRESHOLD_INSERTION.md` §11, `WILSON_PLAQUETTE_LIMIT.md`) — PROVED $O(D^{-4}) \to 0$ UV SUPPRESSION:**  
   Consider $S = \sum_{f\subset S_r} \epsilon_f B_f$ (or the temporal-minus-spatial plaquette sum $b(E_{\rm tm}-E_{\rm sp})$). On the strip of $N_f \asymp q P^3 D^4$ faces, `WILSON_THRESHOLD_INSERTION.md` §6 and `WILSON_PLAQUETTE_LIMIT.md` §1 give $\operatorname{Var}(S) \asymp q P^3 D^4$. Meanwhile the physical finite-temperature mean shift between $\nu$ (period $2q$) and $\mu$ (period $P$) scales as the energy-momentum density $(\epsilon+p)\cdot q P^3 \asymp q^{-3} P^3$ (independent of $D$!). Hence the signal-to-noise ratio is
   $$\frac{|\mathbb E_\nu S - \mathbb E_\mu S|}{\sqrt{\operatorname{Var}(S)}} \asymp \frac{q^{-3} P^3}{\sqrt{q P^3 D^4}} = O_{P,q}(D^{-2}) \longrightarrow 0, \qquad \frac{D_{\rm KL}(\mu_S\|\nu_S)}{P^3} = O(q^{-7} D^{-4}) \longrightarrow 0 \quad (D\to\infty).$$
   *Lesson:* Any linear sum of lattice-scale plaquettes or threshold indicators has vanishing KL divergence as $D\to\infty$.

4. **Mesoscopic Physical-Scale Strip Detectors (Coarse-Blocked Fields & Smeared Wilson Loops) — EXACT BENCHMARK IN 4D MAXWELL & PHYSICAL CONFINEMENT REGIMES:**  
   To survive $D\to\infty$, the detector must average/block down to physical scale $\ell \sim O(1)$ or $O(q)$ (e.g. $M = (P/\ell)^3$ disjoint cubes measuring smeared spatial/temporal Wilson loops or coarse level-$h$ links as in `WILSON_COARSE_PRESSURE.md`).
   - *Exact 4D Compact $U(1)$ Maxwell / Massless Scalar Benchmark (PROVED):* For each spatial momentum mode $\mathbf p$, $\mu$ has $\operatorname{Var}_\mu(X_0)=1, \operatorname{Cov}_\mu(X_0,X_q)=\rho$, whereas $\nu$ has $\operatorname{Var}_\nu(X_0)=\frac{1+\rho^2}{1-\rho^2}, \operatorname{Cov}_\nu(X_0,X_q)=\frac{2\rho}{1-\rho^2}$. Thus:
     - Optimal **single-cut** energy detector $A_1 = \{\sum_{\mathbf p} \frac{\rho^2}{1+\rho^2} X_0(\mathbf p)^2 \le c P^3\}$ achieves
       $$P^{-3} D_{\rm KL}(\mu_{X_0}\|\nu_{X_0}) = \frac{d_{\rm pol}}{2\pi^2 q^3}\left(\frac{\pi^4}{384} - \frac{3}{16}\zeta(3)\right) = 0.104530 \cdot \frac{Y(2q)}{P^3}$$
       (only **$10.453\%$** of $Y(2q)/P^3$, because single-cut KL is $O(\rho^4)$ at high frequencies!).
     - Optimal **two-cut** detector $A_2$ on $(X_0+X_q, X_0-X_q)$ achieves
       $$P^{-3} D_{\rm KL}(\mu_{X_0,X_q}\|\nu_{X_0,X_q}) = \frac{1}{2}\frac{Y(2q)}{P^3} = \frac{d_{\rm pol}\pi^2}{1440 q^3}$$
       (exactly **$50.000\%$** of $Y(2q)/P^3$, matching the hard lower bound $a_{\rm pair}(q) = i_{\rm pair}(q) = \frac{d_{\rm pol}\pi^2}{1440 q^3}$).
   - *Physical Regime Diagnosis for 4D $SU(2)$ Yang–Mills:* For $2q < 1/T_c$ (deconfined short ring), an extensive array of $M=(P/\ell)^3$ mesoscopic temporal-spatial Wilson loops $W_j(q, R)$ of height $q$ and width $R$ (which ARE measurable on the strip $[0,q]$!) distinguishes the confined area-law potential ($\sigma R$) in $\mu$ from the Debye-screened potential in $\nu$ with an $\Omega(P^3)$ drop. **Crucial caveat:** this only operates at finite $q < 1/(2T_c)$; for the required asymptotic regime $q \to \infty$ ($2q \gg 1/T_c$), both rings are already in the confined phase, where the *unrestricted* $Y(2q)/P^3$ is itself expected to be $O(e^{-2m_* q})$.

5. **Direct Quantile Integral $M_{P,D}(t, q) = \mathbb E[e^{-(t/P^3) I_q}]$ (`WILSON_REFLECTED_INCREMENT.md` §6) — EXACT ANALYSIS & MIXTURE OBSTRUCTION:**
   - *Exact Convexity & Tail Bound (PROVED):* $\psi(\lambda) := \log M_{P,D}(\lambda P^3, q)$ is convex on $[0,1]$ with $\psi(0)=\psi(1)=0$. For every $\lambda \in (0, 1/2]$ and $a \ge 0$, Cauchy–Schwarz (using $\mathbb E[e^{-2\lambda I_q}] \le 1$) gives
     $$\sqrt{\mathbb P(I_q / P^3 \le a)} \ge M_{P,D}(\lambda P^3, q) - e^{-\lambda a P^3}.$$
   - *Exact 1D Harmonic Oscillator Formula (PROVED):* Conditional on $X_{2q}$, $(X_0, X_q)$ has correlation $r_{\rm cond} = \rho/\sqrt{1+\rho^2}$, giving
     $$\mathbb E\!\left[e^{-\lambda I_q(\mathbf p)}\right] = \frac{(1+\rho^2)^{(1-\lambda)/2}}{\sqrt{1 + (1-\lambda^2)\rho^2}}, \qquad (\rho = e^{-q|\mathbf p|}).$$
     At fixed $t > 0$ ($\lambda = t/P^3 \to 0$), the variance term is $O(t^2/P^3)\to 0$, so $M_{P,D}(t,q) \to \exp(-t\cdot j_{\rm pair}(q))$ where $j_{\rm pair}(q) = \lim_P P^{-3} J(q,q) = \frac{7}{16}\frac{d_{\rm pol}\pi^2}{720 q^3}$ for 4D massless scalar / Maxwell. At macroscopic $\lambda = 1/2$, $-\frac{2}{P^3}\log M_{P,D}(P^3/2, q) \to 0.518632 \cdot j_{\rm pair}(q)$ in 4D massless scalar.
   - *Obstruction for Macroscopic $\lambda = 1/2$ without Ergodicity (OBSTRUCTION / NO-GO):* In a non-ergodic mixture $\mathbb P = \frac{1}{2}\mathbb P_{\rm gapped} + \frac{1}{2}\mathbb P_{\rm gapless}$, $M_{P,D}(P^3/2, q) \ge \frac{1}{2} M_{\rm gapped}(P^3/2, q)$, so $-\frac{2}{P^3}\log M_{P,D}(P^3/2, q) \sim e^{-2mq}$ even though the gapless phase has probability $1/2$! Even under ergodicity, $\mathbb P(S < x/2)$ can decay sub-exponentially in $P^3$ (e.g. $e^{-c P}$ for a massless scalar), so macroscopic $\lambda = 1/2$ cannot replace fixed $t_0 > 0$ in `WILSON_REFLECTED_INCREMENT.md` eq. (11).

---

## Front 3: Attacking the Remaining Massless Scalar Mode $c_F v^2$ (and Photon/Vector $c_4 v^4$)

Recall from `WILSON_BAND_RIGIDITY.md` that every fixed bounded local reading $F$ of physical side $a$ has
$$\nu_F(0 < E \le v) = c_F v^2 + o(v^2), \qquad c_F \ge 0.$$
Previously, `WILSON_SOURCE_FURTHER.md` proved $c_F > 0 \implies \liminf_{q\to\infty} q^4 p_1(2q) > 0$, and `WILSON_SOURCE_RIGIDITY.md` proved $c_F > 0 \implies p_L(h)/|h|^{4/3} \to \infty$. We now prove **three new theorems** significantly sharpening these exclusions.

### 3.1 Theorem 3A (PROVED / PROVED CONDITIONALLY): Exact Four-Cut Ring Identity & Sharpened `WILSON_SOURCE_FURTHER.md`

**Lemma 3A.1 (PROVED — Unconditional Finite Ring Identity).** *On any positive symmetric transfer ring of length $s$ with four cuts at $s-T, 0, q, q+T$ ($q, T > 0$, $q+2T < s$):*
1. $$I(X_{-T}, X_0;\, X_q, X_{q+T}) - I(X_0; X_q) = (H_{s-q-2T} - H_{s-q}) - 2(H_{s-T} - H_s) \le \Delta_{q+2T}.$$
2. *For all $v, u > 0$ with $v+u < s$,*
   $$I_v - I_{v+u} = J(v, u) - J(s-v-u, u) \le J(v, u),$$
   *and $J(qD, D)$ is monotone nonincreasing in $q$.*

**Proof.** (1) The four-cut density is $P(a,b,c,d) = K_T(a,b)K_q(b,c)K_T(c,d)K_{s-q-2T}(d,a)/Z_s$ and the two marginals are $P(a,b)=K_T(a,b)K_{s-T}(b,a)/Z_s$, $P(c,d)=K_T(c,d)K_{s-T}(d,c)/Z_s$. Dividing and taking expectation of the logarithm yields
$$I(X_{-T}, X_0; X_q, X_{q+T}) = Y(s) + H_q + H_{s-q-2T} - 2 H_{s-T}.$$
Subtracting $I(X_0; X_q) = Y(s) + H_q + H_{s-q} - 2 H_s$ gives the exact identity. Since $H_{s-T} - H_s = \delta_T \ge 0$ and $H_{s-q-2T} - H_{s-q} \le H_{s-q-2T} - H_s = \delta_{q+2T} \le \Delta_{q+2T}$ (`WILSON_RECORD_UPPER.md` §1), the upper bound follows.
(2) By the chain rule on $(X_0, X_v, X_{v+u})$, $I_{v+u} + J(v,u) = I(X_0; X_v, X_{v+u}) = I_v + I(X_0; X_{v+u}\mid X_v) = I_v + J(s-v-u, u)$, and $J(s-v-u,u)\ge 0$. Monotonicity of $J(qD, D) = \sum_{i=qD}^{(q+1)D-1}(H_i-H_{i+1}) - \delta_D$ follows from convexity of $H_i$ (D251–252). $\square$

**Theorem 3A (PROVED CONDITIONALLY — hypotheses of `WILSON_SOURCE_FURTHER.md` §1).** *Let $i_{\rm pair}(q) := \limsup_P\limsup_D P^{-3} I(X_0; X_{qD})$. For every fixed-size bounded reading $F$ (side $a$) and every sufficiently large integer $q$,*
$$c_F(q)^2 + \int_0^\infty c_F(q+r)^2\,dr \le C_a\, i_{\rm pair}(q) \le C_a \min\!\left\{2q p_1(2q) - d_{\rm KL}(q),\ \sum_{m=q}^\infty j(m)\right\},$$
*where $d_{\rm KL}(q) = \liminf_P\liminf_D P^{-3} D_q^{\rm KL}$. For $\mathcal S F = 0$, the weight $(1+r)^4$ can be inserted inside the integral.*

**Proof.** In `WILSON_SOURCE_FURTHER.md` §4 (line 77), the vectors $U, V$ are supported inside $[-T, 0]$ and $[q, q+T]$ with fixed $T = 2b L_k$. By data processing and Lemma 3A.1(1), $I(U;V) \le I(X_{-T}, X_0; X_q, X_{q+T}) \le I(X_0; X_q) + \Delta_{q+2T}$. Replacing $(2 + \frac{2q}{P-2q})Y_P(2q)$ in line 78 of `WILSON_SOURCE_FURTHER.md` by $I(X_0; X_q) + \Delta_{q+2T}$, dividing by $P^3$, and noting $\Delta_{q+2T}/P^3 \to 0$ as $P\to\infty$ at fixed $q, k$ gives $i_{\rm pair}(q)$ on the right-hand side. Finally, $i_{\rm pair}(q) \le 2q p_1(2q) - d_{\rm KL}(q)$ by `WILSON_RECORD_UPPER.md` eq. (1), and telescoping Lemma 3A.1(2) from $q$ to $M$ gives $i_{\rm pair}(q) \le i_{\rm pair}(M) + \sum_{m=q}^{M-1} j(m) \to \sum_{m=q}^\infty j(m)$ as $M\to\infty$ since $i_{\rm pair}(M) \le 2M p_1(2M) \to 0$. $\square$

### 3.2 Theorem 3B (PROVED CONDITIONALLY — Main New Theorem): Direct Single-Clock Exclusion of $c_F v^2$ and $\mathcal S F=0$ Quartic $c_4 v^4$ via $q^4 j(q)$

**Theorem 3B (PROVED CONDITIONALLY — hypotheses of `WILSON_BAND_RIGIDITY.md`, `WILSON_SOURCE_LIMIT.md`, and `WILSON_REFLECTED_INCREMENT.md` (2)).**  
*Let $F$ be any fixed real bounded local reading ($|F|\le 1$) supported in a cube of physical side $a > 0$, with quadratic band coefficient $c_F = \lim_{v\downarrow 0} v^{-2}\nu_F(0 < E \le v) \ge 0$ along a common extraction.*
1. *(Massless Scalar Mode Exclusion):* There exist constants $C_a, C'_a > 0$ depending only on $a$ and the reference inputs such that if $c_F > 0$,
   $$\frac{c_F}{\log(2 + C_a / c_F)} \le C'_a \liminf_{q\to\infty} q^2 \sqrt{j(q)}.$$
   In particular, if $\liminf_{q\to\infty} q^4 j(q) = 0$ — along **even a single unbounded subsequence** of clocks $q_k \to \infty$ (or via $\liminf q^4 g_{\rm m}(q,1) = 0$, $\liminf q^4 g_\mu(q,1) = 0$, or $\liminf q^4 g_{\rm op}(q,1) = 0$) — then
   $$c_F = 0 \qquad\text{for EVERY fixed bounded local reading } F.$$
2. *(Massless Photon / Vector Quartic Exclusion for $\mathcal S F = 0$):* For any fixed bounded local reading $F$ with $\mathcal S F = 0$ (including all $1$-, $2$-, and $3$-odd readings such as $F_{\mu\nu}$-type observables, which were not covered by `WILSON_ODD_UPPER.md` (2) or `WILSON_ORIENTATION_SUM.md`!), put $w_q := q^4 \nu_F([u/q, 2u/q])$ ($u = 1/(16a)$). Then for every large integer $q$,
   $$\frac{w_q}{\log(2 + C_a / w_q)} \le C'_a\, q^2\sqrt{j(q)}.$$
   In particular, if $\lim_{q\to\infty} q^4 j(q) = 0$ (equivalently, by monotonicity of $j(q)$, if $2^{4k} j(2^k) \to 0$ on dyadic clocks!), then $\nu_F(0 < E \le v) = o(v^4)$ as $v\downarrow 0$ for every fixed bounded reading with $\mathcal S F = 0$.

**Complete Proof.** We prove (2) first, then deduce (1) via the first time difference.

*Step 1 (Sub-Gaussian block sum at scale $L$):* Let $G$ be a fixed real reading ($|G|\le 1$) supported in a cube of side $a' > 0$ with facing time plane at $t=0$ and $\mathcal S G = 0$. Set $b_0 := 2a'$ and, for integer $q \ge 4 b_0$, put $L := \lfloor q / b_0 \rfloor$ and
$$X_L := L^{-2} \sum_{r=0}^{L-1} \sum_{z \in \{0,\dots,L-1\}^3} \tau_{(b_0 r,\, b_0 z)} G,$$
with grid steps rounded consistently to ticks. The support of $X_L$ lies inside $[0, q] \times [-q, q]^3$ (after a spatial centering shift, which leaves $\nu_{X_L}$ unchanged). Because $\mathcal S G = 0$, the unconditional quadratic source bound of `WILSON_SOURCE_LIMIT.md` eq. (1) applied to $I = \{0,\dots,L-1\}^4$ with uniform coefficients $h_z = h L^{-2}$ ($\sum_{z\in I} h_z^2 = h^2$) gives, for every fixed $h \in \mathbb R$ and every fixed $L$,
$$\limsup_{P\to\infty}\limsup_{D\to\infty} \log\mathbb E_{P,D} e^{h X_L} \le C h^2, \qquad\text{hence}\qquad \limsup_{P\to\infty}\limsup_{D\to\infty} \mathbb E_{P,D}[\cosh(\lambda X_L)] \le e^{C\lambda^2},$$
with $C > 0$ **independent of $L$ and $q$**.

*Step 2 (Pointwise truncation at finite cutoff):* For any $M > 0$, define the bounded reading
$$Y_q := \frac{1}{M}\operatorname{clip}(X_L, -M, M), \qquad |Y_q| \le 1, \quad \operatorname{supp}(Y_q) \subset [0, q]\times[-q, q]^3.$$
Since $t^2 \le 4 e^{-2} e^t$ for all $t \ge 0$, applying this to $t = \lambda(|x|-M)_+$ ($\lambda > 0$) gives the elementary pointwise inequality
$$(x - M \cdot \tfrac{1}{M}\operatorname{clip}(x, -M, M))^2 = (|x|-M)_+^2 \le \frac{4}{e^2\lambda^2} e^{\lambda(|x|-M)} \le \frac{8}{e^2\lambda^2} e^{-\lambda M}\cosh(\lambda x).$$
Taking expectations at finite $P, D$, taking $\limsup_P\limsup_D$, and choosing the optimal $\lambda = M/(2C)$ yields
$$\limsup_{P\to\infty}\limsup_{D\to\infty} \mathbb E_{P,D}\!\left[(X_L - M Y_q)^2\right] \le \frac{32 C^2}{e^2 M^2} e^{-M^2 / (4C)}. \tag{$\star$}$$

*Step 3 (Macroscopic spectral weight on $[u/q, 2u/q]$):* Set $u := \frac{1}{8 b_0}$, so $[u/q, 2u/q] \subset \left[\frac{1}{8 b_0 L}, \frac{1}{4 b_0 L}\right]$ (up to the negligible factor $q/(b_0 L) = 1 + O(1/q)$, so restrict to $[1.1 u/q, 1.9 u/q]$ for large $q$). At finite $P, D$, the positive spectral measure $\nu_{X_L}^{(P,D)}$ multiplies $\nu_G^{(P,D)}$ by
$$\Phi_{L,D}(E, \mathbf p) = L^{-4}\left|\sum_{r=0}^{L-1} e^{-b_{0,D} r E}\right|^2 \prod_{\ell=1}^3 \left|\sum_{d=0}^{L-1} e^{i b_{0,D} d p_\ell}\right|^2.$$
On $E \in [1.1 u/q, 1.9 u/q]$ inside the momentum cone $|\mathbf p|_\infty \le E$ (`WILSON_MOMENTUM_UPPER.md`), $b_0 L E \le 1/4$, so each term in the time sum is $\ge e^{-1/4}$ and each spatial sum has real part $\ge L \cos(1/4)$. Thus $\Phi_{L,D}(E,\mathbf p) \ge c_2 L^4$ with $c_2 := e^{-1/2}\cos^6(1/4) \approx 0.501834$. Testing against a continuous bump $\chi \in C_c((u/q, 2u/q))$ with $\mathbf 1_{[1.1u/q, 1.9u/q]} \le \chi \le 1$ and passing to the common extraction gives
$$\liminf_{P\to\infty}\liminf_{D\to\infty} \nu_{X_L}^{(P,D)}([u/q, 2u/q]) \ge c_2 L^4 \nu_G([1.1 u/q, 1.9 u/q]).$$

*Step 4 (Triangle inequality & `WILSON_REFLECTED_INCREMENT.md` (2)):* At every finite $P, D$, the reflected measure $\nu_H^{(P,D)}(S)$ is a positive semidefinite Hilbert quadratic form $\|\Pi_S \Phi(H)\|^2$ satisfying $\nu_H^{(P,D)}(S) \le \nu_H^{(P,D)}(\mathbb R) = \mathbb E_{P,D}[(\theta H)H] \le \mathbb E_{P,D}[H^2]$. By Minkowski's inequality at finite $P, D$,
$$\sqrt{\nu_{M Y_q}^{(P,D)}([u/q, 2u/q])} \ge \sqrt{\nu_{X_L}^{(P,D)}([u/q, 2u/q])} - \sqrt{\mathbb E_{P,D}[(X_L - M Y_q)^2]}.$$
Let $\gamma_q := c_2 L^4 \nu_G([1.1 u/q, 1.9 u/q])$. If $\gamma_q > 0$, choose $M = M(\gamma_q)$ such that the right-hand side of $(\star)$ is at most $\gamma_q / 4$; explicitly, $M^2 = 4C \log(2 + K_0 / \gamma_q)$ for a constant $K_0 = K_0(C)$ suffices. Taking $\limsup_P\limsup_D$ along the common extraction gives
$$\limsup_{P\to\infty}\limsup_{D\to\infty} \nu_{Y_q}^{(P,D)}([u/q, 2u/q]) \ge \frac{\gamma_q}{4 M^2} = \frac{\gamma_q}{16 C \log(2 + K_0 / \gamma_q)}.$$
Since $|Y_q|\le 1$ is supported in $[0, q]\times[-q, q]^3$ ($w_0 = 1$), applying `WILSON_REFLECTED_INCREMENT.md` eq. (2) directly yields
$$\left(\frac{\gamma_q}{16 C \log(2 + K_0 / \gamma_q)}\right)^2 \le C_{1, u, 2u}\, q^4 j(q). \tag{$\star\star$}$$
Since $L = \lfloor q/b_0\rfloor \asymp q$, $(\star\star)$ directly proves part (2) (taking $G = F$ when $\mathcal S F = 0$, and summing dyadic shells $[v/2, v]$ when $q^4 j(q)\to 0$).

*Step 5 (Deduction of Part (1) for arbitrary $F$):* Given any fixed bounded reading $F$ of side $a$ with $c_F > 0$, split $F = F_+ + F_-$ under time reflection about its center. By `WILSON_BAND_RIGIDITY.md` §5, $\nu_{F_-}(0 < E \le v) = O(v^4)$, so $F_+$ has the identical quadratic limit $\nu_{F_+}(0 < E \le v) = c_F v^2 + o(v^2)$. As in `WILSON_SOURCE_FURTHER.md` §5, define $G := (F_+ - \tau_{2d} F_+)/2$ with $d = a/2$; then $|G|\le 1$, $\operatorname{supp}(G)$ has side $a' = 2a$ ($b_0 = 4a$), $G$ is odd under time reflection (so $\mathcal S G = 0$), and $d\nu_G = \frac{1}{4}(1 - e^{-2dE})^2\,d\nu_{F_+}$. For all sufficiently large $q$,
$$\nu_{F_+}([1.1 u/q, 1.9 u/q]) = c_F(1.9^2 - 1.1^2) u^2 q^{-2} + o(q^{-2}) = 2.4 c_F u^2 q^{-2} + o(q^{-2}) \ge 2 c_F u^2 q^{-2},$$
and on $[1.1 u/q, 1.9 u/q]$ we have $1 - e^{-2dE} \ge d u / q$, so
$$\gamma_q = c_2 L^4 \nu_G([1.1 u/q, 1.9 u/q]) \ge c_3 c_F > 0 \qquad (\text{for all large } q, \text{ with } c_3 = c_3(a) > 0).$$
Plugging $\gamma_q \ge c_3 c_F$ into $(\star\star)$ and taking $\liminf_{q\to\infty}$ proves (1). Finally, monotonicity of $j(q)$ (Lemma 3A.1(2)) implies that $2^{4k} j(2^k) \to 0 \implies q^4 j(q) \to 0$ for all $q$. $\square$

**Check of Theorem 3B against ALL Gapless Controls:**
- **4D Compact $U(1)$ Maxwell:** $q^4 j(q) \to \frac{\pi^2}{240} > 0$, and $F_{01}$ (odd in 2 axes, $\mathcal S F_{01} = 0$) has $\nu_{F_{01}}(0<E\le v) \sim c_4 v^4$ ($c_4 > 0$). **EXACT POWER MATCH!**
- **4D Massless Compact Scalar (`WILSON_ODD_PRESSURE_TEST.md`):** $q^4 j(q) \to \frac{\pi^2}{480} > 0$, and $\sin\Phi_a$ has $c_F > 0$. **EXACT POWER MATCH!**
- **4D Half-Integer Gas (`WILSON_DYADIC_TEST.md` §4):** $q^4 j(q) \to 0.019457 > 0$. **CONSISTENT!**
- **Biased Hidden-Bit Model (`WILSON_RECORD_UPPER.md` §6):** Has $q^4 p_1(2q) \asymp q^2 \to \infty$ (so `WILSON_SOURCE_FURTHER.md` fails completely), yet $q^4 j(q) \asymp q^4 e^{-2mq} \to 0$ — demonstrating that Theorem 3B is **strictly stronger** than `WILSON_SOURCE_FURTHER.md`!

### 3.3 Theorem 3C (PROVED CONDITIONALLY): Scaling-Dimension Exclusion ($\Delta < 25/8$) on Scheduled Reference Cubes

**Theorem 3C (PROVED CONDITIONALLY — hypotheses of `WILSON_THRESHOLD_INSERTION.md` §§6–10 and `WILSON_STENCIL_SUMS.md` §1).**  
*Work on the scheduled $SU(2)$ Wilson reference cubes of side $n = P_p D_N$ at fixed physical period $P_p$ under the slowly changing calendar of `WILSON_THRESHOLD_INSERTION.md` §6. Let $Y_N = \sum_{x \in Q_a} w_x (A_x - \mathbb E A_x)$ be any linear combination of fixed-lattice-stencil bounded Borel gauge-invariant readings ($|A_x|\le 1$) in a physical cube $Q_a$ of side $a$, with $\|w\|_2 \le C D_N^{\Delta - 2}$ (corresponding to continuum smearing dimension $\Delta$).*
1. *For every $\alpha \in (4, 25/4)$ and every fixed physical separation $t > 2a$, for all sufficiently large $N$,*
   $$|\operatorname{Cov}(Y_N, \tau_{t e_0} Y_N)| \le a^4 C^2 (t - a)^{-\alpha} D_N^{2\Delta - \alpha}.$$
2. *If $\Delta < 25/8$ (which includes every massless scalar $\Delta = 1$, every abelian field strength $\Delta = 2$, and every $\Delta = 3$ operator!), the separated physical covariance vanishes identically as $D_N \to \infty$ at every fixed $P_p$, hence $\nu_Y \equiv 0$ and $c_Y = 0$.*
3. *At the borderline $\Delta = 25/8$ (if rescaled to a finite nonzero limit $R_Y(x)$), $|R_Y(x)| \le C_\alpha (|x|-a)^{-\alpha}$ for all $\alpha < 25/4$, forcing $\nu_Y(0 < E \le v) = O_\alpha(v^\alpha)$, hence $c_Y = 0$ AND vanishing quartic and sextic coefficients (matching the 1-clock $E^{21/4}$ control of `WILSON_THRESHOLD_INSERTION.md` §12, which has $\nu(0<E\le v) \sim v^{25/4}$!).*

**Proof.** Under `WILSON_THRESHOLD_INSERTION.md` §7 eq. (10) and `WILSON_STENCIL_SUMS.md` §3, for lattice separation $r \ge \exp(Q^{30})$ ($Q = \log H_N \sim \log\log n$), $|\operatorname{Cov}(A_x, A_y)| \le \exp(C_p Q^{22}) r^{-25/4}$. For any fixed $\alpha < 25/4$ and fixed physical $t > 2a$, every pair $x \in Q_a$, $y \in Q_a + t e_0$ has lattice separation $r \ge (t-a) D_N \gg \exp(Q^{30})$ and $\exp(C_p Q^{22}) r^{\alpha - 25/4} \le 1$ eventually, so $|\operatorname{Cov}(A_x, A_y)| \le ((t-a)D_N)^{-\alpha}$. By Schur's test on the $(a D_N)^4 \times (a D_N)^4$ off-diagonal block,
$$|\operatorname{Cov}(Y_N, \tau_{t e_0} Y_N)| \le \|w\|_2^2 \cdot (a D_N)^4 ((t-a)D_N)^{-\alpha} \le C^2 a^4 (t-a)^{-\alpha} D_N^{2\Delta - \alpha}.$$
Parts (2) and (3) follow immediately from $R_Y(t,0) = \int_{E>0} e^{-tE} d\nu_Y(E) \ge e^{-1}\nu_Y(0<E\le 1/t)$. $\square$

*Honest Scope & Control Check:* Theorem 3C uses the simplicity of $SU(2)$ (`ref_low` below degree $4$ in `WILSON_THRESHOLD_INSERTION.md` §3), which fails for $U(1)$ Maxwell ($\Delta(F_{\mu\nu})=2$) and compact scalar ($\Delta(\sin\phi)=1$). It does **not** rule out $c_F > 0$ for dimension $\Delta \ge 4$ operators ($\operatorname{tr} F^2$, whose UV renormalization needs $\|w\|_2 \sim D_N^2$) or for arbitrary nonlinear bounded functions of macroscopic physical Wilson loops. Those remain governed by **Theorem 3B**.

---

## Open Targets & Concrete Handoffs for Wave 2

1. **Handoff to Agent 1 (Route A — Pressure & Dyadic Tests):**
   - **Target 1 ($q^4 p_1(2q) \to 0$ / $q^4 j(q) \to 0$):** By **Theorem 3B**, breaking the 4D Maxwell $q^{-4}$ barrier — proving $\liminf_{q\to\infty} q^4 j(q) = 0$ or $\liminf_{q\to\infty} q^4 p_1(2q) = 0$ (even on a single subsequence of clocks!) — IMMEDIATELY eliminates **every** massless scalar mode ($c_F = 0$ for all fixed bounded local readings), and $2^{4k} j(2^k) \to 0$ eliminates **every** massless photon/vector quartic mode ($\nu_F(0<E\le v)=o(v^4)$ for all $\mathcal S F = 0$ readings)!
   - **Target 2 (Connecting $\mathcal C_m$ and $G_{\rm op}$):** By **Theorem 1B**, $g_{\rm op}(a, h) \le \frac{1}{m}\psi_m(a,h) + 2a\, p_1(2ma)$ with $\frac{\Psi_m}{m} = \mathcal C_m(\nu_0) - \mathcal C_m(\nu)$. Any coarse-pressure upper bound on $\mathcal C_m(\nu_0) - \mathcal C_m(\nu)$ (via `WILSON_COARSE_PRESSURE.md`'s level-$h$ sampled bands!) directly bounds $j(q)$!
2. **Handoff to Agent 3 (Route C — Strong/Weak Crossover & Adjoint/Center Dynamics) & Agent 4 (Route D — RG Bridge):**
   - **Target 3 (Single-Cut Bhattacharyya Affinity $G_\mu^{\rm diag}(q)$ and Infinitesimal Fisher Rate $\tau^{-1} g_\mu(q, \tau)$):** By **Theorem 1A** and **Theorem 1D**, we have TWO sharp, Perron-free, tensorizing upper bounds on $j(q)$:
     - $j(q) \le \liminf_{\tau\downarrow 0} \tau^{-1} g_\mu(q, \tau)$, which equals $2 \mathbb E_\mu[I_{\rm Fisher}(Q_q\|\mu)]$ in the continuous-time Kogut–Susskind diffusion limit (losing only a factor of $2$ to $j(q)$!). Can Bakry–Émery / Log-Sobolev / block-spin RG bounds on the Kogut–Susskind diffusion or coarse-blocked $SU(2)$ kernel bound $\mathbb E_\mu[I_{\rm Fisher}(Q_q\|\mu)]$ per physical 3-volume?
     - $g_\mu(q, u) \le g_\mu^{\rm diag}(q) = 2\lim P^{-3}\log\int\sqrt{\mu(x) D_{2q}(x)}\,dx$, which depends ONLY on the single-cut marginals $\mu$ and $\mu_{2q}$!
   - **Target 4 (Closing the Gap Between Theorem 3C and Nonlinear Macroscopic Readings):** Theorem 3C kills all linear stencil sums with $\Delta < 25/8$ on the scheduled cubes. Can the RG two-source calculation of `WILSON_THRESHOLD_INSERTION.md` §8 be extended to a **fixed physical-size smeared Wilson loop** (or a level-$k$ coarse link observable at physical scale $a$, where $k$ is fixed rather than $N$) to rule out $c_F > 0$ directly on the scheduled cubes?
3. **Handoff to Agent 5 (Red Team):**
   - Audit **Theorem 3B** (especially the exact rounding of $b_{0,D}$ and the finite-$P,D$ Minkowski inequality $\sqrt{\nu_{M Y_q}} \ge \sqrt{\nu_{X_L}} - \sqrt{\mathbb E[(X_L-M Y_q)^2]}$) and **Theorem 1D** (especially whether the diffusion limit $D\to\infty$ of the discrete-time Wilson transfer commutes with $\tau\downarrow 0$).
4. **Handoff to Agent 6 (Lean 4 Formalization):**
   - Clean, completely finite, self-contained candidates ready for Lean 4 formalization:
     - **Theorem 1A** ($G_\mu(r,u) \le G_\mu^{\rm diag}(r) \le Y(2r)$ via Cauchy–Schwarz),
     - **Theorem 1B** ($\Psi_m/m = \mathcal C_m(\nu_0)-\mathcal C_m(\nu)$ and tightened sandwich $G_{\rm op} \le \Psi_m/m + Y(2mr)/m$),
     - **Theorem 1C** ($\mathbb E_{\mu^2}[\operatorname{Var}_{L_u}(k_x)] = \operatorname{Tr}(K_{2r}(I-\widetilde L_u^2))$),
     - **Lemma 3A.1** (exact 4-cut identity $I(X_{-T},X_0;X_q,X_{q+T}) - I_q = (H_{s-q-2T}-H_{s-q}) - 2(H_{s-T}-H_s)$ and $I_v - I_{v+u} = J(v,u) - J(s-v-u, u)$),
     - **Theorem 2A** (signed-mark equivalence $p_0^2 e^{\mathcal F_q}\nu(E) \le \Xi_0(A)$),
     - **Pointwise sub-Gaussian truncation lemma** $(|x|-M)_+^2 \le \frac{8}{e^2\lambda^2} e^{-\lambda M}\cosh(\lambda x)$.
