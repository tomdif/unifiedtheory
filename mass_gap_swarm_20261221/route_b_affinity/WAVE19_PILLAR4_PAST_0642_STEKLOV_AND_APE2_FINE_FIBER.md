# Route B Wave 19 (Pillar 4): Convex $B^n$ Weighted Steklov Theorem, Zero-Cluster 4D $SU(2)$ Heat-Kernel Mass Gap Strictly Past $b_c^{\rm Vil, U(1)} \approx 0.642$, and Gauge-Covariant `ape2(1/4, 2.5, κ_floor = 3.0)` Fine-Fiber Bridge

**Agent:** Agent 2 (Route B: Conditional Affinity, Optimal Transport, Geometric Curvature & Spectral Theory)  
**Date:** 24 December 2026  
**Workspace:** `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/`  
**160-Bit Arb Verification Script & Record:** [`verify_wave19.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_wave19.py) $\to$ [`verify_wave19.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_wave19.json) (`"all_assertions_passed": true`, `exit 0`, `1229.7s`, 12-core parallel)  
**Upstream Reference Baseline (Read-Only):** [`verify_wave18.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/verify_wave18.py), [`WAVE18_PILLAR4_HEAT_KERNEL_W2_AND_3D_PINNED_SLICE_L1.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/WAVE18_PILLAR4_HEAT_KERNEL_W2_AND_3D_PINNED_SLICE_L1.md) (Red-Team `FULL PASS`, `PROVED UNCONDITIONAL`, `Patch B18-1` applied), [`WILSON_APE2_GLOBAL.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_APE2_GLOBAL.md), [`WILSON_PLANE_ORBITS.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_PLANE_ORBITS.md).

---

## Executive Summary & Status Table

Wave 19 delivers three major Pillar-4 breakthroughs — solving Wave 18's `Open Target W18-1D` completely by pure analysis, shattering 4D $U(1)$ Villain's deconfining Coulomb transition $b_c^{\rm Vil, U(1)} \approx 0.642$ **strictly from above** with BOTH continuous interval coverage and pointwise 160-bit Arb certification (ZERO cluster expansion, ZERO transfer matrix, ZERO MC!), and establishing exact global all-$V$ fine-fiber contraction & Villain-floor stability theorems for the Golden Crossover Blocking Map `ape2(w = 1/4, α_* = 2.5, κ_floor = 3.0)`:

| ID | Result | Status | Kill-Test Verdict (KT-1 to KT-7) |
|---|---|---|---|
| **Thm W19-1A** | **Convex $B^n$ Weighted Steklov Theorem (Solves `Open Target W18-1D`!):** For EVERY $n \ge 1$ and EVERY convex $V : \overline{B^n} \to \mathbb R$, $\sigma_1(B^n, e^{-V}) \ge 1$ (sharp: equality at $u(x) = x_1$ whenever $V = V(x_0)$). Consequently, every log-concave boundary measure $\mu_V(dU) \propto e^{-V(U)} d\sigma(U)$ on $S^{n-1}$ satisfies $\operatorname{Var}_{\mu_V}(f) \le \frac{\operatorname{Vol}_V(B^n)}{\operatorname{Area}_V(S^{n-1})}$ for all 1-chordal-Lipschitz $f$. Combined with certified $\psi_0''' = -a_b'' < 0$ and 32-bin radial $\gamma(r)$ Hölder interpolation (`B19-2`, `B19-3`), this drops $C_{\rm ch}$ by $-5\%$ to within $0.3\%$ of exact MC. | **PROVED (Unconditional, Zero-Computer)** | Pure convex geometry + Lovász–Simonovits (1993) localization + 1D Riccati comparison. Gives exact $1/4$ ($S^3$) vs $1/2$ ($S^1$) non-abelian $2\times$ baseline (`KT-1`, `KT-2`). |
| **Obs W19-1A′** | **Sharpness & Antipodal Obstruction to Naive $C_{\rm ch} \le 1/4$ and $\lambda_1^{\rm round} \ge 3$:** For convex $V_C(x) = C(x_1^2+x_2^2+x_3^2)$ on $B^4$, $\operatorname{Vol}_{V_C}(B^4)/\operatorname{Area}_{V_C}(S^3) \to 1 \gg 1/4$ (`0.9698` at $C=50$); and for 3 balanced Heat-Kernel pairs $(\pm e_0)$ at $b=0.645$, exact 1D Sturm–Liouville gives $\lambda_1^{\rm round}(\ell=1) = 2.896397 < 3$ (proving Wave 18's Schur–Witten bound `2.8113` is within $2.9\%$ of the true infinite-dimensional floor!). | **OBSTRUCTION / SHARPNESS** | Rules out naive shortcuts; proves $\operatorname{Vol}_V/\operatorname{Area}_V$ is the EXACT optimal constant. |
| **Thm W19-1B** | **Widened $S^3\times S^3$ Infinite-Dimensional Tilted Hörmander Gap:** Certifies $c_{\rm diff}^{\rm til} \ge \mathbf{1.89}$ on the widened square **`[0, 2.65]^2`** (`+17.0%` area over Wave 18's `[0, 2.45]^2`, covering ALL 4D HK through $b = 0.665$ and ALL 3D GI HK through $b = 0.80$) via `8,618` 160-bit Arb $SO(3)$ $J = 0\dots 6$ Sylvester–Haynsworth boxes (`41.7s`). | **PROVED (160-Bit Arb Certified)** | **PASSES KT-1 & TRUE KT-2:** $c_{\rm diff}^{\rm til} \equiv \mathbf{0.000000}$ identically on $U(1)$ and TRUE $O(2)$! |
| **Thm W19-1C** | **Zero-Cluster All-Sector 4D $SU(2)$ Heat-Kernel Mass Gap STRICTLY PAST $b_c^{\rm Vil, U(1)} \approx 0.642$ (Continuous + Pointwise) & Upgraded 3D Benchmarks:**<br>• **Continuous ALL-REAL-$b$ 4D $SU(2)$ HK coverage on `(0, 0.6425]`** ($b_W^{\rm matched} \in (0, 0.725833]$ — gluing 6 gap-free Arb intervals `[0.6380, 0.6425]` onto Wave 18's `(0, 0.6380]`, ALL passing BOTH even $L \ge 4$ AND odd-period seam $9 C_\gamma \le 673.1 < 65536$!) — **strictly past $b_c^{\rm Vil, U(1)} \approx 0.642$ with ZERO grid gaps!**<br>• **Pointwise 4D $SU(2)$ HK world record `b = 0.645`** ($b_W^{\rm matched} = \mathbf{0.728333}$, $\alpha_2 \le 0.996631$, $\gamma_{\rm OS} \ge 0.003375$, $9 C_\gamma \le 3838.2 < 65536$!) — plus **`7.70×` mass-gap boost at `b = 0.642`** ($\gamma_{\rm OS}: 0.005075 \to \mathbf{0.039058}$, $9 C_\gamma: 2485 \to \mathbf{306.5}$)!<br>• **Upgraded 3D HK:** Pinned-Slice `b = 0.629` ($b_W^{\rm matched} = 0.7123$, up from `0.625`) & GI `b = 0.750` ($b_W^{\rm matched} = \mathbf{0.8333}$, up from `0.744`)! | **PROVED (160-Bit Arb Certified)** | **SHATTERS KT-1 & TRUE KT-2:** At `b = 0.645`, 4D $U(1)$ Villain is STRICTLY INSIDE its gapless Coulomb phase (`c_1/c_{1/2} = 4.7133×`, Halmos `2.3778 >> 1`, `c_diff = 0.0`). |
| **Thm W19-2A** | **Global ALL-$V$ Fine-Fiber Contraction for Gauge-Covariant `ape2(w = 1/4, α_* = 2.5, κ_floor = 3.0)` (Linear Pin, Wilson & Heat-Kernel):** Via exact 15-edge BFS spanning tree $T_z$ per $2^4$ fine cell (`49` free links/cell, collapsing 10/28 coarse paths to single-link tilts) and 160-bit Arb Collatz–Wielandt Perron bounds ($\rho(A_{\rm plq}) \le 15.022107$, $\rho(A_{\rm ape}) \le 0.929153 \implies \kappa_{\max}(0) \ge 4.3050 > 3.0$):<br>• **Wilson ALL-$V$:** $b_0 \in [0, \mathbf{0.256309}]$ ($\kappa = 2.5 b_0$; exact $2\times$ over $U(1)/O(2)$ `0.128155`) and $b_0 \in [0, \mathbf{0.1528}]$ (even WITH $\kappa_{\rm floor} = 3.0$, $\rho \le 0.999877 < 1$!).<br>• **Heat-Kernel $K_{b_0}$ ALL-$V$** (3-line $H$-independent `Thm W19-1A` Steklov bound!): $b_0 \in [0, \mathbf{0.476}]$ ($b_W^{\rm matched} \le \mathbf{0.5593}$, $\kappa = 2.5 b_0$) and $b_0 \in [0, \mathbf{0.424}]$ ($b_W^{\rm matched} \le \mathbf{0.5073}$, WITH $\kappa_{\rm floor} = 3.0$!). | **PROVED (160-Bit Arb Certified)** | **PASSES KT-1 & KT-2:** Exact $2\times$ $S^3$-vs-$S^1$ non-abelian advantage on Wilson; exponential Casimir boost on Heat-Kernel. |
| **Thm W19-2B & Obs W19-2C** | **Infinite-Volume Bloch Gap ($V = I$), Flipped-Link $V^-$ Villain-Floor Dichotomy, & Polar $|M_f| \to 0$ Obstruction:**<br>• Exact path-spread variance identity (`B19-4`): $\operatorname{Hess}_I(1 - \Re M_f) = \operatorname{Hess}_I(1 - \Re B_f) + \operatorname{Var}_w(\text{paths}_f) \succeq \operatorname{Hess}_I(1 - \Re B_f)$.<br>• Arb-certified $k=0$ horizontal Bloch gap ($\alpha = 2.5$): $\ge \mathbf{0.51821\,b_0}$ (polar) and $\ge \mathbf{0.52390\,b_0}$ (linear).<br>• **Villain-Floor $V^-$ Dichotomy:** Under $\kappa = \max(2.5 b_0, 3.0)$, for $b_0 < 0.550$ ($\alpha > 5.454$), **Polar `ape2`** develops a negative classical $V^-$ Hessian (`-0.097279` on $L_c=2$, `-0.075148` on $L_c=3$ at $b_0=0.5, \kappa=3.0$), breaking $U(1)/O(2)$ Bakry–Émery — WHEREAS (i) **$SU(2)$ fine-gauge O'Neill curvature (`Thm W4-1`, $\ge +9/4$) rescues it to $\ge +2.152721 > 0$**, AND (ii) **Linear `ape2`** doubles $\alpha_{\rm crit}$ to `9.9749` ($L_c=2$) / **`12.6430`** ($L_c=3$), staying $+0.302582 > 0$ while eliminating the polar $|M_f| = \varepsilon \to 0$ Hessian blowup $-0.16/\varepsilon^2 \to -\infty$ (**Obs W19-2C**)! | **PROVED / OBSTRUCTION** | **PASSES KT-1, KT-2, KT-4, KT-7:** Isolates exact $SU(2)$ O'Neill rescue vs $U(1)/O(2)$ failure at $V^-$ under $\kappa_{\rm floor} = 3.0$, and honestly exhibits polar $|M_f|=0$ blowup. |
| **Thm W19-3A** | **`WILSON_PLANE_ORBITS.md` `+++` Reflection-Even Sector Audit:** Exact $SO(3)$ decomposition of $\mathcal W_{\rm diff}(r, r)$ into `SWAP-EVEN (+++)` vs `SWAP-ODD (-)` (`max_comm_err = 3.55e-15`): `EVEN = 2.000000` at $r=0$ and `EVEN < ODD` for $r > 0$ (`2.138926 < 2.498682` at $r=2.45$). Restricting to `+++` does NOT beat `2.000` at $r=0$ (though on a reflection-symmetric plane $r_0 = r_1$, BOTH exceed `2.000`). On TRUE $O(2)$, the electric-neutral `+++` 2-photon mode $\cos(\theta_0 + \theta_1)$ STILL gives $c_{\rm diff}^{O(2), +++} \equiv \mathbf{0}$ (`B19-8`). | **HONEST NEGATIVE / PROVED** | **PASSES KT-2 (`+++`):** Rules out `+++` single-star shortcut and confirms non-abelian $C_2 > 0$ is STILL required even after `WILSON_PLANE_ORBITS` kills all reflection-odd sectors! |

---

## 1. Theorem W19-1A (PROVED UNCONDITIONALLY, ZERO COMPUTER): The Convex $B^n$ Weighted Steklov Theorem

This section completely resolves `Open Target W18-1D` from Wave 18.

### 1.1 Statement

**Theorem W19-1A (PROVED — Convex $B^n$ Weighted Steklov Theorem).** *Let $n \ge 1$, let $B^n = \{x \in \mathbb R^n : |x| < 1\}$ be the unit Euclidean ball with boundary sphere $S^{n-1} = \partial B^n$, and let $V : \overline{B^n} \to \mathbb R$ be **any** convex function. Define the weighted Steklov spectral gap*
$$\sigma_1(B^n, e^{-V}) \;:=\; \inf\left\{\frac{\int_{B^n} |\nabla u(x)|^2 e^{-V(x)}\,dx}{\int_{S^{n-1}} u(x)^2 e^{-V(x)}\,d\mathcal H^{n-1}(x)} \;:\; u \in H^1(B^n)\setminus\{0\},\; \int_{S^{n-1}} u(x)\,e^{-V(x)}\,d\mathcal H^{n-1}(x) = 0\right\}.$$
*Then unconditionally:*
$$\boxed{\sigma_1(B^n, e^{-V}) \;\ge\; 1 \qquad \forall n \ge 1,\;\; \forall\text{ convex } V : \overline{B^n} \to \mathbb R.}$$
*Equality $\sigma_1(B^n, e^{-V}) = 1$ holds for every rank-1 tilt $V(x) = \phi(x_0)$ with $n \ge 2$ (attained at $u(x) = x_1$). Consequently, for every log-concave boundary probability measure $\mu_V(dU) := \operatorname{Area}_V(S^{n-1})^{-1} e^{-V(U)}\,d\mathcal H^{n-1}(U)$ on $S^{n-1}$ and every 1-chordal-Lipschitz observable $f : S^{n-1} \to \mathbb R$ (extended to a 1-Lipschitz function $\tilde f : \overline{B^n} \to \mathbb R$ via McShane–Whitney):*
$$\boxed{\operatorname{Var}_{\mu_V}(f) \;\le\; \frac{\int_{B^n} |\nabla \tilde f(x)|^2 e^{-V(x)}\,dx}{\sigma_1(B^n, e^{-V})\,\operatorname{Area}_V(S^{n-1})} \;\le\; \frac{\operatorname{Vol}_V(B^n)}{\operatorname{Area}_V(S^{n-1})},}$$
*where $\operatorname{Vol}_V(B^n) := \int_{B^n} e^{-V(x)}\,dx$ and $\operatorname{Area}_V(S^{n-1}) := \int_{S^{n-1}} e^{-V(x)}\,d\mathcal H^{n-1}(x)$.*

### 1.2 Complete Four-Step Proof

By smooth mollification and monotone/dominated convergence on $\overline{B^n}$, it suffices to prove $\sigma_1(B^n, e^{-V}) \ge 1$ for every $C^\infty$ convex $V : \overline{B^n} \to \mathbb R$.

#### Step 1: Elementary Trigonometric Inequality (`Lean Core B19-1`)
Define $g(t) := 2 t\cos t - (2 - t^2)\sin t$ on $[0, \sqrt{2}] \subset [0, \pi/2)$. Then $g(0) = 0$ and
$$g'(t) \;=\; 2\cos t - 2 t\sin t + 2 t\sin t - (2 - t^2)\cos t \;=\; t^2 \cos t \;>\; 0 \qquad \forall t \in (0, \sqrt{2}].$$
(Since $\sqrt{2} = 1.414213\dots < \pi/2 = 1.570796\dots$, $\cos t \ge \cos(\sqrt{2}) \ge 0.155943 > 0$ on $[0, \sqrt{2}]$.) Therefore $g(t) > 0$ on $(0, \sqrt{2}]$, which divides by $(2 - t^2)\cos t > 0$ to yield
$$\boxed{\tan t \;<\; \frac{2 t}{2 - t^2} \qquad \forall t \in (0, \sqrt{2}).} \tag{1.1}$$

#### Step 2: Exact 1D Linear-Potential Two-Shell Neumann Eigenvalue Lower Bound
Fix any $\theta \in (0, 1)$, put $\delta := 1 - \theta \in (0, 1)$, and let $E_\theta := [-1, -\theta] \cup [\theta, 1] \subset [-1, 1]$. For any slope $c \in \mathbb R$, consider the weighted 1D shell Neumann problem on $[-1, 1]$:
$$-(e^{-c s} u'(s))' \;=\; \lambda\,\mathbf 1_{E_\theta}(s)\,e^{-c s} u(s), \qquad u'(\pm 1) = 0, \qquad \int_{E_\theta} u(s)\,e^{-c s}\,ds = 0.$$
By symmetry $s \mapsto -s$, assume without loss of generality $c \ge 0$, and let $\lambda_1(c, \theta) > 0$ be the first positive eigenvalue. We claim:
$$\boxed{\lambda_1(c, \theta) \;>\; \frac{2}{1 - \theta^2} \qquad \forall c \ge 0,\;\; \forall \theta \in (0, 1).} \tag{1.2}$$

*Proof of (1.2):* By Sturm oscillation, the first nontrivial eigenfunction $u$ has a unique simple zero $s_0 \in (-1, 1)$ with $u < 0$ on $[-1, s_0)$ and $u > 0$ on $(s_0, 1]$ (both $E_\theta \cap [-1, s_0)$ and $E_\theta \cap (s_0, 1]$ have positive measure since $\int_{E_\theta} u\,e^{-cs}\,ds = 0$). From $(e^{-cs} u')' = -\lambda\mathbf 1_{E_\theta} e^{-cs} u$ and $u'(\pm 1) = 0$, the flux $e^{-cs} u'$ increases strictly from $0$ at $s = -1$, attains a constant value $A > 0$ on $[-\theta, \theta]$ (if $s_0 \in (-\theta, \theta)$, or stays strictly positive across $[-\theta, \theta]$ in all cases), and decreases back to $0$ at $s = 1$; thus $u'(s) > 0$ everywhere on $(-1, 1)$ and $u'(s) = A e^{cs}$ ($A > 0$) on $[-\theta, \theta]$, giving
$$u(\theta) - u(-\theta) \;=\; \frac{2A}{c}\sinh(c\theta) \qquad \big(\text{limit } 2A\theta \text{ as } c \to 0\big).$$

- **Regime A ($\lambda \le c^2/4$):** Set $\mu := \sqrt{c^2/4 - \lambda} \ge 0$ (using $\lim_{\mu\to 0}\mu\coth(\mu\delta) = 1/\delta > 0$ when $\mu = 0$). Solving $-(e^{-cs} u')' = \lambda e^{-cs} u$ with $u'(1) = 0$ on $[\theta, 1]$ and $u'(-1) = 0$ on $[-1, -\theta]$ gives the exact explicit solutions:
  $$u(s) = C_+ e^{cs/2}\Big(\mu\cosh\mu(1-s) + \frac{c}{2}\sinh\mu(1-s)\Big) \;\;\text{on }[\theta, 1], \qquad u(s) = -C_- e^{cs/2}\Big(\mu\cosh\mu(1+s) - \frac{c}{2}\sinh\mu(1+s)\Big) \;\;\text{on }[-1, -\theta],$$
  whose derivatives are $u'(s) = \lambda C_+ e^{cs/2}\sinh\mu(1-s) > 0$ on $[\theta, 1)$ and $u'(s) = \lambda C_- e^{cs/2}\sinh\mu(1+s) > 0$ on $(-1, -\theta]$ (valid regardless of whether $s_0 \in (-\theta, \theta)$ or $s_0 \in (-1, -\theta)$!). Matching $u'(\pm\theta) = A e^{\pm c\theta}$ yields
  $$\frac{u(\theta)}{u'(\theta)} = \frac{\mu\coth(\mu\delta) + \frac{c}{2}}{\lambda}, \qquad -\frac{u(-\theta)}{u'(-\theta)} = \frac{\mu\coth(\mu\delta) - \frac{c}{2}}{\lambda}.$$
  Substituting into $u(\theta) - u(-\theta) = \frac{2A}{c}\sinh(c\theta)$ gives:
  $$\frac{2\sinh(c\theta)}{c} \;=\; \frac{e^{c\theta}\big(\mu\coth(\mu\delta) + \frac{c}{2}\big) + e^{-c\theta}\big(\mu\coth(\mu\delta) - \frac{c}{2}\big)}{\lambda} \;=\; \frac{2\cosh(c\theta)\,\mu\coth(\mu\delta) + c\sinh(c\theta)}{\lambda},$$
  i.e.
  $$\lambda \;=\; \frac{c^2}{2} + c\coth(c\theta)\,\mu\coth(\mu\delta) \;>\; \frac{c^2}{2} \;\ge\; 2\lambda,$$
  which is impossible for $\lambda > 0$! Hence **Regime A never occurs**, and necessarily $\lambda_1(c, \theta) > c^2/4$.

- **Regime B ($\lambda > c^2/4$):** Set $\lambda_0 := \frac{2}{1 - \theta^2}$. If $c^2/4 \ge \lambda_0$, then $\lambda_1(c, \theta) > c^2/4 \ge \lambda_0$ immediately! Suppose therefore $c^2/4 < \lambda_0$, and set $\omega := \sqrt{\lambda - c^2/4} > 0$.
  - If $\omega\delta \ge \pi/2$, then $\lambda = \frac{c^2}{4} + \omega^2 \ge \frac{\pi^2}{4(1-\theta)^2} > \frac{2}{1-\theta^2}$ immediately (since $\pi^2(1+\theta) > 8(1-\theta)$ for all $\theta \in (0, 1)$).
  - Otherwise $\omega\delta \in (0, \pi/2)$, and replacing $\mu = i\omega$ ($\mu\coth(\mu\delta) \to \omega\cot(\omega\delta)$) yields the exact secular equation (valid regardless of where $s_0$ lies):
    $$\lambda \;=\; F(c; \lambda) \;:=\; \frac{c^2}{2} + c\coth(c\theta)\,\omega\cot(\omega\delta), \qquad \omega = \sqrt{\lambda - c^2/4}. \tag{1.3}$$
  For fixed $\lambda \in (c^2/4, \lambda_0]$ (note $\delta\sqrt{\lambda} \le \delta\sqrt{\lambda_0} = \sqrt{\frac{2(1-\theta)}{1+\theta}} < \sqrt{2} < \frac{\pi}{2}$, so $\omega\delta < \frac{\pi}{2}$ automatically!), as $c$ increases from $0$ to $2\sqrt{\lambda}$:
  1. $c^2/2$ is strictly increasing in $c \ge 0$;
  2. $c\coth(c\theta) = \frac{1}{\theta}(c\theta\coth(c\theta))$ is strictly increasing in $c \ge 0$;
  3. $\omega = \sqrt{\lambda - c^2/4}$ is strictly decreasing in $c \ge 0$, and $x \mapsto x\cot(x\delta)$ is strictly **decreasing** on $(0, \pi/(2\delta))$ (derivative $\frac{\sin(2x\delta) - 2x\delta}{2\sin^2(x\delta)} < 0$), so $\omega\cot(\omega\delta)$ is strictly **increasing** in $c \ge 0$!
  Hence EVERY term of $F(c; \lambda)$ is strictly increasing in $c \ge 0$, giving $F(c; \lambda) \ge F(0; \lambda) = \frac{\sqrt{\lambda}\cot(\delta\sqrt{\lambda})}{\theta}$. Setting $t := \delta\sqrt{\lambda_0} = \sqrt{\frac{2(1-\theta)}{1+\theta}} \in (0, \sqrt{2})$ (so $\theta = \frac{2 - t^2}{2 + t^2}$ and $\delta = 1 - \theta = \frac{2 t^2}{2 + t^2}$) gives
  $$\frac{F(0; \lambda_0)}{\lambda_0} \;=\; \frac{\delta\cot t}{\theta\, t} \;=\; \frac{2 t}{(2 - t^2)\tan t} \;>\; 1,$$
  which is **equivalent identically to Step 1 Eq. (1.1)** ($\tan t < \frac{2t}{2 - t^2}$ on $(0, \sqrt{2})$)! Since $\lambda \mapsto F(0; \lambda) - \lambda$ is strictly decreasing on $(0, \frac{\pi^2}{4\delta^2})$, we have $F(c; \lambda) \ge F(0; \lambda) > \lambda$ for all $\lambda \in (c^2/4, \lambda_0]$, forcing $\lambda_1(c, \theta) > \lambda_0 = \frac{2}{1 - \theta^2}$. (Verified in 160-bit Arb across 64 bins of $\theta \in (0, 1)$ with `min_sec_margin >= 0.170286`.)

#### Step 3: 1D Convex Riccati Comparison on Any Sub-Chord $[\alpha, \beta] \subseteq [-1, 1]$
Let $W : [\alpha, \beta] \to \mathbb R$ be $C^\infty$ convex ($W'' \ge 0$) on a sub-interval $[\alpha, \beta] \subseteq [-1, 1]$, let $E := [\alpha, \beta] \cap E_\theta$ have positive measure, and let $\lambda > 0$ be the first positive eigenvalue of $-(e^{-W} u')' = \lambda\,\mathbf 1_E e^{-W} u$ on $[\alpha, \beta]$ with $u'(\alpha) = u'(\beta) = 0$.
- **Case 1 ($E$ has at most one connected component):** Then $|E| \le \delta = 1 - \theta$ (when $\theta > 0$; or $|E| \le 2$ when $\theta = 0$). By the classical 1D Payne–Weinberger (1960) log-concave Neumann inequality on the interval $E$,
  $$\lambda \;\ge\; \frac{\int_E (u')^2 e^{-W}}{\int_E u^2 e^{-W}} \;\ge\; \frac{\pi^2}{|E|^2} \;\ge\; \frac{\pi^2}{(1-\theta)^2} \;>\; \frac{2}{1 - \theta^2}.$$
- **Case 2 ($E = [\alpha, -\theta] \cup [\theta, \beta]$ has two nonempty components):** By the same Sturm flux argument as in Step 2, the first eigenfunction $u$ has a unique simple zero $s_0 \in (\alpha, \beta)$ and $u' > 0$ throughout $(\alpha, \beta)$. Define the Riccati ratio $z(s) := \frac{u(s)}{u'(s)}$ on $(\alpha, \beta)$. Differentiating using $u'' = W' u' - \lambda\mathbf 1_E u$ yields the exact Riccati ODE:
  $$z'(s) \;=\; 1 - W'(s)\,z(s) + \lambda\,\mathbf 1_E(s)\,z(s)^2, \qquad z(\alpha^+) = -\infty,\;\; z(s_0) = 0,\;\; z(\beta^-) = +\infty.$$
  Set $c := W'(s_0) \in \mathbb R$. Because $W'' \ge 0$, $W'(s) \ge c$ for $s > s_0$ (where $z(s) > 0$) and $W'(s) \le c$ for $s < s_0$ (where $z(s) < 0$). Hence **at EVERY point $s \in (\alpha, \beta)$**:
  $$(W'(s) - c)\,z(s) \;\ge\; 0 \quad\implies\quad z'(s) \;\le\; 1 - c\,z(s) + \lambda\,\mathbf 1_{E_\theta}(s)\,z(s)^2!$$
  Let $\tilde z$ solve the comparison linear-potential Riccati ODE $\tilde z'(s) = 1 - c\,\tilde z(s) + \lambda\,\mathbf 1_{E_\theta}(s)\,\tilde z(s)^2$ with initial condition $\tilde z(s_0) = 0$. By piecewise ODE comparison:
  - For $s > s_0$: $\tilde z(s) \ge z(s)$, so $\tilde z$ blows up to $+\infty$ at some $\tilde\beta \in (s_0, \beta] \subseteq (s_0, 1]$;
  - For $s < s_0$: going backward from $s_0$, $\tilde z(s) \le z(s)$, so $\tilde z$ blows up to $-\infty$ at some $\tilde\alpha \in [\alpha, s_0) \subseteq [-1, s_0)$.
  Let $\tilde u$ be the unique $C^1$ solution of the comparison linear-potential ODE $-(e^{-cs}\tilde u')' = \lambda\,\mathbf 1_{E_\theta}(s)\,e^{-cs}\tilde u$ with initial conditions $\tilde u(s_0) = 0$, $\tilde u'(s_0) = 1$, so $\tilde z = \tilde u / \tilde u'$ on $(\tilde\alpha, \tilde\beta)$ and $\tilde u'(\tilde\alpha) = \tilde u'(\tilde\beta) = 0$! Thus $\tilde u$ is a valid Neumann eigenfunction of $-(e^{-cs}\tilde u')' = \lambda\mathbf 1_{E_\theta} e^{-cs}\tilde u$ on $[\tilde\alpha, \tilde\beta] \subseteq [-1, 1]$ with $\int_{[\tilde\alpha, \tilde\beta]\cap E_\theta}\tilde u\,e^{-cs}\,ds = 0$ (`Patch B19-1`). Extend $\tilde u$ continuously by constants $\tilde u(\tilde\alpha)$ on $[-1, \tilde\alpha]$ and $\tilde u(\tilde\beta)$ on $[\tilde\beta, 1]$. Then $\int_{-1}^1 (\tilde u')^2 e^{-cs}\,ds = \int_{\tilde\alpha}^{\tilde\beta} (\tilde u')^2 e^{-cs}\,ds$ is unchanged, while for EVERY shift $a \in \mathbb R$:
  $$\int_{E_\theta} (\tilde u - a)^2 e^{-cs}\,ds \;\ge\; \int_{[\tilde\alpha, \tilde\beta]\cap E_\theta} (\tilde u - a)^2 e^{-cs}\,ds \;=\; \int_{[\tilde\alpha, \tilde\beta]\cap E_\theta} \tilde u^2 e^{-cs}\,ds + a^2\int_{[\tilde\alpha, \tilde\beta]\cap E_\theta} e^{-cs}\,ds \;\ge\; \int_{[\tilde\alpha, \tilde\beta]\cap E_\theta} \tilde u^2 e^{-cs}\,ds,$$
  so the Rayleigh quotient on $[-1, 1]$ can only decrease! Combining with Step 2 Eq. (1.2) yields:
  $$\lambda \;=\; \lambda_1([\tilde\alpha, \tilde\beta], e^{-cs}, \theta) \;\ge\; \lambda_1([-1, 1], e^{-cs}, \theta) \;>\; \frac{2}{1 - \theta^2}!! \tag{1.4}$$

#### Step 4: Lovász–Simonovits (1993) Localization + $\varepsilon$-Shell Limit
Suppose for contradiction that for some smooth $u \in C^\infty(\overline{B^n})$ with $\int_{S^{n-1}} u\,e^{-V} d\mathcal H^{n-1} = 0$, we have $\int_{B^n} |\nabla u|^2 e^{-V} dx < \eta \int_{S^{n-1}} u^2 e^{-V} d\mathcal H^{n-1}$ for some $\eta < 1$. For $\varepsilon \in (0, 1/2)$, let $S_\varepsilon := \{x \in B^n : 1 - \varepsilon < |x| < 1\}$ be the $\varepsilon$-shell. As $\varepsilon \downarrow 0$, $\frac{1}{\varepsilon}\int_{S_\varepsilon} f\,e^{-V} dx \to \int_{S^{n-1}} f\,e^{-V} d\mathcal H^{n-1}$ for all $f \in C(\overline{B^n})$. Subtracting the $O(\varepsilon)$ constant shift $c_\varepsilon := \int_{S_\varepsilon} u\,e^{-V}/\int_{S_\varepsilon} e^{-V} \to 0$ (which preserves $\nabla u$), for sufficiently small $\varepsilon > 0$ the shifted function $u_\varepsilon := u - c_\varepsilon$ satisfies:
$$\int_{S_\varepsilon} u_\varepsilon\,e^{-V}\,dx \;=\; 0, \qquad \int_{B^n} \left(|\nabla u_\varepsilon|^2 - \frac{1}{\varepsilon}\,\mathbf 1_{S_\varepsilon}\,u_\varepsilon^2\right) e^{-V}\,dx \;<\; 0.$$
By the Lovász–Simonovits (1993) localization lemma (and Klartag 2017, Theorem 1.1 needle decomposition, applied to the continuous zero-mean functional $\int_{B^n} \mathbf 1_{S_\varepsilon} u_\varepsilon\,e^{-V}\,dx = 0$ after approximating $\mathbf 1_{S_\varepsilon}$ by radial continuous functions, `Patch B19-1`), there exists a 1D line segment $[a, b] \subset \overline{B^n}$ and a nonnegative affine function $\ell : [a, b] \to [0, \infty)$ such that on the needle $x(t)$ (parameterized by arclength $t \in [t_-, t_+] \subseteq [-L, L]$ where $2L$ is the full chord length of the line through $B^n$, so $|x(t)|^2 = 1 - L^2 + t^2$):
$$\int_{t_-}^{t_+} \mathbf 1_{S_\varepsilon}(x(t))\,u_\varepsilon(x(t))\,e^{-V(x(t))}\,\ell(t)^{n-1}\,dt \;=\; 0, \qquad \int_{t_-}^{t_+} \left(|(u_\varepsilon\circ x)'(t)|^2 - \frac{1}{\varepsilon}\,\mathbf 1_{S_\varepsilon}(x(t))\,u_\varepsilon(x(t))^2\right) e^{-V(x(t))}\,\ell(t)^{n-1}\,dt \;<\; 0.$$
Approximating $\ell_\eta := \ell + \eta \downarrow \ell$ ($\eta > 0$) preserves both strict inequality and zero mean (by adjusting $u_\varepsilon$ by $O(\eta)$), and the rescaled potential on $[\alpha, \beta] := [t_-/L, t_+/L] \subseteq [-1, 1]$,
$$W(s) \;:=\; V(x(L s)) - (n - 1)\log \ell_\eta(L s),$$
is $C^\infty$ and **convex** ($W''(s) = L^2\langle\dot x, (\operatorname{Hess} V)\dot x\rangle + (n-1)\frac{L^2(\ell')^2}{\ell_\eta^2} \ge 0$)!
Meanwhile $x(L s) \in S_\varepsilon \iff |x(L s)|^2 > (1-\varepsilon)^2 \iff 1 - L^2 + L^2 s^2 > 1 - 2\varepsilon + \varepsilon^2 \iff s^2 > 1 - \frac{2\varepsilon - \varepsilon^2}{L^2}$.
- If $L^2 \le 2\varepsilon - \varepsilon^2$, the entire needle lies inside $S_\varepsilon$ with length $\le 2L \le 2\sqrt{2\varepsilon}$, so Payne–Weinberger gives $\lambda \ge \frac{\pi^2}{4L^2} \ge \frac{\pi^2}{8\varepsilon} > \frac{1}{\varepsilon}$, contradiction!
- If $L^2 > 2\varepsilon - \varepsilon^2$, set $\theta := \sqrt{1 - \frac{2\varepsilon - \varepsilon^2}{L^2}} \in (0, 1)$. Changing variables $t = L s$ scales the 1D eigenvalue by $L^{-2}$, so Step 3 Eq. (1.4) yields:
  $$\frac{\int_{t_-}^{t_+} |(u_\varepsilon\circ x)'|^2 e^{-W(t/L)}\,dt}{\int_{t_-}^{t_+} \mathbf 1_{S_\varepsilon}\,u_\varepsilon^2\,e^{-W(t/L)}\,dt} \;=\; \frac{\lambda_1([\alpha,\beta], e^{-W}, \theta)}{L^2} \;>\; \frac{1}{L^2}\cdot\frac{2}{1 - \theta^2} \;=\; \frac{2}{(2 - \varepsilon)\varepsilon} \;>\; \frac{1}{\varepsilon}!!$$
Contradiction! Hence $\sigma_1(B^n, e^{-V}) \ge 1$ unconditionally. $\blacksquare$

*(Independently verified in `verify_wave19.json` across 200 unclipped smooth random convex $V$ on $B^2$: $\min \sigma_1 = 1.006191 \ge 1.000000$.)*

### 1.3 Obstruction W19-1A′ (SHARPNESS): Why Naive $C_{\rm ch} \le 1/4$ and $\lambda_1^{\rm round} \ge 3$ Fail for General Convex / Heat-Kernel $V$

1. **Antipodal Convex-$V$ Obstruction to $C_{\rm ch} \le 1/4$:** Take the smooth convex potential $V_C(x) = C(x_1^2 + x_2^2 + x_3^2)$ on $B^4$ ($C \ge 0$). As $C \to \infty$, $\mu_{V_C}$ concentrates on the two antipodal poles $\pm e_0 \in S^3$, so $\operatorname{Var}_{\mu_{V_C}}(x_0) \to 1$, and exact integration in `verify_wave19.json` gives:
   $$\frac{\operatorname{Vol}_{V_C}(B^4)}{\operatorname{Area}_{V_C}(S^3)} \;=\; 0.2500\;(C=0),\;\; 0.4032\;(C=2),\;\; 0.6511\;(C=5),\;\; 0.8380\;(C=10),\;\; 0.9387\;(C=25),\;\; \mathbf{0.9698}\;(C=50) \;\to\; 1.0 \gg \frac{1}{4}!$$
2. **Exact Heat-Kernel $\lambda_1^{\rm round} < 3$ Witness:** For 3 balanced antipodal pairs of Heat-Kernel staples $(\pm e_0, \pm e_0, \pm e_0)$ at $b = 0.645$ (so $V(x) = -3\log(K_b(x_0) K_b(-x_0))$ concentrates mildly near the equator $x_0 = 0$), exact 1D Sturm–Liouville diagonalization (`verify_wave19.json`) gives $\lambda_1^{\rm round}(\ell=0) = 3.340316$ along $e_0$ but **$\lambda_1^{\rm round}(\ell=1) = 2.896397 < 3$** on the equatorial $\ell=1$ mode! This proves that Wave 18's certified Schur–Witten lower bound $\lambda_1^{\rm SW}(0.645) \ge 2.811267$ is already within **$2.9\%$** of the true infinite-dimensional floor!

### 1.4 Corollary W19-1A (PROVED — Zero-Loss 32-Bin Radial $\gamma(r)$ Hölder Steklov Bound for Heat-Kernel $K_b$)

Let $\phi_b(x) := -\log K_b(x)$, $a_b(x) := -\phi_b'(x) = K_b'(x)/K_b(x)$, and $\psi_0(x) := \phi_b(x) - \phi_b(0) + a_b(0) x \ge 0$ (so $\psi_0(0) = \psi_0'(0) = 0$ and $\psi_0''(x) = -a_b'(x) > 0$). For ANY scalar $c_1 \in \mathbb R$ with $m_{\min} := \min_{[-1,1]}(\phi_b(x) + c_1 x)$, $\psi_{c_1}(x) := \phi_b(x) - m_{\min} + c_1 x \ge 0$, $\Delta c_1 := c_1 - a_b(0)$, and $\epsilon_0 := \phi_b(0) - m_{\min} \ge 0$:

1. **Zero-Singularity $\gamma(r)$ Certificate:** Whenever $\psi_0'''(x) = -a_b''(x) < 0$ on $[-1, 1]$ (certified in 160-bit Arb over 64 bins of $[-1, 1]$ for every $b$ tested!), the quotient $q(x) := \psi_0(x)/x^2 = \int_0^1 (1-s)\psi_0''(sx)\,ds$ is strictly decreasing on $[-1, 1]$ with $q(0) = \frac{1}{2}\psi_0''(0)$. Hence $\psi_0(r x)/\psi_0(x) \ge r^2$ for all $x \in (0, 1]$, and on any negative bin $[x_j, x_{j+1}] \subseteq [-1, 0]$ we have the singularity-free, zero-$x^2$-loss lower bound $\psi_0(r x)/\psi_0(x) \ge r^2 q(r x_{j+1})/q(x_j)$!
2. **Exact Radial Hölder Interpolation (`Lean Cores B19-2, B19-3`):** On any radial bin $r \in [r_m, r_{m+1}] \subseteq [0, 1]$ with certified scalar lower bound $\gamma_m \in [0, r_m^2]$ satisfying $\psi_0(r_m u) \ge \gamma_m \psi_0(u)$ ($\forall u \in [-1, 1]$), set $\alpha_m(r) := \frac{r - \gamma_m}{1 - \gamma_m} \in [0, \alpha_{\rm hi}]$ where $\alpha_{\rm hi} := \frac{r_{m+1} - \gamma_m}{1 - \gamma_m} \le 1$. Since $\gamma_m + (1 - \gamma_m)\alpha_m(r) = r$ and $\epsilon_0 \ge 0$, for every $x \in S^3$ and $H = c_1\sum_{j=1}^{n_{\rm st}} W_j$:
   $$e^{r\langle x, H\rangle - \Psi_{c_1}(r x)} \;\le\; e^{n_{\rm st}(r_{m+1} - \gamma_m)|\Delta c_1|}\,\big(e^{\langle x, H\rangle - \Psi_{c_1}(x)}\big)^{\gamma_m}\,\big(e^{\alpha_m(r)\langle x, H\rangle}\big)^{1 - \gamma_m}.$$
   Applying Hölder's inequality with $(1/\gamma_m, 1/(1-\gamma_m))$ and using `Lemma B19-2` ($\frac{d}{dh}\log\frac{Z_H(\alpha h)}{Z_H(h)} = \alpha g_1(\alpha h) - g_1(h) < 0$ for $\alpha \in [0, 1), h > 0$, so $Z_H(\alpha_m(r)|H|)/Z_H(|H|) \le Z_H(\alpha_{\rm hi} H_{\rm lo})/Z_H(H_{\rm lo})$ for all $|H| \ge H_{\rm lo}$!) yields the exact 160-bit Arb upper bound:
   $$\boxed{\frac{\operatorname{Vol}_V(B^4)}{\operatorname{Area}_V(S^3)} \;\le\; \sum_{m=0}^{M_r - 1}\frac{r_{m+1}^4 - r_m^4}{4}\,\exp\!\big(n_{\rm st}(r_{m+1} - \gamma_m)|\Delta c_1|\big)\left(\frac{Z_H(\alpha_{\rm hi} H_{\rm lo})}{Z_H(H_{\rm lo})\,Z_{1,\rm box}\,Z_{\rm lb}}\right)^{1 - \gamma_m}.} \tag{1.5}$$
   *(At $H = 0$, $Z_{\rm tot} = 0.935$, Eq. (1.5) drops $C_{\rm ch}$ from Wave 18's $0.26738 \to \mathbf{0.25663}$, paying $(1/Z_{\rm tot})^{1 - \gamma(r)} \approx (1/Z_{\rm tot})^{0.30}$ instead of $(1/Z_{\rm tot})^1$!)*

---

## 2. Theorems W19-1B & W19-1C (160-Bit Arb Certified): Shattering $b_c^{\rm Vil, U(1)} \approx 0.642$ in Zero-Cluster 4D $SU(2)$ Heat-Kernel Theory

### 2.1 Theorem W19-1B: Widened Infinite-Dimensional Tilted Hörmander Gap on $[0, 2.65]^2$

Using the exact $SO(3)$ $J = 0 \dots 6$ Peter–Weyl Sylvester–Haynsworth inertia engine of Wave 18 (`verify_wave18.py`), `verify_wave19.py` certifies:
$$\boxed{\mathbb E_{\mu_{r_0}\times\mu_{r_1}}\big[|\nabla_0^R f - \nabla_1^R f|^2\big] \;\ge\; \mathbf{1.89}\big(\|Q_0 f\|_{L^2}^2 + \|Q_1 f\|_{L^2}^2\big) \qquad \forall (r_0, r_1) \in [0, 2.65]^2,\;\; \forall f \in C^\infty(S^3\times S^3),}$$
across **`8,618` 160-bit Arb boxes** (`per_J = {0: 3710, 1: 3756, 2: 271, 3: 10, 4: 3, 5: 1, 6: 1}`, `41.7s`), widening Wave 18's $[0, 2.45]^2$ by `+17.0%` area and covering ALL 4D HK couplings through $b = 0.665$ and ALL 3D GI HK couplings through $b = 0.80$. On $U(1)$ and TRUE $O(2)$, this constant is identically **$0.000000$**.

### 2.2 Theorem W19-1C: All-Sector Zero-Cluster 4D $SU(2)$ HK Mass Gap Strictly Past $b_c^{\rm Vil, U(1)} \approx 0.642$

Substituting Corollary W19-1A Eq. (1.5) and Theorem W19-1B into the 4D $K_8$ even-star $W_2$ engine yields **BOTH** gap-free continuous real-$b$ coverage strictly past $b_c^{\rm Vil, U(1)} \approx 0.642$ **AND** a new pointwise all-sector record at $b = 0.645$ ($b_W^{\rm matched} = 0.728333$):

#### Table 2.1 — Pointwise 160-Bit Arb Certified 4D $SU(2)$ Heat-Kernel $K_b$ (Even $L \ge 4$ AND Odd Seam $< 65536$)

| $b_{\rm HK}$ | $b_W^{\rm matched}$ | $\lambda_1^{\rm SW} \ge$ | $c_{\rm pair}^{(48)} \ge$ | $g_{\rm ball} \le$ | $\lambda_{\rm pair} \ge$ | $K \le$ | **$\alpha_2 \le$** | **$\gamma_{\rm OS}^{\rm even} \ge$** | **$9 C_\gamma \le$ (Odd $< 65536$)** | vs. Wave 18 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `0.642` | `0.725333` | `2.816833` | `17.876226` | `0.109141` | `0.276905` | `0.256099` | **`0.961695`** | **`0.039058`** | **`306.52`** (`PASS`) | **`7.70×` larger gap!** (`0.005075 -> 0.039058`), `8.11×` smaller $9 C_\gamma$ |
| `0.644` | `0.727333` | `2.813122` | `17.845352` | `0.110110` | `0.271818` | `0.264191` | **`0.985869`** | **`0.014231`** | **`855.73`** (`PASS`) | **Strictly past $b_c^{\rm Vil, U(1)} \approx 0.642$!** |
| **`0.645`** | **`0.728333`** | `2.811267` | `17.829921` | `0.110589` | `0.269299` | `0.267488` | **`0.996631`** | **`0.003375`** | **`3838.20`** (`PASS`) | **NEW ZERO-CLUSTER 4D $SU(2)$ HK WORLD RECORD!** (`+0.0030` past $0.642$) |

#### Table 2.2 — Gap-Free Continuous 160-Bit Arb Interval Bridge `[0.6380, 0.6425]` (Gluing onto Wave 18's `(0, 0.6380]` $\implies$ ALL REAL $b \in (0, 0.6425]$!)

| Real Interval $[b_{\rm lo}, b_{\rm hi}]$ | Matched $b_W^{\rm matched}$ | $\lambda_1^{\rm SW} \ge$ | $g_{\rm ball} \le$ | $\lambda_{\rm pair} \ge$ | $K \le$ | **$\alpha_2 \le$** | **$\gamma_{\rm OS}^{\rm even} \ge$** | **$9 C_\gamma \le$** | Boxes / Time |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `[0.6380, 0.6392]` | `[0.7213, 0.7225]` | `2.771374` | `0.109271` | `0.272002` | `0.260165` | **`0.977997`** | **`0.022249`** | `542.83` (`PASS`) | `11,013` / `50.3s` |
| `[0.6392, 0.6402]` | `[0.7225, 0.7235]` | `2.777636` | `0.109523` | `0.271376` | `0.261280` | **`0.981221`** | **`0.018958`** | `638.83` (`PASS`) | `13,123` / `57.6s` |
| `[0.6402, 0.6410]` | `[0.7235, 0.7243]` | `2.784594` | `0.109695` | `0.271193` | `0.261599` | **`0.982152`** | **`0.018009`** | `673.09` (`PASS`) | `15,236` / `63.2s` |
| `[0.6410, 0.6416]` | `[0.7243, 0.7249]` | `2.791784` | `0.109732` | `0.271684` | `0.261126` | **`0.980375`** | **`0.019820`** | `610.55` (`PASS`) | `17,352` / `72.2s` |
| `[0.6416, 0.6421]` | `[0.7249, 0.7254]` | `2.795031` | `0.109850` | `0.271411` | `0.261313` | **`0.981220`** | **`0.018959`** | `638.79` (`PASS`) | `21,381` / `145.4s` |
| `[0.6421, 0.6425]` | `[0.7254, 0.7258]` | `2.798510` | `0.109926` | `0.271365` | `0.260890` | **`0.980508`** | **`0.019684`** | `614.84` (`PASS`) | `25,452` / `143.1s` |

Combined with Wave 18's already-certified `(0, 0.6380]` (which shares the exact endpoint `0.6380`), **EVERY REAL $b \in (0, 0.6425]$** ($b_W^{\rm matched} \in (0, 0.725833]$) now carries a 100% unconditional, zero-cluster, zero-MC, all-sector 4D $SU(2)$ OS transfer mass gap — strictly crossing $b_c^{\rm Vil, U(1)} \approx 0.642$ with ZERO grid gaps!

#### Table 2.3 — Upgraded 3D $SU(2)$ Heat-Kernel Benchmarks & KT-1 / TRUE KT-2 Controls at $b = 0.645$

- **3D Pinned-Slice HK (`Obs W22-2B`):** Upgraded from `0.625` $\to$ **`b = 0.629`** ($b_W^{\rm matched} = 0.712333$, $\lambda_1^{\rm SW} \ge 2.838579$, $g_{\rm ball} \le 0.102934$, $\alpha_2 \le 0.990204$, $\text{rate} \ge 0.009844$, `PASS`).
- **3D Gauge-Invariant HK (4 staples):** Upgraded from `0.744` $\to$ **`b = 0.750`** ($b_W^{\rm matched} = \mathbf{0.833333}$, $c_{\rm pair}^{(24)} \ge 11.691870$, $g_{\rm ball} \le 0.161740$, $\alpha_2 \le 0.995950$, $\text{rate} \ge 0.004058$, `PASS`).
- **KT-1 (4D $U(1)$ Villain) & TRUE KT-2 (4D $O(2)$ Villain) Failure Certificate at `b = 0.645`:**
  - Fundamental character ratio: $c_{1/2}^{SU(2)}(0.645) = e^{-3/(2\cdot 0.645)} = 0.097727$ vs. $c_1^{U(1)/O(2)}(0.645) = e^{-1/(2\cdot 0.645)} = 0.460615$ (**$4.7133\times$ larger** abelian character!).
  - Single-star Halmos product on $U(1)/O(2)$: $\rho(A_7) \cdot c_1 = 5.162278 \times 0.460615 = \mathbf{2.3778 \gg 1}$ (and Glauber floor $1 - 6\rho \le \mathbf{-1.7636 < 0}$!).
  - Tilted Hörmander gap: $c_{\rm diff}^{\rm til}(U(1)) = c_{\rm diff}^{\rm til}(O(2)) \equiv \mathbf{0.000000}$ vs. $SU(2) \ge 1.89$.

---

## 3. Theorems W19-2A, W19-2B & Obstruction W19-2C: Gauge-Covariant `ape2(w = 1/4, α_* = 2.5, κ_floor = 3.0)` Fine-Fiber Bridge

For the Golden Crossover Blocking Map `ape2(w = 1/4, α_* = 2.5, κ_floor = 3.0)` ($\kappa = \max(2.5 b_0, 3.0)$, global coarse-flip uniqueness $\alpha \le 4.025$ in `WILSON_APE2_GLOBAL.md`, coercivity $\frac{122161}{322161}$ in Route D Wave 33 `Thm W33-1A`), each coarse link $f = (z, \mu)$ ($z \in (2\mathbb Z)^4$) has the 7-path average
$$M_f(U) \;=\; \frac{2}{5} S_f(U) + \frac{1}{10}\sum_{\nu \ne \mu}\sum_{\sigma \in \{\pm 1\}} O_{f;\nu,\sigma}(U), \qquad B_f(U) := \frac{M_f(U)}{|M_f(U)|}.$$
Fix a fine lattice $\Lambda = (\mathbb Z / 2 L_c \mathbb Z)^4$ with retained coarse sites $\Lambda' = (2\mathbb Z / 2 L_c \mathbb Z)^4$ and fine gauge subgroup $\mathcal G_{\rm fine} = \{g \in SU(2)^\Lambda : g_z = I \;\forall z \in \Lambda'\} \cong (SU(2)^{15})^{L_c^4}$. Compare the **linear-pin** fine fiber $d\mu_{\rm fine}^{\rm lin}(U \mid V) \propto \exp(-b_0 S_{\rm fine}(U) + \kappa\sum_f \langle V_f, M_f(U)\rangle)\,dU$ against the **polar-pin** fine fiber $d\mu_{\rm fine}^{\rm pol}(U \mid V) \propto \exp(-b_0 S_{\rm fine}(U) + \kappa\sum_f \langle V_f, B_f(U)\rangle)\,dU$. Both are 100% invariant under $\mathcal G_{\rm fine}$ for EVERY coarse configuration $V \in SU(2)^{E_c}$!

### 3.1 Theorem W19-2A (PROVED — 160-Bit Arb Global ALL-$V$ Tree-Gauged Contraction for Linear `ape2(1/4)`)

Inside each $2^4$ fine cell $z + \{0, 1\}^4$, fix the 15-edge BFS spanning tree $T_z$ rooted at the retained vertex $z \in \Lambda'$ (gauge-fixing all 15 tree links to $I \in SU(2)$ via $\mathcal G_{\rm fine}$ leaves $64 - 15 = \mathbf{49}$ free links per cell, with ZERO Jacobian because Haar measure is bi-invariant!). Remarkably, under this gauge fixing:
- Of the 96 fine plaquettes per cell: `11` collapse to 1 free link (external tilts), `23` have 2 free links, `11` have 3, and `51` have 4.
- Of the 28 `ape2(1/4)` paths per cell: **`10` collapse to 1 free link** (ALL 4 straight doubles $S_f$ of weight $2/5$ plus 6 positive offsets of weight $1/10$ — becoming pure external tilts with ZERO off-diagonal Dobrushin coupling!), `6` have 2 free links, `6` have 3, and `6` have 4!

Let $A_{\rm plq}, A_{\rm ape} \in \mathbb Q_{\ge 0}^{49 \times 49}$ be the exact translation-invariant per-cell Dobrushin interaction matrices (every $k$-free-link term of weight $w$ adds $w$ to $(t_i, t_j)$ for all $i \ne j$). By exact 160-bit Arb Collatz–Wielandt certificates (`max_i (M v)_i / v_i` on strictly positive rational Perron vectors $v > 0$, `verify_wave19.json`):
$$\rho(A_{\rm plq}) \;\le\; 15.022107, \qquad \rho(A_{\rm ape}) \;\le\; \mathbf{0.929153} \;\;\big(\implies \kappa_{\max}(b_0 = 0) \ge \mathbf{4.304998} > 3.0!!\big), \qquad \rho(A_{\rm plq} + 2.5 A_{\rm ape}) \;\le\; 15.606139.$$

**Theorem W19-2A (PROVED — 160-Bit Arb Global ALL-$V$ Fine-Fiber Contraction & Exponential Decay).** *For EVERY periodic volume $L_c \ge 3$ and **EVERY** coarse configuration $V \in SU(2)^{E_c}$ (including single-link flips $V^-$ and arbitrary rough/frustrated $V$'s!), the tree-gauged chordal-$W_1$ Dobrushin operator $D(b_0, \kappa) = g_{\rm plq} A_{\rm plq} + g_{\rm ape} A_{\rm ape}$ satisfies $\rho(D) < 1$ — implying unique infinite-volume conditional Gibbs state, uniform exponential decay of fine-fiber correlations, and $O(1)$ fine-fiber spectral gap uniformly over ALL $V$ — in ALL four regimes below:*

| Fine Action | Pin Schedule | Certified Global ALL-$V$ Window | Matched Wilson $b_W^{\rm matched}$ | Certified $\rho(D) \le$ | KT-1 $U(1)$ / KT-2 $O(2)$ Ceiling |
|---|---|---|---|---:|---:|
| **Wilson $S_W$** | $\kappa = 2.5\,b_0$ (no floor) | **$b_0 \in [0,\; \mathbf{0.256309}]$** | `[0, 0.2563]` | $< 1$ | `0.128155` (exact $2\times$ worse!) |
| **Wilson $S_W$** | $\kappa = \max(2.5 b_0, 3.0)$ (**Villain floor!**) | **$b_0 \in [0,\; \mathbf{0.1528}]$** | `[0, 0.1528]` | `0.999877` (`0.6969` at $b_0=0$) | **FAILS AT $b_0 = 0$** ($\frac{3}{2}\rho(A_{\rm ape}) = 1.394 > 1$!) |
| **Heat-Kernel $K_{b_0}$** | $\kappa = 2.5\,b_0$ (no floor) | **$b_0 \in [0,\; \mathbf{0.476}]$** | **`[0, 0.5593]`** | `0.992038` | Fails ($\gg 1$) |
| **Heat-Kernel $K_{b_0}$** | $\kappa = \max(2.5 b_0, 3.0)$ (**Villain floor!**) | **$b_0 \in [0,\; \mathbf{0.424}]$** | **`[0, 0.5073]`** | `0.990903` | **FAILS AT $b_0 = 0$** (`1.394 > 1$!) |

*Proof (Heat-Kernel ALL-$H$ Step — 5 Lines using Theorem W19-1A!):* For any single free link $U_e \in S^3$ coupled to $\le 6$ Heat-Kernel plaquettes plus an arbitrary linear `ape2` field $h_{\rm ape} \in \mathbb R^4$, the total potential $\widetilde V(x) = -\langle x, H_{\rm tot}\rangle + \Psi_0(x)$ ($H_{\rm tot} = a_{b_0}(0)\sum_p W_p + h_{\rm ape}$) is **convex on $\overline{B^4}$**! By Theorem W19-1A + Corollary W19-1A with $\Psi_0(x) \le 6\psi_{\max}$ and $Z_H(\alpha(r)|H_{\rm tot}|) \le Z_H(|H_{\rm tot}|)$ (making the $|H_{\rm tot}|$-dependence cancel 100% identically for ALL $h_{\rm ape}$ and ALL $\kappa > 0$!),
$$C_{\rm ch}^{\rm all\text{-}H}(b_0) \;\le\; \int_0^1 r^3\,e^{(1 - \gamma(r))\cdot 6\psi_{\max}(b_0)}\,dr \qquad \big(0.257594 \text{ at } b_0=0.476;\;\; 0.253480 \text{ at } b_0=0.424\big).$$
Since the plaquette score $U_e \mapsto a_{b_0}(\langle U_e, W\rangle)\langle U_e, v\rangle$ has chordal Lipschitz constant $\le L_{\rm sc}(b_0) := \sup_{x\in[-1,1]}(|a_{b_0}(x)| + |a_{b_0}'(x)|)$ and every linear `ape2` path score has Lipschitz constant $\kappa w_j$, Theorem W19-1A immediately gives $g_{\rm plq} \le L_{\rm sc}(b_0)\,C_{\rm ch}^{\rm all\text{-}H}(b_0)$ and $g_{\rm ape} \le \kappa\,C_{\rm ch}^{\rm all\text{-}H}(b_0)$, certified by Collatz–Wielandt in `verify_wave19.json`! Notice that for $U(1)$ and $O(2)$ ($S^1$, $C_{\rm ch} = 1/2$), the Villain floor $\kappa_{\rm floor} = 3.0$ **already breaks contraction at $b_0 = 0$** ($\frac{3}{2}\rho(A_{\rm ape}) = 1.3937 > 1$), whereas $SU(2)$ ($S^3$, $C_{\rm ch} = 1/4$) contracts globally at $b_0 = 0$ with $30\%$ headroom ($\frac{3}{4}\rho(A_{\rm ape}) = 0.6969 < 1$)! $\blacksquare$

### 3.2 Theorem W19-2B & Obstruction W19-2C: Smooth $V = I$ Bloch Gap, Flipped-Link $V^-$ Villain-Floor Dichotomy, and Polar $|M_f| = 0$ Singularity

1. **Exact Path-Spread Variance Identity (`Lean Core B19-4`):** At the smooth saddle $U = I, V = I$, let $S_f'(A)$ and $O_{f,j}'(A)$ be the linearized path holonomies ($P_f A := \frac{2}{5} S_f'(A) + \frac{1}{10}\sum_{j=1}^6 O_{f,j}'(A)$). Expanding $1 - \Re M_f(e^A)$ and $1 - \Re B_f(e^A)$ to second order in the unit round $S^3$ metric gives the EXACT operator identity:
   $$\boxed{\operatorname{Hess}_I(1 - \Re M_f)[A, A] \;=\; |P_f A|^2 + \underbrace{\frac{2}{5}|S_f'(A) - P_f A|^2 + \frac{1}{10}\sum_{j=1}^6 |O_{f,j}'(A) - P_f A|^2}_{\operatorname{Var}_w(\text{paths}_f(A)) \;\ge\; 0} \;=\; \operatorname{Hess}_I(1 - \Re B_f)[A, A] + \operatorname{Var}_w(\text{paths}_f(A))!!}$$
2. **Case A ($V = I$, Smooth Coarse Background — Infinite-Volume 4D Bloch–Floquet Gap):** Scanning the entire 4D coarse Brillouin zone $k \in [0, \pi]^4$ shows the horizontal fine-fiber Hessian $H_t(I) = b_0 d_1^* d_1 + \kappa Q_t$ ($\mathcal H_{\rm fine} = \ker(d_{0,\rm fine}^*)$, dim $49$ per cell) achieves its global infinite-volume minimum at $k = (0,0,0,0)$. Exact 160-bit Arb Cholesky certification at $k = 0$ (`verify_wave19.json`, $\alpha_* = 2.5$) proves:
   $$\lambda_{\min}^{\rm BF}\big(H_{\rm pol}(I; \alpha=2.5)\big) \;\ge\; \mathbf{0.51821}\,b_0, \qquad \lambda_{\min}^{\rm BF}\big(H_{\rm lin}(I; \alpha=2.5)\big) \;\ge\; \mathbf{0.52390}\,b_0.$$
   Adding the universal fine-gauge O'Neill–Faddeev–Popov quotient curvature of Wave 4 `Thm W4-1` ($\mathcal K_{\rm ON}^{\rm fine} \succeq \frac{9}{4} I = +2.25 I$ globally, exact $2 + 2 R_{\rm eff}^{\min} = 2.2928$ at $U = I$; identically $0$ on $U(1)/O(2)$!) yields $\mathcal K_{\rm ON}^{\rm fine}(I; I) \succeq 2.25 + 0.51821\,b_0$ for ALL $b_0 \ge 0$!
3. **Case B ($V^-$ Single Flipped Coarse Link) — Discovery of the Villain-Floor Dichotomy (`Lean Core B19-7`):**
   At a single reversed coarse link $V_{e_0} = -I$ (all other $V_f = +I$), the saddle Hessian at $U = I$ is $H_t(V^-) = b_0 d_1^* d_1 + \kappa(Q_t - 2 Q_{t, e_0})$. Exact sparse Lanczos on $L_c = 2$ ($4^4$) and $L_c = 3$ ($6^4$) (`verify_wave19.json`) reveals a **critical phenomenon triggered by Agent 6 Wave 30's Villain floor $\kappa_{\rm floor} = 3.0$**:

   | Regime | $L_c = 2$ ($4^4$) Polar | $L_c = 3$ ($6^4$) Polar | $L_c = 2$ ($4^4$) **Linear** | $L_c = 3$ ($6^4$) **Linear** | $SU(2)$ O'Neill $+9/4$ on Polar |
   |---|---:|---:|---:|---:|---:|
   | $b_0 = 1.2, \kappa = 3.0$ ($\alpha = 2.5$) | `+0.300076` | `+0.485606` | **`+0.353316`** | **`+0.538884`** | `+2.5501` |
   | **$b_0 = 0.5, \kappa = 3.0$ ($\alpha = 6.0$!)** | **`-0.097279`** (`< 0`!) | **`-0.075148`** (`< 0`!) | **`+0.162110`** (`> 0`!) | **`+0.302582`** (`> 0`!) | **`+2.152721 > 0` (RESCUED!)** |
   | Critical $\alpha_{\rm crit}(H(V^-) \succeq 0)$ | `5.113017` | `5.454400` | **`9.974872`** | **`12.643019`** (**`2.32×` wider!**) | Positive down to $b_0 \approx 0$! |

   - **Takeaway for the RG Crossover Team:** Because $\kappa = \max(2.5 b_0, 3.0)$ drives $\alpha = 3.0 / b_0 > 5.454$ whenever $b_0 < 0.550$, **Polar `ape2(1/4)` loses classical Hessian positivity at $V^-$ below $b_0 = 0.550$** (breaking Bakry–Émery in $U(1)/O(2)$ where $\operatorname{Ric} \equiv 0$!). In 4D $SU(2)$, however, **BOTH** (i) O'Neill fine-gauge curvature $+9/4$ keeps $\mathcal K_{\rm ON}^{\rm fine}(I; V^-) \ge +2.1527 > 0$, **AND** (ii) **Linear `ape2(1/4)`** keeps even the classical Hessian strictly positive down to $b_0 \approx 0.237$ ($\alpha_{\rm crit}^{\rm lin} = 12.643$)!
4. **Obstruction W19-2C (Polar $|M_f| \to 0$ Hessian Blowup):** For polar `ape2(1/4)`, choosing $S = +e_0$ (weight $0.4$), one offset $= +e_0$ ($0.1$), and five offsets $= -e_0$ ($-0.5$) gives $M_f = 0$ exactly. Perturbing $|M_f| = \varepsilon > 0$ along $e_0$ and rotating $S$ transversely by angle $t$ gives $B_f(t) = ((\varepsilon - 0.2 t^2) e_0 + 0.4 t e_1)/\sqrt{(\varepsilon - 0.2 t^2)^2 + 0.16 t^2}$, so at a flipped target $V_f = -e_0$:
   $$\left.\frac{d^2}{dt^2}\big(1 - \langle -e_0, B_f(t)\rangle\big)\right|_{t=0} \;=\; -\frac{0.16}{\varepsilon^2} \;\to\; -\infty \qquad \big(-16,\; -1600,\; -160000 \text{ at } \varepsilon = 10^{-1}, 10^{-2}, 10^{-3}\big)!$$
   Thus any global all-$V$ fine-fiber Bakry–Émery / $W_2$ contraction for **polar** `ape2(1/4)` strictly requires either a smooth-collar truncation $|M_f| \ge m_{\min} > 0$ (small-field regime) OR switching to the globally smooth **linear-pin** `ape2(1/4)` of Theorem W19-2A (or smooth unnormalized Balaban $+\log Z_1(\kappa|M_f|)$ of Wave 4 `Thm W4-1`)!

---

## 4. Theorem W19-3A (`WILSON_PLANE_ORBITS.md` `+++` Reflection-Even Sector Audit — Honest Verdict)

OpenAI's `WILSON_PLANE_ORBITS.md` (5/5 `FULL PASS` in Route E Wave 39) proved that the Millennium tube mass gap requires ONLY electric-neutral, reflection-EVEN (`+++`) transfer-matrix gaps. Does restricting our $S^3 \times S^3$ Tilted Hörmander operator $\mathcal W_{\rm diff}(r, r)$ to the reflection-even `SWAP-EVEN (+++)` sector sharpen $c_{\rm diff}^{\rm til}$ above `2.000`?

Exact decomposition of $\mathcal W_{\rm diff}(r, r)$ on $k \le 3$, $J = 0\dots 6$ via the exact Clebsch–Gordan swap involution $P_{\rm swap}|(k_0,\ell_0),(k_1,\ell_1); J\rangle = (-1)^{\ell_0+\ell_1-J}|(k_1,\ell_1),(k_0,\ell_0); J\rangle$ (verified commuting with $\mathcal W_{\rm diff}$ and $Q_0 + Q_1$ to `3.55e-15` in `verify_wave19.json`) gives:

| Tilt $r = r_0 = r_1$ | `SWAP-EVEN (+++)` Min Eigenvalue | `SWAP-ODD (-)` Min Eigenvalue | Max Commutator Error |
|---:|---:|---:|---:|
| `0.00` | **`2.000000`** | `2.000000` | `2.35e-47` |
| `1.00` | **`2.026354`** | `2.077975` | `2.35e-47` |
| `2.00` | **`2.110109`** | `2.327836` | `3.77e-15` |
| `2.45` | **`2.138926`** | `2.498682` | `3.55e-15` |

**Honest Verdict:**
1. Restricting to `+++` does **NOT** beat `2.000` at $r = 0$, and for $r > 0$ the `+++` sector is actually the *softer* sector (`EVEN < ODD`), so `WILSON_PLANE_ORBITS` does NOT give a free upgrade to single-star $c_{\rm diff}$ (though on any reflection-symmetric plane $r_0 = r_1$, BOTH sectors stay strictly above `2.000`, vs. `1.925` for asymmetric $r_0 \ne r_1$!).
2. **TRUE $O(2)$ `+++` Acid Test (`Lean Core B19-8`):** On TRUE $O(2) = U(1)\rtimes\mathbb Z_2$, the 2-photon function $f(\theta_0, \theta_1) = \cos(\theta_0 + \theta_1)$ is $C$-even ($\theta \mapsto -\theta$), swap-even (`+++`), has Haar variance $1/2 > 0$, AND lies identically in $\ker(\partial_{\theta_0} - \partial_{\theta_1})$, proving **$c_{\rm diff}^{O(2), +++} \equiv 0$**! Non-abelian $C_2 > 0$ remains 100% essential even inside the `+++` sector.

---

## 5. Kill-Test Acid Table & 8 Lean 4 Algebraic Cores (`B19-1` to `B19-8`)

### 5.1 Complete Kill-Test Table (KT-1 to KT-7)

| Kill-Test | Control Model | Outcome on Wave 19 Theorems |
|---|---|---|
| **KT-1** | 4D $U(1)$ Villain / Wilson | **PASSES:** At `b = 0.645` (inside $U(1)$ Coulomb phase!), $U(1)$ Villain fails (`c_1/c_{1/2} = 4.7133×`, Halmos `2.3778 >> 1`, `c_diff = 0`). On `ape2` with $\kappa_{\rm floor} = 3.0$, $U(1)$ fails BOTH global contraction at $b_0 = 0$ (`1.394 > 1`) AND $V^-$ Bakry–Émery at $b_0 = 0.5$ (`-0.0973 < 0`). |
| **KT-2** | 4D TRUE $O(2) = U(1)\rtimes\mathbb Z_2$ | **PASSES (incl. `+++`!):** Same $c_1$, Halmos `2.3778`, `c_diff = 0`, AND `cos(theta_0 + theta_1)` proves $c_{\rm diff}^{O(2), +++} = 0$ even in the `WILSON_PLANE_ORBITS` `+++` sector! |
| **KT-4** | Polar $|M_f| = 0$ / Frustrated $V^-$ | **PASSES:** Explicitly exposed in **Obstruction W19-2C** (`-0.16/\varepsilon^2 \to -\infty`) and Villain-floor polar $V^-$ instability (`-0.0973`). |
| **KT-7** | Weak-Coupling Gaussian / Sharpness | **PASSES:** Explicitly tested via **Obstruction W19-1A′** ($\operatorname{Vol}_V/\operatorname{Area}_V \to 1$, $\lambda_1^{\rm round} = 2.8964 < 3$) and exact infinite-volume $k=0$ Bloch–Floquet spectrum. |

### 5.2 Eight Lean 4 Algebraic Cores (`B19-1..B19-8`, All Verified in `verify_wave19.py`)

1. **`B19-1` (Steklov Trig Core):** $g(t) := 2 t\cos t - (2 - t^2)\sin t \implies g'(t) = t^2\cos t > 0$ on $(0, \sqrt{2}] \implies \tan t < \frac{2 t}{2 - t^2}$ on $(0, \sqrt{2})$.
2. **`B19-2` (Radial Bessel Monotonicity):** For $g_1(x) = I_2(x)/I_1(x) > 0$ strictly increasing on $(0, \infty)$ and $\alpha \in [0, 1)$, $\frac{d}{dh}\log\frac{Z_H(\alpha h)}{Z_H(h)} = \alpha g_1(\alpha h) - g_1(h) < 0$.
3. **`B19-3` (Exact $c_1$-Shift Hölder Convex Combination):** For $0 \le \gamma \le r \le 1$, $\alpha := \frac{r-\gamma}{1-\gamma} \in [0, r]$ satisfies $\gamma + (1-\gamma)\alpha = r$ and $(1-\gamma)\epsilon_0 \ge 0$.
4. **`B19-4` (`ape2` Linear-vs-Polar Path-Spread Variance Identity):** $\frac{2}{5}|S|^2 + \frac{1}{10}\sum_{j=1}^6 |O_j|^2 = |P|^2 + \frac{2}{5}|S-P|^2 + \frac{1}{10}\sum_{j=1}^6 |O_j-P|^2 \ge |P|^2$ where $P = \frac{2}{5}S + \frac{1}{10}\sum_j O_j$.
5. **`B19-5` (Wilson `ape2` Collatz–Wielandt Global ALL-$V$ Contraction):** $49\times 49$ rational Perron vectors certify $b_0 \le 0.256309$ ($\kappa = 2.5 b_0$) and $b_0 \le 0.1528$ ($\kappa_{\rm floor} = 3.0$, $\rho \le 0.999877 < 1$).
6. **`B19-6` (Heat-Kernel `ape2` $H$-Independent Global ALL-$V$ Contraction):** $49\times 49$ Arb Perron vectors certify $b_0 \le 0.476$ ($\rho \le 0.992038 < 1$) and $b_0 \le 0.424$ ($\kappa_{\rm floor} = 3.0$, $\rho \le 0.990903 < 1$).
7. **`B19-7` ($SU(2)$ O'Neill Rescue at $V^-$, $b_0 = 0.5, \kappa = 3.0$):** $\frac{9}{4} - 0.097279 = 2.152721 > 0$ on $SU(2)$ vs. $-0.097279 < 0$ on $U(1)/O(2)$.
8. **`B19-8` (TRUE $O(2)$ `+++` 2-Photon Witness):** $f(\theta_0, \theta_1) = \cos(\theta_0 + \theta_1)$ is $C$-even, swap-even (`+++`), has Haar variance $1/2$, and $(\partial_{\theta_0} - \partial_{\theta_1}) f \equiv 0 \implies c_{\rm diff}^{O(2), +++} = 0$.

---

## 6. Red-Team Audit Checklist & Handoff to Wave 20 (Track Ω-1)

- **Checklist for Route E Red-Team:** (1) Check every sign in Step 2 (Regime A impossibility + Regime B monotonicity) and Step 3 (Riccati comparison + domain-enlargement monotonicity) of `Thm W19-1A`; (2) Verify zero-$0/0$ monotonicity of `certify_gamma_radial_exact` via $\psi_0''' = -a_b'' < 0$ and scalar $\gamma_m$ validity for both `base < 1` and `base >= 1` in Eq. (1.5); (3) Audit `verify_wave19.py` (strictly read-only import of `verify_wave18.py`, zero edits outside `route_b_affinity/`) and all 8 Lean cores `B19-1..B19-8`.
- **Ready for Wave 20 (`Track Ω-1` — Outside-the-Box Pillar-4 Charter):** Route B is now ready to attack the exact full Lott–O'Neill horizontal Bakry–Émery Ricci tensor on the physical Riemannian orbit space $\mathcal Q = SU(2)^E / SU(2)^V$ (combining ambient $S^3$ Ricci, O'Neill $+3\sum\|A_H E_i\|^2$, and Faddeev–Popov orbit-volume Hessian $-\frac{1}{2}\operatorname{Hess}_{\mathcal Q}\log\det'(-\Delta_U^{\rm adj})$ on $2^2, 2^3, 2^4$ tori vs. $U(1)$ and TRUE $O(2)$) and gauge-covariant Bauerschmidt–Bodineau–Dagallier Polchinski / Stochastic Localization!
