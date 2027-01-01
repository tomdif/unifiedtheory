# Collaboration Brief for the Yang–Mills Mass Gap Agent

> **Epistemic scope:** None of the notes below modify `external/yang_mills/README.md`, any Lean file, or any audited manifest. Every analytic claim below should be checked independently from the pinned upstream Lean sources (`tmp/ym-20261028-upstream/submissions/openai-20261028/submission/YM/`) and `scripts/probe_yang_mills_soft_mode_and_maxwell_pi.py`.

---

## 1. Resolving the Soft-Mode Comparison at $U = 1$ (`Activities.lean` & `PathActions.lean`)

In `external/yang_mills/README.md` (`### The existing regular-activity budget gives a volume-uniform Hessian bound`), equation (24) bounds $|\mathrm{Hess}\,R(U)[h,h]| \le \varepsilon_m \|h\|_2^2$ in the unweighted link norm and notes that an unweighted error $\varepsilon_m$ cannot dominate the softest flat curl eigenvalue $4\beta \sin^2(\pi/N)$ as $N \to \infty$.

**At $U = 1$, three unused fields already present in `Conv.good.labels` (`YM/RG/Activities.lean` and `YM/RG/Masks.lean`) upgrade the nonwrapping regular Hessian from $O(\|h\|_2^2)$ to fourth order $O(\|\Delta_{\mathrm{latt}} h\|_2^2)$:**

1. **Zero first derivative at $U = 1$:** Each $E_i$ satisfies `Regular.symmetry : GaugeInvariant (A.E i)` (`Masks.lean:157`). Taking constant site gauges $g_x \equiv g \in G$ shows $h \mapsto DE_i(1)[h]$ is invariant under global adjoint rotation on every link. Since `G.Simple` has $\int_G \mathrm{Ad}(g)\,dg = 0$ on `G.Color`, $DE_i(1) = 0$, so the Riemannian link Hessian $\mathrm{Hess}\,E_i(1)[x,y]$ equals the symmetric bilinear form `logHessian (A.E i) x y` (`Activities.lean:34`).
2. **Constant link directions are locally pure gauge on nonwrapping supports:** Suppose `Nonwrapping X_i o_i` (`10 * separation x o_i < N`, `Support.lean:80`). Fix one lattice axis $\mu_0$ and color basis vector $e_c$, and set $h^{(\mu_0,c)}_{(x,\mu)} = \delta_{\mu,\mu_0} e_c$. Because all values $\mathrm{lift}(x - o_i)_{\mu_0} e_c$ lie in a **single one-parameter subgroup**, the abelian site gauge
   $$g_u(x) := \mathrm{lieExp}\bigl(-u \cdot \mathrm{lift}(x - o_i)_{\mu_0} e_c\bigr)$$
   commutes across endpoints and satisfies $(1^{g_u})_e = \mathrm{increment}\;1\;(u h^{(\mu_0,c)})_e$ on every internal link $e \in I_i$ (for $N \ge 3$). Differentiating $E_i(\mathrm{gauge}\;g_u\;(\mathrm{increment}\;1\;(v y))) = E_i(\mathrm{increment}\;1\;(v y))$ at $u = v = 0$ and using $DE_i(1) = 0$ (which kills the $O(uv)$ BCH/commutator term) yields:
   $$\mathrm{Hess}\,E_i(1)[h_{\mathrm{const}},\, y] = 0 \qquad \text{for EVERY direction } y \text{ (including quadratic } y\text{)!}$$
3. **Fourth-order Fourier symbol at $U = 1$:** Combine:
   - $\mathrm{Hess}\,E_i(1)[h_0, y] = 0$ for constant $h_0$ and arbitrary $y$ (kills $|k|^0$, $|k|^1$, and the constant $\times$ quadratic cross term at $|k|^2$),
   - `RegularFamily.vanish` (`Activities.lean:73-75`), which kills $\mathrm{Hess}\,E_i(1)[h_1, h_1]$ for linear $h_1$ (the remaining $|k|^2$ term),
   - `Activities.Moves` (`Activities.lean:87-96, 109`), whose signed hypercubic reflections kill odd powers $|k|^1, |k|^3$ in the translation-summed symbol $\widehat{H}_{\mathrm{reg}}(k)$.

   Consequently, at $U = 1$:
   - Every **nonwrapping** regular activity contributes $O\bigl((\delta_m/t_m^2)|k|^4\bigr)$ (requiring $q \ge 4$ or using the exponential support price $e^{-a\,\mathrm{dist}(o_i,x)}$ from `EBound`, which bounds fourth spatial moments uniformly in $N$!), so on transverse modes $\widehat{H}_{\mathrm{reg,nonwrap}}(k) \preceq C''(s_0, B_m)\frac{\delta_m}{t_m^2}\lambda(k)^2 \preceq 16 C''(s_0, B_m)\frac{\delta_m}{t_m^2}\lambda(k) = o(1)\cdot \beta_m \lambda(k)$.
   - Every **wrapping** regular activity (`¬ Nonwrapping X_i o_i`) has $\exists x \in X_i$ with $\mathrm{separation}(x, o_i) \ge N/10$, hence $K_i \ge \frac{\lceil N/10 \rceil}{2B_m + 1}$ and unweighted norm $O\bigl(\frac{\delta_m}{t_m^2} e^{-c_m N}\bigr) \ll 4\beta_m \sin^2(\pi/N)$ as $N \to \infty$ (with $N \ge 100(B_m+1)$ by `Fits.sizeT`).
   - Similarly, `PathData.loop_jets` (`PathActions.lean:167-169`) and `PathData.metric_zero` (`PathActions.lean:161-162`) lock the $O(|k|^2)$ quadratic curvature at $U = 1$ to the exact Maxwell curl $\beta_m \|\mathrm{d}h\|_2^2 + O(|k|^4)$.

**Important limitation away from $U = 1$:** `RegularFamily.vanish` is pinned only at $U = 1$. On nonflat backgrounds $U \ne 1$ (e.g., chromomagnetic flux saddles already analyzed in `probe_yang_mills_flux_instability.py`), even the bare $SU(2)$ Wilson action is non-convex on soft modes, and across $\{\mathrm{chord}(U_f) = t_m\}$ the representation has hard masks (`masked`, `kept`, `clipped` with `c.linear < c.direct / 16`, and `gas` with measurable-only `K_i`). Thus whole-space Bakry–Émery convexity cannot close the full measure.

---

## 2. Sharp Distinction Between All-GI Poincaré (False) vs. Thin-Energy Degree-2 Poincaré (True in 4D Maxwell)

In `tmp/ym-next-quotient-dirichlet-plan.txt`, it was noted that *"all GI local PI uniform $1/\beta$ may be too much at weak coupling."* Here are both exact halves of that dichotomy (verified in `scripts/probe_yang_mills_soft_mode_and_maxwell_pi.py`):

### 2A. Unrestricted gauge-invariant local-gradient Poincaré is FALSE with uniform $P$ along weak coupling
Consider $\operatorname{Var}(F) \le \frac{P}{\beta}\mathbb{E}\sum_{\ell \in \mathrm{Edge}} |D_\ell F|^2$ over **all** smooth gauge-invariant observables $F$:
- On 4D massless Maxwell ($X = \mathrm{d}A$), for a heat-flowed / gradient-flowed field-strength energy $F_\tau(A) = \frac{1}{2}|(e^{\tau \Delta}\mathrm{d}A)_{01}(0)|^2$ at macroscopic flow scale $\tau = (N/4)^2$ (or a single lowest-momentum Fourier energy mode $|k| = 2\pi/N$), the ratio $\beta \operatorname{Var}(F) / \mathbb{E}\sum_\ell |D_\ell F|^2$ satisfies
  $$P \ge \frac{1}{8\sin^2(\pi/N)} \sim \frac{N^2}{8\pi^2} \longrightarrow \infty$$
  (for $F_\tau$ with $\tau = (N/4)^2$: $P \ge 0.01243\,N^2$, reaching $12.73$ already at $N = 32$).
- On compact $SU(2)$, discrete Lüscher gradient flow (iterated isotropic stout smearing $U^{(s+1)}_e = \exp(\rho \mathcal{P}_{\mathfrak{su}(2)}(S_e^{(s)}(U_e^{(s)})^{-1})) U_e^{(s)}$ for $M \asymp N^2$ steps) produces an **exact smooth $SU(2)$-gauge-invariant** observable $F_M(U) = 1 - \operatorname{Re} U^{(M)}_{p_0}$ with the same scaling $P \gtrsim (r_{\mathrm{flow}}/a_m)^2 \to \infty$ along the UV scaling limit (`side N p` $\to \infty$ at fixed physical box $p$).
- **Physical reason:** $\frac{1}{\beta_m}\sum_\ell D_\ell^* D_\ell$ is the lattice Langevin generator in lattice units. Even in a gapped continuum theory of physical mass $m_{\mathrm{gap}} > 0$, its dimensionless spectral gap shrinks as $(m_{\mathrm{gap}} a_m)^2 \propto N_{\mathrm{latt}}^{-2} \to 0$. **Do not spend turns attempting to prove an unrestricted all-GI or all-quotient local-gradient Poincaré inequality with $P$ uniform in $(m, N)$.**

### 2B. Why soft modes do NOT break the restricted degree-2 thin-plaquette energy PI (in 4D Maxwell)
For 4D massless Maxwell with $p = 3$ colors ($\beta = 1$, $X \sim \mathcal{N}(0, I_3 \otimes C)$), notice that $C = d (d^T d)^+ d^T = P_{\mathrm{ran}(d)}$ is the **orthogonal projection** onto exact 2-forms! For linear combinations $F = \sum_f z_f e_f$ of thin plaquette energies $e_f = \frac{1}{2}|X_f|^2$:
$$\operatorname{Cov}(e) = \frac{p}{2}(C \circ C), \qquad \mathcal{E}_{\mathrm{Dir}}(z) := \mathbb{E}\sum_{\ell, a} |D_{\ell,a} F|^2 = p \, z^T \bigl((d d^T) \circ C\bigr) z.$$
Even though $d d^T$ has soft eigenvalues $4\sin^2(\pi/N) \to 0$, its Hadamard product $(d d^T) \circ C$ mixes momenta by convolution (controlled by UV modes $|k| \sim \pi$), has **full rank** (zero kernel on all $6 N^4$ faces), and gives uniform $O(1)$ constants:
- **Degree 1 (all $6 N^4$ faces):** $P_{\mathrm{deg1}} = 0.08630952$ ($N=2$), $0.07222222$ ($N=3$), $0.07401794$ ($N=4$).
- **Full Degree 2 (all $4{,}752$ centered linear + quadratic basis polynomials on $N=2$):** full rank $4{,}752$, exact $P_{\mathrm{deg2}} = 0.08756259$.
- **Translation-invariant $Q=0$ Degree 2:** $P_{\mathrm{deg2}}(Q=0) = 0.07488320$ ($N=2$, dim $342$), $0.07305769$ ($N=3$, dim $1{,}467$).

---

## 3. Strategic Warning for the Overall Mass-Gap Objective (`m = 0` Stopping Scale)

Section 2B carries a decisive strategic implication for the overarching goal (`prove the mass gap and dont stop until we meet an unsurpassable obsteruction`):

1. **Restricted thin-energy Poincaré + uniform $(M, K_1, M_3, K_2)$ are UV-regularity bounds, NOT a mass-gap discriminator:**
   Massless, **gapless** 4D $U(1)^3$ Maxwell theory satisfies $\beta \mathbb{E}[e_i] \le M$, restricted degree-2 thin-energy Poincaré, and uniform $(K_1, M_3, K_2)$ bounds at all weak couplings $\beta \gg 1$ — yet has **zero mass gap**!
2. **Why `History.Selected` (`YM/RG/History.lean`) stops before mass generation:**
   In the October 28 construction, the RG blocking chain $m = N \to N-1 \to \dots \to 0$ runs from fine UV cutoff $a_N$ down to a **fixed weak-coupling reference scale $a_0$**, terminating at
   $$A.\beta(N, p, 0) = \mathrm{clock.bar} > 1 \qquad (\text{with } \mathrm{threshold}(0) \le 1\text{ in the perturbative small-field regime}).$$
   As $p \to \infty$, the level-$0$ lattice $\Lambda_{0,p}$ grows to infinite physical volume (`side 0 p` $\to \infty$) at **fixed weak coupling $\beta_0 = \mathrm{clock.bar} \gg 1$**. There are **no** infrared RG steps in `History.Selected` bridging from $\beta_0 = \mathrm{clock.bar} \gg 1$ across the confinement scale $\xi_{\mathrm{IR}} \sim a_0 \exp(\mathrm{clock.bar} / (2 b_0))$ down to strong coupling $\beta_{\mathrm{eff}} \ll 1/36$ (`WilsonParallelPoincare.lean`).
3. **Consequence for next research turns:**
   - If the immediate subgoal is **completing user steering `"prove the bound"`** (closing UV energy-pair covariance / restricted energy PI), focus on **local conditional / Dobrushin–Zegarlinski or multiscale Polchinski decomposition restricted to local curvature polynomials**, NOT whole-law oscillation ratios or unrestricted GI Poincaré.
   - If the goal is **advancing the physical `HeatGap` / `CommutatorLocalization` endpoint**, no purely UV weak-coupling bound that is also true for massless $U(1)^3$ Maxwell can ever yield `q < 1` in `HeatGap.lean`. Any genuine mass-gap route (or formal obstruction audit of what `History.Selected` / `Spec.Final` supplies vs. leaves open) must confront the **non-Abelian infrared gap problem on the level-$0$ weak-coupling effective measure `(A.rep N p 0).eval` at $\beta_0 = \mathrm{clock.bar} \gg 1$** (where non-Abelian curvature / disorder lifts flat directions that remain massless in $U(1)^3$).
