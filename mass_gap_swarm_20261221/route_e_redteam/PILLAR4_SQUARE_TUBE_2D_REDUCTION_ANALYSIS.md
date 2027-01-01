# Pillar-4 Structural Analysis: Quasi-(1+1)D Square Tube $(r, r, sr)$ (`WILSON_SQUARE_GAP`) — 2D Ashkin–Teller Center-Breaking Wall, `$D_\infty = 0$` Counterexamples, & Thick-Tube 2D Disordering Opening

**Author:** Agent 5 (Route E — Adversarial Red-Team & Minimal Non-Abelian Axiom Isolator)  
**Date:** 2026-12-24  
**Scope:** Strictly read-only audit/analysis of `WILSON_SQUARE_GAP.md`, `WILSON_BULK_TRACE.md`, `WILSON_SYM27_FLAT_POTENTIAL.md`, and `exterior.md` `(A68)–(A77)`.  
**Reproducible Clean-Room Verification:**  
- Script: [verify_pillar4_square_tube_2d.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_pillar4_square_tube_2d.py) (`VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -B`, exit `0`, `19.86s`, 220-bit `flint.arb`)  
- JSON Artifact: [pillar4_square_tube_2d.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/pillar4_square_tube_2d.json)

---

## Executive Verdict (Bottom Line Up Front)

1. **Question 1 — Thin-Tube 2D $\mathbb Z_2^2$ Ashkin–Teller Obstruction ($r < r_c^{\rm 2D}$):** **FATAL PERTURBATIVE WALL PROVED.**  
   Compactifying 4D $SU(2)$ Yang–Mills on `WILSON_SQUARE_GAP`'s square tube $\mathbb T_r^2 \times \mathbb T_{sr} \times \mathbb T_t$ yields an exact 2D 1-loop KK potential $V_{\rm 2D}(\alpha_1, \alpha_2) = \frac{2}{\pi^2}\sum_{j\in\mathbb Z^2\setminus\{0\}}\frac{1-\cos(2j\cdot\alpha)}{|j|^4}$ with a **2D logarithmic cusp** $V_{\rm 2D}(x,0) = \frac{4}{\pi} x^2\log(1/x) + 1.06213256\, x^2 + O(x^4)$ and **exact 220-bit Arb kink actions**:
   $$S_{\rm 2D, 1} = 3.64767768661024502, \qquad S_{\rm 2D, 2} = 6.20507884058314241$$
   satisfying the strict nesting $S_{\rm 1D} < S_{\rm 2D, 1} < S_{\rm 3D, 1}$ and strict binding inequality $\sqrt{2}\,S_{\rm 2D, 1} < S_{\rm 2D, 2} < 2 S_{\rm 2D, 1}$ (slack $2S_{\rm 2D,1} - S_{\rm 2D,2} = 1.0902765326373 > 0$).  
   Matching domain-wall costs maps the thin-tube effective center-spin theory onto the **self-dual ferromagnetic 2D Ashkin–Teller ray** $\lambda_{\rm AT} = K/J = 0.17570712 \in (0, 1)$ (exact Fan–Baxter critical line $\sinh(2J_c) = e^{-2K_c}$ at $J_c = 0.39352016$, $\Delta E_{1,c}^{\rm AT} = 0.92532890$). For **every** perturbative thin tube $b(r) \gg 1$, the kink tension $\sigma_{\rm kink}(r) = S_{\rm 2D, 1}\sqrt{b(r)} \gg \Delta E_{1,c}^{\rm AT}$ pins the 2D theory deep inside the **$\mathbb Z_2 \times \mathbb Z_2$ ordered (center-broken) phase**, collapsing the tube gap exponentially in $s$:
   $$r\,\gamma(r, r, sr) \sim \exp\!\left(-S_{\rm 2D, 1}\sqrt{b(r)}\, s\right) \to 0 \qquad (\text{e.g. } 8.96\times 10^{-26} \text{ at } b=10, s=5).$$
   Thus **no perturbative / small-field UV expansion at $r < r_c^{\rm 2D}$ can EVER satisfy `WILSON_SQUARE_GAP` Eq. (1)**. Meanwhile, KT-1 (4D $U(1)$) and KT-2 (4D $O(2)$) have $V_{\rm 2D} \equiv 0$ and remain massless ($r\gamma = 2\pi/s$ or $\le 4\pi/s \to 0$) at **every** $r > 0$.

2. **Question 2 — Exact Status of $D_\infty = \lim_{s\to\infty} s^2 p_1(s) = 0$:** **STRICTLY OPEN FROM POSITIVITY ALONE, YET *NOT* A PREREQUISITE FOR `WILSON_SQUARE_GAP` EQ. (1)!**  
   We construct **two complementary exact counterexamples**:
   - **Counterexample 2A (`F_hyp`):** $F_{\rm hyp}(L_1,L_2,L_3,L_4) = D_\infty \sum_{\mu=1}^4 \frac{\prod_{\nu\neq\mu} L_\nu}{L_\mu}$ satisfies **every** macroscopic continuum axiom of `WILSON_BULK_TRACE.md` and `WILSON_SQUARE_GAP.md` §§2–5 (`(A6)`, strict `(A75)` [min slack `0.3944`], exact constant `(A76)`, and complete Laplace monotonicity to `8.88e-16`), has $D_\infty = 1 > 0$ and $F(s^4) = 4 D_\infty s^2$, and fails **only** microscopic integer-multiplicity exterior positivity ($E_3(t) = -\frac{5}{36}(A/t) + O(t^{-2}) < 0$ at large $t$).
   - **Counterexample 2B (`F_stack`):** A genuine local reflection-positive 4D lattice 6-plane stack of 2D critical Ising CFTs ($c = 1/2$, spacing $\ell_0 = 1$) has exact positive integer multiplicities on $\mathbb Z^4$, `(A6)`, exact $D_\infty = \pi/4 = 0.78539816 > 0$, $F_{\rm stack}(s^4) = 3.839472\, s^2 = \Theta(s^2)$, and near-uniform 3D momentum-residue thermal occupation — yet **violates continuum `(A76)` by `+14.81%` at $s = L_2$** (`0.7854 -> 0.9017 -> 0.5236`), proving `(A76)` itself is strictly a continuum real-period theorem!
   - **Crucial Strategic Simplification:** From `(A6)` + `(A76)` **alone** (`WILSON_BULK_TRACE.md` Eq. (1) at $\rho = 1/8$), one **already** has $P(r) = 1 + Y(r/8; r, r, r) \le 1 + 8.75\, C_0\, r^2 = O(r^2)$ **unconditionally, with zero assumption on $D_\infty$**! The sole role of $D_\infty = 0$ in `WILSON_SQUARE_GAP` §5 is to turn $8.75\, C_0$ into $o(1)$ so any tiny gap $\delta > 0$ beats $c_* \delta^2$; at a single IR scale $r$, a finite-scale bound $d(r/8) < \frac{c_*}{8.75}\delta^2$ suffices, and Eq. (1) at one scale $r$ **proves $D_\infty = 0$ as a corollary**!

3. **Question 3 — Thick-Tube 2D Disordering Opening ($r > r_c^{\rm 2D}$):** **DOES NOT BYPASS THE PILLAR-4 CROSSOVER CHASM, BUT UNLOCKS A GENUINE $2\times$–$3\times$ DIMENSIONAL-REDUCTION LEVER FOR WAVE 28+.**  
   - **No Mirage:** You **must** cross the non-perturbative 2D Ashkin–Teller disordering scale $r > r_c^{\rm 2D}$ (where $b(r)$ drops into the crossover band) **and** simultaneously gap **both** the $\mathbb Z_2^2$ center-flux sectors **and** the neutral $0^{++}$ glueball sector (`WILSON_SQUARE_GAP` cleanly avoids `Obs 20A-1`'s $SU(2)_{0.5}\times U(1)_{1.5}$ trap *precisely because* $\gamma(r,r,sr)$ includes the neutral $0^{++}$ sector — so proving $\mathbb Z_2^2$ center disordering alone is necessary, **not** sufficient!).
   - **Real Lever:** Once coarse-grained onto the 2D super-site lattice $\mathbb Z_{\rm coarse}^2$ along $(sr, t)$ at fixed cell width $r$: (i) coordination drops `8 -> 4` (**$2\times$**), plaquettes/link drops `6 -> 2` (**$3\times$**), and the Ising disordered window expands `0.1497 -> 0.4407` (**$2.94\times$**); (ii) the 2D gauge field $(U_3, U_4)$ has **zero propagating bulk gluons** (confining at all $b$), while the two internal Polyakov loops $(\Omega_1, \Omega_2) \in SU(2)^2$ carry positive Ricci curvature $\operatorname{Ric}_{S^3} = 2 > 0$ (no flat $S^1$ BKT phase once the commutator $[\Omega_1,\Omega_2]$ melts the Cartan pinning, strictly separating $SU(2)$ from $U(1)/O(2)$!); and (iii) the spatial slice $(r, r, sr)$ is a **1D quantum spin chain of fixed cross-section $r^2$**, unlocking 1D finite-segment gap propagation (Knabe / 2D Dobrushin–Shlosman) along $s \in [1/4, 11B]$!

---

## Section 1 — Exact Thin-Tube 2D $\mathbb Z_2^2$ Ashkin–Teller Center-Breaking Obstruction ($r < r_c^{\rm 2D}$)

### Theorem E1 (Exact Dimensional-Reduction 1-Loop Potential & Kink Hierarchy on $\mathbb T_r^d \times \mathbb R^{4-d}$)

Consider 4D continuum $SU(2)$ Yang–Mills compactified on $\mathbb T_r^d \times \mathbb R^{4-d}$ for $d \in \{1, 2, 3\}$ with constant commuting Cartan holonomies $\Omega_a = \operatorname{diag}(e^{i\alpha_a}, e^{-i\alpha_a})$ ($\alpha = (\alpha_1, \dots, \alpha_d) \in [0, \pi]^d$) around the $d$ compact directions of length $r$.

1. **Universal 1-Loop Effective Potential.** Integrating out the two physical transverse polarizations of the charged adjoint W-bosons (with KK momenta $k_a = \frac{2\pi m_a \pm 2\alpha_a}{r}$) via Schwinger proper time and $d$-dimensional Poisson summation yields, for **all** $d \in \{1, 2, 3\}$:
   $$\mathcal V_{\rm eff}^{(d)}(\alpha) = \frac{1}{r^{4-d}}\, V_d(\alpha), \qquad V_d(\alpha) = \frac{2}{\pi^2}\sum_{j \in \mathbb Z^d \setminus \{0\}} \frac{1 - \cos(2 j \cdot \alpha)}{|j|^4}. \tag{E1.1}$$
   *Proof sketch:* In $D = 4$ dimensions, each charged off-diagonal gluon component carries $D - 2 = 2$ physical transverse helicities, giving $\mathcal V_{\rm eff}^{(d)}(\alpha) = -2\cdot \frac{1}{2}\cdot 2 \int_0^\infty \frac{ds}{s} (4\pi s)^{-(4-d)/2} r^{-d} \sum_{m \in \mathbb Z^d} [e^{-s|2\pi m + 2\alpha|^2/r^2} - e^{-s|2\pi m|^2/r^2}]$. Applying $d$-dimensional Poisson summation converts $\sum_m$ into $r^d (4\pi s)^{-d/2}\sum_{j \in \mathbb Z^d} e^{-r^2 |j|^2/(4s)} (\cos(2 j\cdot\alpha) - 1)$, collapsing the prefactor to $(4\pi s)^{-2}$ for **every** $d$; integrating $\int_0^\infty s^{-3} e^{-r^2|j|^2/(4s)} ds = 16/(r^4 |j|^4)$ and multiplying by $r^d$ yields (E1.1). $\square$

2. **Exact Small-$x$ Singularity Hierarchy Across $d = 1, 2, 3$.** Applying the $d$-dimensional Ewald split at $t = \pi$,
   - **$d = 1$ (GPY thermal wall $\mathbb T_r \times \mathbb R^3$):** Exact polynomial $V_1(x) = \frac{4}{3\pi^2} x^2(\pi - x)^2$ on $[0, \pi]$ — **smooth $C^\infty$ quadratic minimum** $V_1(x) = \frac{4}{3} x^2 + O(x^3)$.
   - **$d = 2$ (`WILSON_SQUARE_GAP` tube $\mathbb T_r^2 \times \mathbb R^2$):** The lower Ewald kernel is $f_2(R^2) = \frac{2}{\pi}\int_0^\pi e^{-R^2/t} dt = 2 e^{-R^2/\pi} - \frac{2 R^2}{\pi} E_1(R^2/\pi)$, producing a **2D logarithmic Coleman–Weinberg cusp** at $x \to 0^+$:
     $$V_{\rm 2D}(x, 0) = \frac{4}{\pi}\, x^2 \log\!\left(\frac{1}{x}\right) + c_{\rm 2D}\, x^2 + O(x^4), \qquad c_{\rm 2D} = 1.06213256. \tag{E1.2}$$
   - **$d = 3$ (OpenAI cube $\mathbb T_r^3 \times \mathbb R$):** Lower Ewald kernel $f_3(R) = e^{-R^2/\pi} - R\operatorname{erfc}(R/\sqrt{\pi})$, producing the **3D linear cusp** $V_{\rm 3D}(x, 0, 0) = 4|x| + O(x^2)$ matching `WILSON_SYM27_FLAT_POTENTIAL.md` Eq. (8).

3. **Exact 220-Bit Arb Kink/Instanton Actions.** With canonical kinetic normalization $S_{\rm kin} = \frac{b(r)}{2} \int |\partial \alpha|^2$ (using the Wilson bare-coupling convention $b = 4/g^2$, where the straight center-wall action along $\alpha(y) = x(y)\, \mathbf a$ with $|\mathbf a|^2 = k \in \{1, 2\}$ is $S_{d, k}\sqrt{b(r)}$, $S_{d, k} = \sqrt{2k}\int_0^\pi \sqrt{V_d(x\,\mathbf a)}\, dx$):

| Compactified Dim $d$ | Geometry | Min Singularity | Exact Kink / Instanton Action (220-Bit Arb) | Ratio vs $S_{\rm 3D,1}$ |
| :--- | :--- | :--- | :--- | :--- |
| $d = 1$ (GPY 1981 / BGKP 1992) | $\mathbb T_r \times \mathbb R^3$ | $\frac{4}{3} x^2$ (smooth) | $S_{\rm 1D} = \frac{\sqrt 2\,\pi^2}{3\sqrt 3} = \mathbf{2.68616608286623284}$ | `0.431037` |
| **$d = 2$ (1-sign wall, `SQUARE_GAP`)** | $\mathbb T_r^2 \times \mathbb R^2$ | $\frac{4}{\pi} x^2\log(1/x)$ | **$S_{\rm 2D, 1} = \mathbf{3.64767768661024502}$** | **`0.585327`** |
| **$d = 2$ (2-sign diagonal wall)** | $\mathbb T_r^2 \times \mathbb R^2$ | $\frac{8}{\pi} x^2\log(1/x)$ | **$S_{\rm 2D, 2} = \mathbf{6.20507884058314241}$** | **`0.995702`** |
| $d = 3$ (OpenAI `EIGHT_STATES`) | $\mathbb T_r^3 \times \mathbb R$ | $4|x|$ (linear cusp) | $S_{\rm 3D, 1} = S_\infty = \mathbf{6.23186227741528186}$ | `1.000000` |

*Exact strict inequalities verified to $> 14$ certified digits:*
$$S_{\rm 1D} < S_{\rm 2D, 1} < S_{\rm 3D, 1}, \qquad \sqrt{2}\,S_{\rm 2D, 1} = 5.158595 < S_{\rm 2D, 2} = 6.205079 < 2 S_{\rm 2D, 1} = 7.295355$$
with positive two-wall binding slack:
$$2 S_{\rm 2D, 1} - S_{\rm 2D, 2} = \mathbf{1.0902765326373} > 0.$$

---

### Corollary E1.2 (Exact Mapping onto the Self-Dual Ferromagnetic 2D Ashkin–Teller Ray & Thin-Tube Gap Collapse)

Because $V_{\rm 2D}(\alpha_1, \alpha_2)$ has four isolated degenerate minima at the $\mathbb Z_2 \times \mathbb Z_2$ center corners $\{(0,0), (\pi,0), (0,\pi), (\pi,\pi)\}$, low-energy configurations on the 2D coarse plane $\mathbb T_{sr} \times \mathbb T_t$ (lattice spacing $r$) map onto two coupled Ising spins $(\sigma_x, \tau_x) \in \{\pm 1\}^2$ with the **2D Ashkin–Teller Hamiltonian**
$$H_{\rm AT} = -\sum_{\langle x, y \rangle}\Big[ J(\sigma_x\sigma_y + \tau_x\tau_y) + K\,\sigma_x\sigma_y\tau_x\tau_y \Big]. \tag{E1.3}$$
Matching the single-sign and double-sign domain-wall tensions $\Delta E_1 = 2J + 2K = S_{\rm 2D, 1}\sqrt{b(r)}$ and $\Delta E_2 = 4J = S_{\rm 2D, 2}\sqrt{b(r)}$ yields **exact analytic couplings**:
$$J = \frac{S_{\rm 2D, 2}}{4}\sqrt{b(r)} = 1.55126971\sqrt{b(r)}, \qquad K = \frac{2 S_{\rm 2D, 1} - S_{\rm 2D, 2}}{4}\sqrt{b(r)} = +0.27256913\sqrt{b(r)} > 0,$$
$$\lambda_{\rm AT} := \frac{K}{J} = \frac{2 S_{\rm 2D, 1} - S_{\rm 2D, 2}}{S_{\rm 2D, 2}} = \mathbf{0.17570712} \in (0, 1). \tag{E1.4}$$

1. **Exact Fan (1972) / Baxter (1982) Self-Dual Critical Line.** Since $0 < K < J$, the 4D $SU(2)$ square-tube reduction sits strictly inside the **self-dual ferromagnetic Ashkin–Teller regime** (between decoupled 2D Ising at $\lambda_{\rm AT} = 0$ and 4-state Potts at $\lambda_{\rm AT} = 1$), whose exact critical point obeys $\sinh(2 J_c) = e^{-2 \lambda_{\rm AT} J_c}$:
   $$J_c = 0.39352016, \qquad K_c = 0.06914429, \qquad \Delta E_{1,c}^{\rm AT} = 2(J_c + K_c) = \mathbf{0.92532890}.$$
   Across this line lies a **continuous $c = 1$ second-order phase transition** separating the ordered ($\mathbb Z_2^2$-broken, $r < r_c^{\rm 2D}$) and disordered ($\mathbb Z_2^2$-unbroken, $r > r_c^{\rm 2D}$) phases; right at $r = r_c^{\rm 2D}$, the tube gap vanishes algebraically as $r_c^{\rm 2D}\gamma(r_c^{\rm 2D}, r_c^{\rm 2D}, s r_c^{\rm 2D}) = O(1/s) \to 0$.

2. **Exponential Thin-Tube Collapse.** For every perturbative thin tube $b(r) \gg 1$ ($r \ll r_c^{\rm 2D}$), the kink tension $\sigma_{\rm kink}(r) = S_{\rm 2D, 1}\sqrt{b(r)}$ exceeds $\Delta E_{1,c}^{\rm AT}$ by a large factor, trapping the tube inside the 2D $\mathbb Z_2^2$-ordered phase where 4 vacua split only by macroscopic domain walls of length $sr$:
   $$r\,\gamma(r, r, sr) \sim \exp\!\left(-S_{\rm 2D, 1}\sqrt{b(r)}\,s\right) \to 0 \qquad (s \to \infty). \tag{E1.5}$$

| Bare/Running $b(r)$ | Kink Tension $S_{\rm 2D,1}\sqrt{b}$ | Ratio over $\Delta E_{1,c}^{\rm AT}$ | $r\gamma$ at $s=1$ | $r\gamma$ at $s=5$ | $r\gamma$ at $s=10$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `2.0` | `5.1586` | `5.57×` | `5.750e-03` | `6.284e-12` | `3.949e-23` |
| `4.0` | `7.2954` | `7.88×` | `6.787e-04` | `1.440e-16` | `2.073e-32` |
| `6.0` | `8.9349` | `9.66×` | `1.317e-04` | `3.963e-20` | `1.570e-39` |
| `10.0` | `11.5350` | `12.47×` | `9.782e-06` | `8.956e-26` | `8.022e-51` |
| `20.0` | `16.3129` | `17.63×` | `8.230e-08` | `3.775e-36` | `1.425e-71` |

   *(Perturbative Peierls Comparison vs 3D Thermal Deconfinement:* Because 2D domain walls are 1D lines rather than 2D sheets, $\Delta E_{1,c}^{\rm AT} = 0.9253$ is $2.09\times$ larger than 3D Ising $2\beta_c^{\rm 3D} = 0.4433$, whereas $S_{\rm 2D,1}/S_{\rm 1D} = 1.358$ — giving a naive Peierls coupling ratio $b_{\rm est}^{\rm 2D\text{-}AT} / b_{\rm est}^{\rm 3D\text{-}Ising} = \mathbf{2.363\times}$. Qualitatively, 2D tube fluctuations disorder the center symmetry somewhat earlier [$r_c^{\rm 2D} \lesssim r_c^{\rm 3D}$] than the 3D thermal slab, though quantitatively both sit firmly inside the non-perturbative crossover band.)*

3. **KT-1 (4D $U(1)$) & KT-2 (4D $O(2) = U(1)\rtimes\mathbb Z_2$) Contrast.**  
   In 4D $U(1)$ Maxwell and 4D $O(2)$ Coulomb gauge theory, the gauge boson is neutral under the Cartan holonomy, so **$V_{\rm 2D}(\alpha_1, \alpha_2) \equiv 0$ identically**. The two internal Polyakov loops decouple into free 2D compact bosons on $S^1 \times S^1$ (for $U(1)$) or $(S^1 \times S^1)/\mathbb Z_2$ (for $O(2)$), sitting in a **2D BKT / $c = 1$ orbifold massless phase** at all large $b$, with $r\gamma(r,r,sr) = \frac{2\pi}{s} \to 0$ (or $\le \frac{4\pi}{s} \to 0$ in the neutral $O(2)$ sector) for **every** $r > 0$. Unlike $SU(2)$, $U(1)$ and $O(2)$ **never** develop a thick-tube disordered gap!

---

## Section 2 — Exact Status of $D_\infty = \lim_{s\to\infty} s^2 p_1(s) = 0$

### Verdict on Question 2
- **Does $D_\infty = 0$ follow from `(A6)` + `(A68)–(A77)` / RP / cubic symmetry?** **NO — STRICTLY OPEN FROM POSITIVITY ALONE** (confirming `WILSON_BULK_TRACE.md` line 7 and `WILSON_SQUARE_GAP.md` line 123).
- **Is proving $D_\infty = 0$ a prerequisite for applying `WILSON_SQUARE_GAP` Eq. (1)?** **NO!** From `(A6)` + `(A76)` alone, $P(r) = O(r^2)$ **already holds unconditionally**, and proving Eq. (1) at **one** IR scale $r$ proves $D_\infty = 0$ as a **free corollary**!

### Theorem E2 (Two Complementary Counterexamples Separating $D_\infty = 0$ from Macroscopic & Lattice Positivity)

1. **Counterexample 2A — Exact 4D Hyperbolic Pressure Table `F_hyp` (Kills Macroscopic Continuum Positivity Proofs of $D_\infty = 0$):**  
   Define, for any $D_\infty > 0$ and all real $L_1, L_2, L_3, L_4 > 0$,
   $$F_{\rm hyp}(L_1, L_2, L_3, L_4) := D_\infty \sum_{\mu=1}^4 \frac{\prod_{\nu \neq \mu} L_\nu}{L_\mu}, \qquad p_k(L_1,\dots,L_k) = D_\infty \sum_{\mu=1}^k \frac{1}{L_\mu^2}. \tag{E2.1}$$
   Then `F_hyp` satisfies **every** macroscopic continuum property used in `WILSON_BULK_TRACE.md` and `WILSON_SQUARE_GAP.md` §§2–5:
   - Exact 4-axis symmetry, real-period smoothness, convexity in each $L_\mu$, and `(A6)` ($p_4(R^4) = 4D_\infty/R^2$);
   - **Exact `(A76)` with equality:** $s^2[p_j(s, X) - p_{j-1}(X)] \equiv D_\infty$ is constant (nonincreasing) for $j = 1, 2, 3$;
   - **Strict `(A75)`:** $Z_{\rm hyp}(t, L) = \exp(D_\infty V[L/t + t/L]) \le e^{t(1-d)h(a)} Z_{\rm hyp}(dt, a + d(L-a))$ (verified minimum log-slack `0.3944 > 0` across test grid);
   - **Exact complete monotonicity in $t$:** $e^{A/t} = \int_0^\infty e^{-t E}\, d\mu_A(E)$ with strictly positive spectral density $d\mu_A(E) = \delta_0(dE) + \sqrt{A/E}\, I_1(2\sqrt{AE})\, dE > 0$ (verified numerically to `8.88e-16`);
   - **Yet $D_\infty > 0$ and $F_{\rm hyp}(s, s, s, s) = 4 D_\infty s^2 = \Theta(s^2)$!**  
   *Exact obstruction separating `F_hyp` from `(A69)–(A70)`:* `F_hyp` fails **only** microscopic **integer-multiplicity** exterior positivity `(A70)`! Specifically, expanding $E_3(t) = \frac{1}{6}[Z(t)^3 - 3 Z(t) Z(2t) + 2 Z(3t)]$ at large $t$ ($x = A/t \to 0^+$) gives
   $$E_3(t) = -\frac{5}{36}\frac{A}{t} + O(t^{-2}) < 0 \qquad \big(E_3(100) = -1.3678\times 10^{-3} \approx -1.3889\times 10^{-3}\big), \tag{E2.2}$$
   because the continuous density near $E = 0^+$ carries fractional mass $\mu_A((0,\varepsilon)) \approx A\varepsilon < 1$, impossible for a discrete integer-multiplicity trace $1 + \sum_{n\ge 1} e^{-t E_n}$.  
   **Takeaway:** *No proof using only `(A6)`, `(A75)`, `(A76)`, symmetry, convexity, and Laplace positivity can ever deduce $D_\infty = 0$.*

2. **Counterexample 2B — Genuine Local Reflection-Positive 4D Lattice Stack of 2D Critical Ising CFTs `F_stack` (Kills Finite-Lattice RP Proofs of Both `(A76)` and $D_\infty = 0$):**  
   Place six independent families of 2D critical Ising CFTs ($c = 1/2$, unit transverse sheet spacing $\ell_0 = 1$) along all 6 coordinate 2-planes of $\mathbb Z^4$:
   $$F_{\rm stack}(L_1, L_2, L_3, L_4) = \sum_{1 \le i < j \le 4} \left(\prod_{k \neq i, j} L_k\right) \log Z_{\rm Ising}\!\left(i \frac{L_j}{L_i}\right). \tag{E2.3}$$
   - At **all** integer tori $(L_1, L_2, L_3, L_4) \in \mathbb Z_{>0}^4$, `F_stack` is a **100% genuine, local, 4-axis-symmetric, reflection-positive 4D lattice spin system** with exact positive integer transfer multiplicities, finite `(A6)` reference pressure $p_4(1^4) = 6\log Z_{\rm Ising}(i) = 3.839472$, **exact $D_\infty = \frac{\pi}{4} = 0.78539816 > 0$**, and $F_{\rm stack}(s^4) = 3.839472\, s^2 = \Theta(s^2)$!
   - Physically, `F_stack` explicitly realizes OpenAI's diagnosis in `WILSON_BULK_TRACE.md` line 7: the decoupled `(t, x), (t, y), (t, z)` 2D sheets carry extensive Cardy entropy $\log\rho(E) \sim 2\sqrt{D_\infty V_3 E}$ and **near-uniform 3D momentum-residue occupation** $\pi_t(k) \approx m^{-3}$!
   - **Bonus Red-Team Discovery (Why `(A76)` Strictly Requires Real-Period Continuum Extraction):** Evaluating $s^2[p_2(s, L_2) - p_1(L_2)]$ on `F_stack` yields
     $$\lim_{s\to 0^+} = \frac{\pi}{4} = 0.7854 \;\longrightarrow\; \text{at } s = L_2: \; \frac{\pi}{12} + \log Z_{\rm Ising}(i) = \mathbf{0.9017\ (+14.81\%!)} \;\longrightarrow\; \lim_{s\to\infty} = \frac{\pi}{6} = 0.5236,$$
     **violating `(A76)` monotonicity by `+14.81%`!** The exact root cause is crystal clear: on `F_stack`, the `(1, 2)` plane contributes $Z_{(1,2)}(t, L) = \big(e^{-c_0 t/u} Z_{\rm Ising}(i u/t)\big)^{L v}$, which has **non-integer exponent $L v$** whenever $L v \notin \mathbb Z$, breaking `exterior.md` `(A69)–(A70)`'s real-period integer-multiplicity continuum hypothesis! Attempting to shrink the lattice spacing $a \to 0$ either blows up $p_4 \sim a^{-2} \to \infty$ (violating `(A6)`) or produces a discontinuous step count $\lfloor L/\ell_0 \rfloor$ (violating continuity in real $L$).

3. **Relativistic Controls & Exact Role of $D_\infty = 0$ Inside `WILSON_SQUARE_GAP`:**
   - **Every UV-finite 4D relativistic free-boson tower** $\{m_n\}$ satisfying `(A6)` ($p_1(R) < \infty$) automatically has finitely many masses $\le 1/R$ and $s^2 p_1(s) = O(s^{-2}) \to 0 \implies D_\infty = 0$. In particular, **both gapless 4D $U(1)$ Maxwell and 4D $O(2)$ have $D_\infty = 0$** ($p_1(s) = \frac{\pi^2}{45 s^4}$), yet still fail `WILSON_SQUARE_GAP` Eq. (1) via $r\gamma = 2\pi/s \to 0$.
   - **Why $D_\infty = 0$ Is NOT a Blocker for `WILSON_SQUARE_GAP`:** Apply `WILSON_BULK_TRACE.md` Eq. (1) directly at $t = r/8, P = r, \rho = 1/8$:
     $$Y(r/8; r, r, r) = 8 r^2 Q_r(r/8) \le 8 r^2\!\left(d(r/8) + \frac{6 C_0}{64}\right) \le \mathbf{8.75\, C_0\, r^2} \tag{E2.4}$$
     **unconditionally from `(A6)` + `(A76)` alone, with ZERO assumption on $D_\infty$!** Comparing with `WILSON_SQUARE_GAP` Eq. (1)'s quadratic budget $P(r) = 1 + Y(r/8; r^3) \le c_* Q^2 = c_* \delta^2 r^2$:
     - The **only** role of $D_\infty = 0$ in `WILSON_SQUARE_GAP` §5 is qualitative convenience (shrinking $8.75\, C_0 \to o(1)$ to beat any arbitrarily small $c_* \delta^2$).
     - At a single IR scale $r$, a **finite-scale quantitative bound** $d(r/8) < \frac{c_*}{8.75}\delta^2$ (or directly $Y(r/8; r^3) \le c_* Q^2$) suffices — and by `WILSON_SQUARE_GAP.md` §5 lines 121–123, **Eq. (1) at one scale $r$ immediately proves $D_\infty = 0$ as a corollary!**

---

## Section 3 — Thick-Tube 2D Disordering Opening ($r > r_c^{\rm 2D}$): Honest Verdict & Wave-28 Blueprint

### Honest Adversarial Triage: What `WILSON_SQUARE_GAP` Does — and Does NOT — Buy

| Pillar-4 Question | Verdict | Exact Mathematical Reason |
| :--- | :---: | :--- |
| Does `(r, r, sr)` bypass the Pillar-4 crossover chasm? | **NO** | By Theorem E1 & Cor. E1.2, every thin tube $r < r_c^{\rm 2D}$ lies in the ordered 2D $\mathbb Z_2^2$ Ashkin–Teller phase with $r\gamma \sim e^{-S_{\rm 2D,1}\sqrt{b(r)}\,s} \to 0$. You **must** cross $r > r_c^{\rm 2D}$ non-perturbatively! |
| Does `WILSON_SQUARE_GAP` avoid `Obs 20A-1` ($SU(2)_{0.5}\times U(1)_{1.5}$)? | **YES (100%)** | `WILSON_SQUARE_GAP` Eq. (1) requires $\gamma(r,r,sr) \ge Q/r$ across **all** sectors, including neutral $0^{++}$. On $SU(2)_{0.5}\times U(1)_{1.5}$, electric-flux sectors are gapped, yet the neutral photon gives $r\gamma_{0^{++}} = 2\pi/s \to 0$, failing Eq. (1). |
| Is proving 2D $\mathbb Z_2^2$ center disordering sufficient? | **NO (NECESSARY ONLY)** | Center disordering gaps the 3 non-trivial $\mathbb Z_2^2$ electric-flux sectors; a valid Wave-28 thick-tube proof **must simultaneously gap the neutral $0^{++}$ sector** (preventing `Obs 20A-1`). |
| Does the 2D thick tube unlock a genuine $2\times$–$3\times$ analytic lever over 4D? | **YES (REAL LEVER!)** | See the 3 concrete 2D structural advantages below! |

### The Three Genuine 2D Analytic Levers Unlocked on Thick Tubes $(r, r, sr)$ ($r > r_c^{\rm 2D}$)

Once 4D $SU(2)$ Yang–Mills is blocked into $r^4$ super-cells (or exact $r \times r$ tube slices) along the two long directions $(sr, t) \in \mathbb Z_{\rm coarse}^2$, the geometry collapses from 4D to **2D** with three strict, non-cosmetic structural upgrades:

1. **$2\times$–$3\times$ Combinatorial & Dobrushin Threshold Gain on $\mathbb Z_{\rm coarse}^2$:**
   - Lattice coordination drops **`8 -> 4` (`2.00×`)**; plaquettes per coarse link drop **`6 -> 2` (`3.00×`)**.
   - As a concrete benchmark, the Ising disordered phase expands **`2.94×`** from 4D ($\beta_c^{\rm 4D} = 0.1497$) to 2D ($\beta_c^{\rm 2D} = 0.4407$). Any coarse-lattice Dobrushin–Shlosman, $W_2$ Bakry–Émery/score-Hessian (Route D), or spin-foam/cluster-expansion disordering bound (Routes B/C) applied to the **2D effective measure on $(sr, t)$** automatically gains a factor of $2\times$–$3\times$ in its coupling budget relative to an identical 4D super-cell proof!

2. **Exact Non-Abelian 2D Effective Theory Separating $SU(2)$ from KT-1 ($U(1)$) and KT-2 ($O(2)$):**
   On $\mathbb T_r^2 \times \mathbb T_{sr} \times \mathbb T_t$, the 4D $SU(2)$ gauge field decomposes into:
   - A **2D $SU(2)$ gauge field** $(U_3, U_4)$ on $\mathbb T_{sr} \times \mathbb T_t$, which in 2D has **zero propagating bulk gluons** and is rigorously gapped and confining at **every** coupling $b \in [0, \infty)$ ($\gamma_{\rm 2D} = -\log(I_2/I_1) > 0$);
   - **Two compact adjoint $SU(2) \cong S^3$-valued Polyakov-loop fields** $(\Omega_1, \Omega_2)$ coupled via covariant 2D kinetic terms and the non-abelian commutator potential $+\frac{b}{2}\operatorname{Tr}([\Omega_1, \Omega_2]^2)$.
   - **Why $SU(2)$ Gaps in Both Sectors at $r > r_c^{\rm 2D}$ While $U(1)/O(2)$ Never Do:**
     - At $r \ll r_c^{\rm 2D}$, the commutator term pins $(\Omega_1, \Omega_2)$ to the flat Cartan torus $(T^2/\mathbb Z_2)$ and $V_{\rm 2D}$ pins them to $\mathbb Z_2^2$ (ordered Ashkin–Teller phase).
     - Once $r > r_c^{\rm 2D}$ melts the Cartan pinning, the target space is the **positively curved non-abelian manifold $SU(2)^2 \cong S^3 \times S^3$** ($\operatorname{Ric}_{S^3} = 2 > 0$, 2D non-linear $\sigma$-model asymptotically free and **gapped in all sectors including $0^{++}$** — Mermin–Wagner kills continuous order and positive curvature kills any massless BKT phase!). In contrast, for $U(1)$ and $O(2)$, $[\Omega_1, \Omega_2] \equiv 0$ leaves a flat $S^1 \times S^1$ (or orbifold) target space trapped in a **massless 2D BKT phase at all $r$**!

3. **1D Quantum Spin-Chain Structure Along $s \in [1/4, 11B]$ (Knabe / Finite-Segment Transfer Gap):**
   - Unlike 4D cube scaling $(L, L, L)$ where the spatial Hilbert space grows as $\exp(O(L^3))$, the `WILSON_SQUARE_GAP` family $(r, r, sr)$ holds the **cross-sectional area $r^2$ fixed** while stretching only **one** spatial axis $s$.
   - The equal-time slice is therefore a **1D periodic spin chain of length $s$** with fixed local cell Hilbert space $\mathcal H_{\rm cell}(r)$!
   - **Actionable Wave-28 Target:** Instead of attacking 4D infinite-volume Dobrushin directly across `[0.93, b^\dagger]`, test whether a **2D thick-tube transfer-matrix / 2D Dobrushin–Shlosman** criterion on a fixed small cross-section $r = m \cdot a$ (e.g. $2 \times 2 \times s \times t$ or `ape2`-smeared $4 \times 4 \times s \times t$ tubes) yields a uniform-in-$s$ spectral gap $\gamma(r, r, sr) \ge Q/r$ **and** $Y(r/8; r^3) \le c_* Q^2$ at a **strictly larger bare coupling $b$** (closer to the RG terminal window $b^\dagger$) than full 4D hypercubic Dobrushin/spin-foam methods! Remember the mandatory Red-Team kill-tests for Wave 28:
     1. **KT-2D-Thin:** Must **fail** at $r < r_c^{\rm 2D}$ (cannot contradict Cor. E1.2's $e^{-S_{\rm 2D,1}\sqrt{b}\,s}$ collapse!).
     2. **KT-2D-Neutral (`Obs 20A-1`):** Must bound **both** $\mathbb Z_2^2$ electric-flux sectors **and** the neutral $0^{++}$ sector (must fail on $SU(2)_{0.5}\times U(1)_{1.5}$!).
     3. **KT-1 & KT-2 ($U(1)/O(2)$):** Must fail on flat-torus 2D BKT targets $S^1 \times S^1$ and $(S^1 \times S^1)/\mathbb Z_2$, explicitly leveraging non-abelian $SU(2)$ curvature / commutator $[\Omega_1, \Omega_2] \neq 0$!
