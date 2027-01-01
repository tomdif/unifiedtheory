# Wave 28 (Route C): Outside-the-Box Pillar-4 Assault — Transfer-Positive Action-Cone Extremality, Bhanot–Creutz Fisher-Zero Clearing, Knabe Obstruction, and a New All-Volume 3+1D $SU(2)$ Hamiltonian Mass-Gap World Record

**Author:** Agent 3 (Route C — Crossover Chasm, Multiscale Spectral Gap & Strong-to-Weak Band Crossing)
**Date:** 2026-12-24
**Scope:** Strictly inside `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/` (aligned with `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/PILLAR4_OUTSIDE_THE_BOX_CHARTER.md`, **Track Ω-3** & **Track Ω-2**).
**Verification Artifacts:**
- 200-bit FLINT Arb + exact `Fraction` verifier: [`verify_wave28_outside_the_box_action_cone_and_spin_gradient.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_wave28_outside_the_box_action_cone_and_spin_gradient.py) (`exit code 0` in `1.29s`)
- Certified JSON data: [`wave28_outside_the_box_action_cone_and_spin_gradient_result.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/wave28_outside_the_box_action_cone_and_spin_gradient_result.json)
- Lean 4.28.0 algebraic certificate: [`CheckWave28Algebra.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/CheckWave28Algebra.lean) (`6/6` theorems, `exit code 0`, 0 warnings, 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]`)
- Strong-coupling checkpoint (paused per user pivot): [`prefix_tree_w28_int128.cpp`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/prefix_tree_w28_int128.cpp), [`link_ends_flatbent_w28_int128.cpp`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/link_ends_flatbent_w28_int128.cpp), [`star_caps_flatbent_w28_int128.cpp`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/star_caps_flatbent_w28_int128.cpp)
- Wave 27 Red-Team wording patch `Patch C27-1` cleanly applied to [`WAVE27_PILLAR4_CHARACTER_1AXIS_DECIMATION_AND_SPINFOAM_075.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/WAVE27_PILLAR4_CHARACTER_1AXIS_DECIMATION_AND_SPINFOAM_075.md).

---

## Executive Summary & Epistemic Ledger

Following the user-approved outside-the-box Pillar-4 pivot (`PILLAR4_OUTSIDE_THE_BOX_CHARTER.md`), we paused incremental strong-coupling tuning (after recording a verified `-37.62%` `mu`-reduction at `HK 0.780` via Flat-vs-Bent Star-Caps; §3.2) and executed a two-front mathematical attack on **Track Ω-3** (Action-Space Optimization inside the Transfer-Positive Cone & Bhanot–Creutz Fisher-Zero Clearing) and **Track Ω-2** (3+1D Hamiltonian Coupled-Cluster & Finite-Patch Spectral Criteria), audited at every step against the two mandatory gapless controls **`KT-1` (4D/3+1D compact $U(1)$)** and **`KT-2` (TRUE 4D/3+1D compact $O(2) = SO(2) \rtimes \mathbb Z_2$)**.

| ID | Result | Status | Certified Headline | Lean 4 / Arb |
|---|---|---|---|---|
| **Thm W28-1A** | **Manton Action Antipodal-Cusp Sign-Alternation No-Go:** $w_M(\theta) = e^{-b\theta^2/2}$ violates 1-slice transfer positivity ($a_k < 0$ for infinitely many even $k$) at every $b > 0$ | **OBSTRUCTION / NO-GO** (`PROVED`) | 200-bit Arb composite 4th-order Taylor enclosures strictly $< 0$ at $b \in \{0.5, 0.8, 1.0, 1.5, 2.0\}$ ($a_4(0.5) \le -4.830955 \times 10^{-4}$, $a_8(2.0) \le -1.375205 \times 10^{-7}$) | 200-bit Arb |
| **Thm W28-1B** | **3-Line Imaginary-Angle No-Go for ALL Negative-Adjoint ($b_A < 0$) Exponential Actions:** $e^{b_F X_{1/2} + b_A X_1}$ is 1-slice transfer-positive $\iff b_F \ge 0 \text{ and } b_A \ge 0$ | **OBSTRUCTION / NO-GO** (`PROVED`) | $a_k \ge 0 \implies w(it) \ge 1$ $\forall t > 0$, whereas $b_A < 0 \implies w(it) \to 0$ as $t \to \infty$; explicit witnesses certified in 200-bit Arb | **`W28-L1`** + Arb |
| **Thm W28-1C** | **Cone Extremality, UV Needle-Spike Pathology & Exact Heat-Kernel Effective Negative Adjoint:** naive $b_{\rm bare} \to +\infty$ collapses 1-loop $b_W^{\rm matched} \to -\infty$; **Pure Heat-Kernel $K_b$ uniquely minimizes every $a_k$ ($k \ge 2$) in the Bernstein/HK-mixture cone** AND carries exact effective negative adjoint $b_A^{\rm eff}(K_b) = -\frac18 b < 0$ ($b_A^{\rm eff}/b_F^{\rm eff} = -3/32$) while preserving $a_k > 0$ for all $k$ | **PROVED** (+ `OBSTRUCTION` on naive $b_{\rm bare}$) | `Spike K=100`: $b_{\rm bare} = 239.53 \implies b_W^{\rm matched} = -2006.44$; `HK(0.822)` beats `Wilson(0.6565)` (same $a_1$) by `2.270×` in $a_2$, `13.093×` in $a_3$ | **`W28-L2`** + Arb |
| **Thm W28-1D** | **2-Plaquette Symanzik/Iwasaki/DBW2 RP Dichotomy & 4D MK Complex Fisher-Zero Trajectories:** isotropic $c_1 < 0$ breaks site-RP ($\lambda_1 < 0$); anisotropic $T = e^{V_{\rm sp}/2} K_{\rm temp} e^{V_{\rm sp}/2} \succeq 0$ preserves 1-slice link-RP for arbitrary $b_A^{\rm sp} < 0, c_1^{\rm sp} < 0$; in 4D MK, $SU(2)$ Wilson & $K_b$ stay $> 1.22i > 2.1\,h_{\rm AF}$ while $b_A > 0$ drags zeros down (`-33%` to `-50%`) and **BOTH `KT-1` $U(1)$ (`< 0.18i`) AND `KT-2` TRUE $O(2)$ (`< 0.07i`) pinch to the real axis** | **PROVED** (RP dichotomy) + **OPEN TARGET** (4D lattice HK Fisher zeros vs MK shift) | Exact negative odd-spin eigenvalues at $b=2$: Symanzik `-0.08295`, Iwasaki `-0.30920`, DBW2 `-0.74849`; MK caveat flagged honestly | **`W28-L3`** + Arb |
| **Obs W28-2A** | **Finite-Patch (Knabe) Frustration & `KT-1` Polyakov Obstruction on 3+1D Kogut–Susskind Yang–Mills:** bare cube decomposition has extensive frustration excess $+\frac{d^2}{8} L^3 \to +\infty$; truncated Witten parent $H_{\rm RK}(\alpha)$ has wrong sign $H_{\rm KS} - H_{\rm RK} = -\frac12\alpha^2|\nabla V|^2 \preceq 0$ AND fails `KT-1` (3D $U(1)$ Polyakov gap!) | **OBSTRUCTION / NO-GO** (`PROVED`) | 1-plaquette KS gap at $d=0.4$: $SU(2) = 6.0093$ vs $U(1) = 2.0327$ (`2.96×`) vs TRUE $O(2) = 0.0393$ (`152.8×`) | **`W28-L4`** + Arb |
| **Thm W28-2B** | **NEW UNCONDITIONAL ALL-VOLUME ($L \ge 6$) 3+1D $SU(2)$ HAMILTONIAN MASS-GAP WORLD RECORD:** beats `WILSON_SPIN_GRADIENT.md` (`0.404827` $\to$ **`0.416793`**, $4/g^2 \le \mathbf{1.291190}$, boosting `g(0.404)` by **`4.27×–4.39×`**!) on the entire complex disk $|d| \le 0.416793$ via exact all-spin $5/32$ fusion, exact $S^3$ parent-square cancellation (`P01 = 0`, ratio `2095/7872`), exhaustive 6-cycle classification (`a_6 = 79/96` + $L=6,7$ winding sectors), Order-4 quartic fixed point, and 3-sector gap lift | **PROVED** (unconditional all-volume $L \ge 6$ Hamiltonian; **NOT** continuum Clay gap) | **`d_crit >= 0.416793`** (`4/g^2 >= 1.291190`), `g(0.404) >= 1.698890` ($L \ge 8$) / `1.654874` (all $L \ge 6$), `g(0.415) >= 0.722914`, `g(0.4165) >= 0.292134`; **`3.054×` above `KT-1` $U(1)$ (`<= 0.136460`)!** | **`W28-L5`, `W28-L6`** + 200-bit Arb |

> **Honest Epistemic Boundary:** None of the theorems in Wave 28 unconditionally prove the Clay 4D continuum Yang–Mills mass gap (Pillar 4 across $[0.822, b_{\rm UV}]$ remains open). What Wave 28 accomplishes is (1) mapping the exact mathematical boundary of the 1-slice transfer-positive action cone and proving why Heat-Kernel $K_b$ is the canonical negative-effective-adjoint representative (`b_A^eff = -b/8`) avoiding the Bhanot–Creutz artifact while keeping full transfer positivity, and (2) proving a genuinely new unconditional all-volume 3+1D $SU(2)$ Hamiltonian mass-gap record strictly past `WILSON_SPIN_GRADIENT.md` while eliminating the Knabe/RK detour cleanly.

---

## §1. BLOCK 1 (Track Ω-3) — Action-Space Optimization Inside the Transfer-Positive Cone & Bhanot–Creutz Fisher-Zero Clearing

Let a class function $w : SU(2) \to (0, \infty)$ define a 1-plaquette Boltzmann weight with Peter–Weyl character expansion
$$w(\theta) \;=\; 1 + \sum_{k=1}^{\infty} (k + 1)\, a_k\, \chi_k(\theta), \qquad \chi_k(\theta) \;=\; \frac{\sin((k+1)\theta)}{\sin\theta}, \qquad \theta \in [0, \pi],$$
normalized to $\int_{SU(2)} w(U)\,dU = 1$ ($a_0 = 1$). Recall that 1-slice transfer positivity ($T \succeq 0$ on ALL finite spatial tori with arbitrary aspect ratios, required by `WILSON_LOWEST_SITE.md` / `WILSON_EXCESS_SEED.md` / `Route A` 3-clock propagation) holds when $w(\theta) > 0$ pointwise AND $a_k \ge 0$ for every $k \ge 0$ (the **1-slice transfer-positive cone** $\mathcal C_{\rm TP}$).

### 1.1 Theorem W28-1A [OBSTRUCTION / NO-GO, PROVED]: Antipodal-Cusp Sign-Alternation of the Manton Action

**Statement.** *For EVERY coupling $b > 0$, the 4D $SU(2)$ Manton geodesic-distance plaquette weight $w_M(\theta) = Z_M(b)^{-1} \exp\!\left(-\frac12 b\theta^2\right)$ ($\theta \in [0, \pi]$) violates 1-slice transfer positivity: infinitely many even-index character coefficients $a_k^{\rm Manton}(b)$ are strictly negative, with exact asymptotic sign alternation*
$$a_k^{\rm Manton}(b) \;=\; \frac{2 b e^{-b\pi^2/2}}{\pi Z_M(b)}\,\frac{(-1)^{k+1}}{(k+1)^4}\left(2\pi + O(k^{-1})\right) \;=\; \frac{4 b e^{-b\pi^2/2}}{Z_M(b)}\,\frac{(-1)^{k+1}}{(k+1)^4}\left(1 + O(k^{-1})\right) \quad (k \to \infty).$$

**Proof.** On $SU(2)$ with Haar density $\frac{2}{\pi}\sin^2\theta\,d\theta$,
$$a_k^{\rm Manton}(b) \;=\; \frac{2}{\pi (k+1) Z_M(b)} \int_0^\pi e^{-b\theta^2/2} \sin((k+1)\theta)\sin\theta\,d\theta.$$
Set $f(\theta) := e^{-b\theta^2/2}\sin\theta$. Observe that $f(0) = f(\pi) = 0$ and $f'(0) = 1$, $f'(\pi) = -e^{-b\pi^2/2}$, while at the antipodal point $\theta = \pi$ the second derivative is NONZERO:
$$f''(\theta) = \big[(b^2\theta^2 - b - 1)\sin\theta - 2b\theta\cos\theta\big] e^{-b\theta^2/2} \implies f''(0) = 0,\quad f''(\pi) = +2 b \pi e^{-b\pi^2/2} > 0!$$
Three integrations by parts on $\int_0^\pi f(\theta)\sin((k+1)\theta)\,d\theta$ yield:
$$\int_0^\pi f(\theta)\sin((k+1)\theta)\,d\theta \;=\; \frac{(-1)^{k+1} f''(\pi) - f''(0)}{(k+1)^3} - \frac{1}{(k+1)^3}\int_0^\pi f'''(\theta)\cos((k+1)\theta)\,d\theta.$$
By the Riemann–Lebesgue lemma the remainder is $o(k^{-3})$ (in fact $O(k^{-4})$ by one further integration by parts). Since $f''(0) = 0$ and $f''(\pi) = 2 b\pi e^{-b\pi^2/2} > 0$, the leading term is strictly negative for all sufficiently large **even** $k$ (so $(-1)^{k+1} = -1$) at every $b > 0$.

**200-Bit FLINT Arb Certification (`verify_wave28...py`, Block 1A):** Using rigorous 4th-order composite Taylor interval boxes on $[0, \pi]$ (`N = 192` subintervals, exact complex-exponential derivatives `e0, e2, e4`), we enclose strictly negative coefficients $a_k^{\rm Manton}(b) < 0$ across the entire strong-to-crossover regime:

| $b$ | Even spin index $k$ | Certified lower endpoint | Certified upper endpoint ($< 0$) | Strictly $< 0$? |
|---:|---:|---:|---:|:---:|
| `0.5` | `4` | `-4.830967e-04` | **`-4.830955e-04`** | **YES (200-bit Arb)** |
| `0.8` | `4` | `-1.645570e-04` | **`-1.645555e-04`** | **YES (200-bit Arb)** |
| `1.0` | `6` | `-2.637104e-05` | **`-2.636656e-05`** | **YES (200-bit Arb)** |
| `1.5` | `6` | `-1.976373e-06` | **`-1.970422e-06`** | **YES (200-bit Arb)** |
| `2.0` | `8` | `-1.542780e-07` | **`-1.375205e-07`** | **YES (200-bit Arb)** |

**Physical Lesson:** The Manton weight loses transfer positivity solely because truncating the heat kernel to its zero-winding geodesic $\theta \in [0, \pi]$ leaves a $C^1$ cusp at the antipode $U = -I$ ($w_M'(\pi) = -b\pi e^{-b\pi^2/2} \ne 0$). Summing over all $S^3$ geodesic windings restores $w'(\pi) = 0$ and yields the exact Heat-Kernel $K_b(\theta)$ with $a_k = e^{-k(k+2)/(2b)} > 0$! $\square$

---

### 1.2 Theorem W28-1B [OBSTRUCTION / NO-GO, PROVED + Lean `W28-L1`]: Exact 3-Line Imaginary-Angle No-Go for ALL Negative-Adjoint Exponential Actions

**Statement.** *Consider the 2-parameter Bhanot–Creutz exponential action $w(\theta) = Z^{-1}\exp\!\big(b_F \cos\theta + b_A \frac{4\cos^2\theta - 1}{3}\big)$ with $(b_F, b_A) \in \mathbb R^2$. Then $w$ lies in the 1-slice transfer-positive cone $\mathcal C_{\rm TP}$ ($a_k \ge 0$ for all $k \ge 0$) **if and only if** $b_F \ge 0$ AND $b_A \ge 0$.*

**Proof (3 Lines).**
1. *(Sufficiency)* If $b_F \ge 0$ and $b_A \ge 0$, then $b_F \cos\theta + b_A\frac{4\cos^2\theta - 1}{3} = \frac{b_F}{2}\chi_1(\theta) + \frac{b_A}{3}\chi_2(\theta)$ has nonnegative character coefficients; by Clebsch–Gordan positivity ($\chi_j \chi_k = \sum_\ell N_{jk}^\ell \chi_\ell$ with $N_{jk}^\ell \in \mathbb Z_{\ge 0}$), every power and hence the exponential has $a_k \ge 0$ for all $k \ge 0$.
2. *(Necessity of $b_A \ge 0$)* Suppose $a_k \ge 0$ for all $k \ge 0$. Because $w(\theta)$ is entire in $\theta \in \mathbb C$ and the Peter–Weyl expansion converges uniformly on compact subsets of $\mathbb C$ (exponentially fast for entire exponential polynomials of $\cos\theta$), evaluating at the imaginary angle $\theta = it$ ($t > 0$) gives:
   $$w(it) \;=\; 1 + \sum_{k=1}^{\infty} (k + 1)\, a_k\, \frac{\sinh((k+1)t)}{\sinh t} \;\ge\; 1 \qquad \forall\, t > 0,$$
   since $\frac{\sinh((k+1)t)}{\sinh t} > 0$ and $a_k \ge 0$. Yet if $b_A < 0$, then setting $c := \cosh t > 1$:
   $$w(it) \;=\; \frac{1}{Z}\,\exp\!\left(b_F c + b_A\,\frac{4 c^2 - 1}{3}\right) \;\longrightarrow\; 0 \;<\; 1 \qquad (c \to +\infty),$$
   an immediate contradiction! (Similarly if $b_A = 0$ and $b_F < 0$, $w(it) = Z^{-1} e^{b_F \cosh t} \to 0 < 1$ as $t \to \infty$.)
3. *(Generalization)* The exact same 3-line argument eliminates ANY finite-harmonic exponential action $w(\theta) = Z^{-1}\exp\!\big(\sum_{m=1}^M b_m \cos(m\theta)\big)$ whose top harmonic coefficient satisfies $b_M < 0$!

**Certification:** Formally proved in Lean 4.28.0 (`W28-L1`: `negative_adjoint_imaginary_angle_nogo`, exact explicit witness $c = \max(2, 3(|b_F| + |\log Z| + 1)/(-b_A) + 1)$) and independently confirmed in 200-bit Arb (`Block 1B`) at $(b_F, b_A) \in \{(0.5, -0.01), (1.0, -0.001), (2.0, -0.05), (2.5, -0.20)\}$ with $w(it_*) \le 4.462 \times 10^{-6}, 1.088 \times 10^{-148}, 2.261 \times 10^{-19}, 1.547 \times 10^{-14} < 1$ respectively. $\square$

---

### 1.3 Theorem W28-1C [PROVED + OBSTRUCTION + Lean `W28-L2`]: UV Needle-Spike Pathology, Bochner–Jensen Extremality of Pure Heat-Kernel $K_b$, and Exact Effective Negative Adjoint $b_A^{\rm eff}(K_b) = -\frac18 b < 0$

Can one beat Heat-Kernel $K_b$ ($b_{\rm HK} \le 0.822$ in `WILSON_LOWEST_SITE.md`) by solving a linear program over the 1-slice transfer-positive cone $\mathcal C_{\rm TP}$ subject to spin-foam dominance $a_1 \le a_1^{\rm HK}(0.822)$, $\sum_{k \ge 2\text{ even}} c_{\rm SF}(k) a_k \le w_2^{\rm HK}(0.822)$, $\sum_{k \ge 3\text{ odd}} c_{\rm SF}(k) a_k \le w_3^{\rm HK}(0.822)$ (where $c_{\rm SF}(k) = (\frac{k+1}{2})^3 (\frac{3}{k+1})^{7/6}$)? Our analysis proves a **sharp three-part structural theorem**:

1. **(Part 1 — UV Needle-Spike Pathology [OBSTRUCTION / PROVED]):** Using the exact small-$\theta$ expansion of $-\log(w(\theta)/w(0)) = \frac12 b_{\rm bare} \theta^2 + c_4 \theta^4 + O(\theta^6)$ with
   $$w(0) = \sum_{k \ge 0} (k+1)^2 a_k, \qquad b_{\rm bare} = \frac{-w''(0)}{w(0)} = \frac{\sum_{k \ge 0} (k+1)^2 k(k+2)\, a_k}{3\, w(0)}, \qquad c_4 = \frac{b_{\rm bare}^2}{8} - \frac{w^{(4)}(0)}{24\, w(0)},$$
   the **exact 1-loop Dashen–Gross continuum-matched Wilson coupling** (Dashen–Gross 1981; verified to $< 10^{-40}$ in 200-bit Arb on pure Wilson $c_4 = -b/24 \implies b_W^{\rm matched} = b$ and on $K_b$ as $b \to \infty$: $b_{\rm bare} = b - \frac13, c_4 = O(b^{-1}) \implies b_W^{\rm matched} = b + \frac{1}{12}$, Lean `W28-L2`) is:
   $$b_W^{\rm matched}(w) \;=\; b_{\rm bare} + \frac{5}{12} + \frac{10\, c_4}{b_{\rm bare}}.$$
   Maximizing naive $b_{\rm bare}$ inside $\mathcal C_{\rm TP}$ under `HK(0.822)` spin-foam dominance is **pathological**: placing a single high-spin spike $a_K = \frac{999}{1000}\min\!\big(w_2^{\rm HK}/c_{\rm SF}(K),\; (1 - 4 a_1^{\rm HK})/(K+1)^2\big)$ at even $K \gg 1$ keeps $w(\theta) \ge (1 - 4a_1^{\rm HK}) - (K+1)^2 a_K > 0$ unconditionally everywhere on $[0, \pi]$, drives $b_{\rm bare} = \Theta(K^2) \to +\infty$, yet drives $c_4 = -\Theta(K^4)$ so the physical 1-loop continuum coupling **collapses to $-\infty$**!

2. **(Part 2 — Bochner–Jensen Extremality of Pure Heat-Kernel $K_b$ [PROVED]):** Consider the entire physically well-behaved cone of **infinitely-divisible / Bernstein-subordinated heat kernels** on $SU(2)$ ($a_k = e^{-\psi(C_k)}$ with $\psi(0)=0, \psi' \ge 0, \psi'' \le 0$, containing all probability mixtures of heat kernels $w_\nu = \int_0^\infty K_t\,d\nu(t)$). For every $k \ge 2$, the Casimir ratio satisfies $\alpha_k := C_k / C_1 = k(k+2)/3 \ge 8/3 > 1$ (`W28-L2`). By concavity of $\psi$ (equivalently Jensen's inequality on $x \mapsto x^{\alpha_k}$ for heat-kernel mixtures):
   $$\psi(C_k) \;\le\; \alpha_k \psi(C_1) \quad\Longrightarrow\quad a_k(\nu) \;\ge\; \big(a_1(\nu)\big)^{k(k+2)/3} \;=\; a_k^{\rm HK}\!\big(b(a_1)\big) \qquad \forall\, k \ge 2!$$
   Hence **at fixed fundamental coupling $a_1 \in (0, 1)$, pure Heat-Kernel $K_b$ simultaneously minimizes EVERY higher-spin character coefficient $a_k$ ($k \ge 2$)** across the entire Bernstein/heat-kernel-mixture cone!
   *(Remarks on non-infinitely-divisible edge cases: the truncated linear action $w_{\rm lin}(\theta) = 1 + 4 a_1 \cos\theta$ has $a_k = 0$ for $k \ge 2$ and reaches $b_W^{\rm matched} = 0.882209$ at $a_1^{\rm HK}(0.822)$, but hits a hard positivity wall at $a_1 = 1/4$ [$b_W^{\rm matched} = 1.125$] with NO continuum limit; conversely, Super-Casimir weights $a_k = e^{-\alpha C_k - \gamma C_k^2}$ ($\gamma > 0$) violate pointwise positivity $w(\theta) \ge 0$ at large $b$ because their Fourier transform is a 4th-order heat kernel with oscillating negative tails.)*

3. **(Part 3 — Exact Effective Negative Adjoint of Pure Heat-Kernel $K_b$ [PROVED, Lean `W28-L2`]):** Using the exact trigonometric Taylor identity
   $$\frac{1}{2}\theta^2 \;=\; \frac{4}{3}(1 - \cos\theta) - \frac{1}{6}(1 - \cos^2\theta) + O(\theta^6),$$
   and recalling $X_{1/2} = \cos\theta$ and $X_1 = \frac{4\cos^2\theta - 1}{3} \implies 1 - X_1 = \frac{4}{3}(1 - \cos^2\theta)$, we have $-\frac{1}{6}(1 - \cos^2\theta) = -\frac{1}{8}(1 - X_1)$! Expanding $-\log K_b(\theta) = \frac{b}{2}\theta^2 - \log(\theta/\sin\theta) + \text{const}$ therefore gives the **exact weak-coupling fundamental–adjoint coordinates of Heat-Kernel $K_b$**:
   $$b_F^{\rm eff}(K_b) \;=\; \frac{4}{3} b, \qquad b_A^{\rm eff}(K_b) \;=\; -\frac{1}{8} b \;<\; 0, \qquad \frac{b_A^{\rm eff}(K_b)}{b_F^{\rm eff}(K_b)} \;=\; -\frac{3}{32} \;=\; -0.09375!$$
   **Why this evades `Thm W28-1B`:** Even though $K_b$ moves **strictly into the negative-adjoint half-plane** (away from the Bhanot–Creutz critical endpoint $(b_F^*, b_A^*) \approx (1.5, +0.9)$!), it retains $a_k = e^{-k(k+2)/(2b)} > 0$ for ALL $k \ge 0$ because $-\log K_b(\theta)$ is an **infinite** harmonic series (periodized $\theta^2$) rather than a finite polynomial in $\cos\theta$!

**Certified Cone Comparison Table (200-Bit FLINT Arb, `Block 1C`):**

| Action | $a_1$ | $b_{\rm bare}$ | $c_4$ | 1-Loop $b_W^{\rm matched}$ | Spin-Foam / Physical Verdict |
|---|---:|---:|---:|---:|---|
| `Wilson(0.610)` (`WILSON_LOWEST_SITE`) | `0.1501` | `0.610000` | `-0.025417` | `0.610000` | Exact check (`err < 1e-40`) |
| `Wilson(0.6565)` (same $a_1$ as `HK(0.822)`) | `0.161247` | `0.656467` | `-0.027353` | `0.656467` | `2.270×` larger $a_2$, `13.093×` larger $a_3$ than `HK(0.822)`! |
| **`Heat-Kernel K(0.822)`** (`WILSON_LOWEST_SITE`) | `0.161247` | `0.488714` | `-0.005526` | **`0.792301`** | **Unique Bernstein/HK-mixture minimizer; $b_A^{\rm eff} = -b/8 < 0$!** |
| `Linear 1 + 4 a_1 cos(th)` at $a_1^{\rm HK}(0.822)$ | `0.161247` | `0.392093` | `+0.002880` | `0.882209` | Caps at $a_1 = 1/4$ ($b_W^{\rm matched} = 1.125$): **no continuum limit** |
| `UV Spike K=30` ($a_{30} = 1.0637 \times 10^{-4}$) | `0.161247` | `19.091600` | `-403.1689` | **`-191.6678`** | **Unphysical UV needle-spike pathology** |
| `UV Spike K=100` ($a_{100} = 1.2201 \times 10^{-5}$) | `0.161247` | `239.526100` | `-53806.6540` | **`-2006.4368`** | **Diverges $b_{\rm bare} \to +\infty$, $b_W^{\rm matched} \to -\infty$** |

---

### 1.4 Theorem W28-1D [PROVED (RP Dichotomy) + OPEN TARGET (4D Lattice HK Fisher Zeros) + Lean `W28-L3`]: 2-Plaquette Symanzik/Iwasaki/DBW2 RP Dichotomy & Overflow-Free 4D Migdal–Kadanoff Complex Fisher-Zero Trajectories

**Statement (Part 1 — Exact 2-Plaquette RP Dichotomy [PROVED]).**
1. *Isotropic negative-rectangle improvement* $S = -b\big(c_0 \sum_{\text{plaq}} \operatorname{Re}\operatorname{Tr} U_p + c_1 \sum_{1\times 2\text{ rect}} \operatorname{Re}\operatorname{Tr} U_r\big)$ (equivalently $-2b\big(c_0 \sum X_p + c_1 \sum X_r\big)$; under the single-$b$ convention $-b\sum c_1 X_r$ simply replace $2 b |c_1|$ by $b |c_1|$) with $c_1 < 0$ (including tree-level Symanzik $c_1 = -1/12$, Iwasaki $c_1 = -0.331$, and DBW2 $c_1 = -1.4088$) **violates both 1-slice link-RP and site-RP** for every $b > 0$: across any temporal reflection plane bisecting a $1\times 2$ temporal rectangle of holonomy $U_r = W_1^\dagger W_2$, the single-rectangle kernel $\exp(b c_1 \operatorname{Re}\operatorname{Tr}(W_1^\dagger W_2))$ has Peter–Weyl eigenvalues
   $$\lambda_k \;=\; (-1)^k \frac{I_{k+1}(2 b |c_1|)}{I_1(2 b |c_1|)},$$
   which are **strictly negative for every odd $k = 2m + 1$** (`W28-L3`). Certified in 200-bit Arb at $b = 2$ (under $\exp(b c_1 \operatorname{Re}\operatorname{Tr} U_r)$): Symanzik $\lambda_1 \le -0.082950 < 0$, Iwasaki $\lambda_1 \le -0.309195 < 0$, DBW2 $\lambda_1 \le -0.748487 < 0$ (and strictly negative under $\exp(b c_1 X_r)$ as well!).
2. *Anisotropic spatial-only improvement escape:* Keeping pure 1-plaquette Heat-Kernel $K_{b_t}$ (or Wilson) on **temporal** plaquettes while placing ARBITRARY real spatial potential $V_{\rm sp}(U_{\rm sp})$ (including negative spatial adjoint $b_A^{\rm sp} < 0$ and negative spatial Symanzik/Iwasaki/DBW2 $c_1^{\rm sp} < 0$) on **spatial** slices yields the symmetric transfer operator $T = M K_{\rm temp} M$ with $M = \exp(V_{\rm sp}/2) = M^\top$, satisfying
   $$\langle v,\; M K_{\rm temp} M v\rangle \;=\; \langle M v,\; K_{\rm temp} (M v)\rangle \;\ge\; 0 \qquad \forall\, v$$
   (`W28-L3`) — preserving **100% exact 1-slice link-RP**! (Anisotropic renormalization still requires matching temporal/spatial velocities in the continuum limit.)

**Part 2 — Overflow-Free 4D Migdal–Kadanoff Complex Fisher-Zero Trajectories (`KT-1` & `KT-2` Audited):**
Using max-exponent-shifted complex character projections (`K_MAX = 36`, `N_Q = 128` Gauss–Legendre, winding-number root finding + vectorized secant polishing to $|Z_n(z)| < 10^{-9}$) for 4D Migdal–Kadanoff decimation ($a \mapsto a^4$, $w \mapsto w^4$ on $SU(2)$, $U(1)$, and **TRUE** $O(2) = SO(2) \sqcup \text{Refl}$ with exact reflection sector $w_{\rm ref} = a_0 - a_1$), we compare the lowest imaginary part $\operatorname{Im} z_n$ against the asymptotic-freedom strip half-width $h_{\rm AF} = \frac{11}{6\pi} \approx \mathbf{0.58357}$:

| Theory / Action | Step $n = 2$ | Step $n = 3$ | Step $n = 4$ | Step $n = 5$ | Verdict vs $h_{\rm AF} = 0.5836$ |
|---|---:|---:|---:|---:|---|
| **4D $SU(2)$ Wilson** | *(no zero $< 1.45i$)* | `3.5997 + 1.2740i` | `3.6194 + 1.2285i` | **`3.5266 + 1.3422i`** | **STAYS $> 2.10\times h_{\rm AF}$!** |
| **4D $SU(2)$ Heat-Kernel ($b_W^{\rm matched}$)** | `2.1086 + 1.3739i` | `3.2668 + 1.2662i` | `4.0441 + 1.2482i` | **`4.0384 + 1.2804i`** | **STAYS $> 2.13\times h_{\rm AF}$!** |
| 4D $SU(2)$ Bhanot–Creutz ($b_A = +1.0$) | *(none $< 1.0i$)* | `2.5072 + 0.8354i` | `2.5616 + 0.8291i` | `3.2078 + 0.8163i` | Dragged down `-33%` |
| 4D $SU(2)$ Bhanot–Creutz ($b_A = +1.5$) | `2.0269 + 0.8286i` | `2.0817 + 0.6351i` | `2.4146 + 0.6299i` | `2.5552 + 0.6236i` | Dragged down `-50%` (nearing $h_{\rm AF}$!) |
| **`KT-1`: 4D $U(1)$ Wilson** | `1.6815 + 0.5901i` | `1.8916 + 0.3605i` | `2.0390 + 0.2415i` | **`2.0513 + 0.1705i`** | **PINCHES TO REAL AXIS ($< 0.30\,h_{\rm AF}$)!** |
| **`KT-1`: 4D $U(1)$ Villain** | `0.7131 + 0.4968i` | `1.2798 + 0.3383i` | `1.2987 + 0.2372i` | **`1.4564 + 0.1716i`** | **PINCHES TO REAL AXIS ($< 0.30\,h_{\rm AF}$)!** |
| **`KT-2`: TRUE 4D $O(2)$ Wilson** | `2.6412 + 0.3382i` | `2.6515 + 0.1175i` | `2.6468 + 0.0433i` | **`2.6542 + 0.0656i`** | **PINCHES TO REAL AXIS ($< 0.12\,h_{\rm AF}$)!** |

> **Honest Caveat [`OPEN TARGET`]:** In 4D Migdal–Kadanoff, the Bhanot–Creutz critical endpoint shifts upward from the true 4D lattice value $(b_F^*, b_A^*) \approx (1.5, +0.9)$ to $b_A^* \sim +2.5$, so MK cannot measure the exact true-lattice separation between pure Wilson ($b_A = 0$, known to have a Fisher zero near $b \approx 2.25 + 0.18i$ on $4^4$–$8^4$!) and Heat-Kernel $K_b$ ($b_A^{\rm eff} = -b/8 < 0$). Measuring whether true 4D lattice $K_b$ lifts the crossover Fisher zero above $h_{\rm AF} = 0.5836$ on $4^4$–$8^4$ is a **high-priority direct handoff to Route F C-MC** (§4)!

---

## §2. BLOCK 2 (Track Ω-2) — Finite-Patch (Knabe) Obstruction & NEW Unconditional All-Volume 3+1D $SU(2)$ Hamiltonian Mass-Gap World Record

Consider the 3+1D spatial Kogut–Susskind $SU(2)$ lattice gauge Hamiltonian on a 3D periodic cube $(\mathbb Z/L\mathbb Z)^3$ ($M = 3 L^3$ links and $M$ elementary squares, product probability Haar measure, full gauge-invariant Hilbert space $\mathcal H_{\rm inv}$, normalization of `WILSON_SPIN_GRADIENT.md` §1):
$$H \;=\; H_0 - d\, V, \qquad H_0 \;=\; -\frac{1}{2} \sum_e \Delta_e, \qquad V \;=\; \sum_p X_p, \qquad X_p \;=\; \frac{1}{2}\operatorname{Tr} U_p,$$
where in standard Kogut–Susskind coupling conventions $d = \frac{4}{g^4} \iff \frac{4}{g^2} = 2\sqrt{d}$ (`WILSON_EXCITATION_FLOW.md` §7). At $d = 0$, the exact spectral gap is $g(0) = 6$.

### 2.1 Observation W28-2A [OBSTRUCTION / NO-GO, PROVED + Lean `W28-L4`]: Exact Frustration Excess & `KT-1` Polyakov Obstruction to Finite-Patch (Knabe) Criteria on 3+1D Yang–Mills

Before attacking the coupled-cluster operator equation, we settle whether Knabe / Gosset–Mozgunov finite-patch spectral criteria can close Pillar 4 in 3+1D Hamiltonian Yang–Mills:

1. **Exact 1-Plaquette Kogut–Susskind Spectra (`SU(2)` vs `KT-1 U(1)` vs `KT-2 TRUE O(2)`):**
   Diagonalizing $H_{1p} = -\frac12\sum_{e=1}^4 \Delta_e - d X_p$ on a single gauge-invariant plaquette (`N = 25` characters for $SU(2)$, `|m| <= 20` for $U(1)$ and $O(2)$ where the disconnected reflection component $O(2) \setminus SO(2)$ has $X_p \equiv 0$ and eigenvalue $0$):

   | $d$ | $SU(2)$ $E_0$ | **$SU(2)$ gap** | `KT-1` $U(1)$ gap | `KT-2` TRUE $O(2)$ gap | Cube frustration $+d^2/8$ |
   |---:|---:|---:|---:|---:|---:|
   | `0.1` | `-0.000417` | **`6.000583`** | `2.002081` | `0.002497` | `0.001250` |
   | `0.4` | `-0.006662` | **`6.009324`** | `2.032663` | `0.039325` | `0.020000` |
   | `1.0` | `-0.041488` | **`6.057973`** | `2.186082` | `0.227569` | `0.125000` |
   | `2.0` | `-0.163884` | **`6.227728`** | `2.593095` | `0.756978` | `0.500000` |
   | `4.0` | `-0.626559` | **`6.852577`** | `3.513700` | `2.140259` | `2.000000` |

   *(Note the massive 1-plaquette separation: at $d = 0.4$, $SU(2)$ has `2.96×` the gap of $U(1)$ and **`152.8×`** the gap of TRUE $O(2)$, whose $SO(2) \sqcup \text{Refl}$ vacuum degeneracy is broken only at $O(d^2)$!)*

2. **Bare-Cube Extensive Frustration No-Go (`PROVED`, Lean `W28-L4`):** Decomposing $H = \sum_C H_C$ over the $L^3$ elementary unit 3-cubes (each link shared by 4 cubes, each plaquette shared by 2 cubes) gives $H_C = \frac14 \sum_{e \in C} H_{0,e} - \frac{d}{2}\sum_{p \in C} X_p$. By 2nd-order Rayleigh–Schrödinger perturbation theory (since $\mathbb E[X_p^2] = \frac14$ and $H_0 X_p = 6 X_p$, while $H_{C,0} X_p = \frac14 \cdot 6 X_p = \frac32 X_p$):
   $$\frac{E_0^{\rm glob}(H)}{L^3} \;=\; -3 \cdot \frac{d^2 / 4}{6} + O(d^4) \;=\; -\frac{d^2}{8} + O(d^4), \qquad E_0(H_C) \;=\; -6 \cdot \frac{(d/2)^2 / 4}{3/2} + O(d^4) \;=\; -\frac{d^2}{4} + O(d^4)!$$
   Thus the frustration excess per unit cube is strictly positive for ALL $d > 0$:
   $$\frac{E_0^{\rm glob}(H)}{L^3} - E_0(H_C) \;=\; +\frac{d^2}{8} + O(d^4) \;>\; 0 \quad\Longrightarrow\quad E_0^{\rm glob}(H) - \sum_C E_0(H_C) \;=\; +\frac{d^2}{8} L^3 + O(d^4 L^3) \;\to\; +\infty!$$
   Because the frustration excess grows **extensively** with volume $L^3$ (ratio $E_0(H_C) / (E_0^{\rm glob}/L^3) = 2.0000$ as $d \to 0$), raw Knabe/Anderson finite-patch lower bounds on $H = \sum_C H_C$ collapse to $-\infty$ in the thermodynamic limit at every $d > 0$!

3. **Truncated Witten Parent-Hamiltonian Wrong-Sign & `KT-1` Polyakov Obstruction (`PROVED`, Lean `W28-L4`):** To make the Hamiltonian frustration-free, one may conjugate $H_0$ by $\Psi_{\rm trial} = e^{\alpha V}$ ($\alpha > 0$) to form the Rokhsar–Kivelson / Witten parent Hamiltonian
   $$H_{\rm RK}(\alpha) \;:=\; \frac{1}{2} \sum_e (\nabla_e - \alpha \nabla_e V)^\dagger (\nabla_e - \alpha \nabla_e V) \;=\; H_0 - \alpha H_0 V + \frac{\alpha^2}{2} \sum_e |\nabla_e V|^2 \;=\; H_0 - 6\alpha V + \frac{\alpha^2}{2}\sum_e |\nabla_e V|^2 \;\succeq\; 0.$$
   Setting $6\alpha = d$ hits **TWO fatal walls simultaneously**:
   - **(Wrong Operator Sign):** $H_{\rm KS} - H_{\rm RK}(d/6) = -\frac{d^2}{72}\sum_e |\nabla_e V|^2 \preceq 0$ (`W28-L4`), so a spectral gap of $H_{\rm RK}$ gives an **upper** bound, NOT a lower bound, on $H_{\rm KS}$!
   - **(`KT-1` Polyakov Obstruction):** The squared ground state $|\Psi_{\rm trial}|^2 = e^{2\alpha \sum_p X_p}$ is the **3D** Euclidean lattice gauge Boltzmann weight — which by Polyakov (1977) is **exponentially gapped for ALL $\alpha > 0$ even for compact $U(1)$** (whereas 3+1D $U(1)$ Kogut–Susskind is gapless at weak coupling!). Hence NO local frustration-free RK truncation at fixed degree can capture the 3+1D $SU(2)$ vs $U(1)$ dichotomy! $\square$

---

### 2.2 Theorem W28-2B [PROVED, 200-Bit Arb + Exact `Fraction` + Lean `W28-L5`, `W28-L6`]: NEW UNCONDITIONAL ALL-VOLUME 3+1D $SU(2)$ HAMILTONIAN MASS-GAP WORLD RECORD ($d_{\rm crit} = 0.416793$, $4/g^2 \le 1.291190$)

To achieve a genuine, **exact** frustration-free operator conjugation $e^{-f}(H - E_*) e^f = H_0 - \Gamma(f, \cdot)$ with ZERO remainder error (avoiding both barriers of `Obs W28-2A`!), we solve the exact coupled-cluster fixed-point equation $f = f_1 + B(f, f)$ of `WILSON_SPIN_GRADIENT.md` (`d_crit = 0.404827`, $4/g^2 \le 1.27252$) by introducing **FIVE exact structural improvements** that shatter `0.404827` across ALL volumes $L \ge 6$ and boost the certified spectral gap at $d = 0.404$ by **`4.27×–4.39×`**!

**Statement (Theorem W28-2B).** *Let $H = H_0 - d V$ be the 3+1D $SU(2)$ Kogut–Susskind Hamiltonian on a periodic cube $(\mathbb Z/L\mathbb Z)^3$ of ANY side $L \ge 6$, with complex coupling $d \in \mathbb C$ and $F = 4|d|$. Define the exact constants:*
$$a = \frac{161}{208}, \qquad a_6 = \frac{79}{96}, \qquad b_3 \ge 0.218398216984, \qquad c_3 = a - b_3 \le 0.555640244554, \qquad b_4 = \frac{6374483}{36341760} \ge 0.175403805429,$$
*and the Order-4 discriminant*
$$D(F) \;:=\; 9 - 6 F + (1 - a) F^2 + \frac{b_3}{3} F^3 + \frac{b_4}{36} F^4.$$
*Whenever $|d| \le d_{\rm crit}$ where $d_{\rm crit} \ge \mathbf{0.416793071515}$ ($4/g^2 = 2\sqrt{d_{\rm crit}} \ge \mathbf{1.291190259435}$), $D(F) > 0$, the exact fixed point $f = f_1 + f_2 + f_3 + h$ exists uniquely in the complete cubic-symmetric zero-mean $W$-space with $S(f - f_1) \le s - F = 3 - \sqrt{D} - F$, $H$ has an algebraically simple ground eigenvalue $E_*$ (real for real $d$, holomorphic on $|d| < d_{\rm crit}$), and every other eigenvalue $E$ of $H$ satisfies $\operatorname{Re}(E - E_*) \ge g(|d|)$ where:*
1. ***For ALL $L \ge 8$ (and in the zero-winding / contractible glueball sector for ALL $L \ge 6$):***
   $$\boxed{g_{L \ge 8}(|d|) \;\ge\; \min\!\Big\{2\sqrt{D} + 2(1 - a)F,\;\; 3\sqrt{D} + 3(1 - a_6)F,\;\; 4\sqrt{D}\Big\}.}$$
2. ***For ALL $L \ge 6$ in the FULL gauge-invariant Hilbert space (including $L = 6$ and $L = 7$ Polyakov winding sectors):***
   $$\boxed{g_{L \ge 6}^{\rm all}(|d|) \;\ge\; \min\!\Big\{2\sqrt{D} + 2(1 - a)F,\;\; 3\sqrt{D} + \frac{1}{8}F,\;\; \frac{7}{2}\sqrt{D} + \frac{2}{15}F,\;\; 4\sqrt{D}\Big\}.}$$

#### Complete Proof (5 Exact Steps)

**Step 1 — Exact All-Spin ($n, m \ge 2$) Fusion Constant $\frac{5}{32} < \frac{1}{6}$ (`PROVED`, Lean `W28-L5`).**
Recall $C_n = n(n+2)$, $w_n = \frac{2C_n}{n+1}$, $p_\ell = \frac{\ell+1}{(n+1)(m+1)}$, $t_\ell = \frac12(C_n + C_m - C_\ell)$.
- For $n = 2$ and ANY $m \ge 2$: the three channels $\ell \in \{m-2, m, m+2\}$ have $t_{m-2} = 2(m+2) > 0$, $t_m = 4 > 0$, $t_{m+2} = -2m < 0$, yielding the exact closed form
  $$\frac{\sum_\ell p_\ell |t_\ell|}{w_2 w_m} \;=\; \frac{\big((m-1)\cdot 2(m+2) + (m+1)\cdot 4 + (m+3)\cdot 2m\big)/(3(m+1))}{\frac{16}{3} \cdot \frac{2m(m+2)}{m+1}} \;=\; \frac{m + 3}{8(m + 2)} \;\le\; \frac{5}{32} \qquad (\forall\, m \ge 2),$$
  attaining exact equality $\frac{5}{32}$ at $(n, m) = (2, 2)$!
- For ALL $n, m \ge 3$: using the exact second-moment identity $\sum_\ell p_\ell t_\ell^2 = \frac{C_n C_m}{3}$ (`WILSON_SPIN_GRADIENT` §3) and $\frac{w_n^2}{C_n} = 4\big(1 - \frac{1}{(n+1)^2}\big) \ge 4\big(1 - \frac{1}{16}\big) = \frac{15}{4}$ for $n \ge 3$, Cauchy–Schwarz gives:
  $$\left(\frac{\sum_\ell p_\ell |t_\ell|}{w_n w_m}\right)^2 \;\le\; \frac{\sum_\ell p_\ell t_\ell^2}{w_n^2 w_m^2} \;=\; \frac{1}{3}\,\frac{C_n}{w_n^2}\,\frac{C_m}{w_m^2} \;\le\; \frac{1}{3}\cdot\frac{4}{15}\cdot\frac{4}{15} \;=\; \frac{16}{675} \;<\; \frac{25}{1024} \;=\; \left(\frac{5}{32}\right)^2!$$
Hence $\max_{n, m \ge 2} \frac{\sum_\ell p_\ell |t_\ell|}{w_n w_m} = \frac{5}{32} < \frac{1}{6}$ unconditionally for all $n, m \ge 2$!

**Step 2 — Exact $S^3$ Wick Parent-Square Destructive Cancellation (`P01 = 0`, `-73.39%`, `PROVED`, Lean `W28-L5`).**
In $f_2 = B(f_1, f_1) = C^{-1} Q \Gamma(f_1, f_1)$, each ordered pair of distinct plaquettes $(p_1, p_2)$ sharing a link $e_0$ contributes $\frac{d^2}{36} \cdot \frac12(A_0 + A_2)$, where (identifying the 3 outer links of $p_1$ with $a \in S^3$, the shared link $e_0$ with $u \in S^3$, and setting the 3 outer links of $p_2$ to the identity $(1,0,0,0)$ by $SU(2)$ invariance so $X_{p_1} = \langle a, u\rangle$, $X_{p_2} = u_0$, and the 6-cycle trace is $a_0$):
$$\frac{1}{2} A_0 \;=\; \frac{1}{24} a_0, \qquad \frac{1}{2} A_2 \;=\; \frac{1}{26}\left(\frac{1}{4} a_0 - \langle a, u\rangle u_0\right).$$
When forming $B(f_1, f_2)$ with the **parent square $q = p_1$**, the three outer links of $p_1$ all act by the $S^3$-isometric gradient $\Gamma_a$, and $e_0$ acts by $\Gamma_u$, giving the exact combined gradient polynomial
$$G_{\rm comb} \;:=\; \Gamma_{p_1}\!\left(X_{p_1},\; \frac12(A_0 + A_2)\right) \;=\; \frac{3}{24}(u_0 - \langle a, u\rangle a_0) + \frac{3}{26}\!\left(-\frac34 u_0 - \frac14 a_0\langle a, u\rangle + u_0\langle a, u\rangle^2\right) + \frac{1}{26}\!\left(-u_0 - a_0\langle a, u\rangle + 2 u_0\langle a, u\rangle^2\right).$$
Decomposing $G_{\rm comb}$ onto the exact orthogonal spin-network basis on $p_1 \cup p_2$ — namely $P_{01} = u_0$ (spin $(0,1,1)$ on $(p_1\setminus e_0, e_0, p_2\setminus e_0)$), $P_{21} = a_0\langle a, u\rangle - \frac14 u_0$ (spin $(2,1,1)$), and $P_{23} = 2 u_0 \langle a, u\rangle^2 - \frac13 u_0 - \frac23 a_0\langle a, u\rangle$ (spin $(2,3,1)$) — by exact rational $S^3$ Wick integration (`verify_wave28...py` lines 477–531) yields **EXACT DESTRUCTIVE CANCELLATION OF $X_{p_2}$** (`c01 = 0`):
$$G_{\rm comb} \;=\; \mathbf{0}\cdot P_{01} \;-\; \frac{5}{39}\, P_{21} \;+\; \frac{5}{52}\, P_{23}$$
(in `W28-L5`: $\frac{1}{18}\cdot\frac{3}{4}\cdot\frac{9}{4} + \frac{1}{26}(3(-\frac{9}{16}) - \frac{3}{4}) = +\frac{3}{32} - \frac{3}{32} = 0$!).
Crucially, on the graph $p_1 \cup p_2$, every bivalent vertex space is 1-dimensional AND at both trivalent endpoints of $e_0$ the $SU(2)$ Clebsch–Gordan multiplicity of $(2, 1, 1)$ and $(2, 3, 1)$ is **EXACTLY 1**! Hence every coefficient tensor is a single simple tensor, so its projective norm $A_{\mathbf n}$ equals its exact Hilbert norm $\sqrt{\prod_e(n_e+1)}\,\|f_{\mathbf n}\|_{L^2}$:
- $P_{21}$: $\prod_e(n_e+1) = 3^3\cdot 2\cdot 2^3 = 432$, $\|c_{21} P_{21}\|_A = \frac{15}{26}$, $C = 36$, $W = 28$, $W/C = \frac{7}{9}$;
- $P_{23}$: $\prod_e(n_e+1) = 3^3\cdot 4\cdot 2^3 = 864$, $\|c_{23} P_{23}\|_A = \frac{15}{26}$, $C = 48$, $W = \frac{65}{2}$, $W/C = \frac{65}{96}$.

Therefore, the exact $W$-norm of $B(X_{p_1}, \frac12(A_0 + A_2)) = C^{-1} G_{\rm comb}$ is
$$W_{\rm exact}^{\rm parent} \;=\; \frac{15}{26}\left(\frac{7}{9} + \frac{65}{96}\right) \;=\; \frac{2095}{2496} \qquad \text{vs. naive bound } W_{\rm naive}^{\rm parent} = \frac{41}{13},$$
an exact reduction factor of **$\frac{2095}{7872} = 0.266133$ (`-73.39%`!)** on EVERY parent-square interaction in $B(f_1, f_2)$!

**Step 3 — Exact Order-3 Bound $c_3 \le 0.555640244554$ & $b_3 \ge 0.218398216984$ (`2.506×` OpenAI's $b = 145/1664$, `PROVED`).**
At a marked link $e_0$, the $16$ ordered plaquette pairs in $f_2$ partition into `4` flat distinct pairs, `8` bent distinct pairs, and `4` same-square pairs, with total naive $B(f_1, f_2)$ weight $W_{f_3, \rm naive} = 4 \cdot \frac{966}{13}$ (matching $a = \frac{966/13}{96} = \frac{161}{208}$):
1. **Flat distinct pair (`4` pairs):** $2$ parent squares ($2 \cdot \frac{2095}{2496}$), $2$ external squares on $e_0$ fusing with $A_2$ ($\frac{16}{13}\cdot\frac12(1 + \frac{23}{28}) = \frac{102}{91}$), and $18$ external 1-link pairs on outer links ($9\cdot\frac12(1 + \frac{11}{12}) = \frac{69}{8}$ on $A_0$; $\frac{81}{13}\cdot\frac12(\frac{11}{12} + \frac{13}{15}) = \frac{2889}{520}$ on $A_2$):
   $$W_{\rm flat} \;=\; 2\cdot\frac{2095}{2496} + \frac{102}{91} + \frac{69}{8} + \frac{2889}{520}.$$
2. **Bent distinct pair (`8` pairs):** The two corner $yz$-squares $q_0, q_1$ share a **2-link bivalent path** with $A_0$ (whose shared corner has spin $0$ on $e_0$!). By the exact vertex-marginal Cauchy–Schwarz product $\sqrt{p_\ell}^3 = p_\ell^{3/2}$ on the 2-link path ($\ell = 0$: 6 spin-1 links, $W/C = 1$; $\ell = 2$: 6 spin-1 + 2 spin-2 links, $W/C = \frac{43}{51}$), the 4 marked links of $q_0, q_1$ on $A_0$ (naive weight $2$) drop from $\frac{23}{24}$ to
   $$p_{yz}^{\text{2-link}} \;=\; \frac{1}{4} + \frac{\sqrt{3}}{4}\cdot\frac{43}{51} \;\approx\; 0.615109 \;<\; \frac{23}{24}.$$
   *(On $A_2$, where the corner is trivalent, simultaneously fusing the second shared link into $\ell_z \in \{0, 2\}$ strictly decreases $W/C$ from $\frac{11}{12}$ to $\{\frac{35}{39}, \frac{43}{51}\}$ and from $\frac{13}{15}$ to $\{\frac{43}{51}, \frac{17}{21}\}$, so keeping the flat $A_2$ bound $\frac{2889}{520}$ is strictly valid and conservative!)* Thus $W_{\rm bent} = W_{\rm flat} - 2(\frac{23}{24} - p_{yz}^{\text{2-link}})$.
3. **Same-square pair (`4` pairs, $-\frac{1}{128}\chi_2(U_p)$):** Exact parent square $B(X_p, -\frac{1}{128}\chi_2(U_p)) = C^{-1}(-\frac{1}{16}\chi_1(U_p) + \frac{1}{32}\chi_3(U_p))$ has exact $W$-norm $\frac14 + \frac14 = \frac12$ (vs naive $\frac32$); the 12 external 1-link squares give $\frac92 \cdot \frac12(\frac79 + \frac{65}{96}) = \frac{419}{128}$, so $W_{\rm same} = \frac12 + \frac{419}{128}$.

Combining all 16 pairs gives $S(B(f_1, f_2)) \le c_3 \frac{F^3}{36}$ with
$$c_3 \;=\; a\,\frac{4 W_{\rm flat} + 8 W_{\rm bent} + 4 W_{\rm same}}{W_{f_3, \rm naive}} \;\le\; \mathbf{0.555640244554}, \qquad b_3 \;=\; a - c_3 \;\ge\; \mathbf{0.218398216984}$$
(using $\sqrt{3} < 1732051/10^6$ in Lean `W28-L5`, `W28-L6` for an exact rational bound $b_3 > 218398/10^6$ — **`2.506×` larger** than `WILSON_SPIN_GRADIENT`'s $b = 145/1664 \approx 0.087139$!).

**Step 4 — Exact Order-4 Quartic Fixed Point $f = f_1 + f_2 + f_3 + h$ ($b_4 = \frac{6374483}{36341760}$, `PROVED`, Lean `W28-L5`).**
Writing $f_3 := 2 B(f_1, f_2)$ ($S(f_3) \le y_3 := \frac{c_3 F^3}{18}$) and $f = f_1 + f_2 + f_3 + h$, the fixed-point equation $f = f_1 + B(f, f)$ becomes
$$h \;=\; \Phi(h) \;:=\; 2 B(f_1, f_3) + B(f_2, f_2) + 2 B(f_1 + f_2, h) + 2 B(f_2, f_3) + B(f_3 + h, f_3 + h).$$
Two monotone Order-4 savings directly reduce the quartic term by $\frac{b_4 F^4}{216}$:
- **Order-4a (`2 B(f_1, f_3)` via 3-link bivalent paths in every $f_3$ component):** On every explicit component $T$ of $f_3$ (with fixed spin labeling $\mathbf n$, upper bound $U_T$, and exact fraction $\eta_T$ of $W(\mathbf n)$ on disjoint 3-link bivalent constant-spin paths — valid without torus wraparound for all $L \ge 4$, hence all $L \ge 6$!), at least 1 of the 4 plaquettes in $f_1$ shares that 3-link path, giving a monotone factor $1 - \frac{\eta_T}{8} > 0$:
  - Parent terms ($P_{21}, P_{23}$): both 3-link outer paths ($p_1\setminus e_0$ spin 2, $p_2\setminus e_0$ spin 1, weight $25$) are bivalent $\implies \text{elig}_{\rm parent} = \frac{15}{26}\frac{7}{9}\frac{25}{28} + \frac{15}{26}\frac{65}{96}\frac{10}{13} = \frac{875}{1248}$;
  - External $e_0$ terms: all 3 outer 3-link paths (weight $27$) are bivalent $\implies \text{elig}_{e_0} = \frac{8}{13}\frac{9}{10} + \frac{46}{91}\frac{18}{23} = \frac{432}{455}$;
  - External 1-link outer terms ($18$ on flat, $14$ non-$q_0/q_1$ on bent): both $q \setminus e$ and $p_2 \setminus e_0$ (weight $18$) are bivalent $\implies \text{elig}_{A_0} = \frac12\cdot\frac34 + \frac12\cdot\frac{11}{12}\frac{27}{44}$, $\text{elig}_{A_2} = \frac12\cdot\frac{11}{12}\frac{27}{44} + \frac12\cdot\frac{13}{15}\frac{27}{52}$;
  - Same-square terms: parent square ($\eta = 1 \implies \frac12$) + 12 external squares ($q\setminus e$ spin 1 + $p\setminus e$ spin 2, weight $25$ $\implies \frac92(\frac12\frac79\frac{25}{28} + \frac12\frac{65}{96}\frac{10}{13})$).
  Summing gives the exact rational saving $b_{4, 13} = \frac{a}{2}\frac{W_{f_3, \rm elig}}{W_{f_3, \rm naive}} = \mathbf{\frac{973897}{5591040}}$.
- **Order-4b (`B(f_2, f_2)` via Step 1's $\frac{5}{32}$ spin-2 $\times$ spin-2 fusion):** Splitting $S(f_2) = S_1 + S_2$ into spin-1 links ($S_1 \le S_1^{\rm ub} = \frac{132}{208}\frac{F^2}{6}$) and spin-2 links ($S_2 \le S_2^{\rm ub} = \frac{29}{208}\frac{F^2}{6}$, with $S_1^{\rm ub} + S_2^{\rm ub} = y_2$), Step 1 gives
  $$S(B(f_2, f_2)) \;\le\; \frac{1}{6} S_1^2 + \frac{1}{3} S_1 S_2 + \frac{5}{32} S_2^2 \;=\; \frac{(S_1 + S_2)^2}{6} - \frac{1}{96} S_2^2.$$
  Because $\frac16 S_1^2 + \frac13 S_1 S_2 + \frac{5}{32} S_2^2$ has **strictly positive partial derivatives in both $S_1 \ge 0$ and $S_2 \ge 0$**, replacing $(S_1, S_2)$ by $(S_1^{\rm ub}, S_2^{\rm ub})$ is strictly monotone and valid, yielding $b_{4, 22} = \frac{1}{16}\big(\frac{29}{208}\big)^2 = \mathbf{\frac{841}{692224}}$!

Adding both exact rationals gives $b_4 = \frac{973897}{5591040} + \frac{841}{692224} = \mathbf{\frac{6374483}{36341760}} \ge 0.175403805429$. On the ball $S(h) \le t := s - F - y_2 - y_3$ (positive whenever $F + y_2 + y_3 < 3$ and $(3 - F - y_2 - y_3)^2 > D$), the exact identity
$$S(\Phi(h)) \;\le\; \frac{s^2 - F^2 - 2 F y_2 - b_4 F^4 / 36}{6} \;=\; s - F - y_2 - y_3 \;=\; t$$
and Lipschitz factor $\le \frac{2s}{6} = \frac{s}{3} < 1$ prove unique Banach-contraction convergence on the closed disk $|d| \le d_{\rm crit}$.

**Step 5 — Exact Exhaustive $H_0 < 12$ Classification & 3-Sector (plus $L=6,7$ Winding) Spectral Lift (`PROVED`, Lean `W28-L5`, `W28-L6`).**
In the conjugated eigenvalue equation $H_0 k - \Gamma(f, k) = z k$, what are ALL non-constant gauge-invariant spin networks on $(\mathbb Z/L\mathbb Z)^3$ ($L \ge 6$) with $H_0(\mathbf n) = \frac12 C(\mathbf n) < 12 \iff C(\mathbf n) < 24$?
- Any link with $n_e \ge 4$ has $C \ge 24$; any link with $n_e = 3$ has $C \ge 15 + 3\cdot 3 = 24$ (girth $\ge 4$); any link with $n_e = 2$ has either $\ge 4$ spin-2 links ($C \ge 32$, since no 5-edge or 6-edge theta 2-core embeds in $\mathbb Z^3$: two vertices in $\mathbb Z^3$ share at most 2 common neighbors!) or $\ge 7$ edges ($C \ge 8 + 6\cdot 3 = 26 > 24$).
- Hence every state with $H_0 < 12$ has **all occupied links at spin $1$** ($C = 3|E| < 24 \iff |E| \le 7$) and **every occupied vertex of EVEN degree** (since $(\frac12)^{\otimes d} \supset 0 \iff 2 \mid d$). Any vertex of degree $\ge 4$ forces $\ge 2$ edge-disjoint cycles of length $\ge 4$, hence $|E| \ge 8$. Thus the support is a **single simple cycle of length $4, 6,$ or $7$**!
  - $|E| = 4$ ($H_0 = 6$): elementary $1\times 1$ square ($a = \frac{161}{208}$).
  - $|E| = 6$ ($H_0 = 9$):
    - *Contractible 6-cycles* (exhaustive DFS on $\mathbb Z^3$: all `44` directed simple 6-cycles through $(0,0,0)\to(1,0,0)$ fall into **ONLY 3 types**):
      1. **Flat $1\times 2$ rectangle (`12` directed):** 6 marked pairs on the 2 interior squares $p_1, p_2$ (3-link shared path: $\ell=0$ leaves 4 spin-1 links [$W/C=1$], $\ell=2$ leaves 4 spin-1 + 3 spin-2 links [$C=36, W=28, W/C=\frac79$] $\implies$ factor $\frac18\cdot 1 + \frac38\cdot\frac79 = \frac{5}{12}$) + 18 external 1-link pairs ($\frac{23}{24}$), giving exact **$a_6 = \frac14\cdot\frac{5}{12} + \frac34\cdot\frac{23}{24} = \frac{79}{96} = 0.822917$**;
      2. **Bent 2-square boundary (`24` directed):** 6 pairs at $\frac{5}{12}$ + 4 corner 2-link pairs at $p_{yz}^{\text{2-link}}$ + 14 pairs at $\frac{23}{24} \implies a_6^{\rm bent} \le 0.765710 < \frac{79}{96}$;
      3. **Petrie 3-cube polygon (`8` directed):** 12 cube-face 2-link pairs at $p_{yz}^{\text{2-link}}$ + 12 pairs at $\frac{23}{24} \implies a_6^{\rm Petrie} \le 0.786712 < \frac{79}{96}$.
    - *Non-contractible straight winding 6-loop* (ONLY at $L = 6$): all 24 pairs 1-link $\implies a_6^{\rm wind} = \frac{23}{24}$, yielding $3\sqrt{D} + 3(1 - \frac{23}{24})F = 3\sqrt{D} + \frac18 F$.
  - $|E| = 7$ ($H_0 = \frac{21}{2}$): *non-contractible straight winding 7-loop* (ONLY at odd $L = 7$!): all 28 pairs 1-link ($\ell=0$: $W/C = 1$; $\ell=2$: 9 spin-1 + 1 spin-2, $C=35, W=\frac{97}{3}, W/C=\frac{97}{105}$) $\implies a_7^{\rm wind} = \frac{101}{105}$, yielding $\frac72\sqrt{D} + \frac72(1 - \frac{101}{105})F = \frac72\sqrt{D} + \frac{2}{15}F$.
  - **All other states ($L \ge 8$ has NO winding states below $H_0 = 12$!):** $H_0 \ge 12$, yielding $12 - 4s = 4\sqrt{D}$!

Decomposing $Qk$ into these orthogonal kinetic sectors in `WILSON_SPIN_GRADIENT` Eq. (11) immediately proves both (1) and (2) and algebraic simplicity of $E_*$! $\square$

#### Certified 200-Bit Arb World-Record Table & `KT-1` $U(1)$ Non-Abelian Comparison

*(All lower bounds strictly truncated downward `floor` at $10^{-12}$; $U(1)$ upper bound strictly rounded upward `ceil`!)*

| $|d|$ | $4/g^2 = 2\sqrt{|d|}$ | `WILSON_SPIN_GRADIENT` (old) | **Wave 28 $L \ge 8$ / 0-wind (`floor`)** | **Wave 28 ALL $L \ge 6$ (`floor`)** | Boost vs Old | Lean `W28-L6` |
|---:|---:|---:|---:|---:|---:|:---:|
| `0.100` | `0.6325` | `5.333` | **`5.334772`** | **`5.334772`** | `+0.03%` | Arb |
| `0.300` | `1.0954` | `3.492` | **`3.549821`** | **`3.549821`** | `+1.66%` | Arb |
| `0.375` | `1.2247` | `2.235` | **`2.442852`** | **`2.442852`** | `+9.30%` | Arb |
| `0.400` | `1.2649` | `0.936` | **`1.834075`** | **`1.834075`** | **`1.96×`** | Arb |
| `0.404` | `1.2712` | `0.387` | **`1.698890`** | **`1.654874`** | **`4.27×–4.39×`** | **`>= 1.698 / 1.654`** |
| **`0.410`** | **`1.2806`** | *(fails!)* | **`1.409149`** | **`1.261862`** | **NEW** | Arb |
| **`0.415`** | **`1.2884`** | *(fails!)* | **`0.722914`** | **`0.722914`** | **NEW** | **`>= 0.722`** |
| **`0.4165`** | **`1.2907`** | *(fails!)* | **`0.292134`** | **`0.292134`** | **NEW** | **`>= 0.292`** |
| **Record $d_{\rm crit}$** | **`1.291190`** | `0.404827` (`1.27252`) | **`0.416793`** (cubic: `0.414766`) | **`0.416793`** | **NEW RECORD** | **Arb + Lean** |
| **`KT-1` 3+1D $U(1)$** | `0.7388` | — | `<= 0.136460` (`ceil`) | `<= 0.136460` | **`3.054×` below $SU(2)$!** | **`D_U1(0.14) < 0`** |

**Why $SU(2)$ beats `KT-1` $U(1)$ by `3.054×`:** On $U(1)$ with $H_0 = -\frac12 \sum_e \partial_{\theta_e}^2$, the fundamental plaquette gap is $H_0 = 2$ (vs $6$ for $SU(2)$), $w_n^{U(1)} = 2n^2$ has NO $(n+1)$ dimension denominator, and $D_{U(1)}(F) = 1 - 4F + \frac{21}{20}F^2 + \frac{53}{80}F^3$ vanishes already at $d_{\rm crit}^{U(1)} \le 0.136460$ ($F = 2d$), strictly `< 0` at $d = 0.140$ (`W28-L6`)!

---

## §3. BLOCK 3 — Lean 4.28.0 Certification & Strong-Coupling Checkpoint

### 3.1 Lean 4.28.0 Algebraic Verification (`CheckWave28Algebra.lean`)

All six algebraic cores are machine-checked in [`CheckWave28Algebra.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/CheckWave28Algebra.lean) under Lean 4.28.0 (`exit code 0`, 0 warnings, 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):
1. `W28-L1` (`negative_adjoint_imaginary_angle_nogo`): 3-line imaginary-angle no-go for all $b_A < 0$ exponential actions (`Thm W28-1B`).
2. `W28-L2` (`heat_kernel_effective_neg_adjoint_and_bochner_jensen`): exact $b_F^{\rm eff} = \frac43 b$, $b_A^{\rm eff} = -\frac18 b$, ratio $-\frac{3}{32}$, Dashen–Gross identities, and $C_k/3 \ge 8/3$ for all $k \ge 2$ (`Thm W28-1C`).
3. `W28-L3` (`symanzik_rp_dichotomy`): $(-1)^{2m+1} = -1$ odd-spin RP violation for isotropic $c_1 < 0$ AND $v^\top (M K M) v \ge 0$ symmetric congruence for anisotropic spatial improvement (`Thm W28-1D`).
4. `W28-L4` (`bare_cube_frustration_and_rk_wrong_sign`): exact $+\frac{d^2}{8} > 0$ cube frustration excess and $-\frac{\alpha^2}{2}|\nabla V|^2 \le 0$ RK sign (`Obs W28-2A`).
5. `W28-L5` (`wave28_spin_gradient_core_identities`): exact $\frac{5}{32}$ all-spin fusion for all $m \ge 2$ & $n,m \ge 3$, exact `P01 = 0`, exact ratio `2095/7872`, exact `a_6 = 79/96`, exact `a_7^wind = 101/105`, and exact $b_4 > 175403/10^6$ (`Thm W28-2B`).
6. `W28-L6` (`wave28_hamiltonian_world_record_certificate`): exact rational certification of `d = 0.404` (`g >= 1.698` [$L \ge 8$] / `1.654` [all $L \ge 6$]), `d = 0.415` (`g >= 0.722`), `d = 0.4165` (`g >= 0.292`), AND `KT-1` $U(1)$ failure at `d = 0.140` (`Thm W28-2B`).

### 3.2 Checkpoint Note on Paused Strong-Coupling Engines & Wave 27 `Patch C27-1`

- **Strong-Coupling C++ Checkpoint (saved on disk, paused per user pivot):** Before pivoting to Tracks Ω-3 & Ω-2, we built and validated `prefix_tree_w28_int128.cpp` (bit-for-bit identical to `WILSON_FRONTIER` on `HK 0.750` & `W 0.500`, pushing `HK 0.760` cleanly in 72s) and `star_caps_flatbent_w28_int128.cpp` (axis-canonicalized + dead-geometry-erased Flat-vs-Bent Star-Caps, verified bit-for-bit `REF == T1 == T8` at `D = 8` [`5322426855805676`], exact `f = 0` High-Flip bijection on `15,379` orbits / `5,055,876` patterns, and slashing `HK 0.780` at `D = 14` by **`-37.62%`**: `1372717654756649 -> 856238501260462` [`mu = 0.023765`]). Further tuning was halted immediately per user instructions to prioritize genuinely outside-the-box Pillar-4 breakthroughs.
- **Wave 27 `Patch C27-1`:** Applied cleanly to `WAVE27_PILLAR4_CHARACTER_1AXIS_DECIMATION_AND_SPINFOAM_075.md` (clarifying $\chi_j(i\sigma_3) = 0$ for half-integers, removing "unique componentwise minimum", and scoping the even-clock spectral lift to periodic tori $L_\mu \ge 2D_{\max}+4$ and their $\mathbb Z^4$ limit).

---

## §4. Concrete Cross-Swarm Handoffs & Next Targets

1. **Handoff to Route F (C-MC Lab — Decisive Track Ω-3 Test):** Since `Thm W28-1C` proves pure Heat-Kernel $K_b$ carries exact effective negative adjoint $b_A^{\rm eff} = -\frac18 b < 0$ inside the transfer-positive cone (while 4D MK shifts the Bhanot–Creutz endpoint), run multi-histogram **complex Fisher-zero reweighting** on 4D $4^4, 6^4, 8^4$ $SU(2)$ lattices comparing **Heat-Kernel $K_b$** directly against **pure Wilson** across $b_W^{\rm matched} \in [1.5, 3.0]$: does $K_b$'s negative $b_A^{\rm eff}$ push the crossover Fisher zero strictly above $h_{\rm AF} = 0.5836$ (vs Wilson's $\sim 0.18i$)?
2. **Handoff to Route D (RG / Analytic Continuation — Track Ω-2 $\to$ Discrete Time):** Can our `Thm W28-2B` exact $S^3$ parent-square cancellation (`P01 = 0`, `2095/7872`) + `5/32` all-spin fusion + Order-4 quartic fixed point be lifted directly to the **discrete-time 4D Heat-Kernel transfer matrix** $T = e^{-\frac{1}{2b} H_0} e^{b V} e^{-\frac{1}{2b} H_0}$ (or anisotropic continuum-time $\tau$-strip $a_t \to 0$) to obtain an analytic coupled-cluster mass gap in 4D Euclidean Yang–Mills?
3. **Handoff to Route E (Red-Team Audit):** Please audit `Thm W28-1A/1B/1C/1D`, `Obs W28-2A`, `Thm W28-2B` (especially the exact 1-dimensionality of trivalent vertex spaces $(2,1,1)$ & $(2,3,1)$ in Step 2, monotonicity of $b_{4, 13}$ & $b_{4, 22}$ in Step 4, and the $L \ge 8$ vs $L = 6, 7$ winding classification in Step 5), `verify_wave28...py` (`exit 0`, `1.29s`), and `CheckWave28Algebra.lean` (`6/6` clean).
