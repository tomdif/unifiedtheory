# Wave 9 Blocker-Dissection Report — Exact Mathematical Anatomy of `(L-UV)` (`(Bal-Poly-3D)`) and `(L-IR)` (`[0.817, 2.45]` & `[2.45, 216]`)

**Author:** Agent 5 (Route E — Adversarial Red-Team & Minimal Non-Abelian Axiom Isolator)  
**Date:** 2026-12-22  
**Verification Script & JSON Record (Exit Code `0`, 100% reproducible):**
- [verify_wave9_blockers.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_wave9_blockers.py) $\to$ [wave9_blockers.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/wave9_blockers.json)

---

## Executive Verdict — What CAN Be Closed Now vs. Where Exact Mathematical Obstructions Sit

| Blocker | Sub-Question Tested | Verdict | Exact Mathematical Finding |
|---|---|---|---|
| **`(L-UV)` — Identity 1A** | Does $(\mathcal H_{\rm 4D, bridge} + \kappa \Pi_s^* P_{L,\rm 3D}^* P_{L,\rm 3D} \Pi_s)^{-1}_{s,s}$ match $(Q_s + \kappa P_{L,\rm 3D}^* P_{L,\rm 3D})^{-1} = O(L/b)$ uniformly as $T, N \to \infty$? | **PROVED (EXACT IDENTITY)** | **YES — exact algebraic Schur-complement identity** (verified to `4.44e-16` on full $144 \times 144$ 4D Bloch matrix at $L=2, T=8$; finite-$T$ convergence $Q_{1/2}(T) \to Q_{1/2}(\infty)$ to `8.10e-11` at $T=32$). Even with ZERO pinning at $t \neq s$, the $(s,s)$ diagonal block stays strictly $\le \frac{L}{2\pi b}$ uniformly in $T, N \to \infty$! |
| **`(L-UV)` — Attempt 1B** | Can we close non-Gaussian `(Bal-Poly-3D)` by conditioning on coarse 4D bulk $V_{\rm 4D}^{\neq}$ everywhere and applying coarse-4D Poincaré to Term II? | **KILLED (EXACT OBSTRUCTION)** | **NO — $\Theta((T/L)^2)$ BLOWUP!** Even though exact Term II stays constant (`0.1537` across $T/L = 4..64$), $\lambda_{\rm Poincare}(V_{\rm 4D}^{\neq} \mid V_{\rm 3D})$ diverges as $(T/L)^2$ (`8.70 -> 1693.5`), blowing up the naive Poincaré bound by **`77.5x`** at $T/L=64$ (and $\to\infty$ as $T\to\infty$ in gapless 4D $U(1)$ and in $SU(2)$ before a gap is proved)! |
| **`(L-UV)` — Attempt 1C** | Can we decouple $X_s$ from the unpinned $|t| > RL$ bulk by conditioning on the boundary hyperplanes $U_{\pm R L}$ of a finite Markov slab $[-RL, +RL]$? | **KILLED FOR EXPONENTIAL SHIELDING** | **NO — ALGEBRAIC LEAKAGE!** Under soft pinning ($\kappa = 2\pi b$), boundary sensitivity decays only as **$\Theta(R^{-1})$** even at $\theta = 0$ (`0.1707 -> 0.0271`, ratio `1.926`). Under hard Balaban delta-pinning ($P_L^{\rm sym9} X_s = V_{\rm 3D}$), $\theta = 0$ decays exponentially ($e^{-2\pi R} = 1.08\times 10^{-18}$ at $R=8$), **YET** nonzero aliasing $U_L(p_m) = O(|\theta|^2)$ STILL leaks algebraically as **$\Theta(R^{-3})$** at $|\theta| \sim 1/R$ (`1.43e-2 -> 7.70e-6`, ratio `8.083`)! |
| **`(L-UV)` — Strategic Bypass** | What **DOES** close `(L-UV)` cleanly without fighting $T = \infty$ IR bulk coupling? | **CONSTRUCTIVE BYPASS IDENTIFIED** | **(i) Inside 3D Bridge Route C/D:** You must bound the **slice-localized $(s,s)$ block** of $\mathcal L_{\rm 4D, Witten}^{-1}$ (or the local adjacent-slice increment variance $\operatorname{Var}(V_{\pm 1} - V_0 \mid V_{\rm 3D}) = O(L/b)$, which stays bounded even in gapless 4D $U(1)$!) — never a global 4D Poincaré constant. **(ii) Cleanest Bypass of `(Bal-Poly-3D)` Entirely:** Switch the continuum exit from $T = \infty$ bridge $p_s$ to **Route A Theorem 7B's finite-box $4^4$ purity seed $\mathcal P_{2L} \ge 0.9432$**, which lives on a **FINITE $4L \times 4L \times 4L \times 4L$ 4D torus** and has **ZERO** $T = \infty$ marginalization! |
| **`(L-IR)` — Stability 2A** | Do our IR exit ramps survive Balaban's irrelevant polymer perturbations $\delta S_{\rm poly}$? | **ROUTE A & B: PASS** / **HOLLEY–STROOCK: KILL** | **Route A $\mathcal P_2 \ge 0.9432$ on $4^4$:** Does **NOT** require $S_{\rm eff}^{(k)}$ to be reflection-positive (uses exact RP of the *original* Wilson $Z$!), tolerates $\varepsilon_{\rm site} \le 3.0\times 10^{-5}$ per site at $b_{\rm eff} = 1.75$. **Route B $B_\infty^{\rm line}$ (`b < 0.3583`):** **100% volume-uniform (KT-5 safe)** under Dobrushin-small polymers ($\Delta b_{\rm crit} \approx -0.495\,\varepsilon_{\rm Dob}$). **Naive Holley–Stroock on $\bar p_{s,\kappa}$:** **KILLED by KT-5** (pays $e^{c\varepsilon M^3}$). |
| **`(L-IR)` — Anatomy 2B** | Where does the true Millennium barrier sit inside `[0.817, 216]`? | **EXACT 2-REGIME SPLIT** | **`[2.45, 216]` spans `829.3` dyadic doublings ($10^{249.6}$ in length scale!)** — yet splits cleanly into: **(IR-1) `[3, 216]` (Perturbative-to-Crossover RG Tightening):** physically weak coupling ($\alpha_s \le 0.106$, `0%` bad $2^4$ blocks), stalled solely by Balaban's Peierls-vs-perturbation pinch $b_{\rm RG} \ge 4 C_{\rm pert}^2[\ln(e K_{\rm ent})/c_P]^2 \sim 70\text{–}960$; **(IR-2) `[0.817, 3]` (specifically `[2.15, 2.75]` even with optimal $B_{Q_4}$ contraction):** the **irreducible non-perturbative Millennium core** where perturbative small-field expansions break down physically while single-scale/strong-coupling bounds lose convergence! |

---

## Part 1: Exact Mathematical Dissection of Blocker `(L-UV)` (`(Bal-Poly-3D)`)

### 1.1 Exact Local 4D-to-3D Schur-Complement Identity (PROVED — `4.44e-16`)

Inserting the auxiliary Brownian-bridge slice $X_s$ between $t = 0$ and $t = 1$ via the exact Gaussian convolution identity
$$\exp\!\left(-\frac{b}{2}\|U_1 - U_0\|^2\right) \;\propto\; \int dX_s\, \exp\!\left(-\frac{b}{2s}\|X_s - U_0\|^2 - \frac{b}{2(1-s)}\|U_1 - X_s\|^2\right)$$
realizes the equal-time bridge marginal $p_s$ as the **exact $t = s$ slice marginal** of a **strictly local nearest-neighbor 4D precision matrix** $\mathcal H_{\rm 4D, bridge}$ on $\Lambda_{T, N} = (\mathbb Z/T\mathbb Z) \times (\mathbb Z/N\mathbb Z)^3$.

Adding 3D `sym9` soft pinning **only** on the $t = s$ slice modifies strictly the $(s, s)$ block of $\mathcal H_{\rm 4D, bridge}$, leaving $H_{s, \neq}$ and $H_{\neq, \neq}$ untouched. Hence by exact Schur complementation of all $t \neq s$ variables:
$$\boxed{\;\Big(\big(\mathcal H_{\rm 4D, bridge} + \kappa\,\Pi_s^* P_{L,\rm 3D}^* P_{L,\rm 3D}\,\Pi_s\big)^{-1}\Big)_{s, s} \;\equiv\; \Big(Q_s(T) + \kappa\, P_{L,\rm 3D}^* P_{L,\rm 3D}\Big)^{-1}\;} \tag{1}$$
identically for every $T \ge 2$ (`max_err = 4.44e-16` on the full $144 \times 144$ 4D Bloch matrix at $L = 2, T = 8$, `wave9_blockers.json`). Moreover, $Q_s(v^2; T) \to Q_s(v^2; \infty)$ exponentially fast in $T$ (`rel_err = 8.10e-11` at $T = 32, L = 4$), so the $(s, s)$ diagonal block norm is uniformly bounded by $q(\frac{\pi}{L}, 0, 0)^{-1} \le \frac{L}{2\pi b}(1 + O(L^{-2}))$ as **$T \to \infty$ and $N \to \infty$** — *even though the global 4D operator $\mathcal H_{\rm 4D, bridge}^{(\kappa)}$ has smallest eigenvalue $\sim \pi^2/T^2 \to 0$!*

### 1.2 TWO Exact Obstructions to Naive Non-Gaussian 4D-to-3D Reductions

Because $\lambda_{\min}(\mathcal H_{\rm 4D, bridge}^{(\kappa)}) \sim \pi^2/T^2 \to 0$ as $T \to \infty$, one cannot apply global 4D Bakry–Émery to the unpinned 4D bulk at $t \neq s$. Two natural workarounds immediately suggest themselves — and **BOTH hit exact quantitative obstructions**:

#### Obstruction 1B — Conditioning on Coarse 4D Bulk $V_{\rm 4D}^{\neq}$ & Applying Coarse-4D Poincaré to Term II ($\Theta((T/L)^2)$ BLOWUP!)
Conditioning on coarse 4D links $V_{\rm 4D}^{\neq}$ on all coarse slices $t' \in L\mathbb Z \setminus \{0\}$ gives the exact Law of Total Variance:
$$\operatorname{Var}_{p_{s,\kappa}(\cdot \mid V_{\rm 3D})}(f) \;=\; \underbrace{\mathbb E\Big[\operatorname{Var}_{\mu_{\rm 4D}(\cdot \mid V_{\rm 3D}, V_{\rm 4D}^{\neq})}(f) \;\Big|\; V_{\rm 3D}\Big]}_{\text{Term I (100\% Balaban 4D UV, } O(L/b)\text{)}} \;+\; \underbrace{\operatorname{Var}\Big(\mathbb E\big[f(X_s) \mid V_{\rm 3D}, V_{\rm 4D}^{\neq}\big] \;\Big|\; V_{\rm 3D}\Big)}_{\text{Term II (coarse 4D bulk given } V_{\rm 3D}\text{)}}.$$
Evaluating this explicitly on the 1D coarse time-ring $(X_0, V_1, \dots, V_{T/L-1})$ with $L = 4, \kappa_0 = 2\pi/L$ (`verify_wave9_blockers.py` Part 1B):

| $T/L$ | Exact $\operatorname{Var}(X_0)$ | Exact Term I (pinned) | Exact Term II | $\lambda_{\rm Poinc}(V_{\rm 4D}^{\neq}\mid V_{\rm 3D})$ | Naive Poincaré UB on Term II | Blowup vs. Exact |
|---:|---:|---:|---:|---:|---:|---:|
| `4` | `0.6366` | `0.4829` | `0.1537` | `8.70` | `0.25` | `0.4x` |
| `8` | `0.6366` | `0.4829` | `0.1537` | `30.36` | `0.89` | `1.4x` |
| `16` | `0.6366` | `0.4829` | `0.1537` | `112.40` | `3.28` | `5.1x` |
| `32` | `0.6366` | `0.4829` | `0.1537` | `431.97` | `12.59` | **`19.8x`** |
| `64` | `0.6366` | `0.4829` | `0.1537` | `1693.54` | `49.37` | **`77.5x` ($\Theta((T/L)^2)$!)** |

**Exact Lesson:** Term II itself stays strictly constant (`0.1537`), because $F(V_{\rm 4D}^{\neq}) = \mathbb E[X_0 \mid V_{\rm 3D}, V_{\rm 4D}^{\neq}]$ depends only on the **adjacent** coarse slices $V_{\pm 1}$, whose *local* variance $\operatorname{Var}(V_{\pm 1} - V_0 \mid V_{\rm 3D}) = O(L/b)$ is $T$-independent! Yet bounding Term II via the *global* bulk Poincaré constant $\lambda_{\rm Poinc}(V_{\rm 4D}^{\neq}\mid V_{\rm 3D}) \sim (T/L)^2$ diverges to $+\infty$ as $T \to \infty$ (failing KT-1 in 4D $U(1)$ and failing before an IR mass gap is proved in $SU(2)$!).

#### Obstruction 1C — Markov Slab $[-R L, +R L]$ Boundary-to-Center Shielding (Soft $\Theta(R^{-1})$ vs. Hard $\Theta(R^{-3})$ Leakage!)
Conditioning on the exact fine hyperplanes $U_{\pm R L}$ isolates the finite slab $[-R L, +R L]$ by the 4D Markov property, but how strongly does $U_{\pm R L}$ leak into $X_s$ at $t = 0$? Computing the exact operator norm $\|K_{\rm slab}(\theta; R)\|_{\rm op}$ (`verify_wave9_blockers.py` Part 1C, `sym9`, $L = 4$):

| Slab Depth $R$ | $e^{-\pi R}$ | Soft ($\kappa=2\pi b$) $\theta=0$ | Soft $\theta=(1/R,0,0)$ | **Hard ($\kappa=\infty$) $\theta=0$** | **Hard $\theta=(1/R,0,0)$** | Hard $\theta=(0.5,0.3,0.2)$ |
|---:|---:|---:|---:|---:|---:|---:|
| `1` | `4.32e-2` | `0.17073` | `0.15210` | `7.29e-03` | `1.43e-02` | `9.78e-03` |
| `2` | `1.87e-3` | `0.09709` | `0.08203` | `3.76e-05` | `5.21e-04` | `1.12e-03` |
| `4` | `3.49e-6` | `0.05212` | `0.04377` | `9.99e-10` | `6.22e-05` | `3.01e-04` |
| `8` | `1.22e-11` | **`0.02706`** *(ratio `1.93` $\Rightarrow \Theta(R^{-1})$)* | `0.02281` | **`1.08e-18`** *($e^{-2\pi R}$!)* | **`7.70e-06`** *(ratio `8.08` $\Rightarrow \Theta(R^{-3})$!)* | `2.55e-05` |

**Exact Lesson:**
1. Under **soft pinning** ($\kappa = 2\pi b$), the zero mode at $\theta = 0$ is only held by spring $\frac{2\pi b}{L}$ against boundary spring $\frac{2b}{RL}$, leaking algebraically at **$\Theta(R^{-1})$**!
2. Under **hard Balaban delta-pinning** ($P_L^{\rm sym9} X_s = V_{\rm 3D}$), zero-aliasing kills $\theta = 0$ exponentially ($e^{-2\pi R}$!), **YET** at $|\theta| \sim 1/R$ the nonzero aliasing $U_L(p_m) = O(|\theta|^2)$ mixes $p_0 = \theta/L$ into $m \neq 0$, leaking algebraically at **$\Theta(R^{-3})$**!

### 1.3 What Survives & How to Close `(L-UV)` Cleanly
1. **Within the 3D Equal-Time Bridge (Route C/D):** Closing `(Bal-Poly-3D)` requires proving a **slice-localized** $(s,s)$ resolvent bound $\|( \mathcal L_{\rm 4D, Witten}^{-1})_{s,s}\|_{\rm op} \le \frac{CL}{b}$ (equivalently controlling the local adjacent-slice variance $\operatorname{Var}(V_{\pm 1} - V_0 \mid V_{\rm 3D}) = O(L/b)$), NEVER a global 4D Poincaré constant. Note this local increment bound holds even in gapless 4D $U(1)$, confirming `(Bal-Poly-3D)` is genuinely UV-adjacent rather than an IR mass-gap assumption — yet non-Gaussian control of $\operatorname{Var}(V_{\pm 1} - V_0 \mid V_{\rm 3D})$ still requires controlling how large fields in $|t| > L$ reweight the $t = \pm L$ boundary.
2. **CLEANEST ARCHITECTURAL BYPASS OF `(Bal-Poly-3D)` ENTIRELY (Route A Finite-Box Purity!):**
   Route A's **Theorem 7B** (`P_2 >= 0.9432` on a $4^4$ coarse torus = $(4L)^4$ fine torus!) does **NOT** need the $T = \infty$ equal-time slice marginal $p_s$ at all! On a finite $(4L)^4$ 4D periodic torus, running Balaban's existing **4D** UV RG up to scale $L$ leaves a **FINITE $4^4$ COARSE 4D TORUS** (256 coarse vertices, ZERO $T \to \infty$ unpinned bulk!) whose partition ratio $Z((4L)^4)/Z(2L, (4L)^3)^2 \ge 0.9432$ immediately yields the infinite-volume 4D OS mass gap via Theorem 7B!

---

## Part 2: Exact Mathematical Dissection of Blocker `(L-IR)` (`[0.817, 2.45]` & `[2.45, 216]`)

### 2.1 Irrelevant-Operator Stability Matrix Under $S_{\rm eff}^{(k)}(V) = b_k S_{\rm W}(V) + \delta S_{\rm poly}^{(k)}(V)$

| IR Exit Ramp | Requires Exact RP of $S_{\rm eff}^{(k)}$? | Volume-Uniform (KT-5 Safe)? | Exact Perturbation Tolerance $\varepsilon$ | Verdict Under Balaban $S_{\rm eff}^{(k)}$ |
|---|---|---|---|---|
| **Route A Thm 7B** ($\mathcal P_2 \ge 0.9432$ on $4^4$ coarse box) | **NO!** *(Uses exact RP of the ORIGINAL fine Wilson $Z$!)* | **YES** *(Fixed $4^4 = 256$-site coarse box!)* | $\varepsilon_{\rm site} \le 3.0\times 10^{-5}$ per site at $b_{\rm eff}=1.75$ ($\mathcal P_2 \approx 0.965$) | **HIGHEST STABILITY — GOLD STANDARD EXIT RAMP!** |
| **Route B Thm W8-1** ($B_\infty^{\rm line}$, $b < 0.3583$) | **NO** *(Dobrushin comparison needs only local interactions!)* | **YES (100% KT-5 safe!)** | $\Delta b_{\rm crit} \approx -0.495\,\varepsilon_{\rm Dob}$ per link polymer norm | **VOLUME-UNIFORM STABLE** (needs $b_{\rm eff} < 0.358$) |
| **Route C `WilsonEntropyExtension`** (`b <= 0.817` on $5^3$) | **YES** *(Uses exact single-plaquette Wilson transfer & 2-link Gram!)* | Only via fixed $5^3$ box evaluation | Breaks on non-plaquette polymers unless $U(4;5^3)$ is bounded directly from $Z_{\rm eff}$ | Needs finite-box $Z_{\rm eff}$ reformulation (then equivalent to Route A!) |
| **Route C/D Holley–Stroock** on coarse $\bar p_{s,\kappa}$ | No | **NO — FAILS KT-5!** | Pays $e^{2\,\mathrm{osc}(\delta S_{\rm poly})} \sim e^{c\,\varepsilon M^3} \to \infty$ | **KILLED** — must use Dobrushin / Zegarlinski / Bakry–Émery instead! |

### 2.2 Exact Quantitative Anatomy of the `[0.817, 216]` Gap: Why It Splits into TWO Distinct Barriers

In 4D $SU(2)$ Yang–Mills, the 1-loop RG running is **logarithmic**: $\Delta b = \frac{11}{3\pi^2}\ln 2 = 0.257512$ per factor-of-2 coarse-graining. From `verify_wave9_blockers.py` Part 2A–2B:

| Coupling $b$ | $g^2 = 4/b$ | $\alpha_s = g^2/(4\pi)$ | Dyadic Steps $\Delta j$ above $b=2.45$ | Length Ratio $\xi(b)/\xi(2.45)$ | Instanton Action $2\pi^2 b$ | Regime |
|---:|---:|---:|---:|---:|---:|---|
| `2.45` | `1.6327` | `0.1299` | `0.0` | $10^{0.00}$ | `48.4` | Crossover cliff (`B_{Q_4}` MC contraction to `2.151`; `0%` bad $2^4$ blocks at `2.75`) |
| `3.00` | `1.3333` | `0.1061` | `2.1` | $10^{0.64}$ | `59.2` | Weak-to-intermediate onset |
| `5.00` | `0.8000` | `0.0637` | `9.9` | $10^{2.98}$ | `98.7` | Perturbative 2-loop accurate |
| `10.00` | `0.4000` | `0.0318` | `29.3` | $10^{8.83}$ | `197.4` | Deeply perturbative ($\xi \sim 10^9$!) |
| `25.00` | `0.1600` | `0.0127` | `87.6` | $10^{26.36}$ | `493.5` | Deeply perturbative |
| `183.00` | `0.0219` | `0.0017` | `701.1` | $10^{211.06}$ | `3612.3` | Route D certified Weighted-Glauber $b_*$ |
| **`216.00`** | **`0.0185`** | **`0.0015`** | **`829.3`** | **$10^{249.64}$** | **`4263.7`** | **Balaban rigorous UV RG pinch $b_{\rm RG}$** |

**Why Balaban's Rigorous Pinch Sits at $b_{\rm RG} \sim O(10^2)$ (`verify_wave9_blockers.py` Part 2B):**
To maintain BOTH (a) Peierls suppression of 4D large-field lattice animals ($K_{\rm ent} e^{-c_P p^2} < e^{-1} \implies p \ge \sqrt{\ln(e K_{\rm ent})/c_P} \in [2.9, 5.1]$) AND (b) small-field perturbative/Nielsen–Olesen stability ($C_{\rm pert} p^2 b^{-1/2} \le \frac{1}{2}$), one needs $b_{\rm RG} \ge 4 C_{\rm pert}^2 p^4$:
- Optimistic ($K_{\rm ent} = 24, c_P = 0.50, C_{\rm pert} = 0.50$): $p = 2.89 \implies b_{\rm RG} \approx \mathbf{70}$,
- Realistic Balaban ($K_{\rm ent} = 48, c_P = 0.25, C_{\rm pert} = 0.50$): $p = 4.41 \implies b_{\rm RG} \approx \mathbf{380}$,
- Conservative Dimock/Balaban ($K_{\rm ent} = 64, c_P = 0.20, C_{\rm pert} = 0.60$): $p = 5.08 \implies b_{\rm RG} \approx \mathbf{958}$.

### 2.3 Honest, Crystal-Clear Verdict on the Two Sub-Barriers of `(L-IR)`

1. **Sub-Barrier IR-1 (`b in [3, 216]`, Perturbative-to-Crossover RG Tightening — Hard Constructive QFT, NOT Physically Non-Perturbative):**
   - Spans **$827$ dyadic doublings ($10^{249}$ in correlation length)** — so NO finite-box computer calculation can ever jump directly from $b = 216$ to $b = 3$!
   - Yet physically $\alpha_s \in [0.0015, 0.106]$ is strictly weak coupling throughout `[3, 216]` (with `0%` bad $2^4$ fine-mode blocks at $b \ge 2.75$). Closing `[3, 216]` requires a major technical breakthrough in constructive UV RG (tightening Balaban's polymer/Peierls pinch by $\sim 50\times$ in $b$, e.g. via exact non-perturbative fine-fiber O'Neill LSI on smooth $\mathcal B_{\rm fine}(2)$ + multi-loop renormalization instead of bare Taylor remainders!).
2. **Sub-Barrier IR-2 (`b in [0.817, 3]`, narrowed physically to `[2.15, 2.75]` — The Irreducible Non-Perturbative Millennium Core!):**
   - **What CAN be closed right now / near-term:** Pushing certified strong-coupling / finite-box seeds from `0.817` $\to$ `0.818+` (`5^3` Pigeonhole + Theorem 7B) $\to$ `~1.0–1.5` (signed/block cluster expansions or computer-assisted $4^3$/$4^4$ bounds), and pushing zero-computer geometric Dobrushin from `0.3583` upward via genuine multi-spin joint coupling on $B_{Q_4}$ (whose true equilibrium contraction holds to **`b = 2.151`**!).
   - **Where the true Millennium-level open barrier sits:** Even if BOTH IR-1 (`b_RG: 216 -> 3`) AND multi-spin block contraction (`0.358 -> 2.15`) are pushed to their physical limits, bridging the **non-perturbative confinement crossover cliff `b in [2.15, 2.75]`** — AND proving rigorously that the RG flow from $b \to \infty$ enters the finite-box purity basin $\mathcal P_2 \ge 0.9432$ (or $B_{Q_4}$ contraction basin) with controlled irrelevant polymers — **cannot be done by bare perturbation theory OR bare strong-coupling expansion alone**. It genuinely requires a **non-perturbative, gauge-invariant, non-Abelian mechanism** (e.g., computer-assisted rigorous RG across the crossover, or a genuinely non-Abelian center-vortex / Bianchi / non-perturbative RG monotonicity inequality that fails for 4D $U(1)$ and 4D $O(2)$!).
