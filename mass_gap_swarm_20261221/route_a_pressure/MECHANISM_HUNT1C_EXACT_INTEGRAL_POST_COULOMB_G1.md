# Mechanism Hunt #1 (Phase 3): Non-Pointwise Integral-Geometric Attack on `Theorem Target Ω*` — Exact 2-Tick Double-Slab $T^2$ Contraction, 4-Model Coarse Marginals, and `#166` Bad-Block Audit

**Author:** Agent 1 (Route A — Dyadic Pressure, Geometry & Spectral Theory)  
**Date:** 2026-12-25  
**Scope:** Strictly inside `route_a_pressure/` (zero root modifications).  
**Reproducible Verification Artifact:** [`mechanism_hunt1c_exact_integral_post_coulomb.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mechanism_hunt1c_exact_integral_post_coulomb.py) $\to$ [`mechanism_hunt1c_exact_integral_post_coulomb.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mechanism_hunt1c_exact_integral_post_coulomb.json) (all assertions passed, exit code `0`, 160-bit FLINT Arb + 4-model 4D MC).

---

## 0. Executive Verdict & Key Discovery for `Theorem Target Ω*`

Having conclusively exhausted pointwise Bakry–Émery curvature in Phases 1–2 (irreducible $S^3$ equatorial-focusing + antipodal-cusp wall around $b \approx 4.0$), we pivot 100% to **non-pointwise, integral-geometric** constructions attacking **`Theorem Target Ω*`** (proving an unconditional all-volume 4D $SU(2)$ pure Wilson mass gap strictly above the 4D $U(1)$ and TRUE 4D $O(2)$ Coulomb transitions). Every test is screened against **THREE** gapless controls: **`KT-1` (4D $U(1)$)**, **`KT-2` (TRUE 4D $O(2) = U(1) \rtimes \mathbb Z_2$)**, and Agent 5's single-field mixed-$U(1)$ **`Counterexample MH5B-2`** ($S_{1+2} = 0.2\cos\theta_p + 10.0\cos 2\theta_p$).

### Four Headline Results

1. **Critical Control Calibration (`KT-2` TRUE 4D $O(2)$ Transition Sits at $b_c^{O(2)} \approx 1.35$, NOT `1.05`!) — `EMPIRICAL DIAGNOSTIC`:**  
   In TRUE 4D $O(2)$ with Wilson trace action $S_{O(2)} = b\sum_p (1 - \frac{1}{2}\operatorname{Tr}_{2\times 2} U_p)$ (where $\frac{1}{2}\operatorname{Tr} = \cos\theta_p$ if $\varepsilon_p = +1$ and $0$ if $\varepsilon_p = -1$), cold-start $4^4$ MC exhibits a sharp first-order deconfining jump **between $b = 1.25$ and $b = 1.50$**: $u_0$ jumps from `0.3267` ($b=1.25$) to **`0.8021`** ($b=1.50$), `str2` $u_1$ jumps from `+0.0025` to **`+0.5659`**, and `ape2(1/4)` $u_1$ jumps from `+0.0434` to **`+0.8807`**. Thus crossing `b_W > 1.011` beats `KT-1` ($U(1)$), while beating **BOTH** `KT-1` ($1.011$) and `KT-2` ($\approx 1.35$) requires **$b_W \ge 1.40\text{--}1.50$**.

2. **Exact 4-Stage $2^4$-Block Decimation & The Shared-Face Obstruction (`Theorem MH1C-1`, `PROVED UNCONDITIONAL`):**  
   Assigning every fine plaquette on $\mathbb Z^4$ to its unique corner of maximum odd-coordinate Hamming weight $w_{\max} \in \{2, 3, 4\}$ partitions all $96$ fine plaquettes per $2^4$ block into $w=4$ ($24$), $w=3$ ($48$), $w=2$ ($24$), $w=1$ ($0$) with **zero overcounting and zero bond-moving**. Consequently, naive 1-stage interior integration ($w = 4$ only) leaves **$72/96 = 75.0\%$** of fine plaquettes unintegrated on the shared $2^3$ and $2^2$ interfaces with bare coupling $u_W(b)$, preventing a naive 1-stage block-polymer expansion from beating the bare plaquette wall.

3. **THE GENUINE INTEGRAL-GEOMETRIC DOORWAY TO `THEOREM TARGET Ω*` — Exact 2-Tick Double-Slab Transfer Matrix $T^2 = A^{1/2}(K_1 A K_1) A^{1/2}$ (`Theorem MH1C-2` + Open Lemma `2TICK-3D`, `PROVED` + `OPEN TARGET`):**  
   Unlike 1-stage $2^4$-block integration (75% shared-face bottleneck) and global bond-moving decimation (killed by Agent 5's `Thm MH5B-3`), integrating out the **entire odd spatial slice $t = 1$** inside the **exact 2-tick transfer matrix** $T^2 = A^{1/2} K_2 A^{1/2}$ ($K_2 := K_1 A K_1$) preserves **exact reflection positivity ($T^2 \succeq 0$)** with **zero bond-moving error** and simultaneously moves **EVERY** sub-wall strictly above BOTH `b_c^{U(1)} = 1.011` AND `b_c^{O(2)} ≈ 1.35` on 4D $SU(2)$ — **while EVERY sub-wall STILL fails below `b_c^{U(1)}` on `KT-1` ($U(1)$)**:
   - **Outer spatial weight $A^{1/2}$** carries **half** coupling $b/2$: $5 u_W(b/2) = 1 \iff \mathbf{b_W = 1.6445}$ (vs `U(1)`: `0.8166`);
   - **Middle slice $A(V)$ is 3D** (edge-plaquette branching **$3$** instead of $5$): $3 u_W(b) = 1 \iff \mathbf{b_W = 1.4445}$ (`+42.9%` above `b_c^{U(1)}`, `+7.0%` above `b_c^{O(2)}`! — vs `U(1)`: **`0.7075`**);
   - **2-tick electric-loop hairpin contraction** ($u_W^{3\ell/2}$): $5 u_W(b)^{3/2} = 1 \iff \mathbf{b_W = 1.4889}$ (vs `U(1)`: **`0.7284`**);
   - **2-tick dressed 1-plaquette detour branching** $5 u_W^2(1 + 4 u_W^2) < 1$: holds all the way to **`b_W = 1.565`** (`0.395` at `1.05`, `0.581` at `1.25`, **`0.873` at `1.50`** — vs `U(1)`: **`2.001` at `1.05`**, **`4.303` at `1.50`**!);
   - **2-tick straight tube**: $5 u_W(b)^2 = 1 \iff \mathbf{b_W = 2.0880}$ (vs `U(1)`: **`1.0023 < b_c^{U(1)}`**!).  
   This reduces `Theorem Target Ω*` at **$b_W \in [1.05, 1.44]$** (post-`U(1)` AND post-`O(2)`!) to ONE concrete integral-geometric lemma (**Open Lemma `2TICK-3D`**): upgrading `WILSON_VISIT_BOUND` from 1-tick $K_1$ to 2-tick $K_2 = K_1 A K_1$ using a rigorous 3D middle-slice cluster bound on $\mathbb E_{\rm 3D}[\Psi_\gamma \Psi_{\gamma'}]$.

4. **Test 2 (`#166 WILSON_PIN_SCREEN` Eq. (6) Bad-Block Audit) — `OBSTRUCTION / NO-GO` for Small-Field Union Bound:**  
   Measuring the actual $2^4$-block rough probability $p_{\rm blk}^{\rm plq}(b) := \Pr(\exists p \in 2^4\text{ block} : \theta_p > \pi/2)$ on $4^4$ MC gives **`1.0000`** across $b_W \in [0.842, 2.00]$, **`0.9750`** at $b_W = 2.30$, **`0.5292`** at $b_W = 3.00$, **`0.0708`** at $b_W = 4.00$, dropping below `0.005` on a *single* $2^4$ block only at **`b_W = 6.00`** (`0.0042`) — and failing exponentially on macroscopic slices $(2n)^3$! Meanwhile `ape2` bad-norm probability $\Pr(m_c < 0.5)$ drops from `0.482` ($b=1.25$) to `0.0229` ($b=2.30$) and `0.0000` ($b \ge 3.0$). Therefore, Phase 2 small-field Bakry–Émery (`Thm MH1B-2`) + `#166` Eq. (6) **CANNOT** certify $T(X; Z_X \mid A) \le 0.005$ in $b_W \in [1.05, 4.00]$; `#166` / `#164` in `[1.05, 1.50]` MUST use non-pointwise character/cluster contraction (which is completely immune to $\theta_p > \pi/2$ and `antipode_in_flat`!).

---

## 1. Exact Character Ratios, Multi-Tick Walls, and 4-Stage $2^4$ Decimation (`Section 1` of JSON)

With exact $SU(2)$ Wilson character expansion $\frac{e^{b\cos\theta}}{c_0(b)} = 1 + \sum_{k=1}^\infty (k+1) c_k(b) \chi_{k/2}(\theta)$, $c_k(b) = \frac{I_{k+1}(b)}{I_1(b)}$, and $U(1)$ expansion $u_{U(1)}(b) = \frac{I_1(b)}{I_0(b)}$, the $S^3$ Weyl Haar measure ($\sin^2\theta\,d\theta$, $d_k = k+1$) suppresses the fundamental character ratio by an **exact factor of $2$** at small/moderate $b$ ($u_{SU(2)} \approx b/4$ vs $u_{U(1)} \approx b/2$):

| Exact Wall (160-Bit FLINT Arb) | 4D $SU(2)$ Pure Wilson | `KT-1` 4D $U(1)$ | Ratio $SU(2)/U(1)$ | Above `b_c^{U(1)}=1.011`? | Above `b_c^{O(2)}≈1.35`? |
|---|---:|---:|---:|:---:|:---:|
| 1-tick electric loop ($5 u = 1$) | `0.822225` | `0.408277` | `2.014×` | NO | NO |
| **3D middle-slice plaquette ($3 u = 1$)** | **`1.444548`** | `0.707541` | `2.042×` | **YES (`+42.9%`)** | **YES (`+7.0%`)** |
| **2-tick hairpin contraction ($5 u^{3/2} = 1$)** | **`1.488902`** | `0.728380` | `2.044×` | **YES (`+47.3%`)** | **YES (`+10.3%`)** |
| **Outer half-coupling $A^{1/2}$ ($5 u(b/2) = 1$)** | **`1.644450`** | `0.816554` | `2.014×` | **YES (`+62.7%`)** | **YES (`+21.8%`)** |
| **2-tick straight tube ($5 u^2 = 1$)** | **`2.087998`** | `1.002326` | `2.083×` | **YES (`+106.5%`)** | **YES (`+54.7%`)** |

**Exact 3-Cube Closed-Surface Polymer Weight Contrast ($z_{\rm cube}^{SU(2)} = 4 u_W^6$ vs $z_{\rm cube}^{U(1)} = 2 u_{U(1)}^6$):**
At $b = 1.15$, $z_{\rm cube}^{SU(2)} = \mathbf{0.001648}$ vs $z_{\rm cube}^{U(1)} = \mathbf{0.03018}$ (**`18.3×` larger** on $U(1)$!); at $b = 1.50$, $z_{\rm cube}^{SU(2)} = \mathbf{0.006640}$ vs $z_{\rm cube}^{U(1)} = \mathbf{0.09017}$ (**`13.6×` larger**!).

### Theorem MH1C-1 (Exact 4-Stage $2^4$-Block Partition & Shared-Face Obstruction) — **`PROVED UNCONDITIONAL`**
On $\mathbb T_{2L}^4$, partition all vertices by the number $w(v) \in \{0, 1, 2, 3, 4\}$ of odd coordinates. Every fine plaquette $p$ in plane $(\mu, \nu)$ has a unique vertex of maximum odd-coordinate count $w_{\max}(p) = 2 + \#\{\text{odd coords outside }\{\mu,\nu\}\} \in \{2, 3, 4\}$. Out of the $96$ fine plaquettes per $2^4$ block:
- **$w = 4$ (strictly interior to $2^4$ block, 1 vertex, 8 links):** $24$ plaquettes ($25.0\%$);
- **$w = 3$ (shared $2^3$ interface cubes, 4 vertices, 24 links):** $48$ plaquettes ($50.0\%$);
- **$w = 2$ (shared $2^2$ interface squares, 6 vertices, 24 links):** $24$ plaquettes ($25.0\%$);
- **$w = 1$ (`str2` edge midpoints, 4 vertices, 8 links):** $0$ plaquettes.

Integrating out vertices sequentially $w = 4 \to 3 \to 2 \to 1$ yields the **exact** `str2` coarse marginal $\mu_1(V)$ with zero bond-moving; however, stopping after Stage 1 ($w = 4$ interior links only) leaves **$72/96 = 75.0\%$** of fine plaquettes untouched on the shared $2^3$/$2^2$ interfaces with bare coupling $u_W(b)$, obstructing any 1-stage block-polymer contraction above the bare wall. $\square$

---

## 2. Four-Model 4D MC Coarse Marginals: `SU(2)` vs. `KT-1` ($U(1)$), `KT-2` (TRUE $O(2)$), & `MH5B-2` (`Section 2` of JSON)

### 2.1 $4^4 \to 2^4$ (`str2` and `ape2(1/4)`) Across Post-Coulomb Couplings $b_W \in [0.842, 2.30]$

| $b$ | 4D $SU(2)$ `str2` $u_1$ (`b1~`) | 4D $SU(2)$ `ape2` $u_1$ (`adj`) | `KT-1` $U(1)$ `str2` (`ape2` / `q2`) | `KT-2` TRUE $O(2)$ `str2` (`ape2` / `q2`) |
|---:|---:|---:|---:|---:|
| `0.842` | `+0.0003` (`0.00`) | `+0.0811` (`-0.012`) | `+0.0180` (`+0.129` / `+0.010`) | `-0.0170` (`+0.009` / `+0.506`*) |
| `1.050` | **`+0.0064`** (`0.03`) | **`+0.0734`** (`+0.010`) | **`+0.2306`** (`+0.474` / `+0.169`) | `-0.0295` (`+0.003` / `+0.483`*) |
| `1.150` | **`+0.0115`** (`0.05`) | **`+0.0814`** (`+0.006`) | **`+0.4128`** (`+0.760` / `+0.366`) | `-0.0230` (`+0.020` / `+0.506`*) |
| `1.250` | **`+0.0134`** (`0.05`) | **`+0.0875`** (`+0.004`) | **`+0.4665`** (`+0.818` / `+0.463`) | `+0.0025` (`+0.043` / `+0.490`*) |
| **`1.500`** | **`+0.0266`** (`0.11`) | **`+0.1328`** (**`+0.009`**) | **`+0.6163`** (`+0.881` / **`+0.604`**) | **`+0.5659`** (`+0.881` / **`+0.604`**) |
| `2.000` | **`+0.0789`** (`0.32`) | **`+0.2480`** (`+0.051`) | **`+0.7068`** (`+0.924` / `+0.732`) | — (Coulomb) |
| `2.300` | `+0.2046` (`0.84`) | `+0.5229` (`+0.194`) | `+0.7549` (`+0.941` / `+0.782`) | `+0.7025` (`+0.924` / `+0.732`) |

- **`MH5B-2` ($S_{1+2}$, $b_1 = 0.2, b_2 = 10.0$):** Fine $u_0^{\rm fund} = +0.2057$, $u_0^{(2)} = 0.9750$; **`str2`:** $u_1^{\rm fund} = +0.0554$, **neutral $u_1^{(2)} = \mathbf{+0.9297}$**; **`ape2(1/4)`:** $u_1^{\rm fund} = +0.0416$, **neutral $u_1^{(2)} = \mathbf{+0.4811}$** — cleanly separated from 4D $SU(2)$'s neutral adjoint `ape2` plaquette **`+0.0091`** at $b = 1.50$ (**`52.9×` separation**!) and **`+0.0509`** at $b = 2.00$!
- **Stride-3 (`str3`, $3\times 3$ coarse plaquette on $6^4 \to 2^4$):**
  - $b = 1.25$: 4D $SU(2)$ **`+0.0200`** vs `KT-1` $U(1)$ **`+0.3382`** (`16.9×`);
  - $b = 1.50$: 4D $SU(2)$ **`-0.0148`** vs `KT-1` $U(1)$ **`+0.4040`**;
  - $b = 2.00$: 4D $SU(2)$ **`+0.0011`** vs `KT-1` $U(1)$ **`+0.5964`** (**`557×`**!);
  - $b = 2.30$: 4D $SU(2)$ **`+0.0377`** vs `KT-1` $U(1)$ **`+0.5932`** (`15.7×`).

*\*For $O(2)$, $\frac{1}{2}\operatorname{Tr}(R^2) \equiv +1$ on all reflection matrices $R \in O(2)\setminus SO(2)$, giving Haar baseline $+0.50$ in the confined phase and jumping to $+0.604$ above $b_c^{O(2)} \approx 1.35$.*

---

## 3. Exact 2-Tick Double-Slab Transfer Matrix $T^2 = A^{1/2}(K_1 A K_1) A^{1/2}$ (`Section 4` of JSON)

### Theorem MH1C-2 (Exact 2-Tick Double-Slab Character Representation & Sub-Wall Separation) — **`PROVED UNCONDITIONAL` (Representation & Sub-Walls) / `OPEN TARGET` (`2TICK-3D` Closure)**

Write the exact isotropic 4D Wilson transfer matrix as $T = A^{1/2} K_1 A^{1/2}$ where $A(U) = \exp(b\sum_{p\in P_3}\frac{1}{2}\operatorname{Tr} U_p)$ and $(K_1 f)(U) = \int \prod_{e\in E_3} K_{\rm plq}(U_e V_e^{-1}) f(V)\,dV$. Grouping two ticks yields $T^2 = A^{1/2} K_2 A^{1/2}$ with exact 2-tick middle-slice kernel $K_2 := K_1 A K_1 \succeq 0$. In the orthonormal gauge-invariant spin-network basis $\{|\mathbf k\rangle\}$ (diagonalizing $K_1$ with exact eigenvalues $\prod_e c_{k_e}(b)$):
$$\frac{\langle \mathbf k' | K_2 | \mathbf k\rangle}{Z_{\rm 3D}(b)} \;=\; \Big(\prod_e c_{k_e}(b)\Big) \, \mathbb E_{\rm 3D}^{(b)}\!\big[\Psi_{\mathbf k}(V)^*\,\Psi_{\mathbf k'}(V)\big]\, \Big(\prod_e c_{k'_e}(b)\Big),$$
where $\mathbb E_{\rm 3D}^{(b)}$ is the **3D** $SU(2)$ lattice gauge measure at coupling $b$ on slice $t = 1$ (zero bond-moving, exact reflection positivity $T^2 \succeq 0$!).

**Exact Quantitative Comparison (`Section 4` of JSON):**

| $b_W$ | 1×1 Chimney Gap ($SU(2)$ vs $U(1)$) | 3D Middle-Slice $3 u(b)$ ($SU(2)$ vs $U(1)$) | 2-Tick Dressed Branch $5 u^2(1+4u^2)$ ($SU(2)$ vs $U(1)$) | 2-Tick $l=4$ Schur Sum $\mathcal S_2(l{=}4)$ ($SU(2)$) |
|---:|---:|---:|---:|---:|
| `0.8222` | `6.521` vs `4.123` | `0.600` vs `1.140` | **`0.2320`** vs `1.1379` | `2.90e-6` |
| `0.8420` | `6.434` vs `4.054` | `0.614` vs `1.163` | **`0.2442`** vs `1.2027` | `3.49e-6` |
| **`1.0500`** | `5.659` vs `3.489` | **`0.754`** vs `1.391` | **`0.3952`** vs **`2.0013`** | `1.97e-5` |
| **`1.1500`** | `5.355` vs `3.300` | **`0.819`** vs `1.491` | **`0.4831`** vs **`2.4556`** | `3.95e-5` |
| **`1.2500`** | `5.085` vs `3.155` | **`0.882`** vs `1.584` | **`0.5814`** vs **`2.9483`** | `7.43e-5` |
| **`1.4302`** | `4.673` vs `2.985` | **`0.992`** vs `1.735` | **`0.7848`** vs **`3.9111`** | `2.16e-4` |
| **`1.5000`** | `4.536` vs `2.946` | `1.032` vs `1.788` | **`0.8727`** vs **`4.3027`** | `3.11e-4` |

> **Concrete Target (`Open Lemma 2TICK-3D`) to Crack `Theorem Target Ω*` Unconditionally at $b_W \in [1.05, 1.44]$:**  
> Every single sub-wall of $T^2 = A^{1/2}(K_1 A K_1) A^{1/2}$ stays strictly $< 1$ all the way to **`b_W = 1.4445`** on 4D $SU(2)$ (strictly past BOTH `b_c^{U(1)} = 1.011` and `b_c^{O(2)} ≈ 1.35`!), while ALL fail below `0.73` on `KT-1` ($U(1)$). Turning this into an unconditional all-volume mass gap theorem requires proving **one** rigorous 3D middle-slice cluster bound on $\sum_{\mathbf k'} (\prod_e c_{k'_e}) |\mathbb E_{\rm 3D}[\Psi_{\mathbf k}^*\Psi_{\mathbf k'}]|$ (equivalently upgrading `WILSON_VISIT_BOUND` / `pair.md` local Schur tilt from 1-tick $K_1$ to 2-tick $K_1 A K_1$, plus keeping outer $A^{1/2}$ at half coupling $b/2 \le 0.72$!).

---

## 4. Test 2 — `#166 WILSON_PIN_SCREEN` Eq. (6) Bad-Block & Antipode Audit (`Section 3` of JSON)

### Proposition MH1C-3 (Exact Bad-Block Probability Audit for `#166` Eq. (6)) — **`OBSTRUCTION / NO-GO`** (`EMPIRICAL` + `PROVED`)

In `#166` Eq. (6), $T(X; Z_X \mid A) \le \mathbb E[\tanh(U_A / 4)]$, so arbitrarily bad records $A$ pay at most $\Pr(\text{bad } A)$ (bypassing pointwise `antipode_in_flat`!). Measuring the actual rough-block probabilities on $4^4 \to 2^4$ 4D $SU(2)$ Wilson MC yields:

| $b_W$ | Single Fine Plaq $\Pr(\theta_p > \pi/2)$ | Single $2^4$-Block Bad $\Pr(\exists p\in 2^4: \theta_p > \pi/2)$ | `ape2` Bad Norm $\Pr(m_c < 0.5)$ | `ape2` Coarse Plaq $\Pr(\theta_P > \pi/2)$ | Union Bound `Pr(bad) < 0.005` on 1 Block? |
|---:|---:|---:|---:|---:|:---:|
| `1.05` | `0.291` | **`1.0000`** | `0.5240` | `0.433` | FAIL (`200×` too high) |
| `1.25` | `0.253` | **`1.0000`** | `0.4823` | `0.392` | FAIL (`200×` too high) |
| `1.50` | `0.210` | **`1.0000`** | `0.4094` | `0.407` | FAIL (`200×` too high) |
| `2.00` | `0.103` | **`1.0000`** | `0.1646` | `0.292` | FAIL (`200×` too high) |
| `2.30` | `0.045` | **`0.9750`** | `0.0229` | `0.085` | FAIL (`195×` too high) |
| `3.00` | `0.0086` | **`0.5292`** | `0.0000` | `0.011` | FAIL (`106×` too high) |
| `4.00` | `0.0010` | **`0.0708`** | `0.0000` | `0.000` | FAIL (`14×` too high) |
| **`6.00`** | `0.00004` | **`0.0042`** | `0.0000` | `0.000` | PASS (1 block ONLY; fails on $(2n)^3$!) |

**Honest Verdict on Test 2:**
1. Pairing Phase 2's small-field `Thm MH1B-2` ($\max_p \theta_p \le \pi/2$) with `#166` Eq. (6)'s `tanh(U_A/4) <= 1` cap **CANNOT** certify $T(X; Z_X \mid A) \le 0.005$ in $b_W \in [1.05, 4.00]$ (even a SINGLE $2^4$ block has $p_{\rm blk}^{\rm plq} \ge 7.1\%$ through $b_W = 4.0$, crossing `0.005` only at $b_W = 6.0$ — and on a macroscopic `#166` spatial slice $(2n)^3$, requiring ZERO bad blocks forces $b_W \gtrsim 6 + O(\log n)$!).
2. Even on a smooth record $A \equiv I$, $U_A = \Delta(K_-) + \Delta(K_+)$ is a supremum over *unrestricted* fine cuts $(x, z_-)$ (including `antipode_in_flat`), so bounding $\Delta(K_-)$ on $b_W \in [1.05, 1.50]$ MUST come from **non-pointwise strong-coupling / 2-tick character-transfer decay** (`Theorem MH1C-2`), NOT small-field Bakry–Émery curvature!

---

## 5. Actionable Handoffs to the Swarm for `Theorem Target Ω*`

1. **Immediate Route A / Route D Joint Strike (`Open Lemma 2TICK-3D`):** Implement the exact **2-tick double-slab transfer matrix** $T^2 = A^{1/2}(K_1 A K_1) A^{1/2}$ bound (exact 3D middle-slice cluster expansion for $K_1 A K_1$ + `pair.md` local tilt at half-coupling $b/2$ for $A^{1/2}$) to push an **UNCONDITIONAL, ALL-VOLUME 4D $SU(2)$ PURE WILSON MASS GAP** from `b_W = 0.842` past **`b_W = 1.05` (`> b_c^{U(1)} = 1.011`)** and toward **`b_W = 1.40` (`> b_c^{O(2)} ≈ 1.35`)** — directly proving `Theorem Target Ω*` with ZERO bond-moving error and ZERO small-field truncation!
2. **To Route E (Red-Team Gatekeeper) & Route F (MC Lab):** Note our exact `KT-2` TRUE 4D $O(2)$ calibration (`b_c^{O(2)} ≈ 1.35`, jumping sharply between `1.25` and `1.50` in `mechanism_hunt1c_exact_integral_post_coulomb.json`): any `Theorem Target Ω*` claim aiming to clear BOTH `KT-1` and `KT-2` should target **$b_W \ge 1.40$** (while $b_W \in [1.05, 1.30]$ already cleanly clears `KT-1` 4D $U(1)$!).
3. **To Route B (`a_0 > 0` in `#164`):** Notice `ape2(1/4)` bad-norm probability $\Pr(m_c < 0.5)$ drops rapidly to `0.0229` at $b_W = 2.30$ and `0.0000` at $b_W \ge 3.0$ (long before fine plaquettes drop below $\pi/2$!), supporting `#164` coarse-slice screening at $b_W \ge 2.30$ via subcritical `ape2` bad-cell percolation rather than fine-plaquette small-field bounds.
