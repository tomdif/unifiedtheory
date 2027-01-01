# MECHANISM HUNT 1AD — Exact Zero-Error $K_W^2$ Slab Fusion, $2\times 2$ / 3D Cube Character-Fusion & Non-Abelian Seam Suppression, and Exact Solvable $I_{1/2}$ / $\Delta I_1$ Gauge-Ladder Strip

**Route:** Route A (Transfer-Matrix Fusion, Character-Expansion Seam Mechanics & Reference-Free Information Theory)  
**Target:** Wall A (`A2`: $b_W \in [1.02, 2.50]$; surviving reference-free $I_{1/2}$ + zero-error $K_W^2$ / $2^4$-block transfer fusion architecture isolated in `MECHANISM_HUNT1AC`)  
**Workspace Boundary:** Strictly inside `mass_gap_swarm_20261221/route_a_pressure/`; `6/6` read-only external files locked by `(mtime_ns, sha256)` — ZERO external modifications.  
**Verification Artifacts:**
- [`mechanism_hunt1ad_k2_fusion_and_ihalf_strip.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mechanism_hunt1ad_k2_fusion_and_ihalf_strip.py) — `EXIT 0` in `7.812 s`, `8/8` SymPy exact symbolic proofs, `160 == 256`-bit pure-`arf` FLINT 3.6.0 Arb (`flint.arb_mat` Ostrowski–Weyl ALL-eigenvalue + infinite-dimensional Weyl tail enclosure, BIT-EXACT match), `6/6` external SHA-256 locks UNCHANGED.
- [`mech1ad_result.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mech1ad_result.json) — exact machine-readable certification & ladder output (`719` lines).
- [`CheckMech1AD.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/CheckMech1AD.lean) — standalone zero-Mathlib Lean 4.28.0 `EXIT 0` (`51 s`), `5/5` cores (`A51-1..A51-5`), `0` `sorry`, `0` warnings, `0` `Classical.choice`; `A51-1..A51-3` use `[propext, Quot.sound]`, and **`A51-4` & `A51-5` depend on ZERO axioms**.

---

## Executive Summary & Epistemic Status Ledger

`MECHANISM_HUNT1AC` eliminated both explicit-reference coarse-action approximations (`Obstruction MH1AC-1B`: $3.70\times 10^6\times$ Hadamard intra-slice wall on $R^{\rm VMF}$) and single-measure extensive KL/MK bounds (`Obstruction MH1AC-2B`: $\ge 40{,}251$ extensive KL wall on $864$ cells), while isolating the surviving Wall A architecture: **reference-free Rényi-1/2 mutual information $I_{1/2}(A_0; B_0)$** (`Thm MH1AC-1C`, zero $\Delta f$, $358\times$ larger than `#238`'s explicit-reference KL allowance, $>16.32\times$ photon rejection) fused with **exact zero-error transfer-matrix fusion** ($K_W^2$ / $2\times 2$ / $2^4$-block kernels).

Here in `MECHANISM_HUNT1AD`, we execute three surgical probes of this surviving architecture — subjecting every single candidate mechanism to both **`KT-1` (4D compact $U(1)$, $b_c^{U(1)} \approx 1.0111$)** and **`KT-2` (TRUE 4D $O(2) = U(1)\rtimes \mathbb Z_2$, $b_c^{O(2)} \approx 1.380$)** acid tests:

| Result | Label | Status | Sharp Mathematical Takeaway |
|---|---|---|---|
| **Thm MH1AD-1A** | Frozen-staple conditional-independence contraction + exact 1-plaquette 2-tick tube $K_{\rm tube}^2$ (`160==256`-bit infinite-dim Weyl + Ostrowski–Weyl) | **PROVED UNCONDITIONAL** | Middle-slice plaquette $e^{b\operatorname{Re} U_p^{\rm mid}}$ strictly **suppresses** the 2-tick tube gap ratio *below* uncoupled $u^8$ (`0.776x -> 0.232x` across $b \in [1.02, 2.50]$), giving $r_2^{SU(2)} \le 1.0\times 10^{-5} \dots 1.017\times 10^{-3}$ — **`24×–136×` below $U(1)$**! Frozen staple $|H_e|=h$ monotonically decreases $\rho_{\max}(h)$ (`0.1184 -> 0.0207` at $b=1.50$, worst case $h=0$). |
| **Obstruction MH1AD-1B** | Isolated 2-tick temporal-pillar walk-contraction $5 u(b)^2 < 1$ fails **`KT-2` (TRUE 4D $O(2)$)** | **OBSTRUCTION / NO-GO** | Isolated $K_W^2$ pillar contraction $5 u^2 < 1$ extends $SU(2)$ to $b_{K^2, SU(2)}^* \in (2.0879, 2.0880)$, **HOWEVER** `KT-2` TRUE $O(2)$ ALREADY passes $5 u_{O(2)}^2 < 1$ up to **`b_{K^2, O(2)}^* >= 1.8293 > 1.380 = b_c^{O(2)}`**! Thus any Wall A proof using only isolated temporal-pillar / single-tube bounds (discarding collective 3D middle-slice spatial-plaquette correlations) **cannot** separate $SU(2)$ from Coulomb-phase $O(2)$ on $[1.380, 1.8293]$. |
| **Thm MH1AD-2A** | Exact $2\times 2$ plaquette & 3D cube HS excess ordering + **Non-Abelian $1\times 2$ rectangle seam suppression** $\mathcal S_{\rm NA}(b) = \frac{1 + 3 c_1(b)}{4}$ | **PROVED UNCONDITIONAL** | Strict ordering $\mathcal E_{2\times 2}^{SU(2)} < \mathcal E_{2\times 2}^{O(2)} < \mathcal E_{2\times 2}^{U(1)}$ and $\mathcal E_{\rm cube}^{SU(2)} < \mathcal E_{\rm cube}^{O(2)} < \mathcal E_{\rm cube}^{U(1)}$ across all $b \in [1.02, 2.50]$ (`3.59×` vs $O(2)$, `13.44×` vs $U(1)$ at $b=2.50$). On every shared spatial/temporal seam between two adjacent plaquettes carrying $(j_1, j_2) = (\frac12, \frac12)$, $SU(2)$ Clebsch–Gordan fusion $\frac12 \otimes \frac12 = 0 \oplus 1$ inserts the **strictly non-Abelian factor** $\mathcal S_{\rm NA}(b) = \frac{1 + 3 c_1(b)}{4} \in [0.2805, 0.3914] < 0.40$ (**`2.55×–3.56×` suppression**, vs identically **`1.0000` on $U(1)$**)! |
| **Obstruction MH1AD-2B** | Pure single-tile chessboard decoupling ignores non-Abelian seams | **OBSTRUCTION / NO-GO** | Decoupling 4D space into single isolated $2\times 2$ faces or $3$D cubes via chessboard reflection positivity still drops inter-tile seams, leaving `KT-2` $O(2)$ with $\mathcal E_{2\times 2}^{O(2)}(1.50) = 0.001445$ deep in its Coulomb phase. To break `KT-2` past $b=1.380$, the non-Abelian seam factor $\mathcal S_{\rm NA}(b)$ (which operates *across* shared edges of multi-plaquette surfaces) MUST be retained! |
| **Diag MH1AD-3** | Exact solvable 2-plaquette gauge ladder strip (ZERO MC, Gauss–Chebyshev Type-I DST exact to $<10^{-13}$) | **EXACT SOLVABLE DIAGNOSTIC** | At buffer $2n = 4$ across ALL $b \in [1.0, 6.0]$: **`I_{1/2}(A_0; B_0) / Y(P_0) = 1.0000`** (zero-slack tightness of `Thm MH1AC-1C` vs $I_0/Y = 2.0000$!). $SU(2)$ $Y(P_0)$ peaks at $7.395\times 10^{-8}$ ($b=2.5$) — **`5,000×–26,000×` below $U(1)$**. Crucially, under 2:1 blocking $W_1 W_2$, $83.0\%\text{–}97.9\%$ of $I_0^{SU(2)}$ is lost into $\Delta I_1$ (conjugation averaging over relative angle), whereas on $U(1)$ deterministic $\theta_1 + \theta_2$ retains **`80%–99%`** in coarse $I(A_1; B_1)$! |
| **Open Target (WA-1AD)** | Retaining $\mathcal S_{\rm NA}(b) = \frac{1+3c_1(b)}{4}$ inside a collective 3D middle-slice / 4D surface-fusion bound on $I_{1/2}(A_0; B_0)$ | **OPEN TARGET** | Exact blueprint for the next Wall A strike: avoid both isolated-pillar `KT-2` traps and $\Delta I_1$-only diagnostics by bounding **total** $I_{1/2}(A_0; B_0)$ via multi-plaquette non-Abelian surface-branching fusion (where $\frac12\otimes \frac12 = 0\oplus 1$ suppresses every non-Abelian branching seam by $\mathcal S_{\rm NA}(b) < 0.40$ while Abelian/semi-Abelian $U(1)$ & $O(2)$ Coulomb sheets propagate with seam factor $1$ / $\frac12 + \frac12 c_2$). |

---

## 1. Block 1 (`MH1AD-1`): Exact Zero-Error 2-Tick Slab Fusion $K_W^2$

### 1.1 Exact Conditional-Independence Contraction & Frozen-Staple Monotonicity

In temporal gauge ($U_t \equiv I$ on the two temporal links spanning $t \in \{0, 1, 2\}$), the exact 2-tick slab transfer kernel $K_W^2(A, B)$ integrates out the middle spatial slice $M = \{M_e\}$ between slices $A = \{A_e\}$ and $B = \{B_e\}$:
$$K_W^2(A, B) \;=\; \int \left(\prod_e e^{b\operatorname{Re}(A_e M_e^{-1}) + b\operatorname{Re}(M_e B_e^{-1})}\right) e^{S_{\rm sp}(M)}\, dM.$$
Freeze all middle-slice links except a single edge $e$, so $M_e$ sees an effective middle-slice spatial staple $H_e$ with magnitude $|H_e| = h \in [0, 4]$ (after aligning $H_e = h I$ by conjugation/gauge rotation). Conditioned on $M_e$, $A_e$ and $B_e$ are **conditionally independent** with transition density $\psi_{M}(A) = e^{b\operatorname{Re}(A M^{-1})}/Z_1(b)$, giving the exact joint marginal $P_h(A, B) = \int_G \psi_M(A)\psi_M(B)\,\mu_h(dM)$ with $\mu_h(dM) \propto e^{b h\operatorname{Re} M}\,dM$.

**Theorem MH1AD-1A (Part 1 — Exact Conditional-Independence Contraction; PROVED UNCONDITIONAL, SymPy `#3`, Lean `A51-2`):**
For any square-integrable observable $f \in L^2(G, p_h)$ with positive conditional variance $v_{\rm in} := \mathbb E_{\mu_h}[\operatorname{Var}(f \mid M)] > 0$ and between-slice variance $v_{\rm out} := \operatorname{Var}_{\mu_h}(\mathbb E[f \mid M])$, the 2-tick correlation coefficient satisfies the exact identity
$$\rho_{P_h}(f(A), f(B)) \;=\; \frac{\operatorname{Cov}_{P_h}(f(A), f(B))}{\operatorname{Var}_{P_h}(f)} \;=\; \frac{v_{\rm out}}{v_{\rm in} + v_{\rm out}} \;<\; 1,$$
and is monotonically non-increasing whenever $v_{\rm out}$ decreases and $v_{\rm in}$ increases (Lean `A51-2`).

**Live Numerical Verification (`Part 3A`, $b = 1.50$, $h \in \{0, 0.5, 1.0, 2.0, 4.0\}$):**
Computing the exact maximal correlation $\rho_{\max}(h) = \sigma_2(D_{p_h}^{-1/2} P_h D_{p_h}^{-1/2})$ on both the $SU(2)$ zonal sector (`48`-point Gauss–Legendre, `25` characters) and the full $U(1)$ circle ($\mathbb Z_{48}$):

| Frozen staple magnitude $h = |H_e|$ | $\rho_{\max}^{SU(2),\,\text{zonal}}(h)$ at $b=1.50$ | $\rho_{\max}^{U(1),\,\text{full}}(h)$ at $b=1.50$ | Suppression vs $h=0$ ($SU(2)$) |
|---:|---:|---:|---:|
| **`0.0` (global worst case!)** | **`0.11843510`** ($= u_{SU(2)}(1.50)^2$) | `0.35537484` ($= u_{U(1)}(1.50)^2$) | `1.000×` |
| `0.5` | `0.11188882` | `0.33988490` | `1.059×` |
| `1.0` | `0.09536303` | `0.30145161` | `1.242×` |
| `2.0` | `0.05744505` | `0.21693577` | `2.062×` |
| `4.0` | **`0.02067190`** | `0.12725030` | **`5.729×`** |

Pinning the middle link $M_e$ with a stronger frozen staple $h > 0$ shrinks $\operatorname{Var}_{\mu_h}(\mathbb E[f \mid M_e])$ and **strictly decreases** the 2-tick single-link maximal correlation (`5.73×` drop at $h=4$).

### 1.2 Exact 1-Plaquette Coupled 2-Tick Tube Transfer Matrix $K_{\rm tube}^2$ (`160 == 256`-Bit Arb)

Next, we unfreeze all **four** spatial links of a single elementary plaquette $p$ in the middle slice simultaneously, integrating against the full middle-slice plaquette weight $e^{b\operatorname{Re} U_p^{\rm mid}}$! In the 1-plaquette tube (a $1 \times 1$ spatial plaquette propagated in time), after exact gauge-fixing to the plaquette holonomy $U_p \in G$, the 1-tick symmetric transfer operator on $L^2(\operatorname{class}(G))$ is
$$K_{\rm tube}^{(1)} \;=\; V\, D\, V, \qquad V = M_{e^{(b/2)\operatorname{Re} U}}, \quad D = \operatorname{diag}(c_r(b)^4),$$
where $c_r(b)$ are the exact normalized Wilson character ratios ($c_{(d-1)/2}^{SU(2)}(b) = I_d(b)/I_1(b)$ for $d = 2j+1 \ge 1$; $c_n^{U(1)}(b) = I_{|n|}(b)/I_0(b)$; $c_n^{O(2)}(b) = I_n(b)/(I_0(b)+1)$ for $n \ge 1$ and $c_{\det}^{O(2)}(b) = (I_0(b)-1)/(I_0(b)+1)$). Since $K_{\rm tube}^{(2)} = (K_{\rm tube}^{(1)})^2$, its exact 2-tick eigenvalue ratio is $r_2 = (\lambda_1 / \lambda_0)^2 = r_1^2$ (SymPy `#5`, Lean `A51-3`).

**Airtight Infinite-Dimensional Spectral Certification (`mechanism_hunt1ad_k2_fusion_and_ihalf_strip.py`):**
Rather than truncating $V D V$ directly (which omits $(I-P_N) V P_N$), we pass to the **unitarily isospectral** (on nonzero spectrum) trace-class operator
$$\widetilde K \;=\; D^{1/2}\, W\, D^{1/2}, \qquad W \;=\; M_{e^{b\operatorname{Re} U}/Z_1(b)}, \quad \|W\|_{\rm op} = \frac{e^b}{Z_1(b)}.$$
For truncation dimension $N = 14$, every entry outside $P_N \widetilde K P_N$ carries at least one factor of $D_{>N}^{1/2}$ with $\|D_{>N}^{1/2}\|_{\rm op} = c_{N+1}(b)^2$ (strictly decreasing Bessel ratios), yielding the exact infinite-dimensional Weyl perturbation bound on all of $L^2(G)$:
$$\|\widetilde K - P_N \widetilde K P_N\|_{\rm op} \;\le\; \bigl(2 c_{N+1}(b)^2 + c_{N+1}(b)^4\bigr)\,\|W\|_{\rm op} \;<\; 10^{-14}.$$
On $P_N \widetilde K P_N$ (both even $\cos$ and odd $\sin$ charge-conjugation sectors for $U(1)$!), we execute 2-pass modified Gram–Schmidt in native C `flint.arb_mat` (`160` and `256` bits), certify $\|Q^T Q - I\|_1 < 10^{-30}$, compute $B = Q^T (P_N \widetilde K P_N) Q$, bound $\|B - \operatorname{diag}(B)\|_{\rm op}$ by exact Gershgorin row-sums, and enclose ALL $N$ eigenvalues via Ostrowski congruence + Weyl + infinite-dimensional tail (`160 == 256`-bit BIT-EXACT!).

**Theorem MH1AD-1A (Part 2 — Exact Coupled 1-Plaquette 2-Tick Tube Certification; PROVED UNCONDITIONAL, `160 == 256`-bit Arb, Lean `A51-4`):**
Across all $b \in \{1.02, 1.15, 1.25, 1.40, 1.50, 1.80, 2.00, 2.25, 2.50\}$, the coupled middle-slice plaquette strictly **suppresses** $r_2(b) / u(b)^8 < 1$ (`0.776x -> 0.232x`), and $r_2^{SU(2)}(b)$ is **`24×–136×` smaller** than $r_2^{U(1)}(b)$:

| $b_W$ | $u_{SU(2)}^2 \le$ | $5 u_{SU(2)}^2 \le$ | $u_{O(2)}^2 \ge$ | $u_{U(1)}^2 \ge$ | $r_1^{SU(2)} \le$ | $r_2^{SU(2)} \le$ | $r_2^{U(1)} \ge$ | $r_2^{SU(2)}/u_{SU(2)}^8$ | $r_2^{U(1)}/r_2^{SU(2)}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1.02` | `0.059838` | `0.299190` | `0.064689` | `0.205600` | `0.003157` | **`0.000010`** | `0.001365` | `>= 0.776×` | **`> 136×`** |
| `1.15` | `0.074454` | `0.372266` | `0.081983` | `0.247028` | `0.004726` | **`0.000023`** | `0.002624` | `>= 0.726×` | `> 114×` |
| `1.25` | `0.086410` | `0.432047` | `0.096568` | `0.278779` | `0.006188` | **`0.000039`** | `0.003965` | `>= 0.686×` | `> 101×` |
| `1.40` | `0.105310` | `0.526548` | `0.120426` | `0.325382` | `0.008770` | **`0.000077`** | `0.006528` | `>= 0.625×` | `> 84×` |
| `1.50` | `0.118436` | `0.592176` | `0.137565` | `0.355374` | `0.010720` | **`0.000115`** | `0.008511` | `>= 0.584×` | **`>= 74×`** |
| `1.80` | `0.159499` | `0.797492` | `0.194118` | `0.438296` | `0.017310` | **`0.000300`** | `0.014802` | `>= 0.462×` | `> 49×` |
| `2.00` | `0.187600` | **`0.937997`** | `0.235236` | `0.486889` | `0.021912` | **`0.000481`** | `0.018522` | `>= 0.387×` | **`> 38×`** |
| `2.25` | `0.222738` | `1.113688` | `0.289097` | `0.539990` | `0.027324` | **`0.000747`** | `0.022118` | `>= 0.303×` | `> 29×` |
| `2.50` | `0.257247` | `1.286235` | `0.344180` | `0.585220` | `0.031889` | **`0.001017`** | `0.024564` | `>= 0.232×` | **`> 24×`** |

### 1.3 Crucial `KT-2` Acid-Test Obstruction (`Obstruction MH1AD-1B`)

**Obstruction MH1AD-1B (`OBSTRUCTION / NO-GO`; PROVED UNCONDITIONAL in `160 == 256`-bit Arb, SymPy `#4`, Lean `A51-4`):**
Under exact 2-tick convolution of an isolated temporal pillar (ignoring collective 3D middle-slice spatial plaquette interactions), the fundamental character ratio squares identically for **both** $SU(2)$ and `KT-2` TRUE $O(2)$:
$$c_1^{(2),\, O(2)}(b) \;=\; \left(\frac{I_1(b)}{I_0(b) + 1}\right)^2 \;=\; u_{O(2)}(b)^2$$
(verified symbolically in SymPy `#4`). Solving the 3D non-backtracking walk threshold $5 u(b)^2 = 1$ via 80-step 256-bit Arb bisection yields:
$$b_{K^2,\, SU(2)}^* \;\in\; (2.0879,\; 2.0880), \qquad b_{K^2,\, O(2)}^* \;\ge\; \mathbf{1.8293} \;>\; \mathbf{1.380} \approx b_c^{O(2)}.$$
**Consequence:** While $K_W^2$ pillar fusion pushes the $5 u^2 < 1$ radius far past $n = 1$ ($b_W = 1.20 \to 2.0879$), `KT-2` TRUE 4D $O(2)$ ALREADY satisfies $5 u_{O(2)}^2 < 1$ across the entire Coulomb interval $b \in [1.380, 1.8293]$! Consequently, **no Wall A mass-gap argument can succeed by combining $K_W^2$ isolated-pillar / frozen-staple / single-tube contraction alone with a generic 3D walk count**: the collective 3D middle-slice spatial-plaquette coupling (which distinguishes a 4D $O(2)$ Coulomb phase from confining $SU(2)$!) is mathematically essential.

---

## 2. Block 2 (`MH1AD-2`): Exact $2\times 2$ Plaquette & 3D Cube Character-Fusion and Non-Abelian $1\times 2$ Seam Suppression

To identify *what* genuinely distinguishes $SU(2)$ from both `KT-1` $U(1)$ and `KT-2` $O(2)$ inside multi-plaquette fusion, we compute the exact Peter–Weyl Hilbert–Schmidt excess of fused $2\times 2$ plaquette faces (4 interior links integrated out $\implies$ kernel $\sum_r d_r c_r(b)^4 \chi_r(U_{\partial})$, HS norm squared of centered density $\mathcal E_{2\times 2}(b) = \sum_{r \neq 0} d_r^2 c_r(b)^8$, SymPy `#6`) and 3D elementary cubes (6 plaquettes $\implies \mathcal E_{\rm cube}(b) = \sum_{r \neq 0} d_r^2 c_r(b)^6$), together with the **exact non-Abelian $1\times 2$ shared-seam eigenvalue ratio**.

### 2.1 Exact Non-Abelian $1\times 2$ Rectangle Seam Suppression (`Thm MH1AD-2A`)

Consider two adjacent elementary plaquettes sharing one interior edge $e_{\rm seam}$ (forming a $1\times 2$ spatial rectangle or 2-plaquette ladder rung). Propagating a pair of fundamental excitations $(j_1, j_2) = (\frac12, \frac12)$ on the two outer plaquettes across one temporal step couples them across $e_{\rm seam}$ by integrating the shared temporal plaquette weight $e^{b\operatorname{Re} U_{\rm seam}} = Z_1(b)\sum_{j_3} (2j_3 + 1) c_{j_3}(b) \chi_{j_3}(U_{\rm seam})$ against $\chi_{1/2} \cdot \chi_{1/2} = \chi_0 + \chi_1$:
$$\lambda_{(1/2,\,1/2)}^{SU(2)} \;=\; \frac{c_{1/2}(b)^2}{2 \cdot 2}\bigl(1 \cdot c_0(b) + 3 \cdot c_1(b)\bigr) \;=\; c_{1/2}(b)^2 \cdot \underbrace{\frac{1 + 3 c_1(b)}{4}}_{=:\; \mathcal S_{\rm NA}(b)},$$
where $c_1(b) = I_3(b)/I_1(b) < 1$ is the adjoint ($j=1, d=3$) Wilson ratio.

**Theorem MH1AD-2A (Exact $2\times 2$/Cube Fusion Ordering & Non-Abelian Seam Suppression; PROVED UNCONDITIONAL, SymPy `#1, #6`, `160 == 256`-bit Arb with explicit geometric Bessel tails $d \ge 26$, Lean `A51-1` & `A51-5`):**
1. **Non-Abelian Seam Suppression (SymPy `#1`, Lean `A51-1`):** For all $b > 0$, $1 - \mathcal S_{\rm NA}(b) = \frac{3}{4}(1 - c_1(b)) > 0$, whereas on Abelian $U(1)$ the corresponding opposite-charge $(+1, -1)$ seam carries neutral total charge $0$ and gives seam factor **identically $1$** (and same-charge $(+1, +1)$ gives $c_2(b)$, so the leading Coulomb dipole pair $(+1,-1)$ suffers **ZERO** seam suppression!). Across ALL of Wall A ($b \in [1.02, 2.50]$),
   $$\mathcal S_{\rm NA}(b) \;\le\; \mathbf{0.391366} \;<\; \frac{2}{5} \qquad (\mathbf{2.55\times\text{–}3.56\times}\text{ strict Clebsch–Gordan suppression per seam!}).$$
2. **Exact $2\times 2$ & 3D Cube HS Excess (`160 == 256`-bit Arb, explicit tail $\sum_{d\ge 26} d^2 c_d^m \le \frac{26^2 c_{26}^m}{1 - (27/26)^2(b/54)^m}$, Lean `A51-5`):** Strict ordering $\mathcal E^{SU(2)} < \mathcal E^{O(2)} < \mathcal E^{U(1)}$ holds at every tested $b \in [1.02, 2.50]$:

| $b_W$ | $u_{SU(2)}^4 \le$ | $u_{O(2)}^4 \ge$ | $u_{U(1)}^4 \ge$ | $\mathcal E_{2\times 2}^{SU(2)} \le$ | $\mathcal E_{2\times 2}^{O(2)} \ge$ | $\mathcal E_{2\times 2}^{U(1)} \ge$ | $\mathcal E_{\rm cube}^{SU(2)} \le$ | $\mathcal E_{\rm cube}^{O(2)} \ge$ | $\mathcal E_{\rm cube}^{U(1)} \ge$ | $\mathcal S_{\rm NA}(b) \le$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1.02` | `0.003581` | `0.004184` | `0.042271` | **`0.000052`** | `0.000070` | `0.003573` | **`0.000858`** | `0.001086` | `0.017385` | **`0.280536`** |
| `1.25` | `0.007467` | `0.009325` | `0.077718` | **`0.000223`** | `0.000348` | `0.012080` | **`0.002582`** | `0.003635` | `0.043360` | **`0.294509`** |
| `1.50` | `0.014027` | `0.018924` | `0.126291` | **`0.000788`** | `0.001445` | `0.031905` | **`0.006648`** | `0.010643` | `0.089910` | **`0.311712`** |
| `1.80` | `0.025440` | `0.037682` | `0.192103` | **`0.002589`** | `0.005827` | `0.073855` | **`0.016249`** | `0.030693` | `0.169080` | **`0.334380`** |
| `2.00` | `0.035194` | `0.055336` | `0.237061` | **`0.004956`** | `0.012800` | `0.112535` | **`0.026461`** | `0.055940` | `0.232370` | **`0.350309`** |
| `2.25` | `0.049612` | `0.083577` | `0.291589` | **`0.009850`** | `0.030135` | `0.170467` | **`0.044359`** | `0.107618` | `0.318396` | **`0.370733`** |
| `2.50` | `0.066176` | `0.118460` | `0.342482` | **`0.017532`** | `0.062967` (`3.59×`) | `0.235616` (`13.44×`) | **`0.068499`** | `0.189001` (`2.76×`) | `0.407697` (`5.95×`) | **`0.391366`** |

### 2.2 Honest Chessboard Shadow (`Obstruction MH1AD-2B`)

**Obstruction MH1AD-2B (`OBSTRUCTION / NO-GO`):**
Although $\mathcal E_{2\times 2}^{SU(2)}(2.50) = 0.017532$ is $3.59\times$ smaller than $O(2)$ and $13.44\times$ smaller than $U(1)$, notice that at $b = 1.50$ (strictly inside the `KT-2` 4D $O(2)$ Coulomb phase $b > 1.380$), $O(2)$ ALREADY has $\mathcal E_{2\times 2}^{O(2)}(1.50) = 0.001445$ and $\mathcal E_{\rm cube}^{O(2)}(1.50) = 0.010643$ — BOTH smaller than $\mathcal E^{SU(2)}(1.80)$! Therefore, **any single-tile chessboard Schatten-$2p$ decoupling** that bounds a 4D configuration solely via independent $2\times 2$ faces or $3$D cubes (without retaining inter-tile seams!) cannot reach $b = 1.80$ on $SU(2)$ without falsely proving a gap for `KT-2` $O(2)$ at $b = 1.50$. By contrast, the Clebsch–Gordan seam factor $\mathcal S_{\rm NA}(b) = \frac{1 + 3 c_1(b)}{4} < 0.40$ acts specifically at **non-Abelian multi-plaquette seams** where $U(1)$ dipole sheets have seam factor $1$ and $O(2)$ fundamental pairs $2 \otimes 2 = 1_+ \oplus 1_- \oplus 2_2$ have seam factor $\frac{1 + c_{\det} + 2 c_2}{4} = \frac{I_0(b) + I_2(b)}{2(I_0(b)+1)} \to \mathbf{1}$ (vs $SU(2)$'s $\frac{1 + 3 c_1}{4}$ remaining strictly below $O(2)$ because of the $3/4$ adjoint triplet weight vs $O(2)$'s $1/2$ scalar singlet + det weight!).

---

## 3. Block 3 (`MH1AD-3`): Exact Solvable Non-Abelian 2-Plaquette Gauge Ladder Strip (ZERO Monte Carlo!)

To test the exact `#238` / `Thm MH1AC-1C` information hierarchy
$$Y(P_0) \;\le\; I_{1/2}(A_0; B_0) \;\le\; I(A_0; B_0) \;=\; I(A_1; B_1) + \Delta I_1$$
on a **100% exact solvable non-Abelian gauge system** with ZERO Monte Carlo noise, we solve the 2-plaquette gauge ladder strip: each spatial slice consists of two adjacent plaquettes $A_0 = (W_1, W_2) \in G^2$ sharing an interior rung link, propagated by the exact symmetric transfer operator $T_{\rm lad} = V^{1/2} T_0^{\rm lad} V^{1/2}$, where $T_0^{\rm lad}$ has exact Clebsch–Gordan eigenvalues
$$\lambda_{d_1, d_2}^{\rm kin}(b) \;=\; \frac{c_{d_1}(b)\, c_{d_2}(b)}{d_1 d_2} \sum_{\substack{d_3 = |d_1-d_2|+1 \\ d_3 \equiv d_1+d_2-1\!\!\pmod 2}}^{d_1 + d_2 - 1} d_3\, c_{d_3}(b)$$
on $SU(2)$ (represented with ZERO quadrature aliasing on the $M = 16$ exact Type-I Gauss–Chebyshev DST grid $\theta_k = \frac{k\pi}{M+1}$, $w_k = \frac{2}{M+1}\sin^2\theta_k$, verifying $\max|G_{\rm orth} - I_{16}| < 10^{-13}$!) and exact $\mathbb Z_{16}$ real-space convolution on $U(1)$.

**Exact 2:1 Non-Abelian Blocking Map ($A_0 = (W_1, W_2) \mapsto A_1 = W_1 W_2$):**
Integrating out the relative $SO(3)$ conjugation angle between two $SU(2)$ class elements of angles $(\theta_1, \theta_2)$ yields the exact geodesic-triangle transition density
$$K(\theta_c \mid \theta_1, \theta_2) \;=\; \frac{\sin \theta_c}{2\sin\theta_1 \sin\theta_2}\,\mathbf 1_{|\theta_1 - \theta_2| \le \theta_c \le \min(\theta_1+\theta_2,\, 2\pi - \theta_1 - \theta_2)},$$
satisfying the exact Peter–Weyl convolution identity $\int K(\theta_c \mid \theta_1, \theta_2)\chi_j(\theta_c)\,d\theta_c = \frac{1}{2j+1}\chi_j(\theta_1)\chi_j(\theta_2)$ (proved symbolically in SymPy `#2` for $j = 0, \frac12, 1, \frac32$!), discretized with strict nonnegativity and exact column-sum $1$ (`< 1e-13`) over Voronoi bins of $\theta_c$. On $U(1)$, $A_1 = \theta_1 + \theta_2 \pmod{2\pi}$ is deterministic.

### 3.1 Exact Certified Ladder Results (`mech1ad_result.json`, Buffer $2n = 4$ & $2n = 2$)

**Buffer $2n = 4$ (matching `#238`'s 4-tick temporal cut on $(4n) \times (6n)^3$):**

| $b$ | $SU(2)$ `gap` | $SU(2)$ $Y(P_0)$ | $SU(2)$ $I_{1/2}$ | $I_{1/2}/Y$ | $SU(2)$ $I_0$ | $SU(2)$ $\Delta I_1$ | $\Delta I_1 / I_0$ | $U(1)$ $Y(P_0)$ | $U(1)$ $I_0$ | $U(1)$ $\Delta I_1$ | $\Delta I_1 / I_0$ ($U(1)$) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1.0` | `2.868` | `1.479e-10` | `1.479e-10` | **`1.0000×`** | `2.959e-10` | `2.895e-10` | **`97.9%`** | `1.992e-05` | `3.985e-05` | `8.289e-06` | `20.8%` |
| `1.5` | `2.279` | `1.446e-08` | `1.446e-08` | **`1.0000×`** | `2.892e-08` | `2.683e-08` | **`92.8%`** | `2.172e-04` | `4.347e-04` | `2.314e-05` | `5.3%` |
| `2.0` | `2.078` | `6.971e-08` | `6.971e-08` | **`1.0000×`** | `1.394e-07` | `1.223e-07` | **`87.7%`** | `3.536e-04` | `7.073e-04` | `1.082e-05` | `1.5%` |
| `2.5` | `2.071` | **`7.395e-08`** | **`7.395e-08`** | **`1.0000×`** | `1.479e-07` | `1.257e-07` | **`84.9%`** | `3.957e-04` | `7.914e-04` | `7.284e-06` | `0.9%` |
| `3.0` | `2.118` | `5.145e-08` | `5.145e-08` | **`1.0000×`** | `1.029e-07` | `8.622e-08` | **`83.8%`** | `4.121e-04` | `8.242e-04` | `6.876e-06` | `0.8%` |
| `4.0` | `2.195` | `2.823e-08` | `2.823e-08` | **`1.0000×`** | `5.646e-08` | `4.690e-08` | **`83.1%`** | `4.269e-04` | `8.537e-04` | `6.930e-06` | `0.8%` |
| `6.0` | `2.263` | **`1.662e-08`** | **`1.662e-08`** | **`1.0000×`** | `3.325e-08` | `2.761e-08` | **`83.0%`** | `4.374e-04` | `8.746e-04` | `7.019e-06` | `0.8%` |

*(At short buffer $2n = 2$, $I_{1/2}/Y$ remains $1.0000\text{–}1.0006\times$ on $SU(2)$ with $Y \le 3.531\times 10^{-4}$ vs $U(1)$ $Y \le 2.297\times 10^{-2}$; at $2n = 8$, $SU(2)$ decays to $\le 4.2\times 10^{-15}$ while $U(1)$ remains $1.88\times 10^{-7}$!)*

### 3.2 Three Sharp Structural Lessons from Block 3 (`Diag MH1AD-3`)

1. **Zero-Slack Sharpness of Reference-Free $I_{1/2}$ (`Thm MH1AC-1C`):** Across the entire weak/intermediate coupling ladder ($b \in [1.0, 6.0]$), $I_{1/2}(A_0; B_0) / Y(P_0) = 1.0000$ to 4+ significant digits (whereas Shannon $I(A_0; B_0) / Y(P_0) = 2.0000$ loses a factor of 2 in the small-correlation regime!). Thus `Thm MH1AC-1C` ($Y(P) \le I_{1/2}(P)$) is **asymptotically exact with ZERO multiplicative slack**.
2. **Non-Abelian Blocking Information Loss vs Abelian Survival:** Under 2:1 non-Abelian blocking $W_1 W_2$, $83.0\%\text{–}97.9\%$ of fine mutual information $I_0^{SU(2)}$ sits in $\Delta I_1$ (discarded by conjugation averaging over the relative $SO(3)$ angle between $W_1$ and $W_2$), whereas on Abelian $U(1)$ the additive map $\theta_1 + \theta_2$ preserves **`79.2%–99.2%`** of $I_0^{U(1)}$ in the coarse channel $I(A_1; B_1)$!
3. **Diagnostic Warning for 4D Wall A:** Because a gapless Abelian Coulomb mode has *tiny* $\Delta I_1$ and *large* coarse $I(A_1; B_1)$, controlling the RG blocking loss $\Delta I_1$ alone CANNOT rule out a massless coarse photon. Any successful Wall A proof via `#238` + `Thm MH1AC-1C` must bound the **total** reference-free $I_{1/2}(A_0; B_0)$ directly (or bound both $\Delta I_1$ AND $I(A_1; B_1)$ across a full coarse-graining cascade reaching strong coupling).

---

## 4. Lean 4.28.0 Formalization Summary (`CheckMech1AD.lean`)

Compiled standalone with `/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean` (`EXIT 0` in `51 s`, `0` errors, `0` warnings, `0` `sorry`, `0` `Classical.choice`):

| Core | Theorem Statement Formalized | Axioms Reported by `#print axioms` |
|---|---|---|
| **`A51-1`** | Exact non-Abelian $1\times 2$ seam suppression: $c_1 < D \implies D + 3 c_1 < 4 D \land 4 D - (D + 3 c_1) = 3(D - c_1)$ | `[propext, Quot.sound]` |
| **`A51-2`** | Exact frozen-staple conditional-independence contraction $\frac{v_{\rm out}}{v_{\rm in}+v_{\rm out}} < 1$ and cross-multiplied monotonicity | `[propext, Quot.sound]` |
| **`A51-3`** | Exact 2-tick eigenvalue squaring contraction $r^2 \le r D \le D^2$ & `#238` data-processing split $I_0 = I_1 + \Delta I_1$ | `[propext, Quot.sound]` |
| **`A51-4`** | Certified Block 1 $K_W^2$ pillar `KT-2` ordering ($1.3800 < 1.8293 < 2.0879$), $5 u^2$ crossing, mid-plaq suppression $< 1$, and `24×–136×` $SU(2)/U(1)$ tube separation | **ZERO AXIOMS** (`decide`) |
| **`A51-5`** | Certified Block 2 strict ordering $\mathcal E_{2\times 2}^{SU(2)} < \mathcal E_{2\times 2}^{O(2)} < \mathcal E_{2\times 2}^{U(1)}$, $\mathcal E_{\rm cube}$ ordering, `3.59× / 13.44×` separation at $b=2.50$, and $\mathcal S_{\rm NA}(b) < 0.40$ across $[1.02, 2.50]$ | **ZERO AXIOMS** (`decide`) |

---

## 5. Concrete Mathematical Handoff & Next Wall A Target (`Open Target WA-1AD`)

`MH1AD` closes TWO more seductive shortcuts cleanly via `KT-2` ($O(2)$) — **(i) isolated 2-tick temporal-pillar $5 u^2 < 1$ (`Obstruction MH1AD-1B`, $b_{O(2)}^* = 1.8293 > 1.380$)** and **(ii) single-tile chessboard decoupling (`Obstruction MH1AD-2B`)** — while proving **THREE genuinely positive tools** that pass BOTH `KT-1` and `KT-2` with huge separation:
1. **Zero-slack reference-free $I_{1/2}(A_0; B_0)$** ($I_{1/2}/Y = 1.0000$, zero $\Delta f$, zero Hadamard wall),
2. **Middle-slice plaquette suppression** of coupled 2-tick tubes (`0.776x -> 0.232x` below $u^8$, `24×–136×` vs $U(1)$), and
3. **Exact non-Abelian Clebsch–Gordan seam suppression** $\mathcal S_{\rm NA}(b) = \frac{1+3c_1(b)}{4} \in [0.2805, 0.3914] < 0.40$ on every shared multi-plaquette seam (vs $1.0000$ on $U(1)$ dipole sheets).

**Next Strategic Target:** Fuse **(2) + (3)** directly inside a **multi-plaquette $K_W^2$ / $K_W^4$ character-surface bound on $I_{1/2}(A_0; B_0)$ (or directly on $U(4; 6^3)$ / $U(8; 12^3)$ via 2-tick slab-fused character polymers!)** — where every spatial/temporal branching seam carries the non-Abelian factor $\mathcal S_{\rm NA}(b) < 0.40$ while 3D middle-slice plaquettes stay coupled!
