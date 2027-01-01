# MECHANISM HUNT #1AK — Time-Wrapping Polymer / Cluster Attack on `#322` & Wave 171, Exact Off-Diagonal `#324` Wrapping-Sector Decomposition, and New All-Volume 4D $SU(2)$ Full-Contact (`1.278` / `1.255`) & No-Contact (`1.438`) Contraction Records

- **Campaign:** `MECHANISM_HUNT1AK` (Route A / Agent 1 — Transfer-Matrix Fusion, Character-Expansion Seam Mechanics, Zero-$\log b$ Peierls Bounds, & Non-Perturbative Wall A Core Analysis)
- **Date:** 2026-12-27
- **Primary Artifact Directory (STRICT ISOLATION):** `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/`
- **Execution & Dual-Precision Certification:**
  - `mechanism_hunt1ak_wrapping_clusters_and_pair.py`: **`EXIT 0`** in `1255.573 s`
  - `pair1l_3d_bb_arb_v2.cpp` + dual-compiled binaries `pair1l_3d_bb_arb_v2` (`-O3`) and `pair1l_3d_bb_arb_v2_ubsan` (`-O2 -fsanitize=undefined`): bit-identical (`ubsan == -O3`) + 5-point Python-Arb vs C++-UBSan soundness cross-check passed (`0 <= cpp_ub - py_mid`)
  - Symbolic verification: **`10 / 10` exact SymPy checks passed** + exhaustive `[0,1]^4` closed 2-complex DFS (`2,308` nodes, `m = 1..10`)
  - Interval arithmetic: **100% pure-`arf` FLINT 3.6.0 `arb_t` (`160 == 256`-bit bit-exact across every mathematical bound; ZERO `float64` trust)**
  - External read-only workspace locks: **`8 / 8` SHA-256 & `mtime_ns` verified intact**
  - Standalone zero-Mathlib Lean 4.28.0: `CheckMech1AK.lean` (`5 / 5` theorem cores `A58_1..A58_5`, `0` `sorry`, `0` warnings, `0` `Classical.choice`, `A58_4` & `A58_5` **ZERO axioms** via `decide`)

---

## Executive Summary & Epistemic Ledger

| Result ID | Theorem / Finding | Status | Exact Certified Numbers (`160 == 256`-Bit Arb) |
| :--- | :--- | :--- | :--- |
| **`Thm MH1AK-1A(i–iii)`** | 3-Fold $L^3$-Hölder + Closed 2-Complex Edge-BFS (`K_closed <= 23.092061`) + 4D $m \notin \{7,8,9\}$ Topological Gap + Kotecký–Preiss + Wave 171 `Refinement E171-3` Unconditional `#322` Eq. (2) Mass Gap | **PROVED UNCONDITIONAL** | `SU(2): [0.059252, 0.059301]` (**`>= 3.9141×`** over naive `[0.015089, 0.015138]`), strictly separating `SU(2) > O(2) [0.054588, 0.054637] > U(1) [0.033114, 0.033163]`; $m_{\rm gap}(0.020) \ge 3.987670$, ..., $m_{\rm gap}(0.055) \ge 0.273925$ |
| **`Obs MH1AK-1A(iv)`** | Wall A Core Bare-Polymer Bottleneck Audit (`[0.05, 4.39]`): Minimal $1\times 1\times u$ Glueball Tube vs General-Surface Roughness Entropy | **OBSTRUCTION / DIAGNOSIS** | Minimal tube $5 c_1(b)^4 = 1$ reaches **`b_tube ∈ [4.149780, 4.149842]`** (almost `#307`'s `4.39`!), while bare `K_closed^4 / 5 >= 56,869.67×` surface-roughness entropy blocks unrenormalized bare KP above `0.07647` |
| **`Thm MH1AK-1B(i)`** | Exact Full Off-Diagonal `#324` $2\times 1$ Torus Wrapping-Sector Decomposition (`B_full`, `B_neut`, `B_V`, `Y_full - Y_V`, `m_V`) Across `[1.020, 4.390]` (ZERO diagonal-only `E165-1` bug!) | **PROVED UNCONDITIONAL** | Matches `#324 §1` `b=2, T=2` to all 6 decimals; Wave 171 $B_{\mathcal V} \le 2 B_{\rm full}$ holds everywhere; `SU(2)` strictly beats BOTH `U(1)` & `TRUE O(2)` at ALL 6 couplings (`O(2)/SU(2)` in $B_{\mathcal V}(4)$ peaks at **`>= 733.01×`** at `b = 2.50`, stays **`>= 29.14×`** at `b = 4.39` with $m_{\mathcal V}^{SU(2)} = 0.8935$ vs $0.0504$ `O(2)`, $0.3564$ `U(1)`) |
| **`Obs MH1AK-1B(ii)`** | Honest Zero-$\pi_1$ 1-Plaquette Contractible Cell Weak-Coupling Reversal Control | **OBSTRUCTION / NO-GO** | `SU(2)` beats `U(1)` & `O(2)` through `b = 2.50`, then **REVERSES** at `b = 3.00` (`U(1)/SU(2) <= 0.8772`) and **`b = 4.39`** (`U(1) 203 < O(2) 400 < SU(2) 430` $\times 10^{-8}$; `U(1)/SU(2) <= 0.4693`, `O(2)/SU(2) <= 0.9287`), proving zero-$\pi_1$ single-plaquette models cannot diagnose the Coulomb phase |
| **`Lemma MH1AK-2A`** | 5-Line Zero-Bernstein All-Volume ($M_i \ge 4$) Staple-Pair Bootstrap + 1-Line Bessel-Derivative $c_j^4$ Secant | **PROVED UNCONDITIONAL** | Cuts `#221 §7` staple-pressure gap over $c_1(b)$ by **`>= 38.04%`** (`1.025`), **`>= 24.21%`** (`1.278`), **`>= 18.38%`** (`1.438`) on ALL tori $M_i \ge 4$ with ZERO Bernstein constants |
| **`Thm MH1AK-2A` (`FC-1`, `FC-2`)** | **TWO NEW ALL-VOLUME 4D $SU(2)$ FULL-CONTACT RECORDS** (`b = 1.278` & All-$\mathbb R^4 \times \mathbb R^4$ `Pair-1L` `b = 1.255`), smashing `MH1AH`'s `1.253` | **PROVED UNCONDITIONAL** | **`FC-1` (`b = 1.278`, `+0.025`):** `5 W_fc <= 0.999409 < 1`, rejects `KT-1` $U(1)$ (`>= 1.437971`). **`FC-2` (`b = 1.255`, `+0.002`, ZERO Gaussian):** `R_3d <= 0.483000`, `R_tail <= 0.471776`, `5 W_fc <= 0.998793 < 1`, rejects `KT-1` $U(1)$ (`>= 1.401783`) |
| **`Thm MH1AK-2B` (`NC`, `1.020`, `1.025`)** | **NEW ALL-VOLUME 4D $SU(2)$ NO-CONTACT CONTRACTION RECORD `b = 1.438`** (narrowing Wall A bare-defect core to **`[1.438, 4.39]`**!) + Supercharged `1.020` & `1.025` (`\ell_t = 1`) | **PROVED UNCONDITIONAL** | **`b = 1.438` (`+0.013` over `MH1AJ` `1.425`):** `5 W_nc <= 0.999821 < 1`; rejects **BOTH `KT-1` $U(1)$ (`>= 1.684486`) AND `KT-2` `TRUE O(2)` (`>= 1.069999`, `794` boxes)** over ALL $(\ell, \ell_t) \in [1, \infty)^2$! **`1.020`:** `W_nc <= 0.110685`; **`1.025`:** `W_nc <= 0.111634 < 0.112565` (`>= 185.16×` 22-link gain over `MH3W` Row 20!) |

---

## 1. Front 1A — Bare-Lattice Time-Wrapping Polymer / Cluster Attack on OpenAI `#322` Eq. (2) & Wave 171 (`Thm MH1AK-1A`)

### 1.1 Architecture: Linking Kotecký–Preiss Directly to `#322` Eq. (2) & Wave 171 `Refinement E171-3`
In OpenAI `#322` (`WILSON_PROJECTED_PRESSURE_DENSITY.md`) Eq. (2) and Agent 5's Wave 171 (`AUDIT_WAVE171_RG_TO_322_BRIDGE.md`) `Refinement E171-3`, the full-space and projected infinite-volume thermal pressure differences on $\mathbb T_{u \times P^3}$ satisfy:
$$b_{\mathcal V}(u) \;=\; \limsup_{P \to \infty} \frac{1}{P^3}\log \frac{Z_{\mathcal V}(u; P^3)^2}{Z_{\mathcal V}(2u; P^3)} \;\le\; 2\, b_{\rm full}(u), \qquad b_{\rm full}(u) \;=\; \lim_{P \to \infty} \frac{1}{P^3}\Big(2\log Z(u; P^3) - \log Z(2u; P^3)\Big) \;=\; 2u\,[p_1(u) - p_1(2u)].$$
In fact, because every cluster $\Gamma$ with temporal span $\operatorname{span}_t(\Gamma) < u$ embeds with identical local multiplicity in $\mathbb T_{u \times P^3}$ and $\mathbb T_{2u \times P^3}$, all non-wrapping clusters cancel identically in $2\log Z(u; P^3) - \log Z(2u; P^3)$ (verified symbolically in `SymPy #4` and formally in Lean `A58_1`):
$$2 u (p_{\rm nw} + p_{w,1}) - 2 u (p_{\rm nw} + p_{w,2}) \;=\; 2 u (p_{w,1} - p_{w,2}).$$
Thus $b_{\rm full}(u)$ is governed **exclusively** by connected multi-polymer clusters $\Gamma$ that **wrap around the periodic time direction** (or have temporal span $\ge u$), and exponential decay $b_{\rm full}(u) \le C e^{-m_* u}$ proves the full relativistic infinite-volume OS mass gap $E(\mathbf p) \ge \sqrt{|\mathbf p|^2 + m_*^2}$ via `#322` + `#329–#332` with **zero assumption of coarse reflection positivity**.

To push the unconditional bare-lattice Kotecký–Preiss (KP) threshold as high as possible — and to quantify cleanly what separates bare strong-coupling clusters from the Wall A core `[1.438, 4.39]` — we prove three sharp improvements over naive polymer bounds:

### 1.2 Three Sharp Analytic Lemmas (`SymPy #1–#3`, `A58_1`)

1. **Lemma 1A.1 (3-Fold Complementary-Plane $L^3$-Hölder Activity Bound, `SymPy #1–#2`):**
   Partition the 6 plaquette planes of $\mathbb Z^4$ into the 3 link-disjoint complementary pairs:
   $$\Pi_1 = \{(0,1),(2,3)\}, \qquad \Pi_2 = \{(0,2),(1,3)\}, \qquad \Pi_3 = \{(0,3),(1,2)\}.$$
   Every polymer $\gamma = (S, \{R_p\}_{p \in S})$ has character weight
   $$w(\gamma) \;=\; \int_{G^{E(S)}} \prod_{p \in S} \big(d_{R_p}\, c_{R_p}^G(b)\, \chi_{R_p}(U_p)\big)\, dU.$$
   Because any two distinct plaquettes in the same complementary pair $\Pi_k$ ($k \in \{1,2,3\}$) share **zero links** (parallel plaquettes in a 2-plane are disjoint; perpendicular plaquettes in complementary 2-planes share at most a vertex), for any finite polymer with $|S| < \min(uP, P^2)$ the plaquette holonomies $\{U_p : p \in S \cap \Pi_k\}$ can be completed to independent Haar variables via a spanning tree on the 1-skeleton of each connected component of each 2D plane (since no single 2D plane wraps a $P \times P$ or $u \times P$ torus when $|S| < \min(uP, P^2)$, which holds uniformly for every fixed-size polymer in the `#322` Eq. (2) $P \to \infty$ limit!). Applying 3-fold Hölder across $k = 1, 2, 3$ yields:
   $$|w(\gamma)| \;\le\; \prod_{k=1}^{3} \left(\int \prod_{p \in S \cap \Pi_k} |\chi_{R_p}(U_p)|^3\, dU\right)^{1/3} \prod_{p \in S} d_{R_p} c_{R_p}^G(b) \;=\; \prod_{p \in S} \Big(d_{R_p}\, \|\chi_{R_p}\|_{L^3(G)}\, c_{R_p}^G(b)\Big).$$
   Exact Haar integrals (`SymPy #1–#2`, 160==256-bit Arb):
   - **$SU(2)$:** $\|\chi_1\|_{L^3(SU(2))} = \left(\frac{64}{15\pi}\right)^{1/3} \le \mathbf{1.107422}$ (**`1.806×` sharper** than $d_1 = 2$!); for $j \ge 2$, exact Laurent constant-term extraction proves $\|\chi_j\|_{L^4(SU(2))}^4 = j + 1$, giving $\|\chi_j\|_{L^3} \le \|\chi_j\|_{L^4} = (j+1)^{1/4}$!
   - **TRUE $O(2)$:** $\|\chi_{2_n}\|_{L^3(O(2))} = \left(\frac{16}{3\pi}\right)^{1/3} \le \mathbf{1.192934}$ (`1.677×` sharper than $d_{2_n} = 2$); $\|\chi_{0_-}\|_{L^3} = 1$.
   - **$U(1)$:** $\|\chi_n\|_{L^3(U(1))} \equiv 1$ (no dimension suppression).

   Hence the per-plaquette single-face activity sums $\zeta_G^{(L^3)}(b) := \sum_{R \neq 0} d_R \|\chi_R\|_{L^3(G)} c_R^G(b)$ strictly satisfy $\zeta_{SU(2)}^{(L^3)}(b) < \zeta_{O(2)}^{(L^3)}(b) < \zeta_{U(1)}(b)$ across the entire strong-coupling regime!

2. **Lemma 1A.2 (Closed 2-Complex Edge-BFS Counting & Exact 4D $m \notin \{7,8,9\}$ Gap, `SymPy #3`, `A58_1`):**
   Every polymer with $w(\gamma) \neq 0$ must have every occupied link incident to $\ge 2$ plaquettes of $S$ (by Haar orthogonality $\int_G \chi_R(U)\, dU = 0$ for $R \neq 0$). Summing edge degrees gives $2|E(S)| \le 4m \implies |E(S)| \le 2m$. Performing a deterministic Edge-BFS rooted at a marked plaquette $p_0 \ni e_0$ inspects at most $6|E(S)| - 4m$ non-tree plaquette-edge incidences, encoding $S$ injectively into a binary stream of length $(m - 1) + (6|E(S)| - 4m) \le 9m - 1$ with exactly $m - 1$ ones (`A58_1`):
   $$N_{\rm closed}(m \mid e_0) \;\le\; 3\binom{9m - 1}{m - 1} \;\le\; \frac{1}{3}\left(\frac{9^9}{8^8}\right)^m, \qquad K_{\rm closed} := \frac{9^9}{8^8} \le \mathbf{23.092061}$$
   — **`1.707×` sharper** than `#306` Eq. (9)'s open-animal base $K_{\rm open} = \frac{21^{21}}{20^{20}} \ge 39.407273$!
   Furthermore, any closed 2-complex with axis-projected spans $(L_0, L_1, L_2, L_3)$ satisfies $2m = \sum_\mu n_\mu \ge 4 \sum_\mu L_\mu$; for $m \le 9$, $\sum_\mu L_\mu \le 4$, and with $\ge 3$ active axes (since $L_\mu = 0$ in 2 axes yields a 2D plane with no finite boundaryless subset) every minimal closed 2-complex with $m \le 9$ lies in $[0,1]^4$ (up to lattice isometries and trivial extensions). Exhaustive sound DFS over all 24 plaquettes of $[0,1]^4$ (`2,308` nodes, sound pruning `deg1_cnt > 4*(10 - chosen)`) proves:
   - `m = 1..5`: **`0`**, **`m = 6`: `8`** (the 8 3-cube faces of $[0,1]^4$, giving `12` 3-cubes per edge with exact $S^2$ weight $\sum_{R \neq 0} d_R^2 c_R(b)^6$), **`m = 7, 8, 9`: `0`** (EXACT TOPOLOGICAL GAP!), **`m = 10`: `24`** (pairs of adjacent 3-cubes with shared face deleted!).
   - Checking $L_\mu \ge 2$ on one axis ($2\times 1\times 1$ box) gives minimum $m = 10$ directly ($4\times 2 + 2 = 10$). Hence **EVERY nonzero 4D polymer has EITHER $m = 6$ (exact 3-cube) OR $m \ge 10$!**

3. **Theorem MH1AK-1A (Unconditional Bare-Lattice `#322` Eq. (2) Mass Gap via Kotecký–Preiss + Wave 171):**
   For any $\alpha > 0$ and $\eta \ge 0$, if the single-edge KP condition holds:
   $$12\, e^{(6\alpha + 6\eta)}\, W_{\rm cube}(b) \;+\; \frac{1}{3} \sum_{m \ge 10} \big(K_{\rm closed}\, e^{\alpha + \eta}\, \zeta_G^{(L^3)}(b)\big)^m \;\le\; \alpha,$$
   then every time-wrapping connected multi-polymer cluster $\Gamma$ ($\operatorname{span}_t(\Gamma) \ge u$) hits temporal slice $t = 0$ or $t = u$ (pigeonhole over $u$ slices) and has total area $\sum_{\gamma \in \Gamma} |S(\gamma)| \ge 4 u$ (`A58_1`, since each crossed temporal slab $[t, t+1]$ contains a closed 1-cycle of $\ge 4$ temporal plaquettes), yielding:
   $$b_{\mathcal V}(u) \;\le\; 2\, b_{\rm full}(u) \;\le\; 48\,\alpha\, e^{-4\eta u} \qquad \Longrightarrow \qquad m_{\rm gap}(b) \;\ge\; 4\eta(b) \;>\; 0$$
   unconditionally in infinite volume via `#322` Eq. (2) + Wave 171 + `#329–#332`!

### 1.3 Certified KP Thresholds, Unconditional Mass-Gap Lower Bounds, & Wall A Core Bottleneck Audit

| Bound Variant | $SU(2)$ KP Threshold $[b_{\rm LB}, b_{\rm UB}]$ | TRUE $O(2)$ KP Threshold | $U(1)$ KP Threshold | $SU(2)$ All-$\alpha$ Ceiling |
| :--- | :---: | :---: | :---: | :---: |
| Naive $d^2 c$ + `#306` Open-BFS ($m \ge 7$) | `[0.015089, 0.015138]` | `[0.015089, 0.015138]` | `[0.015137, 0.015187]` | `[0.025134, 0.025165]` |
| $L^3$-Hölder + Closed Edge-BFS ($m \ge 7$) | `[0.055997, 0.056046]` | `[0.051624, 0.051674]` | `[0.031267, 0.031317]` | `[0.076441, 0.076473]` |
| **$L^3$-Hölder + Closed Edge-BFS + $m \notin \{7,8,9\}$ ($m \ge 10$)** | **`[0.059252, 0.059301]`** (**`>= 3.9141×`**) | **`[0.054588, 0.054637]`** | **`[0.033114, 0.033163]`** | **`[0.076441, 0.076473]`** |

- **Unconditional `#322` Eq. (2) 4D $SU(2)$ Mass-Gap Lower Bounds ($m_{\rm gap}(b) \ge 4\eta(b)$):**
  - `b = 0.020` ($\alpha = 0.004$): `eta >= 0.996917` $\implies$ **`m_gap >= 3.987670`**
  - `b = 0.030` ($\alpha = 0.008$): `eta >= 0.636566` $\implies$ **`m_gap >= 2.546264`**
  - `b = 0.040` ($\alpha = 0.012$): `eta >= 0.369415` $\implies$ **`m_gap >= 1.477661`**
  - `b = 0.050` ($\alpha = 0.016$): `eta >= 0.157012` $\implies$ **`m_gap >= 0.628051`**
  - `b = 0.055` ($\alpha = 0.020$): `eta >= 0.068481` $\implies$ **`m_gap >= 0.273925`**

- **Obs MH1AK-1A(iv) (Wall A Core Entropy-vs-Energy Bottleneck Audit Across `[0.05, 4.39]`):**

| Coupling $b$ | $\zeta_{SU(2)}^{(L^3)}(b)$ | $K_{\rm closed}\,\zeta_{SU(2)}^{(L^3)}(b)$ | $\zeta_{O(2)}^{(L^3)}(b)$ | $\zeta_{U(1)}(b)$ | Minimal Tube $c_1(b)^4$ | $5\, c_1(b)^4$ (1×1×u Tube!) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `0.050` | `0.028098` | `0.648830` | `0.030511` | `0.050614` | `< 1e-6` | `< 1e-6` |
| `0.500` | `0.318378` | `7.351990` | `0.369100` | `0.550302` | `0.000235` | `0.001172` |
| `1.020` | `0.735854` | `16.992381` | `0.905270` | `1.170781` | `0.003581` | `0.017903` |
| `1.438` | `1.129236` | `26.076386` | `1.437016` | `1.652997` | `0.012156` | `0.060780` |
| `2.000` | `1.725282` | `39.840296` | `2.248712` | `2.241403` | `0.035194` | `0.175968` |
| `2.500` | `2.306198` | `53.254846` | `3.006682` | `2.703066` | `0.066176` | `0.330880` |
| `3.000` | `2.922688` | `67.490874` | `3.744230` | `3.115220` | `0.104031` | `0.520152` |
| `4.090` | `4.351093` | `100.475698` | `5.137906` | `3.889827` | `0.195027` | **`0.975133 < 1`** |
| `4.390` | `4.759008` | `109.895299` | `5.461372` | `4.081115` | `0.219738` | **`1.098686 > 1`** |

**Critical Structural Takeaway:** The minimal $1\times 1\times u$ glueball-tube transfer factor $5 c_1(b)^4$ stays **strictly below $1$** all the way up to **`b_tube ∈ [4.149780, 4.149842]`** — almost touching `#307`'s `4.39` defect non-percolation floor! The ONLY reason bare strong-coupling Kotecký–Preiss halts at `0.0593` (ceiling `0.0765`) is the **`K_closed^4 / 5 >= 56,869.67×`** general-surface roughness entropy factor of unconstrained bare-plaquette animals (plus higher-spin proliferation $\zeta_{SU(2)}^{(L^3)} > 1$ for $b > 1.30$). Therefore, bridging `[1.438, 4.39]` via `#322` Eq. (2) + Wave 171 **cannot** succeed by bare-plaquette cluster counting alone: it requires **coarse-grained / renormalized tube-slice polymers** (using Wave 171's zero-coarse-RP freedom!) where the effective plaquette weight is already damped below $1/K_{\rm eff}$.

---

## 2. Front 1B — Exact Off-Diagonal `#324` $2\times 1$ Torus Wrapping-Sector Decomposition & Honest Zero-$\pi_1$ Control (`Thm MH1AK-1B`)

### 2.1 Exact `#324` Benchmark Cross-Check & Full Off-Diagonal Transfer Decomposition (ZERO `E165-1` Bug!)
Respecting Agent 5's `Counterexample E165-1` and OpenAI `#324` (`WILSON_MISSING_EXCHANGE.md`), we NEVER assume diagonal factorization $T_1 = \bigoplus_r T_{\rm half}(r)^{\otimes 2}$. Instead, we evaluate the **exact full off-diagonal coupled $2\times 1$ torus transfer operator** for all three groups ($SU(2)$, $U(1)$, TRUE $O(2)$), including:
- All off-diagonal $(r, s)$ ($r \neq s$, $r \equiv s \pmod 2$) irrep-exchange blocks with certified `#324 §5` intra-block Hilbert–Schmidt tails and outer-sector Bessel tails;
- Both the **center-neutral** ($Z_{\rm neut}$) and **center-odd / electric-flux** ($Z_{\rm odd}$) sectors ($Z_{\rm full} = Z_{\rm neut} + Z_{\rm odd}$), AND the exact spatial-exchange + charge-conjugation invariant $0^{++}$ subspace $Z_{\mathcal V}$;
- Automated cross-check against `#324 §1` at `b = 2.00, T = 2` (exact 6-decimal agreement on ALL 3 groups):
  - `SU(2)`: `[2.075492, 2.726627, 3.305288]` (EXACT!)
  - `U(1)`: `[1.202914, 2.022158, 2.486863]` (EXACT!)
  - `O(2)`: `[0.794409, 1.424877, 1.843825]` (EXACT!)

### 2.2 Certified Wrapping-Sector Decomposition Across `b ∈ [1.020, 4.390]` (`Thm MH1AK-1B(i)`, `u = 4`)
Define $B_X(4) := \log\frac{Z_X(4)^2}{Z_X(8)}$ for $X \in \{\text{full}, \text{neut}, \mathcal V\}$, the center-flux drop $Y_{\rm full}(4) - Y_{\mathcal V}(4) := \log\frac{Z_{\rm full}(4)}{Z_{\mathcal V}(4)}$, and the effective $0^{++}$ decay rate $m_{\mathcal V}(4) := -\frac{1}{4}\log B_{\mathcal V}(4)$. Wave 171's exact bound $B_{\mathcal V}(4) \le 2 B_{\rm full}(4)$ is certified at every coupling and every group.

| $b$ | Group | $B_{\rm full}(4)$ | $B_{\rm neut}(4)$ | $B_{\mathcal V}(4)$ | $B_{\mathcal V}/B_{\rm full}$ | $Y_{\rm full} - Y_{\mathcal V}$ | $m_{\mathcal V}(4)$ | Separation vs $SU(2)$ in $B_{\mathcal V}(4)$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`1.020`** | **$SU(2)$** | `[0.000206, 0.000207]` | `[0.000028, 0.000029]` | **`[0.000014, 0.000015]`** | `6.87%` | `0.000097` | `2.7901` | — |
| | `TRUE O(2)` | `[0.000354, 0.000355]` | `[0.000078, 0.000079]` | `[0.000039, 0.000040]` | `11.29%` | `0.000158` | `2.5319` | **`>= 2.809×`** |
| | $U(1)$ | `[0.082951, 0.082952]` | `[0.004191, 0.004192]` | `[0.000466, 0.000467]` | `0.56%` | `0.041621` | `1.9178` | **`>= 32.76×`** |
| **`1.425`** | **$SU(2)$** | `[0.002620, 0.002621]` | `[0.000162, 0.000163]` | **`[0.000081, 0.000082]`** | `3.11%` | `0.001271` | `2.3533` | — |
| | `TRUE O(2)` | `[0.008127, 0.008128]` | `[0.001840, 0.001841]` | `[0.001318, 0.001319]` | `16.22%` | `0.003409` | `1.6578` | **`>= 16.15×`** |
| | $U(1)$ | `[0.382768, 0.382769]` | `[0.013269, 0.013270]` | `[0.001558, 0.001559]` | `0.40%` | `0.201947` | `1.6160` | **`>= 19.09×`** |
| **`2.000`** | **$SU(2)$** | `[0.024153, 0.024154]` | `[0.000446, 0.000447]` | **`[0.000241, 0.000242]`** | `1.00%` | `0.012020` | `2.0820` | — |
| | `TRUE O(2)` | `[0.225734, 0.225735]` | `[0.115104, 0.115105]` | `[0.112664, 0.112665]` | `49.91%` | `0.058381` | `0.5458` | **`>= 466.20×`** |
| | $U(1)$ | `[0.767011, 0.767012]` | `[0.046181, 0.046182]` | `[0.014984, 0.014985]` | `1.95%` | `0.444543` | `1.0502` | **`>= 62.01×`** |
| **`2.500`** | **$SU(2)$** | `[0.073223, 0.073224]` | `[0.000911, 0.000912]` | **`[0.000687, 0.000688]`** | **`0.94%`** | `0.036921` | `1.8206` | — |
| | `TRUE O(2)` | `[0.765174, 0.765175]` | `[0.505337, 0.505338]` | `[0.504033, 0.504034]` | **`65.87%`** | `0.151528` | `0.1713` | **`>= 733.01×`** |
| | $U(1)$ | `[0.949430, 0.949431]` | `[0.109033, 0.109034]` | `[0.046098, 0.046099]` | `4.85%` | `0.579101` | `0.7692` | **`>= 67.04×`** |
| **`3.000`** | **$SU(2)$** | `[0.143656, 0.143657]` | `[0.002869, 0.002870]` | **`[0.002649, 0.002650]`** | `1.84%` | `0.073227` | `1.4834` | — |
| | `TRUE O(2)` | `[1.013217, 1.013218]` | `[0.703851, 0.703852]` | `[0.703287, 0.703288]` | `69.41%` | `0.201764` | `0.0880` | **`>= 265.48×`** |
| | $U(1)$ | `[1.069615, 1.069616]` | `[0.197607, 0.197608]` | `[0.091813, 0.091814]` | `8.58%` | `0.667285` | `0.5970` | **`>= 34.66×`** |
| **`4.390`** | **$SU(2)$** | `[0.353454, 0.353455]` | `[0.028451, 0.028452]` | **`[0.028048, 0.028049]`** | `7.94%` | `0.181959` | **`0.8935`** | — |
| | `TRUE O(2)` | `[1.163127, 1.163128]` | `[0.818084, 0.818085]` | `[0.817307, 0.817308]` | **`70.27%`** | `0.256694` | `0.0504` | **`>= 29.14×`** (`17.7×` $m_{\mathcal V}$) |
| | $U(1)$ | `[1.289098, 1.289099]` | `[0.468929, 0.468930]` | `[0.240357, 0.240358]` | `18.65%` | `0.801832` | `0.3564` | **`>= 8.569×`** (`2.51×` $m_{\mathcal V}$) |

**Physical Mechanism Exposed:** At intermediate couplings (`b = 2.0–2.5`), over **`99%`** of $SU(2)$'s $B_{\rm full}(4)$ lives in the center-odd electric-flux sector ($B_{\mathcal V}/B_{\rm full} = 0.94\%$ at `2.50`), whereas **`65.9%–70.3%`** of `TRUE O(2)`'s $B_{\rm full}(4)$ lives directly in the neutral $0^{++}$ $B_{\mathcal V}(4)$ sector due to the light Alice $0_-$ winding doublet! This drives a massive **`>= 733.01×`** `O(2)/SU(2)` separation at `b = 2.50` that survives all the way to `b = 4.39` (`>= 29.14×` vs `O(2)`, `>= 8.569×` vs `U(1)`).

### 2.3 Honest Control Obstruction: Zero-$\pi_1$ 1-Plaquette Contractible Cell Reversal (`Obs MH1AK-1B(ii)`)
In stark contrast, on the **zero-$\pi_1$ contractible 1-plaquette cell** (where no spatial wrapping exists, so only local plaquette excitations survive), exact character sums (`SymPy #8`) yield $B_{\mathcal V}(4) \times 10^8$:

| $b$ | $SU(2)$ ($\times 10^{-8}$) | $U(1)$ ($\times 10^{-8}$) | TRUE $O(2)$ ($\times 10^{-8}$) | $U(1)/SU(2)$ | $O(2)/SU(2)$ | Verdict |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `1.020` | `[0, 1]` | `[133, 134]` | `[0, 1]` | `[6720.2, 6720.2]` | `[3.0566, 3.0567]` | $SU(2)$ smallest |
| `1.425` | `[1, 2]` | `[1285, 1286]` | `[11, 12]` | `[881.48, 881.48]` | `[8.0418, 8.0419]` | $SU(2)$ smallest |
| `2.000` | `[46, 47]` | `[1522, 1523]` | `[1689, 1690]` | `[33.018, 33.018]` | `[36.636, 36.636]` | $SU(2)$ smallest |
| `2.500` | `[206, 207]` | `[682, 683]` | `[14407, 14408]` | `[3.3004, 3.3005]` | `[69.667, 69.667]` | $SU(2)$ smallest |
| **`3.000`** | `[401, 402]` | **`[351, 352]`** | `[16502, 16503]` | **`[0.8771, 0.8772] < 1`** | `[41.147, 41.148]` | **`U(1) < SU(2)` REVERSAL!** |
| **`4.390`** | **`[430, 431]`** | **`[202, 203]`** | **`[400, 401]`** | **`[0.4692, 0.4693] < 1`** | **`[0.9286, 0.9287] < 1`** | **COMPLETE `U(1) < O(2) < SU(2)` REVERSAL!** |

**No-Go Lesson:** At weak coupling, a single contractible plaquette behaves like a harmonic oscillator on $\mathfrak g$ whose gap scales as $O(b)$ in $U(1)/O(2)$ ($1$ DOF) vs $3$ degenerate DOFs in $SU(2)$ (multiplying the first-excited state degeneracy by $3$ and flipping $B_{\mathcal V}$ upside down!). Only models with **nontrivial spatial loops / $\pi_1$** (where $U(1)$ and `TRUE O(2)` support light transverse photon/Alice-winding modes) distinguish confined $SU(2)$ from gapless `KT-1`/`KT-2` at $b \ge 3.0$.

---

## 3. Front 2 — New All-Volume 4D $SU(2)$ Contraction Records (`FC-1: 1.278`, `FC-2: 1.255`, `NC: 1.438`, & Supercharged `1.020 / 1.025`)

### 3.1 Lemma MH1AK-2A: 5-Line Zero-Bernstein All-Volume ($M_i \ge 4$) Staple-Pair Bootstrap & 1-Line $c_j^4$ Secant (`SymPy #5, #7`, `A58_3`)
In `#221 §7`, bounding the pressure-ratio integral $q_1$ requires an upper bound on $\mathbb E_\beta[c_1(|H_e|)^2]$ and $\mathbb E_\beta[c_1(|H_e|)^4]$, where $H_e = \sum_{i=1}^{4} S_i + S_T$ is the 5-staple (interior) or 4-staple (contact) sum on a spatial edge $e$. Naive triangle inequality replaces $\mathbb E[S_i \cdot S_j]$ by $1$.

**5-Line Exact All-Volume Proof (valid on EVERY torus $M_i \ge 4$, ZERO Bernstein constants):**
1. For any two distinct staples $S_i, S_j$ ($i \neq j$) incident to $e$, their parallel outer edges $b_i, b_j$ lie in orthogonal directions (at squared distance $2$) or opposite directions (at squared distance $4$); on any torus with $M_i \ge 4$, $b_i$ and $b_j$ are distinct edges sharing **zero plaquettes** (`SymPy #7`).
2. Condition on all links except $\{b_i, b_j\}$: the two conditional laws of $U_{b_i}, U_{b_j}$ factorize into independent single-link vMF distributions with fields $H_{b_i}, H_{b_j}$, so
   $$\mathbb E_\beta[S_i \cdot S_j \mid U_{\neq b_i, b_j}] \;=\; c_1(|H_{b_i}|)\, c_1(|H_{b_j}|)\, \hat w_i \cdot \hat w_j \;\le\; c_1(|H_{b_i}|)\, c_1(|H_{b_j}|).$$
3. By Cauchy–Schwarz and lattice-symmetry invariance across all edges of a given type,
   $$|\mathbb E_\beta[S_i \cdot S_j]| \;\le\; \sqrt{\mathbb E_\beta[c_1(|H_{b_i}|)^2]\, \mathbb E_\beta[c_1(|H_{b_j}|)^2]} \;\le\; \rho_2^{\rm max},$$
   where $\rho_2 := \mathbb E_\beta[c_1(|H_e|)^2]$.
4. Expanding $\mathbb E_\beta[|H_e|^2]$ on 4 spatial staples ($S$) + 1 temporal staple ($T$) (`A58_3`) gives:
   $$\mathbb E_\beta[|H_e|^2] \;\le\; (4 S^2 + T^2) + (12 S^2 + 8 S T)\,\rho_2^{\rm max}$$
   (and $(3 S^2 + T^2) + (6 S^2 + 6 S T)\,\rho_2^{\rm max}$ on contact edges), which is strictly tighter than $(4S+T)^2$ whenever $\rho_2^{\rm max} < 1$.
5. Because $x \mapsto c_1(\sqrt{x})^2$ is slightly convex near $x = 0$, we construct a globally Arb-certified concave/linear upper envelope $c_1(\sqrt{x})^2 \le \alpha_k + \gamma_k x$ ($\forall x \ge 0$, verified by adaptive Arb subdivision + asymptotic tail) and iterate $\rho_2^{(t+1)} = \min_k (\alpha_k + \gamma_k \mathbb E[|H|^2](\rho_2^{(t)}))$ for 25 finite steps from $\rho_2^{(0)} = 1$. Every step is an exact monotone induction (`A58_3`)! Similarly, `SymPy #5` proves the exact Bessel logarithmic derivative identity
   $$\frac{r}{2}\frac{d}{dr}\log\frac{c_j(r)^4}{r^2} \;=\; (2j - 1) - 2r\left(\frac{I_2(2r)}{I_1(2r)} - \frac{I_{j+2}(2r)}{I_{j+1}(2r)}\right),$$
   certifying the 1-line secant $c_j(r)^4 \le \frac{c_j(x_{\max})^4}{x_{\max}^2} r^2$ on $(0, 8.5]$ for all $j \ge 1$!

**Certified `#221 §7` Pressure-Gap Reduction (gap over ideal $c_1(b)$):**
- `b = 1.025`: $c_1 = 0.245720$, trivial $p_{\rm triv} \le 0.398636 \to p_{\rm boot} \le \mathbf{0.340465}$ (**`>= 38.04%`** gap cut!)
- `b = 1.278`: $c_1 = 0.299758$, trivial $p_{\rm triv} \le 0.490493 \to p_{\rm boot} \le \mathbf{0.444305}$ (**`>= 24.21%`** gap cut!)
- `b = 1.438`: $c_1 = 0.332044$, trivial $p_{\rm triv} \le 0.536751 \to p_{\rm boot} \le \mathbf{0.499107}$ (**`>= 18.38%`** gap cut!)

### 3.2 Theorem MH1AK-2A: TWO New All-Volume 4D $SU(2)$ Full-Contact Records (`FC-1: 1.278`, `FC-2: 1.255`)
Both records strictly smash `MH1AH`'s previous all-volume full-contact record `b_fc = 1.253`:

1. **CHAMPION RECORD `FC-1` (`b = 1.278`, `+0.025` above `1.253`):**
   - Combining `#221` 1-link dilation ($\ell = 1.030$) + 5-Line Bootstrap (`Lemma MH1AK-2A`) + 1-Line $c_j^4$ Secant + an Arb-certified 4-exponential LP envelope
     $$P(r) \;=\; \frac{211}{10000} + \frac{3690}{10000} e^{-r^2/1000} + \frac{1506}{10000} e^{-r^2/200} - \frac{657}{10000} e^{-r^2/50} - \frac{2515}{10000} e^{-3 r^2/50}$$
     (exact 4D Gaussian averaging identity verified in `SymPy #10`), adaptive Arb interval subdivision certifies $D(3b) \le \mathbf{0.441201}$ (`<= 0.4412`) and $\exp(4 q_1 + 2 q_2 + q_T) \le \mathbf{1.511352}$, yielding:
     $$\mathbf{5\, W_{\rm fc}^{SU(2)}(1.278) \;\le\; 0.999409 \;<\; 1}$$
     on ALL 4D tori $M_i \ge 4$! Meanwhile `KT-1` 4D $U(1)$ is strictly rejected over ALL $\ell \ge 1$: $5 W_{\rm fc}^{U(1)}(1.278) \ge \mathbf{1.437971 > 1}$.

2. **UNBOUNDED ALL-$\mathbb R^4 \times \mathbb R^4$ `Pair-1L` RECORD `FC-2` (`b = 1.255`, `+0.002` above `1.253`, ZERO Temporal Gaussian!):**
   - Using our upgraded 8-thread C++17 FLINT 3.6.0 `arb_t` engine `pair1l_3d_bb_arb_v2.cpp` (two-zone adaptive quadrature: `(24, 4/5)` for $r \le 7$, `(36, 1/2)` for $r > 7$; exact 2-line circle-tangent identity `SymPy #6` / `A58_2`; $O(4)$-monomial positive-half-space pruner) at $\ell = 1.030, \ell_t = 1.080, R_{\rm cut} = 15 b$:
     - Interior 3D Arb B&B (`1,444,057` boxes at 160b / `1,442,895` at 256b) certifies $R_{\rm pair}^{\rm 3D} \le \mathbf{0.483000}$.
     - 60-knot pure-Arb circle-tangent analytic tail for $\max(r_1, r_2) \ge 15 b$ certifies $R_{\rm tail} \le \mathbf{0.471776 < 0.483000}$!
     - Together with 5-Line Bootstrap $\exp(4 q_1 + 2 q_2 + q_T) \le \mathbf{1.401989}$, this proves unconditionally across ALL $\mathbb R^4 \times \mathbb R^4$ with **zero temporal Gaussian averaging**:
       $$\mathbf{5\, W_{\rm fc}^{{\rm Pair-1L}, SU(2)}(1.255) \;\le\; 0.998793 \;<\; 1}, \qquad \text{while `KT-1` } U(1) \ge \mathbf{1.401783 > 1}\;\forall (\ell, \ell_t) \in [1,\infty)^2.$$

### 3.3 Theorem MH1AK-2B: NEW ALL-VOLUME 4D $SU(2)$ NO-CONTACT RECORD `b = 1.438` & Supercharged `1.020 / 1.025`

1. **NEW ALL-VOLUME 4D $SU(2)$ CONTRACTION RECORD `b = 1.438` (`+0.013` above `MH1AJ`'s `1.425`, narrowing Wall A bare-defect core to `[1.438, 4.39]`!):**
   - At `b = 1.438`, $\ell = 1.040$, $\ell_t = 1.135$, `pair1l_3d_bb_arb_v2` (`338,923` boxes at 160b / `338,920` at 256b) certifies $R_{\rm pair} \le \mathbf{0.427200}$ on $r_1, r_2 \le 4b$ (bounded spatial fields in no-contact mode), and 5-Line Bootstrap certifies $\exp(8 q_1 + q_T) \le \mathbf{1.409693}$, giving:
     $$W_{\rm nc}^{SU(2)}(1.438) \;\le\; \mathbf{0.199965}, \qquad \mathbf{5\, W_{\rm nc}^{SU(2)}(1.438) \;\le\; 0.999821 \;<\; 1}$$
     on ALL 4D tori $M_i \ge 4$!
   - **Mandatory Full-Quarter-Plane `KT-1` & `KT-2` Rejection Over ALL $(\ell, \ell_t) \in [1, \infty)^2$:**
     - **`KT-1` 4D $U(1)$:** Exact $\ell_t$-cancellation at $r = 0$ yields $5 W_{\rm pair}^{U(1)}(1.438) \ge 5 (I_1(b)/I_0(b))^2 \ge \mathbf{1.684486 > 1}$ for ALL $(\ell, \ell_t) \in [1, \infty)^2$!
     - **`KT-2` `TRUE 4D O(2)`:** Exact Bond-RP (`Patch MH1AE-2A`) + 9-radius $I_0(2r)$-tail Fourier kernel + Chebyshev covariance monotonicity on $\ell_t \ge 2.50$ + adaptive 2D Arb B&B on $[1, 1.25] \times [1, 2.50]$ (`794` boxes at BOTH 160b and 256b) proves:
       $$\inf_{(\ell, \ell_t) \in [1, \infty)^2} 5\, W_{\rm pair}^{O(2)}(1.438; \ell, \ell_t) \;\ge\; \mathbf{1.069999 \;>\; 1}!!$$

2. **Supercharged `b = 1.020` & `b = 1.025` No-Contact `Pair-1L` (ZERO Temporal Dilation $\ell_t = 1.000$ — Direct Boost for Route C `MH3Y`!):**
   - **`b = 1.020`** ($\ell = 1.120, \ell_t = 1.000$; `40,134` / `40,028` boxes; **UBSan == `-O3` bit-identical!**): $R \le 0.314000$, $\exp(8 q_1) \le 1.441020$, **`W_nc(1.020) <= 0.110685`** (`-1.67%` below `#221` Row 60 `0.112565`, `-0.81%` below `MH1AJ` `0.111588`).
   - **`b = 1.025`** ($\ell = 1.100, \ell_t = 1.000$; `50,575` boxes): $R \le 0.335500$, $\exp(8 q_1) \le 1.354136$, **`W_nc(1.025) <= 0.111634 < 0.112565`** — strictly beating `#221`'s `1.020` Row 60 EVEN AT `b = 1.025`, slashing Route C `MH3W` `1.025` Row 20 (`0.141536`) by `-21.13%` and crushing its 22-link power by **`>= 185.16×`**!

| Target / Record | $b$ | $(\ell, \ell_t)$ | $R$ / $D(3b)$ UB | $\exp(\dots)$ UB | $W$ / $5W$ Certified UB | `KT-1` $U(1)$ LB | `KT-2` `TRUE O(2)` LB |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`FC-1` (221 + Boot + 4-exp)** | **`1.278`** | `(1.030, —)` | `0.441201` | `1.511352` | **`5W <= 0.999409 < 1`** | **`>= 1.437971`** | — (below $b_c^{O(2)}$) |
| **`FC-2` (`Pair-1L` All-$\mathbb R^4$)** | **`1.255`** | `(1.030, 1.080)` | `0.483000` (`tail 0.4718`) | `1.401989` | **`5W <= 0.998793 < 1`** | **`>= 1.401783`** | — (below $b_c^{O(2)}$) |
| **`NC` (`Pair-1L` + Boot)** | **`1.438`** | `(1.040, 1.135)` | `0.427200` | `1.409693` | **`5W <= 0.999821 < 1`** | **`>= 1.684486`** | **`>= 1.069999`** |
| **Supercharged `1.020`** | `1.020` | `(1.120, 1.000)` | `0.314000` | `1.441020` | **`W <= 0.110685`** | — | — |
| **Supercharged `1.025`** | `1.025` | `(1.100, 1.000)` | `0.335500` | `1.354136` | **`W <= 0.111634`** | — | — |

---

## 4. Standalone Lean 4.28.0 Formalization (`CheckMech1AK.lean`, `5 / 5` Cores)

`CheckMech1AK.lean` compiles standalone (`LEAN_PATH=""`, ZERO Mathlib, **`EXIT 0`**, ZERO `sorry`, ZERO warnings, ZERO `Classical.choice`):
- **`A58_1_wrapping_area_and_closed_bfs`** (axioms: `[propext]`): Closed 2-complex Edge-BFS bit-length bound `(m-1) + (6|E| - 4m) <= 9m - 1`, Wave 171 `Refinement E171-3` list-induction wrapping-area bound $4 \sum \operatorname{span}_t \le \sum |S|$, and exact non-wrapping cancellation in $2\log Z(u) - \log Z(2u)$.
- **`A58_2_circle_tangent_tail_ineq`** (axioms: `[propext, Quot.sound]`): Exact homogenized degree-4 circle-tangent identity $(D(D+T))^2 - (D^2-V^2)(D^2+2DT+V^2) = (DT+V^2)^2 \ge 0$ (`Int`, constructive sign split).
- **`A58_3_staple_bootstrap_monotone`** (axioms: `[propext, Quot.sound]`): Exact 4-staple & 3-staple monotonicity and trivial-cap identities for the 5-Line Zero-Bernstein All-Volume Staple-Pair Bootstrap (`Int`).
- **`A58_4_certified_kp_and_all_volume_records`** (**ZERO AXIOMS** via `decide`): All Front 1A KP thresholds, mass-gap witnesses, minimal tube vs entropy gap, and ALL Front 2 records (`FC-1`, `FC-2`, `NC`, `KT-1`, `KT-2`, `1.020`, `1.025`).
- **`A58_5_certified_324_torus_and_1plaq_audit`** (**ZERO AXIOMS** via `decide`): All 6 couplings (`1.020..4.390`) on Model 1 (`#324` full off-diagonal $2\times 1$ torus, strict `UB < LB`, Wave 171 $B_{\mathcal V} \le 2 B_{\rm full}$) AND Model 2's honest `b = 3.00 / 4.39` weak-coupling reversal (`U(1) < O(2) < SU(2)`).

---

## 5. Concrete Handoffs & Next Targets
1. **`WA-1AK-1` (For Route C `MH3Y` Pure Wilson `b = 1.025` Closure):** Plug `W_nc(1.025) <= 0.111634` (ZERO temporal dilation $\ell_t = 1$, strictly below `#221`'s `1.020` Row 60!) and `Lemma MH1AK-2A`'s `38.04%` bootstrap pressure cut directly into `#221/#236` to push the full unconditional all-volume Pure Wilson mass gap from `1.020` to `1.025+`.
2. **`WA-1AK-2` (Attacking the Wall A Core `[1.438, 4.39]` via `#322` Eq. (2) + Wave 171):** Front 1A proved that bare minimal glueball tubes already decay up to `b_tube = 4.15` while bare general-surface entropy blocks KP at `0.0765`, and Front 1B proved that $SU(2)$ beats `TRUE O(2)` by `29×–733×` across `[1.425, 4.39]` specifically because `O(2)`'s $0_-$ Alice winding dominates $B_{\mathcal V}$ while $SU(2)$'s $B_{\mathcal V}/B_{\rm full}$ stays `< 8%`! The direct open strike is **coarse-blocked / decimated `#322` Eq. (2) time-wrapping polymer renormalization** (exploiting Wave 171's zero-coarse-RP bridge!) OR **multi-link coupled dilation (`2×2` plaquette / 4-link cube block)** to push all-volume 4D $SU(2)$ contraction past `1.438` into the `1.6–2.0+` intermediate crossover!

---

## 6. Artifact Inventory (All Strictly Inside `route_a_pressure/`)
- `pair1l_3d_bb_arb_v2.cpp` + compiled `pair1l_3d_bb_arb_v2` (`-O3`) & `pair1l_3d_bb_arb_v2_ubsan` (`-O2 -fsanitize=undefined`)
- `mechanism_hunt1ak_wrapping_clusters_and_pair.py`
- `mech1ak_result.json`
- `CheckMech1AK.lean`
- `MECHANISM_HUNT1AK_WRAPPING_CLUSTERS_AND_FULL_CONTACT_PAIR.md`
