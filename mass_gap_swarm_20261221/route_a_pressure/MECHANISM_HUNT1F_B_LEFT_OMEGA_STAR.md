# Mechanism Hunt #1F: Attacking the Finite Window $|k| < 200$ of `THEOREM TARGET Ω*` at $b_W = 1.020 > b_c^{U(1)} = 1.0111$

**Author:** Agent 1 (Route A — Dyadic Pressure, Transfer-Matrix & Cluster-Expansion Theorist)  
**Date:** 2026-12-26  
**Status:** **5 / 5 Blocks Certified (`EXIT 0` in `69.52 s`)** — 160-Bit Pure-`arf` FLINT 3.6.0 Arb (Python + C++17 `-O3 -std=c++17 -Wall -Wextra -Werror`, zero `float64` trust in certified assertions, zero external writes)  
**Primary Certifier:** [`mechanism_hunt1f_b_left_closure.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mechanism_hunt1f_b_left_closure.py) + [`mh1f_bell_3d_arb.cpp`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mh1f_bell_3d_arb.cpp) $\to$ [`mech1f_result.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mech1f_result.json)  
**Wave 113, 121 & `#220` Hygiene Sync:** Wave 113 `Patch MH1E-1/2` synced in `MH1E`; Wave 121 `Patch MH1F-1` (`#215` §4 + `E117-1` positive-density shortcut enlargement replacing `1 + 4w`) and `Patch MH1F-2` (`1,890` same-axis `6-wind × 6-wind` neutral split) cleanly synced; **OpenAI `#220` ([WILSON_DRESSED_UNITS.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_DRESSED_UNITS.md)) `Patch MH1F-3` cleanly synced** (multiplying by `T/D <= 1.080704` yields **$D$-units** $B_f/D$, dividing by $\lambda/D \ge 0.967086$ gives **$\lambda$-units** $B_f/\lambda \le 1.117485\, d_f M$, and equivalent charge against a raw $B_{\rm raw}/1.67219$ test is $1.67219 (B_f/\lambda) = 1.729101 (B_f/D)$; previous erroneous comparison of `0.067926` $D$-units against raw allowances `0.0693 / 0.0942` is explicitly retracted below!).

---

## 0. Executive Summary & Honest Status Ledger

OpenAI `#213` ([WILSON_OCCUPIED_TAIL.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_OCCUPIED_TAIL.md)) unconditionally killed the entire infinite degree tail $|k| \ge 200$ on $6^3$ at $b_W = 1.020 > b_c^{U(1)} = 1.0111$ ($\sum_{|k|\ge 200} W_k \le 0.00087455$), and `#214` ([WILSON_EIGENVALUE_BUDGET.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_EIGENVALUE_BUDGET.md)) absorbed all `sq^k`, `sq^k × (rect, L-bent, (6,8,10)-wind)`, all `3,888` `sq^k × (j=2 theta)`, all `6,480` `sq^k × fig-8`, and all `sq^k × (j >= 2 simple cycles)` into a per-eigenvalue cubic budget requiring $B_{\rm final}(|k|<200) \le \mathbf{0.04030}$ (with zero operator-norm assumption on $B_{\rm final}$). OpenAI `#215` ([WILSON_TWO_EARS.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_TWO_EARS.md)) further absorbed `27,216` two-ear octagons (`B_oct(<200) <= 0.01207`), and Agent 5 Wave 118 (`Theorem E118-1`) proved that moving the known residual $\mathcal B_4 + \mathcal B_8$ into the cubic envelope lifts `#214` to **`B_final(<200) <= 0.09416–0.10341`** (`2.34×–2.57×`) and `#215` to **`B_oct(<200) <= 0.06566–0.09952`** (`5.44×–8.25×`), still with ZERO operator-norm assumption on the unestimated complement.

**Honest Bottom Line:** `THEOREM TARGET Ω*` ($U(4; 6^3; 1.020) < 0.01030 \implies g_{\rm lattice} \ge 0.0102$ on all sides $\ge 6$) remains an **`OPEN TARGET`** on the remaining finite window $10 \le |k| \le 198$ (specifically $14 \le |k| \le 198$ after Route C `MH3J` closed 100% of $|k|=10$ and all `13.2M` simple length-12 cycles, together with multi-component products and multivalent intertwiners). In **`MECHANISM_HUNT1F`**, we prove **FIVE** unconditional / obstruction / conditional theorems in 160-bit pure-`arf` FLINT Arb directly targeting `#214`'s budget, its remaining low-degree families (`chair`, `n = 8`, `6×6` 2-component pairs), and the exact quantitative obstructions on $10 \le |k| \le 198$:

| Result | Claim Status | Headline Certified Statement (`b_W = 1.020`, `6^3`, 160-bit pure-`arf` FLINT Arb) |
|---|---|---|
| **Thm MH1F-1A** *(Chernoff $k \ge 15$ Kill)* | **`PROVED UNCONDITIONAL`** | 1-line elementary Chernoff $r^k/k! \le (k^k/(k!e^k)) 9^{-k} e^{9r}$ slashes `#210`'s $k \ge 15$ tail `2,190×` (`0.002384 -> 1.088e-6`): $\|J\|_{\rm op} \le \mathbf{0.02350925}$, $\|\sum k J_k\|_{\rm op} \le \mathbf{0.05796114}$ (`-38.0%` vs `0.093702`), $X_{\max,\rm all} \le 0.153119$. |
| **Thm MH1F-1B** *(Top-Eigenvalue Split of `#214`)* | **`PROVED UNCONDITIONAL`** | Peeling $z_1 \in [0, 0.01030^{1/4}]$ via 1D analytic supporting-line Arb B&B (`318` strips across all `17` arbitrary $\mathbb Z_2^3$ flux-split bins!) lifts plain `#214 + #213` (`0` extra op-norm) to **`B_tot <= 0.04145`**, **`B_<200 <= 0.040575`** (vs `0.04030`). |
| **Thm MH1F-1C** *(`Split-E113-1` inside `#214`)* | **`PROVED CONDITIONALLY`** *(on $\|\mathcal R_{\rm known}^{\rm triv}\|_{\rm op} \le \mu_k$; ZERO op-norm on $B_{\rm final}$!)* | Across **100% arbitrary $\mathbb Z_2^3$ flux distributions** (`354–422` 1D Arb strips per row!): **`B_<200 <= 0.05348`** ($\mu_k = 0.030$, `1.33×`), **`0.06463`** (`0.020`, `1.60×`), **`0.06933`** (`0.015`, `1.72×`), **`0.07313`** (`0.010`, `1.81×`), **`0.07653`** (`0.005`, `1.90×`). |
| **Thm MH1F-2** *(Exact Bell-Basis Continuum $\operatorname{Tr}|K_{11}|^{2,4,3}$ & ALL `864` Chairs)* | **`PROVED UNCONDITIONAL`** | Singularity-free Bessel–Chebyshev series ($l \ge 12$ tail $\le 1.120 \times 10^{-16}$) + exact Bell-basis diagonalization + C++17 FLINT Arb 3D B&B (`99,194` boxes, $l \ge 11$ tail $\le 2.378 \times 10^{-11}$, slacks $\ge 7.44 \times 10^{-8} / 5.15 \times 10^{-8}$) certifies $\mathbb E\operatorname{Tr}|K_{11}|^2 \le \mathbf{0.420126}$, $\mathbb E\operatorname{Tr}|K_{11}|^4 \le \mathbf{0.063492}$ (`1.43×` sharper than `0.09107`), $\mathbb E\operatorname{Tr}|K_{11}|^3 \le \mathbf{0.163323}$ (`1.43×` sharper than `0.23445`). Yields **ALL `864` infinite dressed `sq^k × chair` $\le \mathbf{0.032674}$ $D$-units $= \mathbf{0.033786}$ $\lambda$-units (`0.056496` equiv raw charge; `Patch MH1F-3`)** with **ZERO deletions, ZERO splits, ZERO `#214` mod**, plus symmetry-free 3rd-face restoration LB $\ge \mathbf{0.817470}$. |
| **Thm MH1F-3A** *(Zero-Omission ALL `44,712` `sq^k × (n = 8)`)* | **`PROVED UNCONDITIONAL`** | Exact 11-orbit census (`44,712` loops) + 4-staple 1-split $E_{11,4\rm st} \le 0.056558$ + centered square $\|X_p - 2u\|_{\pi_p} \le 0.214034$ + `Patch MH1F-1` (`#215` §4 positive-density shortcut enlargement: $A_{\rm rig} \le 0.092801, B_{\rm rig} \le 0.206550, \text{lin}_{3\rm sq,\rm rig} \le 0.070175$) + $C_{1\rm sp} \le 0.129633, C_{3\rm sp} \le 0.303751$: **0-del $\le 0.038931$ $D$-u (`0.040256` $\lambda$-u)**, **ZERO-`#214`-MOD $\le \mathbf{0.035252}$ $D$-u $= \mathbf{0.036451}$ $\lambda$-u (`0.060953` equiv raw; `Patch MH1F-3`)**, Q-absorbed $\le 0.027086$ $D$-u (`0.028008` $\lambda$-u), pure 2-/1-face residual $\le 0.011553$ $D$-u. |
| **Thm MH1F-3B** *(Zero-Omission ALL `7,647,642` 2-Comp `6×6` Pairs)* | **`PROVED UNCONDITIONAL`** | Exhaustive edge-disjoint contact audit using **strict 2-trace Hölder $4^{2 - k/6}$** (`Patch MH1F-2` & `MH1F-3` synced): `804,168` `sq^k × (rect × rect)` $\le \mathbf{0.005632}$ $D$-u $= \mathbf{0.005824}$ $\lambda$-u (`0.009738` eq-raw); `399,168` nontrivial-flux `sq^k × 6-wind × (rect, L-bent)` $\le \mathbf{0.001126}$ $\lambda$-u (**`4.22 × 10^{-7}`** in `#214` Eq. (7) flux quadrature!); `6,438,528` `(rect × L-bent, L-bent^2)` + `5,778` `6-wind × 6-wind` (`1,890` same-axis neutral + `3,888` diff-axis `j=2`, conservatively placed in neutral) $\implies$ neutral subtotal $\le \mathbf{0.052511}$ $\lambda$-u (`0.087809` eq-raw). |
| **Thm MH1F-4** *(Structural Obstructions on $10 \le |k| \le 198$)* | **`OBSTRUCTION / NO-GO`** | (1) 2-layer matched-pair independence density threshold $c_{\rm crit} \ge \mathbf{0.28183} > 1/4$ (4-coloring rate $\ge \mathbf{1.02300} > 1$); (2) tilted $r = 4$ ($I_X \leftrightarrow J_X$) Cauchy–Schwarz floor $Q_8 \ge \mathbf{0.68277} > Q_{\rm crit} = 0.66847$ ($5u\sqrt{Q_8} \ge \mathbf{1.01064} > 1$); (3) zero-correlation Haar $R = 0$ single-layer floor $Q_5^{\rm Haar} \ge \mathbf{0.46716}$ ($5u\sqrt{Q_5^{\rm Haar}} \ge \mathbf{0.83597}$). Cross-synced with Wave 116 `Obs E116-1/2` and Route C `Obs M3J-1`. |
| **Thm MH1F-5** *(3-Control Acid Test & Lean Cores)* | **`PROVED UNCONDITIONAL`** | **100% REJECTED** in 160-bit Arb: `KT-1` 4D $U(1)$ at $1.020$ ($648 u^4 \ge 27.39 \gg 0.094$), `KT-2` TRUE 4D $O(2)$ at $1.350$ ($648 u^4 \ge 8.16 \gg 0.094$), `MH5B-2` ($0.2\cos\theta + 10\cos 2\theta$, $648 c_2^4 \ge 524.8 \gg 0.00045$). Five Lean 4.28.0 cores `A27-1..A27-5` specified. |

---

## 1. Theorem MH1F-1: Chernoff $k \ge 15$ Tail Kill, Top-Eigenvalue Split of `#214`, and Arbitrary-Flux `Split-E113-1`

### 1.1 Theorem MH1F-1A — Elementary 1-Line Chernoff $k \ge 15$ Kill (`PROVED UNCONDITIONAL`)

**Lemma 1.1 (`A27-1`).** *For every real $r \ge 0$ and every integer $k \ge 1$,*
$$\frac{r^k}{k!} \;\le\; \frac{k^k}{k!\, e^k}\, 9^{-k}\, e^{9r}.$$
*Moreover, the sequence $C_k := \frac{k^k}{k!\, e^k}$ is strictly decreasing in $k \ge 1$, since $C_{k+1}/C_k = (1 + 1/k)^k / e < 1$.*

*Proof.* Set $x := 9r / k \ge 0$. From $x \le e^{x - 1}$ for all $x \in \mathbb R$, raising to the $k$-th power gives $(9r/k)^k \le e^{9r - k}$, hence $r^k \le (k / (9e))^k e^{9r}$. Dividing by $k!$ yields the claim. $\square$

**Application to `#210` Eq. (1):** From OpenAI `#210` ([WILSON_MAGNETIC_DEGREES.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_MAGNETIC_DEGREES.md), `data/wilson_magnetic_degrees.json`), $\log \mathbb E_\nu[e^{9r}] \le M := 22.4914211795$, and at every degree $k \ge 1$ the magnetic Gram norm satisfies $\beta_k \le \mathbb E_\nu[r^k/k!]$ (since $\sum_{|S|=k}\prod_{p \in S} Z_p^2 \le (\sum_p Z_p^2)^k / k! = r^k / k!$), with $d_k^* = \beta_k / 0.97796^2$ and $\|J_k\|_{\rm op} \le H_* d_k^*$ ($H_* = 0.31858$). Evaluating Lemma 1.1 explicitly for $k = 15, 16, 17, 18$ and summing the geometric tail $k \ge 19$ with $C_k \le C_{19}$ ($\sum_{k\ge 19} 9^{-k} = 9^{-18}/8$ and $\sum_{k\ge 19} k\, 9^{-k} = (1377/64)\, 9^{-19}$) certifies in 160-bit pure-`arf` Arb:
- $\sum_{k \ge 15} c_k \le \mathbf{1.0883 \times 10^{-6}}$ (replacing `#210`'s `0.002384` tail by a **`2,190×`** sharper bound; $k \ge 19$ tail $c_{\ge 19} \le \mathbf{1.4813 \times 10^{-10}}$);
- $\|J\|_{\rm op} \le \mathbf{0.02350925}$ (down from `0.025892`);
- $\|\sum_{k \ge 1} k J_k\|_{\rm op} \le \mathbf{0.05796114}$ (down **`-38.0%`** from `0.093702`);
- Total square-degree linear cap across ALL $i \ge 1$: $X_{\max,\rm all} = \sum_{i \ge 1} G_i^* d_i^* \le \mathbf{0.153119}$ (verified using exact `#214` $G_i^*$ for $i \le 18$ and verified $G_k^* \le 5k$ for $k \ge 19$). $\square$

### 1.2 Theorems MH1F-1B & MH1F-1C — Exact 1D Supporting-Line Top-Eigenvalue Split of `#214` Across Arbitrary $\mathbb Z_2^3$ Flux Distributions

In `#214` §2, assuming $U(4; 6^3) \ge 0.01030$ produces $\alpha \in (0, 1]$ such that $R = \alpha P T_\mu^2 P / \ell_0^2 \succeq 0$ has $\operatorname{Tr}(R^2) = \sum_{\text{all } h} z_h^4 = H_{4,\rm full} := \mathbf{0.01030}$ **exactly**, commuting with the $\mathbb Z_2^3$ electric-flux symmetries. Let $b_{\rm nt} := \sum_{j=1}^3 (D_j + B_j/\lambda) \in [0, D_{\rm nt}^{\max} + B/\lambda]$ be the total normalized nontrivial-flux trace outside the known short windings $W_{\rm wind} \le 0.004532$, with $D_{\rm nt}^{\max} = 0.000454$ (`#214` §4) and $B = B_0 + B_1 + B_2 + B_3$ the total uncentered remainder across all 8 flux sectors.

1. **Exact Arbitrary-Flux-Split Decomposition:** By `#214` Eq. (7) ($S_3$ axis-permutation equality of traces within each $j$-odd-axis class), maximizing the convex quadratic $(W_{\rm wind} + b_1)^2/3 + b_2^2/3 + b_3^2$ over the simplex $\{b_1 + b_2 + b_3 = b_{\rm nt},\, b_j \ge 0\}$ attains its exact maximum at one of the vertices $(b_{\rm nt}, 0, 0)$ or $(0, 0, b_{\rm nt})$:
   $$S_{\rm nt} \;:=\; \sum_{h \in \text{nontriv}} z_h^4 \;\le\; S_{\rm nt}^{\max}(b_{\rm nt}) \;:=\; \frac{W_{\rm wind}^2}{3} + \max\!\left(\frac{2 W_{\rm wind}\, b_{\rm nt} + b_{\rm nt}^2}{3},\; b_{\rm nt}^2\right).$$
   Meanwhile the trivial-sector eigenvalues $z_1 \ge z_2 \ge \dots \ge 0$ satisfy **both** $H_{4,\rm full} - S_{\rm nt}^{\max}(b_{\rm nt}) \le \sum_{h \in \text{triv}} z_h^4 \le H_{4,\rm full}$ (so $z_1 \in [0, H_{\rm full}]$ with $H_{\rm full} := 0.01030^{1/4} < H_* = 0.31858$, and $z_m \le Z_2(z_1) := \min(z_1, (H_{4,\rm full} - z_1^4)^{1/4})$ for every $m \ge 2$) **and** $R_{\rm triv} \le R_{\rm tot} - b_{\rm nt}$ (where $R_{\rm tot} = C_{\rm res} + B/\lambda$, $C_{\rm res} \le 0.03923653$), with top-eigenvalue cap
   $$r_1 \;\le\; r_{1,\rm cap}^{\rm triv} \;:=\; \min\!\left(R_{\rm triv},\; \mu_k + \frac{B}{\lambda} - (b_{\rm nt} - D_{\rm nt}^{\max})_+\right)$$
   whenever $\|\mathcal R_{\rm known}^{\rm triv}\|_{\rm op} \le \mu_k$ (**zero** operator-norm assumption on $B_{\rm final}$; setting $\mu_k = C_{\rm res}$ gives the completely unconditional Theorem MH1F-1B).

2. **Exact Global Supporting-Line Reduction over $q_1 \in [0, D_2]$ (`A27-5`):** Define $s_i := (G_i^{*,\rm hi} / (i 2^{i-1}))^{\rm up}$ (verified strictly decreasing for $i = 1, \dots, 15$). Then for every $k \in \{0, \dots, 14\}$ and every feasible $(y_i)$ with $0 \le y_i \le d_i^*$ and $\sum i 2^{i-1} y_i \le u$,
   $$\sum_{i \ge 1} G_i^* y_i \;\le\; B_k + s_{k+1} u, \qquad B_k \;:=\; \sum_{i=1}^k (G_i^{*,\rm hi} - s_{k+1} i 2^{i-1})_+ d_i^{*,\rm hi}$$
   (plus $(B_{15}, s_{16}) = (X_{\max,\rm all}, 0)$). On any $z_1$-strip $[z_{\rm lo}, z_{\rm hi}]$, $r_1 \ge z_{\rm lo}(z_{\rm lo} - B_k - s_{k+1} q_1/z_{\rm lo})_+$ globally, yielding an analytic lower cutoff $q_{\rm crit}^{\rm lb}$ where $q_1 < q_{\rm crit}^{\rm lb} \implies r_1 > r_{1,\rm cap}^{\rm triv}$. On each subinterval $[p_a, p_b]$ of the finite breakpoint partition of $[q_{\rm crit}^{\rm lb}, D_2]$, for any certified `#214` Eq. (5) tail pair $(a_2, M)$ on $[0, Z_2(z_{\rm lo})]$, the upper bound $z_{\rm hi}^4 + a_2(D_2 - q_1) + M \max(0, R_{\rm triv} - z_{\rm lo}(z_{\rm lo} - B_k - s_{k+1} q_1/z_{\rm lo}))$ is **convex** on $[p_a, p_b]$ and hence maximized at $\{p_a, p_b\}$. Subdividing $b_{\rm nt} \in [0, D_{\rm nt}^{\max} + B/\lambda]$ into `17` Arb bins (`[0, D_nt_max]` plus `16` equal bins on `[D_nt_max, D_nt_max + B/lam]`) certifies every row below across **100% arbitrary $\mathbb Z_2^3$ flux distributions**:

| Mode | Known Op-Norm Cap $\mu_k \ge \|\mathcal R_{\rm known}^{\rm triv}\|_{\rm op}$ | Op-Norm on $B_{\rm final}$? | Certified $B_{\rm tot}$ | Certified $B_{\rm final}(|k|<200)$ | Gain vs `#214` (`0.04030`) | 1D Arb Strips (all 17 flux bins) | Status |
|---|---:|:---:|---:|---:|---:|---:|---|
| **`plain_214_top_split`** (Thm 1B) | `0.03924` *(trivial $= C_{\rm res}$)* | **NONE** | **`0.04145`** | **`0.040575`** | `1.007×` | `318` | **`PROVED UNCONDITIONAL`** |
| `split_E113_mu030` (Thm 1C) | `0.03000` | **NONE** | **`0.05435`** | **`0.053475`** | **`1.33×`** | `354` | **`PROVED CONDITIONALLY`** |
| `split_E113_mu025` (Thm 1C) | `0.02500` | **NONE** | **`0.06020`** | **`0.059325`** | **`1.47×`** | `364` | **`PROVED CONDITIONALLY`** |
| `split_E113_mu020` (Thm 1C) | `0.02000` | **NONE** | **`0.06550`** | **`0.064625`** | **`1.60×`** | `392` | **`PROVED CONDITIONALLY`** |
| `split_E113_mu015` (Thm 1C) | `0.01500` | **NONE** | **`0.07020`** | **`0.069325`** | **`1.72×`** | `402` | **`PROVED CONDITIONALLY`** |
| `split_E113_mu010` (Thm 1C) | `0.01000` | **NONE** | **`0.07400`** | **`0.073125`** | **`1.81×`** | `390` | **`PROVED CONDITIONALLY`** |
| `split_E113_mu005` (Thm 1C) | `0.00500` | **NONE** | **`0.07740`** | **`0.076525`** | **`1.90×`** | `422` | **`PROVED CONDITIONALLY`** |

*(Exact comparison with Agent 5 Wave 118 `Theorem E118-1`: our `Thm MH1F-1C` keeps $\mathcal B_4 + \mathcal B_8$ in $r_h$ and bounds only its operator norm $\mu_k$, achieving `0.0535–0.0765`; Wave 118 `Thm E118-1` goes even further by moving $\mathcal B^{(0)}$ directly into the cubic variable $X$, lifting `#214` to `0.0942–0.1034` and `#215` to `0.0657–0.0995`!)*

---

## 2. Theorem MH1F-2: Singularity-Free Bessel–Chebyshev Bell-Basis Continuum $\operatorname{Tr}|K_{11}|^{2,4,3}$ & ALL `864` Infinite Dressed `sq^k × Chair` (`PROVED UNCONDITIONAL`)

### 2.1 Lemma MH1F-2.1 — Singularity-Free Bessel–Chebyshev Series & Exact Bell-Basis Diagonalization (`A27-2`, `A27-3`)

For two $SU(2)$ links $x, y \in S^3 \subset \mathbb R^4$ coupled by $e^{b(A\cdot x + B\cdot y + x\cdot y)}$ (where $A, B \in \mathbb R^4$ are the 4-staple exterior fields with $|A|, |B| \le 4$), let $a = |A|, b_0 = |B|, c = \cos\theta_{AB} \in [-1, 1]$, $y = a^2, z = b_0^2, x_0 = a b_0 c$. Expanding $e^{b x\cdot y}$ in $SU(2)$ characters gives the exact entire normalization function:
$$Z(A, B) \;=\; \frac{2 I_1(b)}{b}\, F(x_0, y, z), \qquad F(x_0, y, z) \;=\; \sum_{l=0}^{\infty} (l+1)\, c_l(b)\, \left(\frac{b}{2}\right)^{2l} g_l(y)\, g_l(z)\, (a b_0)^l U_l(c),$$
where $g_l(y) := \sum_{k=0}^\infty \frac{(b^2 y / 4)^k}{k!(l+k+1)!}$ is entire, strictly positive, strictly increasing in $y \ge 0$, satisfies $\frac{d}{dy} g_l(y) = \frac{b^2}{4} g_{l+1}(y)$, and has zero $0/0$ singularities at $a = 0$ or $b_0 = 0$. The 1st-order covariance matrix $M_{ij} = \mathbb E[x_i y_j \mid A, B] = \frac{1}{b^2 F}\frac{\partial^2 F}{\partial A_i \partial B_j}$ in the orthonormal frame $A = (a, 0, 0, 0), B = (b_0 c, b_0 \sqrt{1 - c^2}, 0, 0)$ has a $2 \times 2$ block $\begin{pmatrix} p & q \\ r & s \end{pmatrix}$ on $\{0, 1\}$ and $M_{22} = M_{33} = m$ on $\{2, 3\}$.

**Exact Bell-Basis Diagonalization (`A27-2`):** Write $K_{11} = \mathbb E[D_1(x) \otimes D_1(y) \mid A, B] = \sum_{i,j=0}^3 M_{ij}(E_i \otimes E_j)$ ($E_0 = I, E_k = i\sigma_k$). In the Bell basis $\{v_1, v_3, v_2, v_4\} = \frac{1}{\sqrt 2}\{|00\rangle+|11\rangle, |01\rangle+|10\rangle, |00\rangle-|11\rangle, |01\rangle-|10\rangle\}$, $K_{11}$ block-diagonalizes **identically** into two $2 \times 2$ blocks:
$$K_A \;=\; \begin{pmatrix} p - s & i(q + r) \\ i(q + r) & p - s \end{pmatrix}, \qquad K_B \;=\; \begin{pmatrix} p + s - 2m & i(q - r) \\ i(q - r) & p + s + 2m \end{pmatrix}.$$
Setting $s_A^2 := (p - s)^2 + (q + r)^2$, $u_1 := p + s - 2m$, $u_2 := p + s + 2m$, $v^2 := (q - r)^2$, $b_{11} := u_1^2 + v^2$, $b_{22} := u_2^2 + v^2$, every factor of $\sqrt{1 - c^2}$ appears **exclusively squared** via $1 - c^2$, yielding exact **square-root-free, complex-free** closed forms:
$$\operatorname{Tr}(K_{11}^* K_{11}) \;=\; 2 s_A^2 + b_{11} + b_{22}, \qquad \operatorname{Tr}\!\big((K_{11}^* K_{11})^2\big) \;=\; 2 s_A^4 + b_{11}^2 + b_{22}^2 + 2 v^2 (u_2 - u_1)^2.$$

### 2.2 Lemma MH1F-2.2 — Certified 3D Continuum Global Majorants & Sharp $\mathbb E\operatorname{Tr}|K_{11}|^{2,4,3}$ (`PROVED UNCONDITIONAL`)

Dividing numerator and denominator of $M_{ij}$ by $g_0(y) g_0(z)$ replaces $g_l(y)$ with $r_l(y) := g_l(y) / g_0(y)$ (certified strictly decreasing on $y \in [0, 16]$ for $l = 1, \dots, 12$ via 128 Arb subintervals of $g_{l+1} g_0 - g_l g_1 < 0$). Using 1st-order forward-mode `Jet3` centered arithmetic and Chebyshev derivative bounds $|U_l^{(r)}(c)| \le U_l^{(r)}(1)$, our C++17 FLINT 3.6.0 Arb binary [`mh1f_bell_3d_arb.cpp`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mh1f_bell_3d_arb.cpp) (`-O3 -std=c++17 -Wall -Wextra -Werror`, `LCUT = 10`, rigorous $l \ge 11$ value + partial-derivative tail $\le \mathbf{2.3777 \times 10^{-11}}$; Python cross-check at $l \ge 12$ tail $\le 1.120 \times 10^{-16}$) exhaustively certifies across **`99,194`** 3D continuum boxes covering 100% of $0 \le a \le b_0 \le 4, c \in [-1, 1]$ (with exact $a \leftrightarrow b_0$ symmetry) that:
$$\operatorname{Tr}|K_{11}|^2 \;\le\; P_2(A, B) := 0.0630 + 0.0200(|A|^2 + |B|^2) + 0.0008 |A|^2 |B|^2 + 0.0220 A \cdot B \qquad (\text{min slack } \ge 7.44 \times 10^{-8}),$$
$$\operatorname{Tr}|K_{11}|^4 \;\le\; P_4(A, B) := 0.0078 + 0.0009 |A|^2 |B|^2 + 0.0040 A \cdot B \qquad (\text{min slack } \ge 5.15 \times 10^{-8}).$$
Both majorants are globally nonnegative on all of $\mathbb R^4 \times \mathbb R^4$ since $4 q_0 q_2 \ge ((q_3 - 2 q_1)_+)^2$. Plugging `#207` line 86's certified dressed 4-staple moments $(s_4, h_4, z_4) = (6.38034, 49.25109, 2.84142)$ and Cauchy–Schwarz on singular values (`A27-3`: $\operatorname{Tr}|K|^3 \le \sqrt{\operatorname{Tr}|K|^2 \operatorname{Tr}|K|^4}$) yields:
$$\mathbb E\operatorname{Tr}|K_{11}|^2 \;\le\; \mathbf{0.420126}, \qquad \mathbb E\operatorname{Tr}|K_{11}|^4 \;\le\; \mathbf{0.063492} \;\;(\mathbf{1.434\times}\text{ sharper than } 4^{1/3} S_6^{2/3} = 0.091072),$$
$$\mathbb E\operatorname{Tr}|K_{11}|^3 \;\le\; \sqrt{\mathbb E\operatorname{Tr}|K_{11}|^2 \cdot \mathbb E\operatorname{Tr}|K_{11}|^4} \;\le\; \mathbf{0.163323} \;\;(\mathbf{1.436\times}\text{ sharper than } 2\sqrt{S_6} = 0.234453).$$

### 2.3 Theorem MH1F-2 — Zero-Mod Bound on ALL `864` Infinite Dressed `sq^k × Chair` + 3rd-Face Restoration LB (`PROVED UNCONDITIONAL`)

1. **Zero-Deletion, Zero-Split, Zero-`#214`-Mod Bound on ALL `864` Chairs (`Patch MH1F-3` Unit-Corrected per `#220`):** On every 6-link Petrie ("chair") hexagon $\gamma$ on a unit 3-cube $[0,1]^3$, its three alternating edges $\{b_1, b_3, b_5\}$ share **zero** spatial plaquettes pairwise (verified explicitly on `chair_edges`), and in the dressed subset expansion (`#207` Eq. (4)) no extra factor $1 + w X_f Y_f$ touches any link of $\gamma$. Conditioning on all links outside $\{b_1, b_3, b_5\}$ and applying Schatten-3 Hölder + ordinary Hölder over the 3 independent 4-staple matched pairs gives $\mathbb E_{\pi_\gamma}[\chi_\gamma(X)\chi_\gamma(Y)] \le \mathbb E\operatorname{Tr}|K_{11}|^3 \le 0.163323$. Summing all `864` chairs with all compatible `sq^k` products using `#220` Eq. (1) ($T_\gamma/D \le T/D \le 1.080704$ gives **$D$-units**, dividing by $\lambda/D \ge 0.967086$ gives **$\lambda$-units**, multiplying by $\lambda_{\rm lb} = 1.67219$ gives equivalent charge against a raw $B_{\rm raw}/1.67219$ test):
   $$\text{ALL } 864 \text{ infinite dressed } \texttt{sq}^k \times \texttt{chair}:\quad \frac{B_{\rm chair}}{D} \le \mathbf{0.032674},\quad \frac{B_{\rm chair}}{\lambda} \le \mathbf{0.033786}\quad (\mathbf{0.056496}\text{ equiv raw charge}).$$
2. **Symmetry-Free 3rd-Face Restoration Lower Bound (for Cube-Corner 3-Face Deletion):** For any 3-face deletion $\{p_1, p_2, p_3\}$ around a cube corner (where $p_1, p_2$ share a coordinate direction giving $T^-_{p_1, p_2} \le T/c^2$, while $p_3$ is orthogonal to $p_1 \cap p_2$), restoring $p_3$ directly via the exact character expansion $v(X)v(Y)(1+wXY) = \sum_{j,k\ge 0} g_{jk}\chi_j(X)\chi_k(Y)$ with 512-interval Arb $\sup_{x \in (0, 16]} c_1(b\sqrt x)^4 / x \le 0.012380$, `#211` moments $(M_{11}, M_{12}, M_{22}, W_3)$, and time-partner conditioning $|\mathbb E[\chi_j(X)\chi_k(Y)]| \le (j+1)(k+1) c_{\max(j,k)}(4b)^4$ certifies with **zero spatial-reflection symmetry**:
   $$\mathbb E_{\pi^-}[v(X_{p_3})v(Y_{p_3})(1 + w X_{p_3} Y_{p_3})] \;\ge\; \mathbf{0.817470}.$$

---

## 3. Theorem MH1F-3: Zero-Omission Demolition of ALL `44,712` `sq^k × (n = 8)` & ALL `7,647,642` 2-Component `6×6` Pairs (`PROVED UNCONDITIONAL`)

### 3.1 Theorem MH1F-3A — Exhaustive 11-Orbit Bound on ALL `44,712` Infinite Dressed `sq^k × (n = 8)`

Exhaustive DFS from a canonical oriented edge on $6^3$ enumerates all $552 \times 81 = \mathbf{44,712}$ simple contractible 8-link cycles. Every cycle is bounded via the tighter of:
1. **Strict $k \le 6$ Max-Degree-$\le 1$ 0-Deletion Matching** using our newly certified 4-staple 1-split constant $E_{11, 4\rm st} \le \mathbf{0.056558}$ (extending `#211`'s $|A| c_1(b(|A|+1)) \le 0.20|A|^2 + 0.35$ across ALL $0 \le |A| \le 4$ on `4,096` Arb intervals with min slack $+2.93 \times 10^{-4}$, shift-5 chi-square tail $\le 6.647 \times 10^{-5}$) and our new Theorem MH1F-2 constants $\mathbb E\operatorname{Tr}|K_{11}|^{3,4}$ for $(k, n_0, n_1) \in \{(3,3,0), (4,4,0)\}$;
2. **Exact 2-Face Cycle Identity (`A27-4`)** on pairs of disjoint 3-edge faces $(p_1, p_2)$ with middle square $p_{\rm mid} = C \triangle p_1 \triangle p_2$ and 6-link reductions $C^{p_1}, C^{p_2} \in \{\text{rect}, \text{L-bent}\}$:
   $$\chi_C \;=\; B_{C; p_1, p_2} + u(B_{C^{p_1}} + B_{C^{p_2}}) + u^2(X_{p_1} + X_{p_2} + X_{p_{\rm mid}}) - 4u^3.$$
   We certify:
   - Single-square centered norm $\|X_p - 2u\|_{\pi_p} \le \mathbf{0.214034}$;
   - **Exact Positive-Density Shortcut Enlargement (`Patch MH1F-1`, Wave 121 Red-Team Sync):** Because the shortcut links $g_1 = p_1 \cap p_{\rm mid}$ and $g_2 = p_2 \cap p_{\rm mid}$ do not lie on $C$, at most ONE edge-disjoint square $q \in I_C \setminus I_{C^{p_i}}$ ($\le 2$ choices) touches $g_i$. Rather than pulling $1 + w X_q Y_q$ out of a signed two-slice expectation (invalid in general), `#215` §4 + `Upgrade E117-1`'s nonnegative squared-norm enlargement over the strictly positive density $\prod_{r \in I_{C^{p_i}}}(1 + w X_r(X) X_r(Y)) > 0$ yields exact 160-bit Arb fixed-shortcut constants $A_{\rm rig} \le \mathbf{0.092801}$, $B_{\rm rig} \le \mathbf{0.206550}$, $\|X_{p_i} - 2u\|_{\pi_C} \le \mathbf{0.224243}$, $\|X_{p_{\rm mid}} - 2u\|_{\pi_C} \le \mathbf{0.235037}$, and unprojected 3-square linear norm $\text{lin}_{3\rm sq,\rm rig} \le \mathbf{0.070175}$ (while $B_{C; p_1, p_2}$ integrates only over $e_1 \cup e_2 \subset C$ and needs **no** factor!);
   - Mixed-split path constants $C_{1\rm sp} \le \mathbf{0.129633}$ (1 split + 2 unsplit) and $C_{3\rm sp} \le \mathbf{0.303751}$ (3 splits).

**Certified Totals Across ALL `44,712` Infinite Dressed `sq^k × (n = 8)` (`Patch MH1F-1` & `Patch MH1F-3` Synced):**
- Pure 0-deletion (zero `#214` mod, using our new Bell-basis $\mathbb E\operatorname{Tr}|K|^{3,4}$): **`0.038931` $D$-units = `0.040256` $\lambda$-units (`0.067316` equiv raw charge)**;
- Combined `0-del` (`35,640`) + `2-del` (`9,072`, **ZERO `#214` modification**, `Patch MH1F-1` & `MH1F-3` synced): **`0.035252` $D$-units = `0.036451` $\lambda$-units (`0.060953` equiv raw charge)**;
- With $\text{lin}_{3\rm sq,\rm rig}$ absorbed into `#214`'s enlarged square family $Q$: **`0.027086` $D$-units = `0.028008` $\lambda$-units (`0.046835` equiv raw charge)**;
- Pure 2-face / 1-face residual diagnostic ($B_{C;p_1,p_2}$): **`0.011553` $D$-units = `0.011946` $\lambda$-units**.

*(Unit Retraction per OpenAI `#220` [`WILSON_DRESSED_UNITS.md`]: In true $\lambda$-units, `864` chairs (`0.033786`) + `44,712` octagons (`0.036451`) sum to **`0.070237` $\lambda$-units (`0.117449` equiv raw charge)**; the earlier comparison of `0.067926` $D$-units against raw allowances `0.069325` and `0.094164` was a $D$-vs-raw unit error and is cleanly retracted!)*

### 3.2 Theorem MH1F-3B — Zero-Omission Exhaustive Contact Audit of ALL `7,647,642` Edge-Disjoint 2-Component `6×6` Pairs (`PROVED UNCONDITIONAL`)

For every edge-disjoint unordered pair $\{A, B\}$ of 6-link polygons from $\{\text{rect } (1296),\, \text{L-bent } (2592),\, \text{6-wind } (108)\}$ on $6^3$, selecting $k = k_1 + k_2 \le 6$ max-degree-$\le 1$ links ($n_0$ isolated, $n_1$ in shared-plaquette pairs) yields the **strict 2-trace Hölder** bound:
$$\mathbb E_{\pi_{A \cup B}}\big[|\chi_A(X)\chi_A(Y)\chi_B(X)\chi_B(Y)|\big] \;\le\; 4^{2 - k/6}\, S_{6, 4\rm st}^{n_0 / 6}\, E_{11, 4\rm st}^{n_1 / 6}$$
(since each trace factor incurs $4^{1 - k_a/6}$ from $\|K\|_{S_{k_a}}^6 \le 4^{6/k_a - 1}\operatorname{Tr}|K|^6$, avoiding any 1-trace $4^{1 - k/6}$ undercount!). Exhaustive contact enumeration in 160-bit Arb certifies:

| 2-Component `6×6` Family (all `sq^k`-dressed) | Exact Edge-Disjoint Pairs | $\mathbb Z_2^3$ Flux Sector | Certified $D$-Units UB | Certified $\lambda$-Units UB | Equiv Raw Charge |
|---|---:|:---:|---:|---:|---:|
| **`rect × rect`** | `804,168` | Trivial `(0,0,0)` | **`0.005632`** | **`0.005824`** | `0.009738` |
| `rect × L-bent` | `3,208,896` | Trivial `(0,0,0)` | `0.022495` | `0.023261` | `0.038896` |
| `L-bent × L-bent` | `3,229,632` | Trivial `(0,0,0)` | `0.022640` | `0.023411` | `0.039147` |
| `6-wind × 6-wind` (`Patch MH1F-2`: `1,890` same-axis neutral + `3,888` diff-axis `j=2`) | `5,778` | Neutral (cons.) | `0.000016` | `0.000016` | `0.000027` |
| **Subtotal Neutral (incl. all `6-wind × 6-wind`)** | **`7,248,474`** | **Trivial** | **`0.050783`** | **`0.052511`** | **`0.087809`** |
| `6-wind × rect` | `134,784` | Nontrivial (1 odd axis) | `0.000368` | `0.000380` | `0.000636` |
| `6-wind × L-bent` | `264,384` | Nontrivial (1 odd axis) | `0.000721` | `0.000745` | `0.001247` |
| **Subtotal Nontrivial-Flux `6-wind × (rect, L-bent)`** | **`399,168`** | **Nontrivial** | **`0.001089`** | **`0.001126`** | **`4.22 × 10^{-7}`** in `#214` Eq. (7) quadrature! |

---

## 4. Theorem MH1F-4: Exact Quantitative Obstructions on the Remaining Finite Window $10 \le |k| \le 198$ (`OBSTRUCTION / NO-GO`)

Why has no frozen-exterior single-link or 2-layer matched-pair bound yet closed the remaining finite window $14 \le |k| \le 198$ on Pure Wilson $b_W = 1.020$? We certify three sharp barriers in 160-bit pure-`arf` Arb (fully corroborating Agent 5 Wave 116 `Obs E116-1/2` and Route C `MH3J` `Obs M3J-1`):

1. **Critical 2-Layer Matched-Pair Independence Density ($c_{\rm crit} > 1/4$):** On a general 3D simple cycle of length $n$, a greedy plaquette-disjoint link selection (4-coloring of the spatial-coplanarity graph) guarantees only density $c = 1/4$. To beat the 3D non-backtracking growth rate $5 u(1.020) = 1.223075$ using $S_{6,4\rm st} = 0.013742$, we require $5 u (S_{6,4\rm st}^{1/6})^c < 1 \iff c > c_{\rm crit}$, certified in 160-bit Arb as:
   $$c_{\rm crit} \;\ge\; \mathbf{0.281828} \;>\; \frac{1}{4}, \qquad 5 u \cdot S_{6,4\rm st}^{1/24} \;\ge\; \mathbf{1.023004} \;>\; 1.$$
2. **Tilted $r = 4$ ($I_X \leftrightarrow J_X$) Cauchy–Schwarz Obstruction:** Under 1-layer Cauchy–Schwarz with tilt $\delta b = 4 w / (1 - 4w)$ and $b_{\rm eff} = b + \delta b$, the self-consistent fixed point $u(b_{\rm eff}\sqrt{(1+4v)^2 + 4(1-v^2)}) \le v$ forces $v > 0.663$, which certifies:
   $$Q_8 \;\ge\; \mathbf{0.682766} \;>\; Q_{\rm crit} = \frac{1}{(5u)^2} = 0.668472, \qquad 5 u \sqrt{Q_8} \;\ge\; \mathbf{1.010635} \;>\; 1.$$
3. **Zero-Correlation Haar ($R = 0$) Single-Layer Floor:** Even for 5 completely independent Haar-random staples on $S^3$ ($\mathbb E|H|^2 = 5$, $\mathbb E|H|^4 = 35$), certifying the strict quadratic lower bound $u(b\sqrt x)^5 \ge -0.0193 + 0.0095 x - 0.00017 x^2$ across `1,024` Arb subintervals of $[0, 25]$ proves:
   $$\mathbb E_{\rm Haar}[u(b|H|)^5] \;\ge\; \mathbf{0.02225}, \qquad Q_5^{\rm Haar} \;\ge\; \mathbf{0.467160}, \qquad 5 u \sqrt{Q_5^{\rm Haar}} \;\ge\; \mathbf{0.835971}.$$
   *(Once physical staple correlation $R > 0$ is included, frozen-exterior single-link $w$ sits at $\approx 0.1955$, whereas Agent 5 Wave 116 `Obs E116-2` proves single-cycle $|k| \ge 10 \le 0.015$ requires $w \le 0.15224$ and square-peeled `#213` requires $w \le 0.12310$! Also per `Obs E116-1`, we strictly avoided naive $m = 4$ removal in `#213` Eq. (3) since it undercounts 1-vertex-touching pairs.)*

**Exact Strategic Conclusion (`OPEN TARGET`):** Closing `14 <= |k| <= 198` on Pure Wilson $b_W = 1.020$ requires breaking past frozen-exterior single-link decoupling — either via (i) **non-frozen multi-link / plaquette-block equilibrium contraction** (reducing per-link weight from $0.1955$ to $\le 0.123\text{–}0.152$), (ii) **activating Wave 118 `Theorem E118-1`** (proving the single-slice magnetic Gram bound $d_{\mathcal B^{(0)}}^* \le 0.005$ and $\tau_{\ge 1} \le 0.004$ to open `0.094–0.100` of room), or (iii) **slightly lowering the target coupling to $b_W = 1.012\text{–}1.015$** (still strictly above $b_c^{U(1)} = 1.0111$, where `#213` `tail[200]` drops `3.36×` and $5u$ drops toward `1.21`!).

---

## 5. Theorem MH1F-5: Mandatory 3-Control Acid Test & Lean 4.28.0 Cores `A27-1..A27-5` (`PROVED UNCONDITIONAL`)

### 5.1 Mandatory 3-Control Acid Test (160-Bit Pure-`arf` FLINT Arb)

| Control | Parameters | Certified 160-Bit Arb Lower Bound | `#214` Budget | Verdict |
|---|---|---:|---:|:---:|
| **`KT-1`** *(4D $U(1)$ Wilson, Coulomb phase)* | $b = 1.020 > b_c^{U(1)} = 1.0111$ | $u_{U(1)} \ge 0.453432 \implies 648 u^4 \ge \mathbf{27.3920}$ | `0.0937` | **100% REJECTED (`292×`)** |
| **`KT-2`** *(TRUE 4D $O(2) = U(1) \rtimes \mathbb Z_2$ Wilson)* | $b = 1.350$ (Coulomb phase) | $u_{O(2)} \ge 0.334991 \implies 648 u^4 \ge \mathbf{8.1604}$ | `0.0937` | **100% REJECTED (`87×`)** |
| **`MH5B-2`** *(Non-monotonic $0.2\cos\theta + 10\cos 2\theta$)* | Exact Bessel convolution + $|n| \ge 11$ tail $\le 10^{-32}$ | $c_1 \le 0.192369,\, c_2 \ge 0.948652 \implies 648 c_2^4 \ge \mathbf{524.81}$ | `0.000454` | **100% REJECTED (`1.16 × 10^6×`)** |

### 5.2 Five Lean 4.28.0 Scalar / Algebraic Cores (`A27-1..A27-5`) for Agent 6

1. **`A27-1` (1-Line Elementary Chernoff Bound):** $\forall r \ge 0,\, k \in \mathbb N_{\ge 1},\; r^k / k! \le (k^k / (k!\, e^k))\, 9^{-k}\, e^{9r}$, and $C_{k+1} < C_k$ via $(1 + 1/k)^k < e$.
2. **`A27-2` (Exact Bell-Basis Trace Identities for $K_{11}$):** For any real $(p, q, r, s, m)$ and $K = p(E_0\otimes E_0) + q(E_0\otimes E_1) + r(E_1\otimes E_0) + s(E_1\otimes E_1) + m(E_2\otimes E_2 + E_3\otimes E_3)$ ($E_0 = I_2, E_k = i\sigma_k$), $\operatorname{Tr}(K^* K) = 2 s_A^2 + b_{11} + b_{22}$ and $\operatorname{Tr}((K^* K)^2) = 2 s_A^4 + b_{11}^2 + b_{22}^2 + 2 v^2 (u_2 - u_1)^2$ identically as a polynomial identity in $\mathbb R[p, q, r, s, m]$.
3. **`A27-3` (Schatten-3 Cauchy–Schwarz):** For any $s_1, \dots, s_n \ge 0$, $(\sum_i s_i^3)^2 \le (\sum_i s_i^2)(\sum_i s_i^4)$.
4. **`A27-4` (2-Face Cycle Identity for `n = 8`):** For any $2 \times 2$ matrices $W_1, W_2, A, B$ and scalar $u \in \mathbb R$,
   $$\operatorname{Tr}(W_1 A W_2 B) = \operatorname{Tr}\big((W_1 - uI)A(W_2 - uI)B\big) + u\big(B_{1} + B_{2}\big) + u^2(\operatorname{Tr} W_1 + \operatorname{Tr} W_2 + \operatorname{Tr}(AB)) - 4u^3$$
   where $B_1 = \operatorname{Tr}(A W_2 B) - u(\operatorname{Tr} W_2 + \operatorname{Tr}(AB)) + 2u^2$ and $B_2 = \operatorname{Tr}(W_1 A B) - u(\operatorname{Tr} W_1 + \operatorname{Tr}(AB)) + 2u^2$.
5. **`A27-5` (Supporting-Line Top-Eigenvalue Contradiction):** For $z_1 \in [z_{\rm lo}, z_{\rm hi}]$, global supporting line $X_1 \le B_k + s_{k+1} q_1/z_{\rm lo}$, and convex endpoint evaluation on $[p_a, p_b]$ with certified `#214` Eq. (5) tail parameters $(a_2, M) \ge 0$ on $[0, Z_2]$, $\max(L(p_a), L(p_b)) < H_{4,\rm tgt} \implies \sum_{h \in \text{triv}} z_h^4 < H_{4,\rm tgt}$.

---

## 6. Exact Reproduction Command

```bash
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
  python3 -B /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mechanism_hunt1f_b_left_closure.py
```
Compiles `mh1f_bell_3d_arb.cpp` cleanly under `g++ -O3 -std=c++17 -Wall -Wextra -Werror`, verifies all 5 blocks in 160-bit pure-`arf` FLINT Arb, and writes [`mech1f_result.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mech1f_result.json) (`EXIT 0` in `69.52 s`).
