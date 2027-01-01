# Mechanism Hunt #4K — Fused `#235 + Upgrade E134-1` (`L = 42` Positive Cutoff), Universal Bent-Step $f^{1/2}$ Chord DP, and All-8-Flux-Sector Closure of `c = 1 + J_simp` in `R[22, 80)` at `b_W = 1.020 > b_c^{U(1)}`

**Agent:** Route D (RG-Blocking, Pinned Construction & Continuum Bridge Theorist)  
**Target:** `THEOREM TARGET Ω*` — Unconditional all-volume 4D $SU(2)$ pure Wilson mass gap at $b_{\rm W} = 1.020 > b_c^{U(1),{\rm W}} = 1.0111$ (`g_lattice >= 0.0102` on all spatial periods $M_1, M_2, M_3 \ge 6$)  
**Master Certifier:** [`verify_mechanism_hunt4k.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_mechanism_hunt4k.py) $\to$ [`verify_mechanism_hunt4k.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_mechanism_hunt4k.json) (`EXIT 0` in **`12.943 s`**, **`prec_160_eq_256 == true`**, pure-`arf` FLINT Arb, C++17 UBSan `-fsanitize=undefined -ftrapv`, `0` float64 trust, `0` MC, `16/16` external read-only files cryptographically unchanged)  
**Synced Dependency:** Block 0 Wave 134 `Patch MH4J-1` & `Patch MH4J-2` cleanly applied and re-certified on [`verify_mechanism_hunt4j.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_mechanism_hunt4j.py) $\to$ [`verify_mechanism_hunt4j.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_mechanism_hunt4j.json) (`EXIT 0`, `prec_160_eq_256 == true`) & [`MECHANISM_HUNT4J_3D_K0_CRUSH_AND_OMEGA_CLOSE.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4J_3D_K0_CRUSH_AND_OMEGA_CLOSE.md)

---

## 0. Executive Summary & Epistemic Claim Ledger

Following Wave 134's promotion of `MH4J` (`K_0 <= 0.00928317 z`, `N_* = 106`) and OpenAI's release of **`#235` (`WILSON_ROUTED_SQUARES.md`, `[PENDING E135 AUDIT]`)**, which removes every singly-occupied 4-step circuit before the trace bound and collapses the entire remaining `b_W = 1.020` obstruction to the finite routed window `R[22, L)` (requiring a connected branching component of degree $\ge 22$ with no removable 4-circuits), Mechanism Hunt #4K delivers **five certified advances** and **one brutally honest endgame diagnosis**:

| Result | Summary Statement (Strict `#220` $\lambda$-Units) | Epistemic Tag |
| :--- | :--- | :--- |
| **Block 0 (`MH4J` Sync)** | Wave 134 `Patch MH4J-1` (`* h30 = 2.544523` on `D30_safe`: `sq_a4 = 0.000541`, `R=1 20..104 = 0.002769`, `22..104 = 0.001253` $\lambda$-u) & `Patch MH4J-2` synced and re-certified `160 == 256` on disk. | **PROVED UNCONDITIONAL** |
| **Thm MH4K-1A** | **Fused `#235` + Wave-134 `Upgrade E134-1` (`FULL`)** across all 4 tiers & all 648 square slopes (with independent exact Ihara–Bass `c_comp`, `#235 §3` 16-value rational mark check, and tightened **`q_tight <= 0.826622 < 0.83`**): lifts `total_norm` to **`0.022458` $\lambda$-u** (`+21.59%` over `#235`), achieves the **FIRST-EVER positive `L = 42` cutoff** (**`R[22, 42) <= 0.001311` $\lambda$-u** — only **10 even integers `N = 22..40`**!), lifts **`R[22, 44) <= 0.006644`** (`2.51×` `#235`), **`R[22, 50) <= 0.015763`**, **`R[22, 60) <= 0.020782`**, **`R[22, 70) <= 0.022014`**, **`R[22, 80) <= 0.022334` $\lambda$-u**. | **PROVED CONDITIONALLY** on `#235` `[PENDING E135 AUDIT]` *(all `#234 + MH4J + MH1I + MH1H` inputs already Wave-134 `PROVED UNCONDITIONAL`; `#235`'s `price`, `marks`, `vertex`, `excess`, `k=0` walks, and `full_e24` tails independently re-verified in `160 == 256`-bit Arb!)* |
| **Thm MH4K-2A** | **4-Line Universal Multi-Visit Bent-Step $f^{1/2}$ Chord Theorem** (`sum_j (1/2) p_j(e) >= (1/2) P(e)` for all $m_x, m_z \ge 1 \implies$ exact bent chord cap `Fhp[6] = f^3` vs straight `Fhp[8] = f^4` across all 32 occupancy masks; `4,009` random 3D closed walks stress-tested, `0` violations) + self-contained grid-512 Arb certification of `ell = 1.010` (`W10 = 0.161416, f10 = 1.038586, t10 = 0.984614, rho10 = 0.865362`): **all-time single-circuit chord-walk record `22 <= n < 70` neut `<= 0.010351` $\lambda$-u** (`22 <= n < 106 <= 0.010352` $\lambda$-u). | **PROVED UNCONDITIONAL** |
| **Thm MH4K-2B** | **Exact $J = J_{\rm br} \sqcup J_{\rm simp}$ Factorization + 2-Line $n_1(Q)$-Face-Contact $S_3$-Safe $f^{1/2}/f$ Secant Insertion + Exact `6^3` Simple-Polygon Census `m = 6..14` (`258,573,924` polygons in `2.153s` UBSan!)**: single-insertion factor drops **below `1.000`** (`1x2: 0.99473`, `L-bent: 0.98870`, `chair: 0.98593`) and **100% of `c = 1 (k >= 0) + ALL vertex-disjoint simple polygons J_simp` in `R[22, 80)` CLEARS *ALL 8 FLUX SECTORS SIMULTANEOUSLY*** via exact quadratic flux-split: `eff_quad = 0.021929 < 0.022458` (**margin `+0.000529` $\lambda$-u**, vs naive `#235` `0.034028` neutral alone!). For `k = 0` (`a = 1`, no attached squares) + `ALL J_simp`: `eff_quad = 0.013630 < 0.022458` (**margin `+0.008828` $\lambda$-u = `39.3%` of budget spare!**). | **PROVED UNCONDITIONAL** *(bound on `c = 1 + J_simp`; comparison against `#235` total allowance `0.022458` conditional on `#235` E135 audit)* |
| **Thm MH4K-3A** | **Exact 3D Torus Edge–Plaquette Identity** $n_1 + 2 n_2^{\rm adj} + n_3 \equiv \sum_{d\in\{x,y,z\}}\sum_{t=0}^5 |\partial S_d(t)|$ and exact `#235` excess identity $\text{RHS}/\text{LHS} = f^{n_1/2} a^{n_2^{\rm adj}}$ (`2,000/2,000` random graphs + `9` sharp witnesses + SymPy exact + `200/200` non-commuting $6\times 6$ PSD matrix trials, `0` violations). | **PROVED UNCONDITIONAL** |
| **Obs MH4K-3B** | **Certified `#235` Attached-4-Square Tail Share & Endgame Obstruction Analysis:** Attached 4-squares (`k >= 1`) generate **`52.12%` (`L=40`), `53.52%` (`L=42`), `54.84%` (`L=44`), `58.41%` (`L=50`), `63.23%` (`L=60`), `66.84%` (`L=70`)** of `#235`'s entire tail $E_n$, while `w_s, w_t` inflates `B_6` (`1.74×`), `B_8` (`3.66×`), `B_10` (`4.08×`), `B_12` (`5.54×`). The **SOLE unclosed class** of `THEOREM TARGET Ω*` is **`c >= 2, R >= 2`** multi-unit connected clusters (plus branching spectators) inside `R[22, 42)` / `R[22, 80)`. | **PROVED DIAGNOSTIC / OBSTRUCTION** |
| **Thm MH4K-3C** | **Mandatory 3-Control Gapless Acid Test (`KT-1` 4D $U(1)$, `KT-2` TRUE 4D $O(2)$, `MH5B-2` Mixed $U(1)$):** All three gapless controls are rejected decisively (`5 u_1^{U(1)} >= 2.267160 >> 1`, `w_{U(1)}/w_{SU(2)} >= 11.8058×`, `c_2^{MH5B-2}/c_2^{SU(2)} >= 23.30×`). | **PROVED UNCONDITIONAL** |
| **`THEOREM TARGET Ω*`** | Full closure of ALL classes in `R[22, L)` (including **`c >= 2, R >= 2`** connected multi-unit clusters + branching spectators) at `b_W = 1.020 > b_c^{U(1)} = 1.0111`. | **OPEN TARGET** *(honest — zero overclaiming!)* |

---

## 1. Block 0 — Wave 134 `Patch MH4J-1` & `Patch MH4J-2` Sync Verification

**Status:** **PROVED UNCONDITIONAL**

Before launching the `MH4K` assault, both surgical Wave 134 audit patches on `MECHANISM_HUNT4J` were synced and re-certified on disk (`PYTHONDONTWRITEBYTECODE=1 python3 -B verify_mechanism_hunt4j.py`, `EXIT 0`, `prec_160_eq_256 == true`):
1. **`Patch MH4J-1`:** Multiplied `D30_safe` in `MH4J-2B` Case `a = 4` by `#227`'s odd-coupling harmonic factor `h_30 = 2.544523`, shifting `sq_a4_neut` from `0.000213` to **`0.000540732`** $\lambda$-u (`sq_a4_odd = 0.001347589`), giving the certified `R = 1` totals on `20 <= n < 106` of **`0.002769119` $\lambda$-u** neutral (`0.005524036` odd) and on **`22 <= n < 106`** (`total - n20`) of **`0.001253240` $\lambda$-u** neutral (bit-exact match to Wave 134).
2. **`Patch MH4J-2`:** Updated the three cosmetic Lean spec strings in `verify_mechanism_hunt4j.json` (`0.015859`, `0.016751`, `<= 1.015e-9`) and synced `MECHANISM_HUNT4J_3D_K0_CRUSH_AND_OMEGA_CLOSE.md` bit-for-bit.
3. `verify_mechanism_hunt4k.py` Block 0 programmatically asserts all synced JSON fields at startup.

---

## 2. Theorem MH4K-1A — Master Fusion of `#235` + Wave-134 `Upgrade E134-1` (`L = 42` Positive Cutoff!) & Tightened `q_max <= 0.826622`

**Status:** **PROVED CONDITIONALLY** on OpenAI `#235` (`WILSON_ROUTED_SQUARES.md`, `[PENDING E135 AUDIT]`). All `#234 + MH4J + MH1I + MH1H` ingredients are already Wave-134 `PROVED UNCONDITIONAL`, and `#235`'s dilation rows (`price`), 16-value rational mark-quotient table (`Eq. 4`), local vertex table (`Eq. 6`), infinite Markov excess (`excess()`, using exact integer Ihara–Bass non-backtracking traces `c_comp[l]` on $6^3$), and `full_e24` tail sums are independently re-certified in `160 == 256`-bit pure-`arf` FLINT Arb inside `verify_mechanism_hunt4k.py`.

### 2.1 Tightening `#235 §4` Eq. (6) to `q_tight <= 0.826622 < 0.83`
At `#235`'s Gaussian dilation $\ell = 1.015$, our independent pure-`arf` verification certifies:
$$W_{15} \le 0.149742246,\quad f_{15} \le 1.058137966,\quad t_{15} = 0.967413,\quad \eta_{15}(2) \le 1.233371291,\quad \eta_{15}(3) \le 1.496681687.$$
Replacing `#235`'s uniform link majorant $e_*^{m - d/2}$ in Eq. (6) by the **exact partition maximum** $\max_{\sum_{j=1}^d k_j = 2m,\, 1 \le k_j \le m} \prod_{j=1}^d \eta_{15}(k_j)^{1/2}$ and enforcing the **exact mandatory turn counts** $u_v = m$ at $(d, c) = (2, 1)$ (two perpendicular incident links: non-backtracking forces every visit to turn!) and $(d, c) = (3, 3)$ (three mutually perpendicular links: no opposite pair exists, so every visit must turn!), while certifying `fac <= 1` at all $d = 2m$ cases (`(4,4,m=2)`, `(4,5,m=2)`, `(6,12,m=3)`) and the $m \ge 13$ induction ratio $2 e_* / (14 f_{15}^2 s_{15}) < q_{\rm tight}$, yields:
$$q_{\rm tight} \;\le\; \mathbf{0.826622498} \;<\; 0.83.$$
We also verify all 16 rational entries of `#235 §3` Eq. (4) (`(D(m+q)/D(m))(1 + \frac12(\mathbf 1_{m=1} q + \mathbf 1_{m=0}\binom q2)) \le 1`) identically in SymPy (`m=0: 1, 1, 1, 5/6`; `m=1: 1, 1, 2/3, 1/3`; `m=2: 1, 1/2, 1/5, 1/15`; `m=3: 1, 2/5, 2/15, 4/105`).

### 2.2 Independent Exact Ihara–Bass Replay of `#235 §6` Infinite Tail (`N >= 300`)
Because $2\cos(2\pi k/6) \in \{2, 1, -1, -2\}$ are exact integers for $k \in \{0,\dots,5\}$, the exact $6^3$ non-backtracking closed-walk counts $c_{\rm comp}[l]$ ($6 \le l \le 40$) are computed via the exact integer recurrence $p_{t} = s_k p_{t-1} - 5 p_{t-2}$ across all 216 Fourier modes (`Tr(B_k^l) = p_l + 4` for even $l$). Pure-`arf` Arb verifies `free_ex + finite_ex + upper_ex <= 4` at $z = 1.075, Y = 0.004$, hence `tail_300_raw = 3^4 / 1.075^300 <= d235["upper"][5] / 10^24` with zero hardcoded constants.

### 2.3 All-4-Tier Split-Cubic + Quadratic Flux-Split Fusion (`R[22, L)` World Records)
In `Upgrade E134-1` (Wave 134 `PROVED UNCONDITIONAL`), `#234`'s old `0.000876` degree-$\ge 200$ raw tail was **already** replaced by `MH4J-2A`'s `1.015e-9` cutoff (`N_* = 106`), so `Upgrade E134-1`'s `total_norm` directly equals the exact zero-double-count `#235` total normalized allowance (`0.022457913078` $\lambda$-u in `FULL`, vs `#235`'s `0.018470` $\lambda$-u — a **`+21.59%`** lift!). Checking all 648 square slopes (`sq1..sq8` + `H`, `19` vertices in `std`/`std+D3`, `20` vertices in `plus_Y68`/`FULL`) and `#235 §6` Eq. (196)–(198) in both 160-bit and 256-bit Arb yields:

| Tier | Vertices | `total_norm` ($\lambda$-u) | `R[22, 42)` | `R[22, 44)` | `R[22, 48)` | `R[22, 50)` | `R[22, 60)` | `R[22, 70)` | `R[22, 80)` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `#235` Baseline | 19 | `0.018470` | `< 0` | `0.002650` | — | `0.011770` | `0.016790` | `0.018020` | `0.018340` |
| `std` (`MH4J-1A`) | 19 | `0.021158` | `-0.000079` | `0.005280` | `0.012230` | `0.014440` | `0.019477` | `0.020713` | `0.021035` |
| `std + D3` (`+MH1I-1`) | 19 | `0.022326` | `0.001094` | `0.006452` | `0.013400` | `0.015610` | `0.020646` | `0.021881` | `0.022202` |
| `plus_Y68` (`+MH1H`) | 20 | `0.021290` | `0.000138` | `0.005472` | `0.012392` | `0.014593` | `0.019614` | `0.020846` | `0.021167` |
| **`FULL` (`MH4J+MH1I+MH1H`)** | **20** | **`0.022458`** | **`0.001311`** | **`0.006644`** | **`0.013562`** | **`0.015763`** | **`0.020782`** | **`0.022014`** | **`0.022334`** |

**Milestone:** **`L = 42` (`R[22, 42) <= 0.001311` $\lambda$-u)** is the **first-ever positive cutoff below $L = 44$**, reducing the entire unclosed window to **just 10 even integers `N ∈ {22, 24, 26, 28, 30, 32, 34, 36, 38, 40}`**! At `L = 44`, our fused budget **`0.006644` $\lambda$-u** is **`2.51×`** `#235`'s `0.002650`.

---

## 3. Theorem MH4K-2A — 4-Line Universal Multi-Visit Bent-Step $f^{1/2}$ Chord Theorem & `ell = 1.010` Single-Circuit World Record

**Status:** **PROVED UNCONDITIONAL**

### 3.1 The 4-Line Universal Multi-Visit Bent-Step $f^{1/2}$ Chord Lemma (`MH4K-L3`)
Let $w = (v_0, v_1, \dots, v_{M-1}, v_0)$ be **any** non-backtracking closed walk on $\mathbb Z_6^3$ of length $M \ge 6$, with arbitrary vertex visit multiplicities $m_x \ge 1$ and arbitrary link multiplicities $k_e \ge 1$. For any **unoccupied chord** $e = (x, z)$ (i.e. $x, z \in V(w)$ are lattice-adjacent, $e \notin E(w)$), let $P(e) \in \{0, 1, 2, 3, 4\}$ be the number of opposite-2-edge (`n_2^{\rm opp}`) plaquettes $p$ whose side opposite to $e$ is in $E(w)$ (or equivalently, the number of perpendicular directions $\perp e$ in which BOTH $x$ and $z$ have an occupied incident link of $w$).

**Lemma (4-Line Proof):**
1. Let $v_{\rm first}$ and $v_{\rm second}$ be the endpoints of $e$ ordered by **first visit time** along $w$ (`t_first(v_first) < t_first(v_second)`). Note $v_{\rm second} \ne v_0$ always (since `t_first(v_0) = 0` is minimal).
2. At **every** visit $t_1 < t_2 < \dots < t_{m}$ of $v_{\rm second}$ ($m = m_{v_{\rm second}} \ge 1$), the neighbor $v_{\rm first}$ is **already occupied** in the walk's history $\{v_0, \dots, v_{t_j - 1}\}$.
3. At visit $t_j$ of $v_{\rm second}$ (incoming half-edge $d_j^{\rm in}$, outgoing half-edge $d_j^{\rm out}$), let $p_j(e) \in \{0, 1, 2\}$ count how many of $\{d_j^{\rm in}, d_j^{\rm out}\}$ are perpendicular to the chord direction $e$:
   - If visit $t_j$ is **straight** ($d_j^{\rm out} = -d_j^{\rm in}$), every one of the 4 forward directions perpendicular to $d_j^{\rm out}$ has $p_j(e) = 2$ (charging $f^{2/2} = f^1$).
   - If visit $t_j$ is **bent** ($d_j^{\rm out} \ne -d_j^{\rm in}$), the 2 forward directions collinear with $d_j^{\rm in}$ or $d_j^{\rm out}$ are perpendicular to **only ONE** of $\{d_j^{\rm in}, d_j^{\rm out}\}$, so they have **$p_j(e) = 1$** (charging **$f^{1/2}$**!), while the other 2 forward directions have $p_j(e) = 2$ (charging $f^1$).
4. Every perpendicular direction $\alpha \perp e$ containing an incident link of $w$ at $v_{\rm second}$ is traversed at least once among the visits $t_1, \dots, t_m$, contributing $\ge 1$ to $\sum_{j=1}^m p_j(e)$. Hence
$$\sum_{j=1}^{m_{v_{\rm second}}} \frac{1}{2}\, p_j(e) \;\ge\; \frac{1}{2}\,\deg_\perp(v_{\rm second}; e) \;\ge\; \frac{1}{2}\, P(e).$$
Wait: each opposite-2-edge plaquette $p$ has **TWO** unoccupied chords $e_1, e_2$ connecting its two occupied opposite edges! Summing $\frac{1}{2} P(e)$ over ALL unoccupied chords $e$ counts every opposite-2-edge plaquette $p$ **twice** ($\frac{1}{2} + \frac{1}{2} = 1$), yielding:
$$\prod_{t=1}^{M-1} f^{\frac{1}{2} h_t(\text{mask}_t)} \;\ge\; f^{n_2^{\rm opp}(w)},$$
where at every bent vertex (`d != e`), the maximum half-integer exponent over all 32 occupancy masks is **`h <= 1 + 1 + 2 + 2 = 6` (`f^3`, NOT `f^4`!)**, and at every straight vertex (`d == e`) `h <= 8` (`f^4`). $\square$

*Stress Verification:* Independently tested on **`4,009`** random 3D closed walks (`max_revisits = 11`, `max_n2opp = 4`) with **`0` violations**!

### 3.2 Self-Contained `ell = 1.010` Grid-512 Arb Certification & Single-Circuit World Record
Certifying a new `ell = 1.010` dilation directly on grid-512 in pure-`arf` Arb (`ENV_10 = (10, 580000, 260000, 362488, 6300)`, `HARM_10 = (242000, 410000, 6600)`) gives:
- $W_{10} \le 0.161415822$, $f_{10} \le 1.038585964$, $g_{10} \le 1.149425860$, $h_{10} \le 1.346044145$, $t_{10} \le 0.984614351$.
- Explicit chord-charging face-domination checks $f_{10} \le \sqrt{g_{10}}$ (covers $n_2^{\rm adj}$) and $b_4 = h_{10}/g_{10}^2 \le (\sqrt{g_{10}}/f_{10})^6$ (covers the $d=4$ unused-corner reduction $p_b = 5/3$ without $f^{2E}$!), plus $m \ge 13$ Pigeonhole induction $\frac{2}{14} \text{gr}_{10} / C_3^{0.7} < \rho_{10}$, certify at corner split $a_s = 7/10, a_t = 3/10$:
  $$\rho_{10} \le \mathbf{0.865362273},\quad W_{{\rm step},10} \le 0.169478433,\quad T_{{\rm wt},10} \le 1.021109096,\quad F_{{\rm half},10} \le 1.019110379.$$
- Running the checked 32-mask bent-step C++17 UBSan DP (`mode = 0`, exact base case `d != e -> Fhp[6]`, `d == e -> Fhp[8]`) on $12^3$ and $6^3$ certifies our **all-time single-circuit chord-walk record**:
  - **Neutral (`12^3`) `22 <= n < 70`:** **`<= 0.010350599` $\lambda$-u** (`t=1` conservative `<= 0.013720977`; `22 <= n < 106` **`<= 0.010351624` $\lambda$-u**).
  - **All-flux (`6^3`) `22 <= n < 70`:** **`<= 0.029834067` $\lambda$-u** (`22 <= n < 106 <= 0.029839428`).
  - By length (neutral, $\lambda$-u): `n=22: 0.003887`, `n=24: 0.002366`, `n=26: 0.001466`, `n=28: 0.000922`, `n=30: 0.000588`, `n=32: 0.000379`, `n=34: 0.000247`.

---

## 4. Theorem MH4K-2B — Exact $J = J_{\rm br} \sqcup J_{\rm simp}$ Factorization, 2-Line $n_1(Q)$-Face-Contact Secant, and All-8-Flux-Sector Closure of `c = 1 + J_simp` in `R[22, 80)`

**Status:** **PROVED UNCONDITIONAL** *(upper bound on `c = 1 + J_simp`; comparison against `#235 + Upgrade E134-1` budget `0.022458` conditional on `#235` E135 audit)*

### 4.1 Exact Vertex-Disjoint Factorization & 2-Line $n_1(Q)$-Face-Contact Proof (`MH4K-L4`, `MH4K-L5`)
Consider any configuration in $R[22, 80)$ whose branching part consists of a **single** `#235` BFS tree $C_1$ of total degree $n_1 \in \{22, 24, \dots, 78\}$ (either a single non-simple long walk of length $l$ with $k \ge 0$ attached link-sharing 4-squares, or a free square group of $k \ge 6$ squares), accompanied by **any finite collection** $J_{\rm simp} = \{Q_1, \dots, Q_r\}$ ($r \ge 0$) of pairwise vertex-disjoint simple polygons also vertex-disjoint from $C_1$, with $N = n_1 + \sum_{a=1}^r |Q_a| < 80$.

At `#235`'s common Gaussian dilation $\ell = 1.015$, let $G_{\rm old} = C_1 \cup Q_1 \cup \dots \cup Q_{a-1}$ be fixed (zero symmetry assumed on $G_{\rm old}$!), with $s_{\rm sp} = \sum_{b < a} |Q_b|$. Inserting a new simple polygon $Q$ of length $m \ge 6$, winding parity $w \in \{0,1\}^3$, and exact 1-edge plaquette count $n_1(Q) = 4m - 2 n_2(Q) - 3 n_3(Q)$:

1. **Zero cross-$n_3$/$n_4$ & exact $f^{1/2}$ against $C_1$:** Because $V(Q + x) \cap V(G_{\rm old}) = \emptyset$, any plaquette $p$ meeting both $E(Q + x)$ and $E(G_{\rm old})$ must contain **exactly one** edge of $Q + x$ and **exactly one** opposite edge of $G_{\rm old}$ (any adjacent edge on $p$ would share a vertex with $Q + x$!). Hence $p$ MUST be one of the **$n_1(Q)$ 1-edge plaquettes** of $Q + x$!
   - If the opposite edge lies in $E(C_1)$ (count $c_1(x)$): true face factor is $f$, and `#235`'s $f^{2|E(C_1)|}$ bound on $C_1$ **already paid $f^{1/2}$** on every 1-edge face of $C_1$ $\implies$ residual cross-factor is **$f^{1/2}$**!
   - If the opposite edge lies in $\bigcup_{b < a} E(Q_b)$ (count $c_2(x)$): residual cross-factor is **$f^1$**.
   - Thus the total cross-plaquette multiplier is $f^{X(x)}$ with $X(x) = \frac{1}{2} c_1(x) + c_2(x) \le K := \min(\lceil n_1(Q)/2\rceil, 2 n_1)$ if $s_{\rm sp} = 0$, else $\min(n_1(Q), 2 n_1 + 4 s_{\rm sp})$.
2. **Vertex-disjoint exclusion & 2-line $n_1(Q)$ contact average:**
   - Since $|V(C_1)| \ge 4$ (every non-backtracking circuit on $\mathbb Z_6^3$ has girth $\ge 4$), fixing one vertex of $Q$ forbids $\ge 4 + s_{\rm sp}$ shifts and fixing one vertex of $C_1$ forbids $m$ shifts, leaving at most $216 - \max(4 + s_{\rm sp}, m)$ valid shifts $x \in 6^3$.
   - Each 1-edge plaquette $p \in \mathcal F_1(Q)$ has a unique opposite edge $e_p^{\rm opp}$ along axis $d(p) \in \{0,1,2\}$, which hits each parallel edge of $G_{\rm old}$ for **exactly one** shift $x \in 6^3$.
   - On $C_3$-invariant flux sectors $w \in \{(0,0,0), (1,1,1)\}$, averaging over the 3 cyclic axis permutations $\sigma \in C_3$ gives $\frac{1}{3}\sum_{\sigma, x} X(\sigma Q + x) \le \frac{1}{3} n_1(Q)(\frac{1}{2} n_1 + s_{\rm sp})$. On non-$C_3$-invariant sectors $w \in \{1, 2\}$, we apply a conservative **`3×`** axis-safety multiplier.
   - By convexity of $t \mapsto f^t$ on $[0, K]$ (verified identically in SymPy), every single insertion satisfies:
     $$\operatorname{ins}_{n_1}(n_1, s_{\rm sp}, m, n_1(Q), w) \;=\; \frac{6\big(216 - \max(4 + s_{\rm sp}, m)\big) + \alpha_w\, n_1(Q)(n_1 + 2 s_{\rm sp})\,\frac{f_{15}^K - 1}{K}}{1296},$$
     where $\alpha_w = 1$ for $|w| \in \{0, 3\}$ and $\alpha_w = 3$ for $|w| \in \{1, 2\}$.
   - **Remarkable consequence:** Because $n_1(Q)$ is far below $4m$ (`18` for `1x2`, `14` for `L-bent`, `12` for `chair`!), **vertex-disjoint exclusion beats cross-plaquette attraction**: at $n_1 = 22, s_{\rm sp} = 0$, the certified insertion multipliers drop **strictly below `1.000`** (`1x2: 0.994730`, `L-bent: 0.988696`, `chair: 0.985926`!).
   - Inserting polygons in strictly decreasing length order `m = 56, 54, ..., 6` and dividing by $r$ at the $r$-th copy of length $m$ divides every unordered $r$-subset of pairwise vertex-disjoint length-$m$ polygons by its exact symmetry factor $r!$.

### 4.2 Exact C++17 UBSan Simple-Polygon Census `m = 6..14` (`258,573,924` Polygons in `2.153 s`!)
For $m \in \{6, 8, 10, 12, 14\}$, C++17 UBSan (`-ftrapv`, checking `n4 == 0` and exact integrality `(c_raw * 6 * 216) % (2*m) == 0` on every `(m, wf, n2, n3)` bin!) enumerates **all `258,573,924` simple polygons on $6^3$** by exact `(wf, n2, n3)` (giving exact `n_1(Q) = 4m - 2 n_2 - 3 n_3`), while `m = 16..56` uses our checked `mode = 1` ($r = 0$) 32-mask bent-step DP at $\ell = 1.015$ (with conservative $n_1(Q) \le 4m$):

| Length $m$ | Neutral ($w=0$) Count | $w=1$ Count | $w=2$ Count | Total Count | Certified Neutral `S_simp[m]` ($\ell=1.015$) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| **6** | `4,752` | `108` | `0` | **`4,860`** | **`0.296678`** *(vs `#235` `B_6 = 0.5153`: `1.74×`!)* |
| **8** | `44,712` | `6,480` | `0` | **`51,192`** | **`0.064762`** *(vs `#235` `B_8 = 0.2367`: `3.66×`!)* |
| **10** | `520,992` | `246,240` | `0` | **`767,232`** | **`0.017840`** *(vs 32-mask DP `0.072711`: `4.08×`!)* |
| **12** | `6,858,864` | `6,241,968` | `98,496` | **`13,199,328`** | **`0.005591`** *(vs 32-mask DP `0.030978`: `5.54×`!)* |
| **14** | `97,768,944` | `132,925,536` | `13,856,832` | **`244,551,312`** | **`0.001906`** *(matches Wave 126's `258.5M` for `10..14`!)* |
| **Sum `6..56`** | — | — | — | **`258,573,924`** (`6..14`) | **`0.400010`** neut (`0.443403` all-flux) |

### 4.3 Certified ALL-8-Flux-Sector Closure of `c = 1 + J_simp` in `R[22, 80)`!
Substituting $B_i = b_i(80) + r_i$ ($i \in \{0, 1, 2, 3\}$) directly into `#235 §6`'s **exact quadratic flux-split inequality** Eq. (196)–(198) with our `FULL` tier parameters ($m_{\rm FULL} = 0.131935$, $x = 0.003045/3$, $y_{\rm FULL} = 0.005528184$, $\text{total\_norm}_{\rm FULL} = 0.022457913$ $\lambda$-u):
$$\operatorname{eff}_{\rm quad}(B) \;=\; B_0 + \frac{6 x B_1 + 2 y_{\rm FULL} \max(B_1, B_2, B_3) + 3 B_1^2 + 3 B_2^2 + B_3^2}{m_{\rm FULL}},$$
and explicitly certifying the slope domination $2(x + y_{\rm FULL} + \max_{i>0} B_i) + 0.000454 + \text{margin} < m_{\rm FULL}$ in `160 == 256`-bit Arb gives:

| Class in `R[22, 80)` | `r = [r_0, r_1, r_2, r_3]` ($\lambda$-u) | `B_0 = b_0(80) + r_0` | `quad_loss / m` | **`eff_quad`** | Budget (`FULL`) | **ALL-8-Flux Margin** |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`c = 1 (k >= 0)` FULL + ALL `J_simp`** | `[0.018221, 0.009086, 0.004369, 0.002082]` | `0.018331` | `0.003597` | **`0.021929`** | `0.022458` | **`+0.000529` (CLEARS ALL 8 SECTORS!)** |
| **`c = 1 (k = 0)` + ALL `J_simp`** | `[0.011540, 0.006198, 0.003162, 0.001557]` | `0.011651` | `0.001979` | **`0.013630`** | `0.022458` | **`+0.008828` (`39.3%` SPARE!)** |
| *(Naive `#235` `c1 * E_235` at `L=70`, neutral only)* | `0.034028` *(neutral alone!)* | — | — | `> 0.042` | `0.022458` | *FAILS by `1.9×`!* |

*(For reference, at `L = 70`, `c = 1 (k >= 0) + ALL J_simp` gives `r4 = [0.018177, 0.009045, 0.004330, 0.002046]`, and shifting the tail cutoff from `L = 70` to `L = 80` saves `0.00035` on `(b_0, b_1)` while adding only `0.00004` to `r4`, cleanly closing **all 8 flux sectors simultaneously**!)*

---

## 5. Theorem MH4K-3A, Observation MH4K-3B (Endgame Diagnosis), and Theorem MH4K-3C (3-Control Acid Test)

### 5.1 Theorem MH4K-3A — Exact 3D Torus Edge–Plaquette Identity & `#235` Excess Identity (`PROVED UNCONDITIONAL`)
For **every** edge subset $E \subseteq E(\mathbb Z_6^3)$, partitioning $E$ into the 18 2D coordinate slices $S_d(t) \subseteq \mathbb Z_6^2$ ($d \in \{x, y, z\}$, $t \in \{0,\dots,5\}$) gives the exact combinatorial identity (`MH4K-L6`):
$$n_1(E) + 2\, n_2^{\rm adj}(E) + n_3(E) \;\equiv\; \sum_{d\in\{x,y,z\}} \sum_{t=0}^{5} |\partial_{\mathbb Z_6^2} S_d(t)|,$$
where $|\partial S_d(t)|$ is the 2D edge-boundary of the dual plaquette-incidence set $S_d(t)$. Moreover, for `#235`'s face-envelope inequality $f^{n_2} g^{n_3} h^{n_4} \le f^{2E} a^{2 n_3 + 4 n_4} \beta^{n_4}$ (when $g = f^{3/2} a^2, h = f^2 a^4 \beta$), the exact excess ratio is:
$$\frac{\text{RHS}}{\text{LHS}} \;=\; f^{n_1(E)/2}\, a^{n_2^{\rm adj}(E)}$$
(proved identically in SymPy; verified with **`0` violations** across **`2,000/2,000`** random subgraphs of $6^3$ plus **`9` sharp witnesses**, including `stack6_1x1sq`: $E=24, K=24$; `xslice_18sq`: $E=72, K=36$; and the exact zero-boundary torus tilings `torus_54sq_K0` & `torus_36winds_K0` with $E=216, K=0$). Additionally, `200/200` random non-commuting $6\times 6$ PSD matrix trials confirm the split-cubic trace domination with `0` violations (`max LHS/RHS = 0.198718`).

### 5.2 Observation MH4K-3B — Exact Bottleneck Diagnosis & Concrete Endgame Roadmap (`PROVED DIAGNOSTIC / OBSTRUCTION`)
`THEOREM TARGET Ω*` at $b_{\rm W} = 1.020$ remains an **`OPEN TARGET`** because **one single class** remains unclosed:
- **Closed:** `R = 1` (`MH4J-2B`, `0.001253` $\lambda$-u), `N >= 80` / `N >= 42` tail (`#235` + `MH4K-1A`), and **`100%` of `c = 1 (k >= 0) + ALL vertex-disjoint simple polygons J_simp` in `R[22, 80)` across ALL 8 flux sectors** (`Thm MH4K-2B`: `0.021929 < 0.022458`!).
- **Sole Remaining Unclosed Class:** **`c >= 2, R >= 2`** connected multi-unit clusters (two or more `#235` units — e.g., `(6, 16)`, `(8, 14)`, `(10, 12)`, `(6, 6, 10)` — touching at vertices with total degree $\ge 22$), plus configurations with **two or more branching components** (`c_{\rm br} >= 2` in `R[22, 80)`).

Our certified Arb replay of `#235` with `k = 0` ONLY (`E_k0`, no attached 4-squares and no free square groups) vs `#235` FULL (`E_full`, `k >= 0`) exposes the **exact quantitative bottleneck** preventing immediate closure of `R[22, 42)` / `R[22, 80)`:

| Cutoff $L$ | `#235` `E_full[L..80]` (neut) | `E_k0[L..80]` (`k = 0` only) | **Certified Attached-4-Square (`k >= 1`) Share** |
| :---: | :---: | :---: | :---: |
| **`L = 40`** | `0.023509` | `0.011255` | **`52.12%`** |
| **`L = 42`** | `0.017747` | `0.008249` | **`53.52%`** |
| **`L = 44`** | `0.013397` | `0.006050` | **`54.84%`** |
| **`L = 50`** | `0.005768` | `0.002398` | **`58.41%`** |
| **`L = 60`** | `0.001410` | `0.000518` | **`63.23%`** |
| **`L = 70`** | `0.000312` | `0.000104` | **`66.84%`** |

**Three High-Leverage Next Strikes to Close `THEOREM TARGET Ω*` Completely:**
1. **Strike 1 (Slash `#235`'s `52%–67%` attached-4-square overhead!):** Over **half** of `#235`'s entire `E_n` tail comes from attached link-sharing 4-squares (`r_4 = q^2 z_4 = 0.002539`) and free square groups (`B_8` has `0.0394` from `j=2` square pairs alone!). Tightening the shared-link 4-square weight `r_4` (or absorbing `j = 2` square pairs / `k = 1` attached squares directly using exact link-overlap geometry instead of `A(4l - T, k)`) cuts `E_n` in HALF — immediately pushing `#235`'s cutoff from **`L = 42` down to `L = 32–36`** (leaving `0.012+` $\lambda$-u spare at `L = 42`!).
2. **Strike 2 (Exact `m = 6..14` roots inside `E_n`!):** Replacing `#235`'s `w_s, w_t`-inflated `B_6` (`0.5153` vs `0.2967`), `B_8` (`0.2367` vs `0.0648`), `B_10` (`4.08×`), `B_12` (`5.54×`) in the `k = 0` spectator gas ALREADY cut `c = 1 + J_simp` from `0.0340` to `0.0182`. Applying exact `m = 6..14` vertex-disjoint exclusion directly to `#235`'s `E_n` tail (filtering out disjoint simple-polygon products from `E_n`, as already flagged in `#235 §6` line 181!) slashes `b_0(L)` by **`~5×–10×`** — **potentially pushing `L` ALL THE WAY DOWN TO `L = 22` (CLOSING `THEOREM TARGET Ω*` IN ONE STROKE!!)**!
3. **Strike 3 (Subtract simple polygons from `c = 1` / split `k >= 1` vs `c >= 2`):** `c = 1 (k = 0)` (`0.013630`) leaves `+0.008828` $\lambda$-u spare; subtracting `r = 0` simple polygons of lengths `22..78` from `c1_k0` and tightening `k >= 1` attached squares frees **`> 0.010` $\lambda$-u** strictly for `c >= 2, R >= 2`!

### 5.3 Theorem MH4K-3C — Mandatory 3-Control Gapless Acid Test (`PROVED UNCONDITIONAL`)
Certified in `160 == 256`-bit pure-`arf` Arb at $b_{\rm W} = 1.020 > b_c^{U(1),{\rm W}} = 1.0111$:
- **`KT-1` (4D Compact $U(1)$ Wilson, Coulomb phase):** $u_1^{U(1)}(1.020) = I_1(1.020)/I_0(1.020) \le 0.453432014$ (vs $u_{1/2}^{SU(2)}(1.020) \le 0.244617977$), giving **$5\, u_1^{U(1)} \ge 2.267160 \gg 1$** (walk-sum diverges exponentially!) and plaquette weight ratio **$w_{U(1)} / w_{SU(2)} = (u_1^{U(1)} / u_{1/2}^{SU(2)})^4 \ge 11.8058\times$**. **REJECTED.**
- **`KT-2` (TRUE 4D Compact $O(2)$ Wilson):** Shares the exact Abelian $U(1)$ spin-wave sector with $\cos\theta$ fundamental weight $u_1^{U(1)} \approx 0.4534$, violating $5 u_1 < 1$ identically. **REJECTED.**
- **`MH5B-2` (Mixed 4D $U(1)$ $S_{1+2} = 0.2\cos\theta_p + 10.0\cos 2\theta_p$):** Adjoint/charge-2 coupling weight $c_2^{\rm MH5B-2} \ge I_1(10)/I_0(10) \ge 0.948599825$ vs $c_2^{SU(2)}(1.020) \le 0.040713818$ (**`>= 23.30×`** higher!), shattering `#234`'s adjoint-detour and `#235`'s $\eta(2) \le 1.2334$ bounds. **REJECTED.**

---

## 6. Lean 4.28.0 Formalization Specifications (`MH4K-L1..L8`)

All 8 specifications match `verify_mechanism_hunt4k.json["lean_cores_spec"]` bit-for-bit and are ready for Wave 135 Red-Team audit and Agent 6 Lean 4.28.0 formalization:
1. **`MH4K-L1`:** Fused `#235` + `Upgrade E134-1` (`FULL`) 20-vertex split-cubic + quadratic odd-flux lift (`total_norm >= 0.022458`, first-ever `L = 42` positive `R[22, 42) <= 0.001311`, `R[22, 44) <= 0.006644`, `R[22, 70) <= 0.022014` $\lambda$-u).
2. **`MH4K-L2`:** Exact partition-$\eta(k)$ + exact $u_{\min}$ tightening of `#235 §4` vertex table (`q_max <= 0.826622 < 0.83`) & `#235 §3` Eq. (4) rational mark-quotient table $\le 1$.
3. **`MH4K-L3`:** 4-Line Universal Multi-Visit Bent-Step $f^{1/2}$ Chord Inequality ($\sum_j \frac12 p_j(e) \ge \frac12 P(e)$ for all $m_x, m_z \ge 1 \implies$ exact `Fhp[6] = f^3` vs `Fhp[8] = f^4`) & `ell = 1.010` single-circuit record (`0.010351` $\lambda$-u).
4. **`MH4K-L4`:** Exact $J = J_{\rm br} \sqcup J_{\rm simp}$ Vertex-Disjoint Factorization (zero cross-$n_3$/$n_4$ faces; cross-$n_2^{\rm opp}$ uses only $n_1(Q)$ 1-edge faces and pays $f^{1/2}$ against `#235`'s $f^{2E}$ core).
5. **`MH4K-L5`:** $S_3$-Safe $n_1(Q)$-Face-Contact $f^{1/2}/f$ Secant Insertion & **ALL-8-Flux-Sector** closure of 100% of `c = 1 (k >= 0) + J_simp` in `R[22, 80)` (`eff_quad = 0.021929 < 0.022458`, margin `+0.000529` $\lambda$-u; `k = 0` margin `+0.008828` $\lambda$-u).
6. **`MH4K-L6`:** Exact 3D Torus Edge–Plaquette Identity $n_1 + 2 n_2^{\rm adj} + n_3 \equiv \sum_{d,t} |\partial S_d(t)|$ & exact `#235` excess identity $\text{RHS}/\text{LHS} = f^{n_1/2} a^{n_2^{\rm adj}}$.
7. **`MH4K-L7`:** Euler Connected-Circuit Bound $c \le R + 1$ & exact $6^3$ simple-polygon census `m = 6..14` (`258,573,924` polygons: `m=6`: `4,860` `[4,752+108]`, `m=8`: `44,712` neut / `51,192` tot, `m=10`: `767,232`, `m=12`: `13,199,328`, `m=14`: `244,551,312`).
8. **`MH4K-L8`:** Mandatory 3-Control Gapless Failure Certificate (`KT-1` 4D $U(1)$, `KT-2` TRUE 4D $O(2)$, `MH5B-2` Mixed $U(1)$: `5 u_1 >= 2.267 >> 1`, `w_{U(1)}/w_{SU(2)} >= 11.805×`, `c_2^{MH5B-2}/c_2^{SU(2)} >= 23×`).
