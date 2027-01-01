# MECHANISM HUNT #3J: Complete Zero-Omission Closure of $|k| = 10$ & All 13,199,328 Simple Length-12 Cycles Inside `#214` at $b_W = 1.020 > b_c^{U(1)}$, Plus Tilted-Core Shift & the $14 \le |k| \le 198$ Obstruction

**Route C (Neutral Crossover Window, Multiscale Spectral Gap & Strong-to-Weak Band Crossing)**  
**Date:** 26 December 2026  
**Master Verifier:** [`verify_mech3j.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_mech3j.py) (`EXIT 0` in `6.13 s`, `210`-bit pure-`arf` FLINT Arb + C++17 UBSan `-std=c++17 -O3 -Wall -Wextra -ftrapv -fsanitize=undefined,signed-integer-overflow`, ZERO float64 trust in certified bounds)  
**Verified Output:** [`mech3j_result.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/mech3j_result.json)  
**Prerequisite Hygiene Sync:** Wave 114 `Patch M3I-1` + $S^1$ $n \ge 25$ Arb tail ball ALREADY applied and re-verified (`EXIT 0` in `4.12 s`) in [`verify_mech3i.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_mech3i.py) & [`MECHANISM_HUNT3I_COUPLED_PAIR_AND_B_CLOSURE.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3I_COUPLED_PAIR_AND_B_CLOSURE.md).

---

## Executive Summary & Strict Epistemic Claim Ledger

Following OpenAI **`#213`** ([`WILSON_OCCUPIED_TAIL.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_OCCUPIED_TAIL.md), certifying $\sum_{|k| \ge 200} W_k < 0.000876$) and **`#214`** ([`WILSON_EIGENVALUE_BUDGET.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_EIGENVALUE_BUDGET.md), lifting the remaining $|k| < 200$ complement budget to **$B_{\rm final}(< 200) \le 0.04030$** with ZERO operator-norm assumption on $B_{\rm final}$ at $b_W = 1.020 > b_c^{U(1)} = 1.0111$ on $6^3$), and coordinating with Route D `MH4H` (`864` chairs + `44,712` len-8 loops) and Route E Wave 116 (`Obs E116-1/2`), **Mechanism Hunt #3J** attacks the finite window $10 \le |k| \le 198$ head-on.

| Claim ID | Statement | Status | Exact Dependencies / Scope |
|---|---|---|---|
| **Lemma M3J-0** | On any triangle-free simple graph, $\max_e k_e = M \implies |k| \ge 4 M$ (eliminating ALL $k_e \ge 3$ at $|k| = 10$); bipartite girth-4 classification proves `Cat 1..5` + `sq × {rect, L-bent, wrap-6, chair}` exhausts **100.000%** of all gauge-invariant $|k| = 10$ spin networks on $6^3$ (**ZERO omissions**). | **`PROVED UNCONDITIONAL`** | Pure graph theory + C++17 UBSan verification (`6.06 s`). |
| **Thm M3J-1** | Complete zero-omission bound on **100.000% of $|k| = 10$** on $6^3$ at $b_W = 1.020$ (`782,784` supports / `813,888` orthonormal basis vectors outside `518,400` vertex-disjoint `sq × chair`): **$B_{|k|=10} \le 0.029741 < 0.04030$** (`73.8%` of `#214`, **including** `Cat 2b`'s `25,920` $\chi_p\chi_{\rm chair}$ conservatively; **`0.026893` = `66.7%`** excluding $\chi_p\chi_{\rm chair}$), plus **ALL-$S$ dressed** `sq^k × (|k|=10)` $\le 0.050480\,\lambda$. | **`PROVED CONDITIONALLY`** | Uses 210-bit Arb + C++17 UBSan + certified moment/path inputs from `#202/#204/#207/#211/#214`. |
| **Thm M3J-2** | Complete bound on **ALL `13,199,328` simple length-12 cycles** on $6^3$ at $b_W = 1.020$: `6,858,864` contractible 12-cycles give $B_{\rm c12} \le 0.004955$; **ZERO** of the `6,340,464` wrap-12 cycles are $\mathbb Z_2^3$-neutral (`6,241,968` in $j=1$, `98,496` in $j=2$, 100% $\alpha_{\rm nc} \ge 6$), giving $B_{\rm w12}^{\rm raw} \le 0.002547$ and `#214` Eq. (7) $B_0$-equivalent **`<= 0.000066`** (`38.6×` flux suppression, incl. Wave 119 `Patch M3J-1` $D_1 \le 0.000454$ cross-term!). Combined **100% $|k| = 10$ + ALL `13.2M` len-12**: **$B \le 0.037243 < 0.04030$** linear (**$0.034763$** via `#214` Eq. 7)! | **`PROVED CONDITIONALLY`** | Uses 210-bit Arb + C++17 UBSan + `#202/#207/#211/#214` inputs. |
| **Thm M3J-3A** | Under vertex-disjoint square peeling $k = k_{\rm core} + \partial S_{\rm vd}(k)$, ZERO tilt factors $1 + u^4 X_p Y_p$ touch $\operatorname{supp}(k_{\rm core})$, while background plaquettes shift $b \mapsto b_{\rm tilt} = b + 4u^4 = 1.034322$ (aligned) with exact non-exponential log-ratio error $\Delta_4 \le 4.162 \times 10^{-4}$ ($E_4 = \sinh\Delta_4 \le 4.162 \times 10^{-4}$), shifting aligned $\|K_{11}\|_{\rm op}$ by **`+0.702%`** (`0.56716876 -> <= 0.57114886`, and all-orientation uniform envelope $b_t \to b + 16 u^4$ per Wave 119 `Patch M3J-3` gives `<= 0.57299142`, `+1.027%`). | **`PROVED UNCONDITIONAL`** | Self-contained 210-bit pure-`arf` Arb Bessel character series (cross-checked to 8 digits by $64^3$ Gauss–Legendre quadrature). |
| **Thm M3J-3B** | Exact $b = 1.020$ edge spin-decay ratios $r_k = c_k/u^k$ (`1.00000, 0.68040, 0.35012, 0.14475, 0.04999, 0.01482`, saving `24.4%–89.8%` vs geometric $r_2^{k-1}$) and exact $d \le 6, k_i \le m_v$ half-edge vertex factors $V(m_v)$ (`1.00000, 1.00000, 0.83333, 0.17010, 0.03472, 0.00656`, collapsing `152×` by $m_v = 6$). | **`PROVED UNCONDITIONAL`** | Self-contained exact $SU(2)$ intertwiner polynomial rings + 210-bit Arb. |
| **Obs M3J-1** | **Middle-Window $14 \le |k| \le 198$ Obstruction:** Even at the idealized $c_4 = 0$ ($m \ge 6$ lower floor, strictly below the true `#213` core per Wave 116 `Obs E116-1`), the occupied-site DP explodes to **`59.67`** ($n \ge 10$) and **`25.18`** ($n \ge 80$) at frozen-exterior $w = 0.19548$ (`65.70` at $0.19572$), collapsing below `0.01` only at Wave 116's $w \le 0.12310$ (`0.00943`). Meanwhile, dense adversarial cycles (`3×2×2`, `4×2×2`, `3×3×2`) trap 1-HS matching-split at $w_{\rm eff} \approx 0.1788–0.1826 > 0.15224$. | **`OBSTRUCTION / NO-GO`** | Pinpoints the exact remaining barrier for `14 <= |k| <= 198` (synced with Wave 116 `Obs E116-1/2`). |
| **Open Target M3J-4** | Closing the remaining complement in $14 \le |k| \le 198$ (and non-simple $|k| = 12$ graphs) to finish `THEOREM TARGET Ω*` at $b_W = 1.020 > b_c^{U(1)}$ unconditionally: requires breaking frozen-exterior $w = 0.19548 \to \le 0.123$ (non-frozen multi-link/pair MGFs) OR extending `#214`'s magnetic operator compression beyond squares/hexagons. | **`OPEN TARGET`** | **We do NOT claim `THEOREM TARGET Ω*` or `14 <= |k| <= 198` is closed.** |

---

## 1. Strike 1 — Zero-Omission Taxonomy & Complete Closure of 100% of $|k| = 10$ on $6^3$

### 1.1 Proof of `Lemma M3J-0` (`PROVED UNCONDITIONAL`): Zero Omissions at $|k| = 10$

Let $k = (k_e)_{e \in E(\mathbb Z_6^3)}$ with $k_e = 2 j_e \in \mathbb Z_{\ge 0}$ be any valid gauge-invariant electric-flux configuration on the $6^3$ periodic torus (every vertex $v$ has $\sum_{e \ni v} k_e$ even and $k_e \le \sum_{e' \ni v, e' \neq e} k_{e'}$) with total degree $|k| = \sum_e k_e = 10$.

1. **Four-Disjoint-Sets Lower Bound ($\max_e k_e = M \implies |k| \ge 4 M$):**  
   Suppose $e_0 = (u, v)$ achieves $k_{e_0} = M \ge 1$. Consider four edge subsets:
   - $A_0 = \{e_0\}$ (weight $M$),
   - $A_1 = E_u \setminus \{e_0\}$ (edges incident to $u$ other than $e_0$; weight $\ge M$ by the triangle inequality at $u$),
   - $A_2 = E_v \setminus \{e_0\}$ (edges incident to $v$ other than $e_0$; disjoint from $A_1$ since $\mathbb Z_6^3$ is simple; weight $\ge M$ by the triangle inequality at $v$),
   - $A_3 = \{e = (x, w) : x \in N(u)\setminus\{v\},\; w \neq u\}$ (edges incident to $N(u)\setminus\{v\}$ excluding $A_1$). Because $\mathbb Z_6^3$ is **triangle-free**, $N(u)\setminus\{v\} \cap N(v) = \varnothing$, so $A_3$ is **disjoint** from $A_0 \cup A_1 \cup A_2$. By the vertex triangle inequality at every $x \in N(u)\setminus\{v\}$, $\sum_{e \ni x, e \neq (u,x)} k_e \ge k_{(u,x)}$; summing over $x \in N(u)\setminus\{v\}$ gives $\sum_{e \in A_3} k_e \ge \sum_{x} k_{(u,x)} = \sum_{e \in A_1} k_e \ge M$.
   
   Summing the four pairwise-disjoint sets yields $|k| \ge 4 M$. For $|k| = 10$, this immediately rules out **every** configuration with $M = \max_e k_e \ge 3$ ($4 \cdot 3 = 12 > 10$).

2. **Exhaustive Parity Decomposition $(m_2, m_1)$ with $2 m_2 + m_1 = 10$:**  
   Let $E_1 = \{e : k_e = 1\}$ ($m_1 = |E_1|$) and $E_2 = \{e : k_e = 2\}$ ($m_2 = |E_2|$). Because $k_e = 2 \equiv 0 \pmod 2$, every vertex has **even** degree in $E_1$, so $E_1$ is an edge-disjoint union of simple cycles of even length $\ge 4$ on bipartite girth-4 $\mathbb Z_6^3$. Thus $m_1 \in \{0, 4, 6, 8, 10\}$:
   - **$(m_2 = 5, m_1 = 0)$:** Every vertex of $E_2$ has degree $\ge 2$, so $2|V| \le 2|E_2| = 10 \implies |V| \le 5$. No bipartite simple graph on $\le 5$ vertices has $5$ edges and minimum degree $\ge 2$ (the only 5-edge 5-vertex 2-regular graph is $C_5$, odd; $K_{2,3}$ minus an edge has a degree-1 leaf). **Exact count = `0`.**
   - **$(m_2 = 3, m_1 = 4)$ (`Cat 5`):** $E_1$ is an elementary square $p$. $E_2$ is a 3-edge triangle-free forest whose leaves all lie in $V(p)$. Since $p$ has no chords and opposite corners of $p$ share only the two vertices already in $p$, $E_2$ must be a single 3-edge simple path $P$ joining two adjacent corners of $p$ (edge $e_* \in E(p)$). Thus $P \cup \{e_*\}$ is a square $q$ sharing $e_*$ with $p$, and $P \cup (p \setminus \{e_*\})$ is a hexagon $h$ (`rect` or `L-bent`). Exact count: $648 \times 4 \times 3 = \mathbf{7,776}$ (`1` unique intertwiner per support).
   - **$(m_2 = 2, m_1 = 6)$ (`Cat 4`):** $E_1$ is a simple hexagon $h$ (`1,296` rect, `2,592` L-bent, `864` chair, `108` wrap-6). No hexagon on $\mathbb Z_6^3$ has two chords (rect and L-bent have 1; chair and wrap-6 have 0), so `Cat 4b` ($E_2$ = two disjoint chords) has **`0` graphs**. Thus $E_2$ is a 2-edge path joining two distance-2 vertices of $h$ across an elementary square $p$: `L-bent` ($2,592 \times 2 = 5,184$) + `chair` ($864 \times 6 = 5,184$) = **`10,368`** supports (`Cat 4a`, `1` intertwiner each).
   - **$(m_2 = 1, m_1 = 8)$ (`Cat 3`):** Either:
     - `Cat 3a`: $E_1 = p_1 \cup p_2$ (two edge-disjoint squares) and $E_2 = \{e_0\}$ bridges $p_1$ to $p_2$. By C++17 UBSan enumeration (and parity on 4 distinct axes at a shared vertex), `0` bridged figure-8s exist; all **`41,472`** supports are vertex-disjoint dumbbells (`1` intertwiner each).
     - `Cat 3b`: $E_1$ is a simple 8-cycle and $E_2 = \{e_0\}$ is a chord splitting it into two even cycles of lengths summing to $10$, necessarily $4 + 6$ = `(square p, hexagon h)` sharing $e_0$: **`72,576`** supports (`1` intertwiner each).
   - **$(m_2 = 0, m_1 = 10)$:**
     - Disconnected ($4 + 6$): vertex-disjoint `sq × {rect, L-bent, wrap-6}` (100% absorbed in `#212`/`#214`) + `518,400` vertex-disjoint `sq × chair` (part of `sq^k × 864 chairs`).
     - Connected, all vertices degree 2: `767,232` simple 10-cycles = `246,240` wrap-10 (100% absorbed in `#212`/`#214`) + **`520,992` contractible 10-cycles (`Cat 1`)**.
     - Connected, at least one vertex of degree $\ge 4$: A degree-6 vertex is impossible (4 remaining edges on a bipartite graph touch $\le 4 < 6$ neighbors of $v_0$). With 1 degree-4 vertex: edge-disjoint `(sq + hex)` touching at 1 vertex = **`101,088` `Cat 2a`** (`sq + {rect, L-bent, wrap-6}`, `dim = 2`, 1 already in `#214`, `rem_dim = 1`) + **`25,920` `Cat 2b`** (`sq + chair`, `dim = 2`, `rem_dim = 2`). With $\ge 2$ degree-4 vertices: 3 degree-4 vertices force $|V| = 7$ with bipartition $(3, 4)$ where two degree-4 vertices share all 4 neighbors in $B$ (impossible since two vertices in $\mathbb Z_6^3$ share $\le 2$ neighbors); $\ge 4$ degree-4 vertices violate $|E| \le \max K_{a,b} < 10$; and with 2 degree-4 vertices $\{u, v\}$, the unique simple girth-4 realization is four paths of lengths `{1, 3, 3, 3}` between adjacent $u, v$, i.e., **3-staple books** $(e_0; A_1, A_2, A_3)$ = $648 \times \binom{4}{3} = \mathbf{2,592}$ unique supports (**`Cat 2c`**, `dim = 4`, $\Phi_{00} = X_{p_1} X_{\rm rect}$ already in `#212`/`#214`, `rem_dim = 3`). $\square$

---

### 1.2 Exact Algebraic Identities & Proof of `Thm M3J-1` (`PROVED CONDITIONALLY` on `#202/#204/#207/#211/#214`)

All algebraic identities below are certified in Phase 1 of [`verify_mech3j.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_mech3j.py) (to exact integer identity or $\le 3.61 \times 10^{-61}$ in 210-bit Arb). Recall from `#202` §3 line 79 and `#207` §3 line 71 that all moment bounds (`ES4_u = 0.052050`, `ES5_u = 0.023761`, `ES6_u = 0.010848`, `ES6_d = 0.013742`, $C_4 = 0.083372379$, $C_4^{\rm tilt} = 0.090177$) remain valid under any subset of deleted spatial faces and any subset $I_\gamma$ of tilt factors $1 + w X_q Y_q$, and by `#214` §4 line 89, deleting 1 or 2 spatial faces in 3D satisfies $Z_{\rm del}/Z_{\rm full} \le 1$ (undressed) and $T_\gamma^- \le T/c^d$ (dressed, $c = 1 + 4u^6$).

1. **`Cat 1` (`520,992` Contractible 10-Cycles — 1-Line Deterministic Operator-Norm Matching-Split):**  
   Exhaustive C++17 UBSan enumeration over all $s \in \{0,\dots,215\}$ proves **100%** of the `520,992` contractible 10-cycles admit $\alpha_{\rm nc} \ge 4$ AND a max-degree-$\le 1$ matching-split subset $S = S_0 \cup S_1$ with $K = k_0 + k_1 \ge 6$ (`14` exact `(ind, K, k0)` classes). Placing $r_0 = \min(k_0, 6)$ unsplit links and $r_1 = 6 - r_0$ 1-HS links in $S_{\rm core}$ (size 6) and the remaining $e_0 = k_0 - r_0$ unsplit and $e_1 = k_1 - r_1$ 1-HS links in $S_{\rm extra}$, Schatten Hölder plus the 1-line deterministic operator-norm bounds $\|K_{11}^{(e)}\|_{\rm op} \le c_1(5b) \le 0.72435$ (on $S_0$) and $\|K_{11}^{(e)}\|_{\rm op} \le c_1(12b) \le 0.88062$ on $\{|A'|, |B'| \le 11\}$ (with shift-5 $\chi_4^2$ tail $\Pr(|A'| > 11) \le 2.38 \times 10^{-8}$, adding $\le 8 e_1 \Pr(|A'| > 11)$!) yields:
   $$B_{\rm Cat\,1} \le \mathbf{0.011463} \quad (\text{ALL-}S \text{ dressed } \le \mathbf{0.015632}\,\lambda).$$

2. **`Cat 2a` (`101,088` 1-Vertex-Touching `sq + {rect, L-bent, wrap-6}`, $\Psi_\perp = -\frac{4}{\sqrt 3} \operatorname{Im} U_p \cdot \operatorname{Im} U_h$):**  
   Deleting $p$ (1 face) leaves 3 links on $p$ (`C_4`) and $r$ links on $h$ (`r = 2` for all `31,104` rect and `67,392` L-bent; `r = 4` for all `2,592` wrap-6) mutually non-cofacial. Since the traceless projection $\Pi_0 \otimes \Pi_0$ is $S_2$-contractive, $\|\Psi_\perp\|_{\mathbb P}^2 \le \frac{4}{3} C_4 \|M_h\|_{L^2(S_2)}$ with $\|M_h\|_{L^2(S_2)} \le \sqrt{\text{ES}_4}$ ($r=2$) or $c_1(5b)\sqrt{\text{ES}_6}$ ($r=4$):
   $$B_{\rm Cat\,2a} \le \mathbf{0.001933} \quad (\text{ALL-}S \text{ dressed } \le \mathbf{0.003084}\,\lambda).$$

3. **`Cat 2b` (`25,920` 1-Vertex-Touching `sq + chair`, `rem_dim = 2`: $\Psi_\perp$ & $\chi_p\chi_{\rm chair}$):**  
   100% (`25,920/25,920`) admit `(3 on p, 3 on chair)` mutually non-cofacial under 1-face deletion of $p$ (and `(1, 3)` undeleted):
   - $\Psi_\perp$: $\frac{4}{3} C_4 \sqrt{\text{ES}_6} \implies B_{\rm Cat\,2b,\Psi_\perp} \le \mathbf{0.000230}$ (`dressed <= 0.000313 lam`).
   - $\chi_p \chi_{\rm chair} = 2u\chi_{\rm chair} + 2\operatorname{Tr}(\Pi_{\rm sc}(U_p - uI)^*\Pi_{\rm sc}(V_h))$: Minkowski gives $\|\chi_p\chi_{\rm chair}\|_{\mathbb P}^2 \le (2u\sqrt{\text{ES}_3} + \sqrt{4 C_4 \sqrt{\text{ES}_6}})^2$, yielding $B_{\rm Cat\,2b,\rm prod} \le \mathbf{0.002848}$ (`dressed <= 0.004350 lam`). Total `Cat 2b` $\le \mathbf{0.003078}$ (kept conservatively in full even if Route D `MH4H` absorbs `sq^k × 864 chairs`!).

4. **`Cat 2c` (`2,592` 3-Staple Books $(e_0; A_1, A_2, A_3)$, Exact Orthonormal Basis $\Phi_{00}, \Phi_{20}, \Phi_{02}, \Phi_{22}$ — Wave 119 `Patch M3J-2` synced!):**  
   Orient $p_1$ perpendicular to the coplanar pair $(p_2, p_3)$. The exact unit-Haar-norm 4D basis is $\Phi_{00} = X_{p_1} X_{\rm rect}$ (already in `#212`/`#214`), $\Phi_{20} = -\frac{4}{\sqrt 3}\operatorname{Im}(g_{e_0} g_{A_1}^*)\cdot\operatorname{Im}(g_{A_2} g_{A_3}^*)$, $\Phi_{02} = -\frac{4}{\sqrt 3}\operatorname{Im}(g_{A_1}^* g_{e_0})\cdot\operatorname{Im}(g_{A_3}^* g_{A_2})$, and $\Phi_{22}^{\rm true} = \frac{4}{3}\operatorname{Tr}((T_1^{\rm true})^T T_2^{\rm true})$ where $T_{1,ab}^{\rm true} = \frac{1}{2}\operatorname{Tr}(\sigma_a g_{e_0}\sigma_b g_{A_1}^*) = (R(g_{e_0}) M(g_{e_0}^* g_{A_1}))_{ab}$ and $T_2^{\rm true} = \mathcal B(g_{A_2} \otimes g_{A_3}^*)$ with $M(U)_{ac} = x_0\delta_{ac} - \epsilon_{acd} x_d$.
   - **Exact Partial-Isometry Lemma ($\mathcal B \mathcal B^* = I_9$):** Verified identically in exact integer arithmetic (`M2 @ M2^H == 16 * I_9`), proving $\|\mathcal B\|_{S_2\to S_2} = 1$, while $\|\mathcal M\|_{S_2 \to S_2} = \sqrt{3/2}$.
   - **Exact Split Identity (`err <= 3.61e-61`, Wave 119 `Patch M3J-2`):** $\Phi_{22}^{\rm true} = \frac{2}{\sqrt 3} u \Psi_{\theta(p_2, p_3)} + \frac{4}{3}\operatorname{Tr}(M(g_{e_0}^* g_{A_1} - uI)^T Q^{\rm true})$ with $Q^{\rm true} = R(g_{e_0})^T T_2^{\rm true}$. Deleting $p_1$ (`3` links on $A_1$) and integrating the two parallel middle links $m_2 \in A_2, m_3 \in A_3$ (verified 100% mutually non-cofacial on all `2,592` books!) bounds the second term squared by $\frac{16}{9}\cdot\frac{3}{2} C_4 \cdot (2\sqrt{\text{ES}_4}) = \frac{16}{3} C_4 \sqrt{\text{ES}_4}$, while $\Psi_{\theta(p_2, p_3)}$ uses `#202/#204` (`2`-face deletion of coplanar $p_2, p_3$). Together with $\Phi_{20}, \Phi_{02}$ ($\frac{4}{3} C_4 \sqrt{\text{ES}_4}$ each):
   $$B_{\rm Cat\,2c} \le \mathbf{0.000564} \quad (\text{ALL-}S \text{ dressed } \le \mathbf{0.002447}\,\lambda).$$

5. **`Cat 3a` (`41,472` Dumbbells — `38,880` 6-Link Independent + `2,592` Parallel-Face):**  
   $\Psi_{\rm dumb} = -\frac{4}{\sqrt 3}\langle \operatorname{Im} U_{p_1}, D_2(U_{e_0}) \operatorname{Im} U_{p_2}\rangle$. Since $p_1, p_2$ in 3D always share a coordinate direction (`#214` §4), `38,880` (`93.75%`) admit 2-face deletion with 3 independent links on $p_1$ + 3 on $p_2$, giving $\frac{4}{3} C_4^2$ (`#214` Eq. §4); the `2,592` directly facing pairs use 1-face deletion of $p_1$ ($\frac{8}{3} C_4$):
   $$B_{\rm Cat\,3a} \le \mathbf{0.000489} \quad (\text{ALL-}S \text{ dressed } \le \mathbf{0.000609}\,\lambda).$$

6. **`Cat 3b` (`72,576` 1-Edge $j=2$ Thetas), `Cat 4a` (`10,368` 2-Edge), `Cat 5` (`7,776` 3-Edge):**  
   Every graph in `Cat 3b, 4a, 5` is a `(square p, hexagon h)` theta sharing a $j = 2$ path $P$ of length $1, 2,$ or $3$, with two exact identities (`err <= 1.48e-61`):
   $$\Psi_{\theta(p, h)} = \sqrt 3\,u\,X_h + \operatorname{Tr}\!\big(\mathcal D(U_p - uI)^* V_h\big) = \frac{2}{\sqrt 3}\operatorname{Tr}\!\big(D_2(g_P)^T Q(g_{p\setminus P}, g_{h\setminus P})\big),$$
   where $\mathcal D = \sqrt 3\,\Pi_{\rm sc} - \frac{1}{\sqrt 3}\Pi_0$ has $\|\mathcal D\|_{S_2 \to S_2} = \sqrt 3$, and $Q = M(g_{p\setminus P} g_{h\setminus P}^*) R(g_{h\setminus P})$ has single-link linear map norm $\sqrt{3/2}$.
   - For **`Cat 3b`**: deleting $p$ (`3` links on $p\setminus\{e_0\}$) plus $r \in \{0, 1, 2, 3\}$ non-cofacial links on $h\setminus\{e_0\}$ (`54,432` have $r=2$, `2,592` have $r=3$, `10,368` have $r=1$, `5,184` have $r=0$) and exact per-type $\|X_h\|_{\mathbb P}$ (`rect <= 0.2797`, `L-bent <= 0.3819`, `chair <= sqrt(ES_3)`, `wrap6 <= sqrt(ES_6)`) yields **`B_{Cat 3b} <= 0.008017`** (`dressed <= 0.018425 lam`).
   - For **`Cat 4a` & `Cat 5`**: 100% (`10,368` and `7,776`) admit an undeleted non-cofacial pair `(1 j=2 edge on P, 1 j=1 edge outside P)`, giving $\|\Psi_\theta\|_{\mathbb P}^2 \le 2 (\mathbb E\operatorname{Tr}|K_{22}|^2)^{1/2} (\mathbb E\operatorname{Tr}|K_{11}|^2)^{1/2}$ (sharp `= 12` at $I_2$!), where $\mathbb E\operatorname{Tr}|K_{22}|^2 \le 9^{2/3}(\mathbb E\operatorname{Tr}|K_{22}|^6)^{1/3}$ uses `#211`'s `(2, 2)` Bernstein polynomial certified on $|A'|, |B'| \le 9$ (strictly containing $|A|, |B| \le 4$ with ZERO tail!). This yields **`B_{Cat 4a} <= 0.002780`** and **`B_{Cat 5} <= 0.001418`**.

### 1.3 Master 210-Bit Certified Summary Table for $|k| = 10$ (from `mech3j_result.json`)

| Category | Exact Supports | Basis Dims | Raw Weight ($b=1.020$) | Certified $B$ (`210-bit Arb`) | ALL-$S$ Dressed ($\lambda$ units) |
|---|---:|---:|---:|---:|---:|
| `Cat 1` Contractible 10-cycles | `520,992` | `520,992` | `0.399682` | **`0.011463`** | `0.015632` |
| `Cat 2a` 1-v `sq+{r,L,w6}` $\Psi_\perp$ | `101,088` | `101,088` | `0.077550` | **`0.001933`** | `0.003084` |
| `Cat 2b` 1-v `sq+chair` ($\Psi_\perp$) | `25,920` | `25,920` | `0.019885` | **`0.000230`** | `0.000313` |
| `Cat 2b` 1-v `sq+chair` ($\chi_p\chi_{\rm ch}$) | *(same)* | `25,920` | `0.019885` | **`0.002848`** | `0.004350` |
| `Cat 2c` 3-staple books (3 rem dims) | `2,592` | `7,776` | `0.005965` | **`0.000564`** | `0.002447` |
| `Cat 3a` Adjoint dumbbells | `41,472` | `41,472` | `0.021647` | **`0.000489`** | `0.000609` |
| `Cat 3b` 1-edge $j=2$ thetas | `72,576` | `72,576` | `0.037883` | **`0.008017`** | `0.018425` |
| `Cat 4a` 2-edge $j=2$ thetas (`4b = 0`) | `10,368` | `10,368` | `0.003682` | **`0.002780`** | `0.003722` |
| `Cat 5` 3-edge $j=2$ thetas | `7,776` | `7,776` | `0.001879` | **`0.001418`** | `0.001899` |
| **TOTAL 100% OF $|k| = 10$ (incl. `Cat 2b` prod)** | **`782,784`** | **`813,888`** | `0.588058` | **`0.029741`** (`73.8%` of `#214`) | `0.050480` |
| **TOTAL 100% OF $|k| = 10$ (excl. `Cat 2b` prod)** | **`782,784`** | **`787,968`** | `0.568173` | **`0.026893`** (`66.7%` of `#214`) | `0.046130` |

---

## 2. Strike 2 — Complete Closure of All 13,199,328 Simple Length-12 Cycles (`Thm M3J-2`)

Using exact translation invariance on the $6^3$ torus ($\times 216/24 = \times 9$, verified identically against full-vertex enumeration), our C++17 UBSan engine enumerates and classifies **every single one of the `13,199,328` simple length-12 cycles**:

1. **`6,858,864` Contractible Simple 12-Cycles ($j = 0$, $\mathbb Z_2^3$-neutral):**  
   100% satisfy $\alpha_{\rm nc} \ge 4$ (`32` exact `(ind, K, k0)` matching-split classes, 100% with $K = k_0 + k_1 \ge 6$). Applying the same 1-line deterministic $c_1(5b)/c_1(12b)$ Matching-Split bound certifies:
   $$B_{\rm contr\text{-}12} \le \mathbf{0.004955} \quad (\text{ALL-}S \text{ dressed } \le \mathbf{0.007055}\,\lambda).$$

2. **`6,340,464` Wrapping Simple 12-Cycles — ZERO $\mathbb Z_2^3$-Neutral Cycles!**  
   A vertex-simple 12-cycle on $6^3$ cannot wrap any axis twice (wrapping one axis twice takes 12 steps along that axis and revisits the origin at step 6). Therefore **ZERO (`0`)** wrapping simple 12-cycles lie in the neutral sector $j = 0$:
   - **`6,241,968`** in $j = 1$ (1 odd axis): `2,179,008` (`ind=6`), `3,698,784` (`ind=7`), `364,176` (`ind=8`) $\implies B_1 \le \mathbf{0.002514}$.
   - **`98,496`** in $j = 2$ (2 odd axes): `13,608` (`ind=6`), `41,472` (`ind=7`), `33,048` (`ind=8`), `10,368` (`ind=9`) $\implies B_2 \le \mathbf{0.000032}$.
   - Raw sum $B_{\rm wrap\text{-}12}^{\rm raw} \le \mathbf{0.002547}$ (`ALL-S dressed <= 0.003605 lam`).
   - **In `#214` Eq. (7) (squared nontrivial $\mathbb Z_2^3$ flux sectors, incl. Wave 119 `Patch M3J-1` $D_1 \le 0.000454$):**
     $$B_{0\text{-}\rm eq}(\text{wrap-12}) = \frac{\lambda}{0.1454}\!\left[\frac{(0.004532 + D_1 + B_1/\lambda)^2 - (0.004532+D_1)^2}{3} + \frac{(D_1 + B_2/\lambda)^2 - D_1^2}{3}\right] \le \mathbf{0.000066} \quad (\mathbf{38.6\times}\text{ CRUSH!!}).$$

3. **Combined $|k| = 10$ + All `13,199,328` Length-12 Simple Cycles:**
   - **Linear sum (no flux split on wrap-12):** $B \le \mathbf{0.037243 < 0.04030}$ (`92.4%` of `#214`).
   - **With `#214` Eq. (7) flux split on wrap-12:** $B_0 \le \mathbf{0.034763 < 0.04030}$ (`86.3%` of `#214`, or **`0.031915`** excluding `Cat 2b` $\chi_p\chi_{\rm chair}$).

---

## 3. Strike 3 — Tilted-Core Shift, Exact $b = 1.020$ Vertex Decay, & the $14 \le |k| \le 198$ Obstruction

### 3.1 `Thm M3J-3A` (`PROVED UNCONDITIONAL`): Exact Tilted-Measure Shift Under Isolated-Square Peeling

Under vertex-disjoint square peeling $k = k_{\rm core} + \partial S_{\rm vd}(k)$, every tilted plaquette $p \in I_{k_{\rm core}}$ is link-disjoint from $\operatorname{supp}(k_{\rm core})$, so **ZERO** tilt factors $g_p = 1 + u^4 X_p Y_p$ touch any link of $\operatorname{supp}(k_{\rm core})$. On a background link $e \notin \operatorname{supp}(k_{\rm core})$, each of its at most 4 spatial plaquettes carries $g_p = \exp(u^4 X_p Y_p - r_p)$ with $|u^4 X_p Y_p| \le \epsilon_t := 4 u^4 \le 0.014322$ and $0 \le r_p \le \frac{\epsilon_t^2}{2(1-\epsilon_t)}$. Thus:
- Per-staple effective coupling shifts by at most $b \mapsto b_{\rm tilt} = b + 4 u^4 \le \mathbf{1.034322}$ (`+1.404%`).
- Total non-exponential log-ratio remainder over 4 plaquettes obeys $\Delta_4 := \frac{2\epsilon_t^2}{1-\epsilon_t} \le \mathbf{4.162 \times 10^{-4}}$, shifting any $[-1, 1]$-valued expectation by at most $2\tanh(\Delta_4/4) \le \sinh(\Delta_4) = E_4 \le \mathbf{4.162 \times 10^{-4}}$.
- Computing the exact $4 \times 4$ aligned matched-link matrix $K_{11}(4 e_0, 4 e_0)$ via 210-bit Arb $SU(2)$ Bessel character expansion (cross-checked to 8 significant digits against $64^3$ Gauss–Legendre quadrature):
  - At $b = 1.020$: $\alpha = \mathbb E[x_0 y_0] = 0.49888575$, $\beta = \mathbb E[x_1 y_1] = 0.02276100$, top singlet singular value $\|K_{11}\|_{\rm op} = \alpha + 3\beta = \mathbb E[g \cdot h] = \mathbf{0.56716876}$, triplet singular value $\alpha - \beta = \mathbf{0.47612474}$.
  - At $b_{\rm tilt} = 1.034322$ including $E_4$: $\|K_{11}^{\rm tilt}\|_{\rm op} \le \mathbf{0.57114886}$ (**only `+0.702%` shift**; corresponding `#195` $w$ shifts by `+0.12%`, `0.19548 -> 0.19572`).

### 3.2 `Thm M3J-3B` (`PROVED UNCONDITIONAL`): Exact $b = 1.020$ Spin-$k$ & Vertex-Multiplicity Decay

At $b = 1.020$, the exact electric spin-weight ratios $r_k = c_k(b)/u(b)^k$ decay factorially faster than `#213`'s geometric proxy $r_2^{k-1}$, and combining exact $SU(2)$ intertwiner dimensions $I(k_1, \dots, k_d)$ with the no-self-pairing bound $k_i \le m_v$ and cubic lattice degree cap $d \le 6$ yields sharp half-edge vertex factors $V(m_v) := \max_{\sum k_i = 2 m_v,\, k_i \le m_v,\, d \le 6} I(k)\prod_i r_{k_i}^{1/2} / m_v!$:

| $k$ or $m_v$ | $r_k = c_k(1.020)/u^k$ | Inc. Ratio $r_k/r_{k-1}$ | Saving vs $r_2^{k-1}$ | Worst Vertex Partition ($d \le 6$) | $I(k)$ | Half-Edge $V(m_v)$ |
|---:|---:|---:|---:|---|---:|---:|
| `1` | `1.00000` | `1.0000` | `0.0%` | `[1, 1]` | `1` | `1.00000` |
| `2` | `0.68040` | `0.6804` | `0.0%` | `[1, 1, 1, 1]` | `2` | `1.00000` |
| `3` | `0.35012` | `0.5146` | **`24.4%`** | `[1, 1, 1, 1, 1, 1]` | `5` | `0.83333` |
| `4` | `0.14475` | `0.4134` | **`54.0%`** | `[2, 2, 1, 1, 1, 1]` | `6` | **`0.17010`** |
| `5` | `0.04999` | `0.3454` | **`76.7%`** | `[2, 2, 2, 2, 1, 1]` | `9` | **`0.03472`** |
| `6` | `0.01482` | `0.2965` | **`89.8%`** | `[2, 2, 2, 2, 2, 2]` | `15` | **`0.00656`** (`152×`!) |

### 3.3 `Obs M3J-1` (`OBSTRUCTION / NO-GO`): Why Isolated-Square Peeling + 1-HS Matching-Split Cannot Yet Close $14 \le |k| \le 198$

Synced directly with Agent 5 Wave 116 (`Obs E116-1` & `Obs E116-2`), two exact numerical barriers prove that **neither** isolated-square peeling inside `#213` at $w = 0.19548$ **nor** 1-HS matching-split on general long cycles can close the middle window $14 \le |k| \le 198$ by itself:

1. **Idealized $c_4 = 0$ ($m \ge 6$ Lower Floor) `#213` Occupied-Site DP Sweep:**  
   Even after deleting *all* $m = 4$ squares completely (which per Wave 116 `Obs E116-1` is a **strict lower floor**, undercounting 100% of touching `(4, 4)` and 40% of `(4, 6)` cores!), the `#213` occupied-site DP (`q = 0.858`, factor 4/word) explodes at frozen-exterior $w = 0.19548$ and collapses sharply only below Wave 116's thresholds ($w \le 0.15224$ single-cycle; $w \le 0.12310$ multi-word `#213` core):

   | Step Weight $w$ | 1-Cycle $[10, 198]$ | 1-Cycle $[14, 198]$ | `#213` DP $[10, 198]$ | `#213` DP $[20, 198]$ | `#213` DP $[80, 198]$ | `#213` DP $[140, 198]$ |
   |---:|---:|---:|---:|---:|---:|---:|
   | `0.19572` (tilted `#195`) | `0.65344` | `0.48139` | **`65.70240`** | `61.83698` | `29.25640` | `8.75279` |
   | `0.19548` (base `#195`) | `0.63072` | `0.46095` | **`59.67306`** | `55.87574` | `25.17854` | `7.15589` |
   | `0.17500` | `0.08779` | `0.03632` | `1.35811` | `0.56026` | `0.00056` | `0.00000` |
   | `0.15500` | `0.01858` | `0.00450` | `0.18421` | `0.02564` | `0.00000` | `0.00000` |
   | `0.14500` | `0.00850` | `0.00155` | `0.07333` | `0.00552` | `0.00000` | `0.00000` |
   | `0.12310` (`Obs E116-2`) | `0.00137` | `0.00013` | **`0.00943`** | `0.00015` | `0.00000` | `0.00000` |

2. **Adversarial Dense Hamiltonian Cycles vs Wave 116 `Obs E116-2` Active-Fraction Thresholds:**  
   While our certified single-link weights at $b_W = 1.020$ are **already below** Wave 116's targets ($w_{\rm unsplit} = u (\text{ES}_6)^{1/6} \le \mathbf{0.11509 < 0.12310}$, and $w_{\rm 1\text{-}HS} = u (E_{11, 6})^{1/6} \le \mathbf{0.14842 < 0.15224}$), explicit Hamiltonian cycles on $3\times 2\times 2$ ($n=12$), $4\times 2\times 2$ ($n=16$), and $3\times 3\times 2$ ($n=18$) show that worst-case dense cycles have $\alpha_{\rm nc}/n \in [0.333, 0.375]$ (below Wave 116's required $\theta_0 \ge 0.629$) and 1-HS matching-split fraction $K/n \in [0.500, 0.556]$ (below $\theta_1 \ge 0.948$), yielding worst-case effective step rates:
   - $3\times 2\times 2$ ($n=12$): `ind = 4/12` ($w_{\rm eff} \le 0.19026$), `MS = (2+4)/12` ($w_{\rm eff} \le \mathbf{0.18264}$);
   - $4\times 2\times 2$ ($n=16$): `ind = 6/16` ($w_{\rm eff} \le 0.18437$), `MS = (4+4)/16` ($w_{\rm eff} \le \mathbf{0.17881}$);
   - $3\times 3\times 2$ ($n=18$): `ind = 6/18` ($w_{\rm eff} \le 0.19026$), `MS = (2+8)/18` ($w_{\rm eff} \le \mathbf{0.18016}$).

---

## 4. Concrete Handoff & Open Target (`Open Target M3J-4`)

1. **What is now CLOSED inside `#214`'s $B_{\rm final}(< 200) \le 0.04030$:**
   - **100.000% of $|k| = 10$** (`782,784` supports / `813,888` basis vectors, ZERO omissions outside `sq × chair`): **`0.029741`** (`0.026893` excl. `Cat 2b` $\chi_p\chi_{\rm chair}$).
   - **100.000% of all `13,199,328` simple length-12 cycles**: **`0.004955`** contractible + **`0.000061`** (`#214` Eq. 7 $B_0$-eq for all `6,340,464` wrap-12!).
   - Together: **`0.034757 < 0.04030`** (`0.031909` excl. `Cat 2b` $\chi_p\chi_{\rm chair}$).
   - Note for coordinator / Route D (`MH4H`): once `MH4H`'s `864` chairs + `44,712` len-8 loops are added to `0.034757`, the **sum of low-degree trace bounds** will slightly exceed `#214`'s `0.04030` unless either (a) `Cat 1` + `Cat 3b` are compressed into `#214`'s `C` operator column (`0.1454` multiplier instead of `1.0`, or Route E's `Split-E113-1` operator-norm lift!), OR (b) `Cat 3b`'s `5,184` $r=0$ graphs are tightened via 2-face deletion (`-0.002`) and `Cat 1`'s `c_1(5b)=0.72435` is upgraded to `#195`/`K_11`'s `0.56717` (`-0.002`).
2. **Exact Missing Mechanism for `14 <= |k| <= 198` (`Open Target M3J-4`):**  
   `Obs M3J-1` + Wave 116 `Obs E116-2` prove that closing `14 <= |k| <= 198` at $b_W = 1.020$ requires **lowering the global/core step weight from frozen-exterior $w = 0.19548$ down to $w \le 0.12310$** (e.g., via non-frozen equilibrium exterior moments on the 4-coloring — note that our certified single-link equilibrium weight $u(\text{ES}_6)^{1/6} = \mathbf{0.11509}$ ALREADY clears $0.12310$ if active density reaches $\theta_0 \approx 0.91$, OR via **multi-link/plaquette-block equilibrium MGFs** that integrate all 4 links of a cofacial block jointly rather than leaving 50%–75% of links frozen!).
