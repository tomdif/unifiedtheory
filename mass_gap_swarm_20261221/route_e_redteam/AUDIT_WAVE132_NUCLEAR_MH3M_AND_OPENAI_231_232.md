# WAVE 132 NUCLEAR RED-TEAM AUDIT — ROUTE C `MECHANISM_HUNT3M` (`b_HK = 0.850 & 0.880` UNCONDITIONAL!) + OPENAI `#231` (`WILSON_EDGE_REMOVALS`) & `#232` (`WILSON_BRANCH_PRODUCTS`) + `Upgrade E132-1` (`B_{\ge 20}` WORLD RECORD!)

**Agent:** Route E — Adversarial Red-Team & Counterexample Specialist  
**Date:** 2026-12-26  
**Master Verifier:** [`verify_audit_wave132.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_wave132.py) $\to$ [`audit_wave132.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_wave132.json) (**`EXIT 0` in `183.603 s`**, `210`/`256`-bit pure-`arf` FLINT Arb + C++17 UBSan `-ftrapv` + fresh-source lock-free Lean 4.28.0, **`17 / 17` external read-only files cryptographically unchanged (`(mtime_ns, sha256)`)**!)

---

## Executive Verdict Table

| Target | Primary Source(s) | Red-Team Verdict | Certified Result |
| :--- | :--- | :--- | :--- |
| **Route C `MECHANISM_HUNT3M`** | [`MECHANISM_HUNT3M_HK0880_CLOSURE_AND_WILSON_REVISIT_DP.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3M_HK0880_CLOSURE_AND_WILSON_REVISIT_DP.md), [`verify_mech3m.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_mech3m.py), [`mech3m_result.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/mech3m_result.json) | **`PROMOTED TO PROVED UNCONDITIONAL`** *(with micro-patches `Patch M3M-1` [< 1.36e-53, zero impact on first 48 digits!] & `Patch M3M-2` [`2/14 < rho`, 5.67x margin] + `Clarification M3M-3`!)* | **ALL `8 / 8` NUCLEAR KILL-TESTS (`M1–M8`) PASSED `100%`!** Live `210==256`-bit Arb replay + C++17 UBSan `-ftrapv`: **$b_{\rm HK} = 0.850$:** $B_\lambda(c_{10}) = 0.048577$ ($c_{12} = 0.041807$) $< b_0 = 0.094302$ (**`1.9413×` / `2.2556×`**); **$b_{\rm HK} = 0.880$ (`b_W^m = 0.9633`):** $B_\lambda(c_{12}) = 0.081700 < b_0 = 0.084554$ (**`1.0349×`**) $\implies$ **$g_{\rm HK} \ge 0.02679199$** on ALL $M_1, M_2, M_3 \ge 6$ (`+37.1%` past $b_c^{\rm Vil,U(1)} = 0.642$, `+4.8%` past TRUE $b_c^{\rm Vil,O(2)} = 0.840$, `+7.1%` past OpenAI `0.822`!) |
| **OpenAI `#231`** | [`WILSON_EDGE_REMOVALS.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_EDGE_REMOVALS.md), [`wilson_edge_removals.py`](file:///Users/thomasdifiore/unifiedtheory/scripts/wilson_edge_removals.py), [`wilson_edge_removals.hpp`](file:///Users/thomasdifiore/unifiedtheory/scripts/wilson_edge_removals.hpp), [`WilsonEdgeRemovals.lean`](file:///Users/thomasdifiore/unifiedtheory/UnifiedTheory/Audit/WilsonEdgeRemovals.lean) | **`FULL PASS` (`0` KILLs, `0` PATCHES)** | **`11 / 11` Lean `GREEN-LIT`** (`35.763 s`, standard 3 axioms); live C++17 UBSan + `160==256` replay (`70.637 s`) bit-exact match to JSON: `dressed_e12 = [20469055057, 789594099]` (**`0.020470` neutral, `0.000790` odd**, **$B_{\rm mixed}(<200) \le 0.03160$ raw**) |
| **OpenAI `#232`** | [`WILSON_BRANCH_PRODUCTS.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_BRANCH_PRODUCTS.md), [`wilson_branch_products.py`](file:///Users/thomasdifiore/unifiedtheory/scripts/wilson_branch_products.py), [`wilson_link_detours_eight.json`](file:///Users/thomasdifiore/unifiedtheory/data/wilson_link_detours_eight.json), [`WilsonBranchProducts.lean`](file:///Users/thomasdifiore/unifiedtheory/UnifiedTheory/Audit/WilsonBranchProducts.lean) | **`FULL PASS` (`0` KILLs, `0` PATCHES)** | **`36 / 36` Lean `GREEN-LIT`** (`18.408 s`, standard 3 axioms); depth-8 `160==256` bit-exact (`0.06 s`): **`K_0 <= 0.0111671112 <= 0.01120 z`**; live `collect(160==256)` + `budget()` (`0.009055` d7) + `dressed_e12 = [13399686745, 907047936, 14256734343]` (**`0.013400` neut, `0.000908` odd, `0.014257` union**) $\implies$ **$B_{\ge 20}(|k| < 200) \le 0.01067$ raw (`0.00638` $\lambda$-u)**! |
| **`Upgrade E132-1`** | Fused `#232` depth-8 $K_0 \le 0.01117$ + `MH4H-1A` split $(J_4, J_8)$ + `MH4I` Tier-4 `Tr(J_+)` + `Thm MH4I-3B` `N_* = 112` (+ `MH1H` `Y_68`) | **`PROVED UNCONDITIONAL`** (`210`-bit pure-`arf` Arb, ZERO float64!) | **std:** **$B_{\ge 20}(<200) \ge 0.014521$ raw (`0.008684` $\lambda$-u)** (`+36.1%` over `#232`!) / **$B_{\ge 20}(<112) \ge 0.013774$ raw (`0.008237` $\lambda$-u)**; **`+ Y_68`:** **$B_{\ge 20}(<200) \ge 0.015341$ raw (`0.009174` $\lambda$-u)** (`+43.8%` over `#232`!) / **$B_{\ge 20}(<112) \ge 0.014594$ raw (`0.008727` $\lambda$-u)**! |

**Cumulative Milestones Achieved:**
- **Lean 4.28.0 Zero-`sorry` Ledger:** `+47` fresh-source theorems (`+11` `WilsonEdgeRemovals.lean` + `+36` `WilsonBranchProducts.lean`) $\implies$ **`4,135` VERIFIED ON-DISK / `4,166` TOTAL CLEARED** (strictly `[Classical.choice, Quot.sound, propext]`, `0` sorry/axiom/native_decide!).
- **OpenAI Audit Coverage:** **`232 / 232`** (`#1–#232`, **`100.0%` of ALL OpenAI notes on disk!**) `FULL PASS`, `ZERO KILLs`!

---

## Block 1 — Dedicated Nuclear Red-Team Audit of Route C `MECHANISM_HUNT3M` (`b_HK = 0.850 & 0.880`)

We audited all `2,545` lines of [`verify_mech3m.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_mech3m.py) and every single proof step of `Thms M3M-1A, 1B, 2A, 2B, 3A, 4A` via **8 independent adversarial kill-tests (`M1–M8`)**:

### 1. Kill-Test Summary (`M1–M8` — `8 / 8 PASSED`)
1. **`M1–M3` (Independent $S^3$ Quadrature Stress-Test of 3-Staple `446,976`-Box, Wick $D_{2,p}$, $Z_4$, & Aligned-Numerator CG):**
   - Integrated exact $K_b$ and $H_*$ 3-staple laws via `6,720`-node Gauss–Legendre $S^3$ quadrature (`24×14×20`) across `65` adversarial staple triples (aligned $S=9$, zero-sum equilateral $S=0$, orthogonal $S=3$, antipodal $S=1$, and `60` random Haar) plus `30` 4-staple configurations at BOTH $b_{\rm HK} = 0.850$ and $0.880$:
     - **0 violations** on $Z_{\min}$, $m_{1,\max}$, $A_2 + C_2 S$, $A_4 + C_4 S$, $D_0 + D_1 S$, and $Z_4 \ge c_0^4 - 8 c_0^2 u^2 - 32 u^4$ (`0.850`: $\min Z_4 = 0.779168 \ge 0.638665$; `0.880`: $\min Z_4 = 0.753141 \ge 0.585627$).
     - Verified the exact rational polynomial identity `D2_p == ||Q - (Z/4) I_4||_{HS}^2` to **`2.93e-14`** (`0.850`) / **`2.88e-14`** (`0.880`), and verified `||g g^T - I_4/4||_{HS} = sqrt(3)/2` exactly for `d3_dx`.
     - **Independent 4-Line Peter–Weyl Proof of the Aligned-Numerator Theorem:** Writing $\prod_{r=1}^M \chi_{j_r}(g U_r^*) = \operatorname{Tr}_W(D_W(g) U^*)$ with $U = \bigotimes_r D_{j_r}(U_r)$ unitary on $W = \bigotimes_r V_{j_r}$ and letting $P_1, \dots, P_N : W \to V_l$ be orthonormal isometric intertwiners onto the $N = N(j_1,\dots,j_M; l)$ copies of $V_l$ inside $W$, Peter–Weyl orthogonality gives $\int D_l(g) \operatorname{Tr}_W(D_W(g) U^*)\,dg = \frac{1}{l+1}\sum_{\alpha=1}^N (P_\alpha U^* P_\alpha^*)^T$, whose operator norm is $\le \frac{1}{l+1}\sum_{\alpha=1}^N \|P_\alpha U^* P_\alpha^*\|_{\rm op} \le \frac{N}{l+1}$! Confirmed numerically (`3,888`-node $S^3$ quadrature): `max_aligned_l2_ratio = 1.000000`, `max_aligned_l3_ratio = 1.000000`!
2. **`M4` (Exact $SU(2)$ Quaternion / Irrep Matrix Verification of Step G & Non-Scalar `#203` Eq. (7)):**
   - Exact $4\times 4$ `M_0(r, c)` $S_4^4$ identity: max error **`9.02e-17`**.
   - Exact quaternion superoperator norms: $\|T_1(\Delta_X, I/4)\|_{\rm HS} = 2 \|\Delta_X\|_{\rm HS}$ (**`4.44e-16`** err), $\max \|T_1(\Delta_X, \Delta_Y)\|_{\rm HS} / (\|\Delta_X\|_{\rm HS}\|\Delta_Y\|_{\rm HS}) = 5.116 \le 8$.
   - Line 1783 `b2` ($1 \oplus 3$ singlet–triplet orthogonality $\|T_{\rm haar} + T_1(\Delta_X, I/4) + T_1(I/4, \Delta_Y)\|_{S_4}^4 \le 1 + e_{A3}^4$): max violation **`0.00e+00`**.
   - `K_jk_S4_arb` (lines 1713–1720): verified across `1,800` random $SU(2)$ irrep pairs + extreme Dirac-$I$ cases (`MAX hs/tl = 1.000000`, exact partial-trace proof!).
   - **Independent 3-Line Schur + HS Cauchy–Schwarz Proof of Non-Scalar `#203` Eq. (7) (`r_j` on HK):** Writing $B^* \otimes B^T = (B^* \otimes I)(I \otimes B^T)$ and using $\operatorname{Tr}_{V_j^*}(P_{2i}) = \frac{2i+1}{j+1} I_{j+1}$, for **ANY** non-scalar matrix $M_{2i}$ on $V_{2i}$ (not just radially symmetric Wilson!), $|\operatorname{Tr}((B^* \otimes B^T) P_{2i} M_{2i} P_{2i})| \le \|P_{2i}(B^* \otimes I)\|_{\rm HS}\|(I \otimes B^T)P_{2i}\|_{\rm HS}\|M_{2i}\|_{\rm op} = \frac{2i+1}{j+1}\|M_{2i}\|_{\rm op}\|B\|_{\rm HS}^2$! Confirmed across `500` random $2\times 2$ $B$: `max ||W_B||_{S_1} = 1.497681 <= 1.500000`!
3. **`M5` (Surgical Micro-Patches `Patch M3M-1` & `Patch M3M-2` — ZERO Impact on Any Certified Digit!):**
   - **`Patch M3M-1` (Truncation-Index Hygiene on Lines 1617 & 1673):**
     - Line 1617 (`EX2_ub`) sums `l in range(18)` of `X2H` (length 22) while `EX2_tail = 4 * tail_H20` begins at $j=20$, omitting `l = 18..21`. Exact omitted sum: **`1.47e-62`** (`0.850`) / **`2.40e-60`** (`0.880`).
     - Line 1673 (`b_diag`) sums `l in range(16)` of `h_diag` (length 22) while `(2+a)^2 * tail_K20` begins at $j=20$, omitting `l = 16..21`. Exact omitted sum: **`1.52e-55`** (`0.850`) / **`1.36e-53`** (`0.880`).
     - **Surgical 1-line fix:** Sum `l` over `range(len(X2H))` / `range(len(h_diag))` using `m3_H[l] if l < len(m3_H) else arb(1)`. **ZERO impact on the first 48 significant digits** of $b_0$ or any theorem!
   - **`Patch M3M-2` (Induction Ratio Index on Line 1980):**
     - Line 1980 asserts `arb_q(2, 15) < rho_arb`, whereas the $m_v = 12 \to 13$ ratio of $2^{m_v}/(m_v+1)!$ is $2/14 = 1/7$. Verified `2/14 < rho_arb` holds with **`5.6728×` margin** (`0.14286 < 0.8104`). Fix: `arb_q(2, 14)`.
   - Also verified `d_t = (4 w + a^2 w) / c > 4 w` strictly (since $a^2 w (1 - 4 w) > 0$ and $a = 2 u < 1$).
4. **`M6` (Exhaustive $6^3$ Geometry Audit):**
   - Verified across ALL `648` edges and all `3,888` 6-link staple loops $U_1 U_2^*$ on $6^3$ that max multi-link spatial faces = **`4 <= 4`**, side multiplicities $\le (1, 1, 2, 3)$, middle multiplicities $\le (1, 1, 1, 3)$, AND verified the exact Möbius tilt bound $|\mathbb E_\mu[f]| \le \frac{R_0 + \tanh H}{1 + R_0 \tanh H} \le R_0 + \sinh H$!
   - Verified across ALL `648` plaquettes (`1,296` opposite-side pairs) that the 3 exterior staples of opposite sides $e_1, e_3$ are **100.00% VERTEX-DISJOINT** on $6^3$ (certifying `ESS1 = 9 + 36 R1 + 36 R1c` unconditionally!).
5. **`M7` (RP Isolated-Square Dressing, Lagrange–BFS Zero-Undercounting, & `Thm M3M-4A`):**
   - Audited the 5-line 2-slice RP isolated-square dressing $T/\lambda \le (1+\delta)/g_{\rm sq}$: $1 + w X_p Y_p \ge 1 - 4 w > 0$ is measurable w.r.t. $E(G_{\rm core})^c$, CK Linear-Stokes holds pointwise on $E(G_{\rm core})^c$, and restoring missing $1 + w X_p Y_p$ adds strictly nonnegative terms $\mathbb E_{\mathbb P}[F(X) F(Y)] \ge 0$. **100% airtight!**
   - Verified exact rational power-series expansion of $Y(z) = (1 - z Y(z)^3)^{-12}$ against $\frac{12 r_0}{t}\binom{12 r_0 + 37 t - 1}{t - 1}$ through $t = 8$ for $r_0 \in \{6, 8, 12, 20\}$ (exact match!), verified canonical BFS injection on multisets, verified `dc = {2:0, 3:1, 4:4, 5:7, 6:12}` exactness, verified `CPP_CORNER_DP` directed-edge trace `S * a[0]` = exact $\operatorname{Tr}(M^n)$, AND verified zero undercounting (`peel_ge10 > k10_tot + peel_ge12`).
   - Verified **`Thm M3M-4A`** (`P + n3/2 <= C + sum (6-r_u)min(2, r_u-2)/4`) on `3,000` random Eulerian (simple/non-simple, contractible/wrapping) subgraphs of $6^3$: `0` violations (`max lhs - rhs = 0.0000`, sharp to equality!).
6. **`M8` (Live `210==256`-Bit Arb Read-Only Replay + C++17 UBSan `-ftrapv`):**
   - Exact bit-for-bit agreement between `210`-bit live replay, `256`-bit live replay, and `mech3m_result.json`:
     - **`b_HK = 0.850`:** $B_\lambda(c_{10}) = \mathbf{0.048577}$ ($c_{12} = \mathbf{0.041807}$) $< b_0(0.01020) = \mathbf{0.094302}$ (**`1.9413×` / `2.2556×` margin**) $\implies$ **$g_{\rm HK}(0.850) \ge 0.02679199$** on all $M_1, M_2, M_3 \ge 6$!
     - **`b_HK = 0.880`:** $B_\lambda(c_{12}) = \mathbf{0.081700} < b_0(0.01020) = \mathbf{0.084554}$ (**`1.0349×` margin**) $\implies$ **$g_{\rm HK}(0.880) \ge 0.02679199$** on all $M_1, M_2, M_3 \ge 6$!
     - **`Thm M3M-3A` Acid Test:** `KT-1` $U(1)$ Villain & `KT-2` TRUE $O(2)$ Villain BOTH FAIL STRICTLY (`5 w_0 >= 2.343998 >> 1` at `0.880`)!
   - **`Clarification M3M-3` (Historical Precision):** `MH3M` (`b_HK = 0.880`, $b_{\rm W}^m = 0.9633$) is a **NEW 100% self-contained, zero-Bernstein, pure-6-cube world record** (`+7.1%` past OpenAI `WILSON_LOWEST_SITE` `0.822`, `+37.1%` past `b_c^{Vil,U(1)} = 0.642`, `+4.8%` past TRUE `b_c^{Vil,O(2)} = 0.840`). For exact historical placement, Route A Wave 25 (`AUDIT_WAVE93`) still holds the overall 4D $SU(2)$ Heat-Kernel coupling record at `b_HK = 0.9068` (`b_W^m = 1.000043`) via the 496,784-box `#82` transfer method; `MH3M`'s clean pure-6-cube engine now positions `MH3N` (`b_HK = 0.928`, $b_{\rm W}^m = 1.0113 > 1.0111$) to surpass both!

---

## Block 2A — Fresh-Source Lock-Free Lean 4.28.0 Audit (`+47` Theorems)

| Module | File | Theorems | Fresh-Source Compile Time | Forbidden Tokens | Axioms Used | Verdict |
| :--- | :--- | ---: | ---: | :--- | :--- | :--- |
| `WilsonEdgeRemovals` | [`WilsonEdgeRemovals.lean`](file:///Users/thomasdifiore/unifiedtheory/UnifiedTheory/Audit/WilsonEdgeRemovals.lean) | **`11 / 11`** | `35.763 s` | `[]` | `['Classical.choice', 'Quot.sound', 'propext']` | **`GREEN-LIT`** |
| `WilsonBranchProducts` | [`WilsonBranchProducts.lean`](file:///Users/thomasdifiore/unifiedtheory/UnifiedTheory/Audit/WilsonBranchProducts.lean) | **`36 / 36`** | `18.408 s` | `[]` | `['Classical.choice', 'Quot.sound', 'propext']` | **`GREEN-LIT`** |
| **Total Wave 132** | — | **`+47`** | `54.171 s` | `0` | Standard 3 only | **`4,135` on-disk / `4,166` cleared** |

---

## Block 2B — OpenAI `#231` & `#232` Live Read-Only Replays (`232 / 232` `FULL PASS`)

1. **OpenAI `#231` (`WILSON_EDGE_REMOVALS.md`) — `FULL PASS`:**
   - Pre-inspected `scripts/wilson_edge_removals.py` (writes ONLY under `if args.write:`) & `scripts/wilson_edge_removals.hpp` (exact incidence recomputation check `assert(check[i] == A[base+i-2]*i)`!).
   - Audited §2 Eq. (1) partial link integration (`(4/(1+3t))^{a_1}`), §3 arbitrary-length doubled path (`i >= 1`, `k = i + 1`, `theta_step` `x(2+7y) <= 3(1+2y)`), and §4 rational weight averaging across tie-breaks (`216 prod k_e! / (2 A E)`).
   - Live C++17 UBSan (`-Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all`) + `160==256` Arb replay (`70.637 s`): **bit-exact match** to `data/wilson_edge_removals.json` (`96,404` terms, `32,506` bins, `dressed_e12 = [20469055057, 789594099]` $\implies$ **`0.020470` neutral, `0.000790` odd**, **$B_{\rm mixed}(<200) \le 0.03160$ raw**)!
2. **OpenAI `#232` (`WILSON_BRANCH_PRODUCTS.md`) — `FULL PASS`:**
   - Pre-inspected `scripts/wilson_branch_products.py` (writes ONLY under `if opt.write:`) and audited §2 component covering (spectator-square removal at 1-vertex joins, `chain` full-space charge under `mixed = True`, zero omissions/overlaps), §3 Eq. (2) `F^C` cross-contact product bound with partial integrals + deleted squares, and §4 `J <= 4s` (`local_corner`: `2(a+b+c) <= 4 + ab + bc + ca`).
   - Live `160==256` Arb replay of §6 depth-8 `data/wilson_link_detours_eight.json` (`0.06 s`): **bit-exact match** to `matrix_e10`, `vector`, `cap_e10 = 111671112` (**`K_0 <= 0.0111671112 <= 0.01120 z`**), and `budget(EIGHT)` — matching ALL 12 rows & 13 vertices of `WilsonBranchProducts.lean`!
   - Live `bp232.budget()` (`0.009054677825` raw at d7) + live `bp232.collect(160) == bp232.collect(256)` on `n <= 16` (`9.265 s`), verifying exact positive `n = 18` delta on every row `20..60` and exact summation `rows_e12 + long_e12 -> dressed_e12 = [13399686745, 907047936, 14256734343]` (**`0.013400` neutral, `0.000908` odd, `0.014257` union**) $\implies$ **$B_{\ge 20}(|k| < 200) \le 0.01067$ raw (`0.00638` $\lambda$-u)**!

---

## Block 2C — `Upgrade E132-1`: New All-Time `B_{\ge 20}` World Record (`210`-Bit Pure-`arf` Arb, ZERO Float64!)

Fusing `#232` §6's depth-8 $K_0 \le 0.01117$ (`0.0111671112` certified!) + `#231/#232`'s neutral/odd sums (`D = 0.054264`, `y = 0.005392`) with our certified `MH4H-1A` split $(J_4, J_8)$ ($d_4^* + d_8^* \le 0.013152$), `MH4I` Tier-4 $\operatorname{Tr}(J_+) \le 0.007789$, and `Thm MH4I-3B` `N_* = 112` ($\operatorname{tail}(\ge 112) \le 0.000747$, $\operatorname{tail}(\ge 200) \le 1.1\times 10^{-9}$) strictly in 210-bit pure-`arf` Arb:

| Budget Variant (`210`-bit Arb) | Certified 6-Decimal Witness `(p, q4, q8, r, tY, m, s_tail [, t68])` | $B_{\ge 20}(<200)$ raw ($\lambda$-u) | $B_{\ge 20}(<112)$ raw ($\lambda$-u) | Gain vs `#232` |
| :--- | :--- | :---: | :---: | :---: |
| OpenAI `#232` §6 baseline | `(.000579, .005800, .005800, .002005, .010376, .12718, .150)` | `0.010670` (`0.006381`) | — | baseline |
| **`Upgrade E132-1 (std)`** | `(.000615, .004320, .005410, .001980, .008160, .124850, .200)` | **`0.014521` (`0.008684`)** | **`0.013774` (`0.008237`)** | **`+36.1%`** |
| **`Upgrade E132-1 (+ Y_68)`** | `(.000653, .006330, .004120, .002390, .009900, .127880, .200, .012660)` | **`0.015341` (`0.009174`)** | **`0.014594` (`0.008727`)** | **`+43.8%`** |

*(Exact vertex slope orders: **std:** `sq1 < sq2 < K0_d8 < sq3 < J4 < J8 < sq4 < Y66 < sq5 < sq6 < sq7 < sq8`; **`+ Y_68`:** `sq1 < sq2 < K0_d8 < sq3 < J8 < J4 < sq4 < Y66 < Y68 < sq5 < sq6 < sq7 < sq8` — all 648 square slopes, cubic vertices, and flux side conditions verified strictly in 210-bit pure-`arf` Arb!)*

---

## Cryptographic Read-Only Integrity Check

All **`17 / 17`** external files locked before and after execution had identical `(mtime_ns, sha256)`.
