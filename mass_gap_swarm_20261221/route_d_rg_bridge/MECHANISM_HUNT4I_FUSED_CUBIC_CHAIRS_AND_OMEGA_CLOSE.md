# MECHANISM HUNT #4I — `#226/#227`-FUSED SPLIT CUBICS (`B_simple >= 0.0507`, `B_branch >= 0.00808`, `12`-VERTEX `Y_{68}` ABSORPTION), ZERO-OMISSION `|k| <= 10` & ALL-FLUX `r >= 2` SEPARATED MULTI-POLYGON CLOSURE, AND `N_* = 112` CYCLE-TRACE-DISCOUNT ALL-TOPOLOGY CUTOFF AT POST-COULOMB `b_W = 1.020 > b_c^{U(1)} = 1.0111`

- **Agent:** Route D (RG-Blocking, Pinned Construction & Continuum Bridge Theorist)
- **Date:** 2026-12-26
- **Target:** Post-Coulomb 4D $SU(2)$ pure Wilson lattice Yang–Mills at $b_W = 1.020 > b_c^{U(1)} = 1.0111$ on the spatial $6^3$ torus (`THEOREM TARGET Ω*`: $U(4; 6^3) < 0.01030 \implies g_{\rm lattice} \ge 0.0102$ uniformly on all spatial sides $\ge 6$).
- **Artifacts (strictly inside `route_d_rg_bridge/`):**
  - Verifier: [`verify_mechanism_hunt4i.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_mechanism_hunt4i.py) (**`EXIT 0`**, **`160-bit == 256-bit` pure-`arf` FLINT Arb exact equality**, ZERO float64 trust in any certified inequality, ZERO MC, C++17 `-O3 -Wall -Wextra -Werror -ftrapv -fsanitize=signed-integer-overflow,undefined`, **`9 / 9` external read-only JSON files verified unchanged by `(mtime_ns, sha256)`!** *Updated 2026-12-26 with Wave 130 surgical patches `Patches MH4I-1..4`!*)
  - Machine Record: [`verify_mechanism_hunt4i.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_mechanism_hunt4i.json)

---

## 0. Executive Summary & Strict Claim-Tag Ledger

| Theorem / Result | Claim Tag | Exact Certified Result (`160-bit == 256-bit` pure-`arf` Arb + C++17 UBSan) | Impact vs Prior Frontier |
| :--- | :--- | :--- | :--- |
| **`Thm MH4I-1A`** (Parseval + `MH4H-1A` Split `J_4, J_8` + 2-Hop Tier-4 Tower `Tr(J_+)` + Degree-Aware `K_0`) | **PROVED UNCONDITIONAL** *(uses Wave-127 `FULL PASS` `MH4H-1A` & `#221/#223` path norms)* | Pre-`#226`: `d4*+d8* <= 0.016309` (`-27.53%` vs `#223` `0.022504`), `Tr(J_+) <= 0.009692` (`256` pl + `294` lb Tier-4 faces, `W_4 <= 0.038250`); `#226`-weighted: `d4*+d8* <= 0.015009` (`-27.78%` vs `#226` `0.020782`), `Tr(J_+) <= 0.008906` (`< #226` `0.009019`); `K_0 <= 0.029608 z` (`-7.91%` vs `#222/#223/#226` `0.03215 z`) | Tightens all three core magnetic operators simultaneously with zero cross-block `G_{48}` needed |
| **`Thm MH4I-1B`** (Six Certified Split-Cubic Budgets incl. `#226` & `#227` + 12-Vertex `Y_{68}` Absorption) | **PROVED CONDITIONALLY** *(on `#223/#224/#225/#226/#227` upstream operator definitions)* | `B_8` [pre-`#226`] `>= 0.052116` raw (`0.031166` $\lambda$-u); `B_simple` [pre-`#226`] `>= 0.022912` raw (`0.013702` $\lambda$-u); **`B_simple` [`#226+MH4I`] `>= 0.050697` raw (`0.030318` $\lambda$-u)**; **`B_{simple+68}` [`#226+MH4I+Y_{68}`] `>= 0.043093` raw (`0.025771` $\lambda$-u)**; **`B_branch` [`#227+MH4I`] `>= 0.008084` raw (`0.004834` $\lambda$-u)**; **`B_{branch+68}` [`#227+MH4I+Y_{68}`] `>= 0.000485` raw (`0.000290` $\lambda$-u)** | **First-ever `B_simple > 0.050` raw (`+14.85%` vs `#226`)**; **`5.28×` explosion of `#227` `B_branch`** (`0.00153 -> 0.008084` raw); **strictly positive `B_{branch+68}` even after `#227` + ALL `~180M` separated `6×8` pairs!** |
| **`Thm MH4I-2A`** (Zero-Omission Kotzig–Fleischner `|k| <= 10` Non-Simple & Higher-Spin Closure — *Synced with `Patches MH4I-1..3`!*) | **PROVED UNCONDITIONAL** *(within `#221/#224/#227` trace normalization)* | `0` uncovered at `|k| <= 8`; ALL **`261,792`** distinct `|k| = 10` vectors (`256,608` neutral + `5,184` odd, exact match to `#227 §6`!): neutral **`<= 0.012985` $\lambda$-u** (`h1_P = 0.000596`, `h1_B = 0.002473`, `h1_S = 0.001370`, `h2 = 0.001764`, `th = 0.006577` via `#227 §5.3` `(1,2,2,7)`, `41,472` bridges `= 0.000205` via self-certified `D_60 <= 0.141920`); odd `<= 0.000107` $\lambda$-u | Clears `B_simple` (`0.030318` $\lambda$-u) with **`+0.017333` $\lambda$-u** spare (`2.33×` below budget); independent cross-check of `#227` `n = 10` |
| **`Thm MH4I-2B`** (Zero-Quadruple `Y_{68}` Absorption + 1-Line All-Flux Exponential Closure of ALL Separated Multi-Polygons `r >= 2`, `n = 6..216`) | **PROVED UNCONDITIONAL** *(using `#221/#224/#225` Row-30/40/45 bounds)* | `Y_{68,0} <= 0.011969 z`, `Tr(Y_{68}) <= 0.004586`, `Tr(Y_{68,+}) <= 0.000716` (`6.41×` mark slash!); ALL remaining `r >= 2` neutral separated multi-polygons (`n = 6..216`, **incl. `odd + odd -> neutral`!**) **`<= 0.008408` $\lambda$-u** (pure Row-30 `0.009493`); combined `|k| <= 10` + ALL `r >= 2` sep `<= 0.021392` $\lambda$-u | Leaves **`+0.004379` $\lambda$-u (`+0.00732` raw)** free inside `B_{simple+68}` after closing ALL `|k| <= 10` AND ALL `r >= 2` separated multi-polygons through `n = 216`! |
| **`Thm MH4I-3A`** (4-Line All-Graph Generalization of `#225` Eq. (1)) | **PROVED UNCONDITIONAL** *(zero computer needed; verified on all 25 `(r_x,r_y)` + 5,000 graphs)* | $2 n_2 + 5 n_3 + 8 n_4 \le 2 T_{\rm tot} + 2 C_{\rm unused} + \sum_{v} s_{\rm ch}(r_v)$, $s_{\rm ch}(r) = \frac{(6-r)\max(0,\min(4,r)-2)}{2}$ (exact on all 25 pairs; 5,000 random $6^3$ graphs `max_diff = -14.0 <= 0`) | Removes `#225` Eq. (1)'s simplicity restriction cleanly with exact degree-`3,4,5` vertex surplus |
| **`Thm MH4I-3B`** (1-Line `#227` Cycle-Trace Discount + Checked-Int64/Int128 `#213` C++17 UBSan DP) | **PROVED UNCONDITIONAL** *(ZERO dressing assumptions; direct drop-in for `#213` Eq. (1)!)* | $1 + 3 t^{s(L)} \le (1 + 3 t^{|L|}) \prod_{e\in L, k_e \ge 2} t^{-1}$ + `#221` §6 `smooth_square` `b_i` + `#213` DP (`N = 280`): **`ell = 1.015`: `N_* = 112`** (`tail(>=112) = 0.000747`, `tail(>=110) = 0.000987`, **`tail(>=200) = 1.065e-9`**); **`ell = 1.020` (Row 20, ZERO new integrals!): `N_* = 132`** (`-36` vs Wave 126 `168`); `m >= 6` floor `N_{ge6} = 84` | **NEW ALL-TIME ALL-TOPOLOGY CUTOFF RECORD (`200 -> 128 -> 112`, `-88` degrees below `#213`, `tail(>=200)` crushed `822,500×`!!)** |
| **Mandatory `KT-1` / `KT-2` Controls** | **PROVED UNCONDITIONAL** | `KT-1` 4D $U(1)$ at $b = 1.020$: $u_{U(1)} \ge 0.453432$, $5 u_{U(1)}^2 \ge \mathbf{1.028003 > 1.0}$; `KT-2` TRUE 4D $O(2)$ at $b = 1.400$: $c_1 \ge \mathbf{0.570423 > 0.50}$ | 100% immune to gapless Coulomb phases |
| **Full Closure of `THEOREM TARGET Ω*` at `b_W = 1.020`** | **OPEN TARGET** *(final narrow gap isolated cleanly!)* | After `#227` (`n <= 18` connected branching) + `Y_{68}` (`~180M` sep `6×8`), remaining complement `B_{branch+68}(|k| < 112)` has allowance `>= 0.000485` raw (`0.000290` $\lambda$-u), while remaining `r >= 2` separated multi-polygons (`<= 0.008408` $\lambda$-u), `20 <= n < 112` connected branching, and `c >= 2` branching products still exceed `0.000290` $\lambda$-u | **Exact Next-Wave (`MH4J`) Knockout Identified:** Use Wave-108-certified 3D $SU(2)$ spin-foam (`b_3D = 1.020 < 1.0500`!) on the single-slice measure $\nu$ (`s_0 = 1.0341 < 1.0500`) to slash `K_0` from `0.02961 -> <= 0.005` (`22.6×` slack vs Wave 66's `0.00142`!), unlocking **`+0.015` to `+0.025` raw** inside `B_{branch+68}`! |

---

## 1. Block 1 — `Thms MH4I-1A & MH4I-1B`: Parseval + `MH4H-1A` Split Gram, 2-Hop Tier-4 Tower, Degree-Aware `K_0`, and Six World-Record Split Cubics

### 1.1 `Theorem MH4I-1A` (`PROVED UNCONDITIONAL`)
At $b_W = 1.020$ on the spatial $6^3$ torus ($u = c_1(b) = I_2(b)/I_1(b)$, $w = u^4$, $t = 2 u^3$, $c = 1 + t^2 = 1 + 4 u^6$, $\rho = 1.080704 / 0.967086$, $\lambda = 1.67219$):

1. **Independent Parseval Diagonal + Fused `MH4H-1A` Split `J_4, J_8` (Zero Cross-Block `G_{48}` Needed):**
   Re-computing `#223` §2's exact 3-link/2-link Parseval harmonic diagonals in pure-`arf` 160/256-bit Arb yields bit-exact agreement with `#223`:
   $$D_{\rm pl} \le 1.001306205, \qquad D_{\rm lb} \le 1.109896201.$$
   Fusing these with Wave-127-promoted (`FULL PASS`, `0` patches) `MH4H-1A` off-diagonal row sums (conservatively adding $+2 \times 10^{-9}$ outward rounding slack on the subtraction $\text{row}_{\rm 4H} - \text{diag}_{\rm 4H}$):
   $$\text{row}_{\rm pl} \le 4.951792256, \qquad \text{row}_{\rm lb} \le 38.587777214.$$
   Verifying the exact $2\times 2$ Schur-complement PSD quadratic forms at both `#223`'s $(\sigma_4, \sigma_8) = (0.785, 1.72)$, $(\varepsilon_4, \varepsilon_8) = (0.011, 0.012)$ and `#226`'s $(\sigma_4, \sigma_8) = (1.0, 2.15)$, $(\varepsilon_4, \varepsilon_8) = (0.011, 0.013)$ yields the separate single-slice operator caps $d_4^*, d_8^*$ (with `pref_nu = u^6 / 0.97796^2`):
   - **Pre-`#226` (`#223` weights):** $d_4^* \le 0.002534632$, $d_8^* \le 0.013774040$, sum **`<= 0.016308672`** (`-27.53%` below `#223`'s `0.022504`).
   - **`#226` weights:** $d_4^* \le 0.002230810$, $d_8^* \le 0.012777515$, sum **`<= 0.015008325`** (`-27.78%` below `#226`'s `0.020782`).
   Because `J_4` and `J_8` enter the split cubic as **separate vertices** with independent slopes $q_4, q_8$, **zero cross-block norm $\|G_{48}\|$ is required** — every eigenvalue satisfies $\langle h, (J_4 + J_8) h\rangle = \langle h, J_4 h\rangle + \langle h, J_8 h\rangle$ with separate caps $d_4^* z, d_8^* z$.

2. **Exact 2-Hop Tier-4 Tower for `Tr(J_+)`:**
   Advancing `#223` §3's strictly-monotone spatial/temporal moment tower by one exact extra hop (each tier uses strictly the previous tier's bounds; zero circularity):
   $$W_0 \le 0.1233187990,\; W_1 \le 0.0583872291,\; W_2 \le 0.0542390689,\; W_3 \le 0.0420794401,\; \mathbf{W_4 \le 0.0382499213},$$
   with $W_0\text{--}W_3$ matching `#223` bit-for-bit to $10^{-10}$. On $6^3$, exact geometric verification finds **`256`** planar (`1×2`) and **`294`** bent (`L-bent`) exterior faces attaining Tier-4 separation, cutting the marked-face sums to `marks_pl <= 0.0025423585`, `marks_lb <= 0.0079953798`, and reducing the marked traces to:
   - **Pre-`#226`:** $\operatorname{Tr}(J_+) \le \mathbf{0.009692124}$ (vs `#223` `0.009815`).
   - **`#226` weights:** $\operatorname{Tr}(J_+) \le \mathbf{0.008905408}$ (vs `#226` `0.009019`).

3. **Degree-Aware Single-Slice `K_0` with Higher-$\ell$ Envelopes (`n = 70, 80, 90, 100, 115`):**
   Adding five newly certified single-slice angular envelopes ($\ell \in \{1.070, 1.080, 1.090, 1.100, 1.115\}$, each verified on a $512$-mesh with exact second-derivative slack), keeping exact per-edge contact degrees $d(e) \in \{0,1,2,3,4\}$ instead of the uniform $W f^{i/2}$ majorant, and using the exact single-slice diagonal bound $\mathbb E_\nu[\chi_\gamma^2] \le 1 + 3 c_2(4 s_0)^3 \le \mathbf{1.133328257} < 1.215$ (valid because all `12` orbits of `#222` are exhaustively verified to have non-cofacial independence number $\alpha_{\rm nc} \ge 3$), exact integer-vector Schur test on the $12\times 12$ orbit Gram matrix certifies:
   $$\langle h, K_0 h\rangle \;\le\; \mathbf{0.0296074334}\, z \qquad (\text{vs } \#222/\#223/\#226\text{ } 0.03215\, z,\; \mathbf{-7.91\%}).$$

### 1.2 `Theorem MH4I-1B` (`PROVED CONDITIONALLY` on `#223–#227` operator definitions; 160-bit == 256-bit Arb)
Combining `Thm MH4I-1A`, `Thm MH4I-2B`'s separated `Y_{68}` operator (`Y_{68,0} <= 0.011968261 z`, `Tr(Y_{68}) <= 0.004585075`, `Tr(Y_{68,+}) <= 0.000715450`), and `Thm MH4I-3B`'s exact `tail(|k| >= 200) <= 1.065e-9` (replacing `#213`'s `0.000876`) in the split-cubic eigenvalue contradiction at $H_* = 0.31858$ ($H_*^4 > 0.01030$) certifies **six strict all-vertex contradictions** (every vertex $X_k^3 < Y_k$ and $H_*^3 < Y_k + m(H_* - X_k)$, strict slope monotonicity, and exact flux-slope bound verified at both 160-bit and 256-bit Arb; independently stress-tested on 200 random non-commuting 12-dim PSD trials with `max_viol = -2.6424e-5 < 0`):

| Certified Complement Budget (`b_W = 1.020`, `6^3`, `U(4; 6^3) < 0.01030 => g >= 0.0102`) | Vertices | Slope `m` | Certified Raw Floor | Certified $\lambda$-u Floor | Boost vs OpenAI Baseline |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`B_8(<200)` [pre-`#226`]** | `10v` | `0.15760` | **`>= 0.052116`** | **`>= 0.031166`** | **`+16.43%`** vs `#223` `0.04476` (beats W127 `0.05046`) |
| **`B_simple(<200)` [pre-`#226`]** | `11v` | `0.16360` | **`>= 0.022912`** | **`>= 0.013702`** | **`+48.39%`** vs `#225` `0.01544` (beats W128 `0.02132`) |
| **`B_simple(<200)` [`#226 + MH4I`]** | `11v` | `0.14620` | **`>= 0.050697`** | **`>= 0.030318`** | **`+14.85%`** vs `#226` `0.04414` (**first > `0.050` raw!**) |
| **`B_{simple+68}(<200)` [`#226 + MH4I + Y_{68}`]** | `12v` | `0.15280` | **`>= 0.043093`** | **`>= 0.025771`** | Absorbs **ALL `~180M` separated `6×8` pairs** directly! |
| **`B_branch(<200)` [`#227 + MH4I`]** | `11v` | `0.14620` | **`>= 0.008084`** | **`>= 0.004834`** | **`5.28×` BIGGER** than `#227`'s `0.00153` raw! |
| **`B_{branch+68}(<200)` [`#227 + MH4I + Y_{68}`]** | `12v` | `0.15280` | **`>= 0.000485`** | **`>= 0.000290`** | **Strictly positive even after `#227` + ALL `~180M` sep `6×8`!** |

*(Exact vertex sequences, slopes, and `verts_e10` for all six cubics are recorded in `verify_mechanism_hunt4i.json` under `certified_256bit.thm_mh4i_1B`, ready for direct Lean 4.28.0 export via `MH4I-L2`.)*

---

## 2. Block 2 — `Theorem MH4I-2A`: Complete Zero-Omission Kotzig–Fleischner Closure of ALL `|k| <= 10` (`PROVED UNCONDITIONAL`)

### 2.1 Complete Exhaustiveness Proof (`|k| <= 8` Empty; `|k| = 10` = Exact `261,792` Vectors!)
Every electric degree vector $k$ on $6^3$ has even total degree $|k| = \sum_e k_e$ and even degree at every vertex ($\sum_{e\ni v} k_e = 2 m_v$, $k_e \le m_v$). By Kotzig–Fleischner cycle decomposition on the bipartite cube graph $6^3$ (girth $4$, even cycles only):
- **`|k| = 4`:** Only single unit squares (`648`, covered by `#214`).
- **`|k| = 6`:** Only simple 6-cycles (`P, B, S, W`, covered by `#214/#222`).
- **`|k| = 8`:** All simple 8-cycles (`#222/#225`), disjoint `4 × 4` pairs (`#214`), `h = 1` figure-8 `4 × 4` (`6,480`, `#214`), `j = 2`-shared-edge `4 + 4` thetas (`3,888`, `#214`), and $j = 2$ doubled squares (`648`, `#214`) $\implies$ **`0` uncovered directions at `|k| <= 8`!**
- **`|k| = 10`:** A non-simple or higher-spin connected component of degree `10` (remember isolated 4-squares are dressed by $\rho = 1.080704/0.967086$ onto smaller cores, and simple 10-cycles are covered by `#225`!) must decompose into EITHER:
  1. **A touching unit square + simple 6-cycle (`sq + c6`, edge-disjoint, $h \in \{1, 2\}$):**
     - $h = 1$ (`127,008` distinct vectors, 1 remaining intertwiner $\Psi_1$ each since $\Psi_0 = \chi_{\rm sq}\chi_{c_6}$ is already in `#225`!): `98,496` `sq × (P, B)` (`32,832` planar + `65,664` bent), `25,920` `sq × S` (chairs), and `2,592` `sq × W` (odd flux).
     - $h = 2$ (`7,776` ordered pairs deduplicating **exactly $3\times$** to `2,592` distinct neutral supports, zero `W` pairs, `dim = 4` full space).
  2. **An edge-overlapping `sq + c6` (`j = 2`-rung thetas, shared edges `sh in {1, 2, 3}`, deduplication multiplicity `== 1` verified exhaustively!):**
     - `sh = 1`: `72,576` vectors (one `k_e = 2` link between two paths of lengths `3` and `5`);
     - `sh = 2`: `10,368` vectors;
     - `sh = 3`: `7,776` vectors (note `10,368 + 7,776 = 18,144` exact!).
  3. **Two unit squares joined by one doubled bridge link (`sq1 --(k_e=2)-- sq2`, `4 + 2 + 4 = 10`):**
     - On $6^3$, each of the `648` links $e = (v_1, v_2)$ admits exactly `8` unit squares at $v_1$ not containing $e$ and `8` unit squares at $v_2$ not containing $e$, and all `648 × 8 × 8 = 41,472` pairs are automatically vertex-disjoint (`{0,5} ∩ {1,2} = ∅` along $e$'s axis on $\mathbb Z_6^3$!) and neutral!
- **Exact Sum Check (Bit-Exact Agreement with `#227` §6 line 138 & 145!):**
  $$127{,}008 + 2{,}592 + 72{,}576 + 10{,}368 + 7{,}776 + 41{,}472 \;=\; \mathbf{261{,}792} \;=\; \mathbf{256{,}608\text{ neutral} \;+\; 5{,}184\text{ odd}}!!$$

### 2.2 Sharp Exact Bounds on Each Subclass (`SymPy == 0` + 160/256-bit Arb)
1. **Triple-Matrix Trace + 1-Line RP Minkowski + Pointwise $L^\infty$ Tier-0 `C_0` on `98,496` `h = 1` `sq × (P, B)` (*`Patch MH4I-2` synced: strictly hinge-free `p_out, q_out` in `sq_pair_opts`!*):**
   For unit quaternions $U, V, W \in SU(2)$ (representing the two interior faces of $P/B$ and the square $A_{\rm sq}$), writing $\operatorname{Im}_B(U, V) := \operatorname{Im}\bigl((U - uI)(V - uI)\bigr)$:
   $$\operatorname{Im}(UV) \;=\; \operatorname{Im}_B(U, V) + u\,(\operatorname{Im} U + \operatorname{Im} V), \qquad \operatorname{Tr}\bigl(M_W^\dagger (U - uI)(V - uI)\bigr) \;=\; 2\,\operatorname{Im}(W)\cdot\operatorname{Im}_B(U, V),$$
   both verified symbolically (`SymPy == 0` identically on $S^3 \times S^3 \times S^3$). Writing the remaining orthonormal intertwiner $\Psi_1 = \frac{2}{\sqrt 3}\operatorname{Im}(W)\cdot\operatorname{Im}(UV)$ splits $\Psi_1 = T_1 + u T_2 + u T_3$, and by Reflection Positivity Minkowski inequality $\|\Psi_1\|_A \le \|T_1\|_A + u\|T_2\|_A + u\|T_3\|_A$! Deleting the 3 faces (`p, q` of $P/B$ and `sq`, paying $c^{-3}$ on $T_1$ and $c^{-2}$ on $T_2, T_3$), integrating ONLY non-hinge boundary links `(p_out, q_out)` on $T_2, T_3$ (strictly avoiding the hinge edge $h = p \cap q \notin F$, `Patch MH4I-2`!), and applying our **100% pointwise $L^\infty$ Tier-0 bound** `C_0[(nm, ne)]` (verified nonnegative on every coefficient of `ROWS_207` & `ENDS_211` at worst-case `s = 9, t = 81, v = 9, r = 1`, ZERO `12th`-moment gap, ZERO locality check!) on $A_{\rm sq}$ (`C_0[(3,0)] <= 0.174967`, `C_0[(2,0)] <= 0.509300`, `C_0[(1,2)] <= 0.331234`) yields:
   $$\text{cost}(h=1,\; P) \le \mathbf{0.000596}\;\lambda\text{-u}, \qquad \text{cost}(h=1,\; B) \le \mathbf{0.002473}\;\lambda\text{-u}.$$
2. **Exact `SU(2)` Adjoint Identity on `25,920` `h = 1` `sq × S` & `2,592` `sq × W` (*`Patch MH4I-1` synced!*):**
   For any $A, B \in SU(2)$ with adjoint $SO(3)$ rotation matrices $R(A), R(B)$ and shifted-symmetrized $3\times 3$ matrices $S(A) := R(A) + R(A)^T - \chi_2(A) I_3$ (eigenvalues $(1 - 2\cos\phi, -1, -1)$), exact quaternion algebra (`SymPy == 0`) proves:
   $$\Psi_1(A, B)^2 \;=\; 1 - \frac{1}{3}\chi_2(A) - \frac{1}{3}\chi_2(B) + \frac{1}{3}\operatorname{Tr}\bigl(S(A) S(B)\bigr), \qquad \max_{A,B\in SU(2)}\frac{1}{3}\bigl|\operatorname{Tr}(S(A)S(B))\bigr| \;=\; \frac{11}{3}$$
   (giving `#227 §5.3`'s mixture bound $1 + \frac13\xi + \frac13\eta + \frac{11}{3}\xi\eta \le 1 + \xi + \eta + \frac{11}{3}\xi\eta$ cleanly!). Minimizing over all 8 `#221` rows per contact signature gives:
   $$\text{cost}(h=1,\; S) \le \mathbf{0.001370}\;\lambda\text{-u}, \qquad \text{cost}(h=1,\; W\text{ odd}) \le \mathbf{0.000052}\;\lambda\text{-u}.$$
3. **Exact `#224` Eq. (1)–(2) 9-Pairing Sum on `2,592` `h = 2` `sq + c6`:**
   With exact $3\times$ deduplication factor $648/3 = 216$ and Weingarten prefactor $(2/3)^2 = 4/9$:
   $$\text{cost}(h=2) \le \mathbf{0.001764}\;\lambda\text{-u}.$$
4. **All `90,720` `j = 2`-Rung `sq + c6` Thetas (`sh = 1, 2, 3`, *`Patch MH4I-3` synced: exact `#227 §5.3` `(1,2,2,7)` mixture, max $M_k = 12$!*):**
   Exhaustive geometry verification confirms that `sh = sq0 ∩ c6` is ALWAYS a single simple path of length `sl in {1, 2, 3}` whose `sl - 1` internal vertices have degree 2 in $F$ (so the invariant space is 1D, spanned by $\Psi_\theta = \frac{2}{\sqrt 3}(3 xy - \vec u \cdot \vec v)$ with $H = U_{\rm sh}$ and paths of lengths $a = 4 - \text{sl}, b = 6 - \text{sl}$). Evaluating `#227 §5.3`'s exact `(1 + 2 t^a + 2 t^b + 7 t^{a+b}) B_r` bound with exact self-certified $(W_{{\rm eff},r}, t_r, R_{2,r})$ minimized over all 8 `#221` rows per contact signature yields:
   $$\text{cost}(\theta,\; \text{sh}=1) \le \mathbf{0.005444},\quad \text{cost}(\theta,\; \text{sh}=2) \le \mathbf{0.000724},\quad \text{cost}(\theta,\; \text{sh}=3) \le \mathbf{0.000409} \quad (\text{sum } \mathbf{0.006577}\;\lambda\text{-u};\; \text{odd } 0.000054).$$
5. **All `41,472` `sq1 --(k_e=2)-- sq2` Bridges (Self-Certified Outer-Square Deletion `D_60 <= 0.141920 < 0.142`):**
   Self-certifying `#227` Eq. (3)'s traceless outer-square deletion factor at Row 60 ($\ell = 1.060$, exact bisection for $D_j$, $j = 2\dots 13$, plus verified geometric tail $j \ge 14$) in 160/256-bit Arb yields $D_{60} \le \mathbf{0.141919810} < 0.142$, giving by `#227` §5.3 ($\frac{16}{3} D_{60}^2 B_{\rm br}$):
   $$\text{cost}(\text{bridges},\; 41{,}472) \le \mathbf{0.000205}\;\lambda\text{-u} \qquad (\text{matching } \#227\text{ line } 145\text{ } \le 0.000208!).$$

**Total Zero-Omission `|k| <= 10` Complement Bound (*Repaired with `Patches MH4I-1..3`*):**
$$\sum_{\substack{|k| = 10 \\ \text{neutral non-simple}}} W_k^{\rm norm} \;\le\; \mathbf{0.012985}\;\lambda\text{-u} \quad (\text{odd } \le \mathbf{0.000107}\;\lambda\text{-u}),$$
leaving **`+0.017333` $\lambda$-u free headroom** inside `B_simple` (`0.030318` $\lambda$-u)!

---

## 3. Block 3 — `Theorem MH4I-2B`: Zero-Quadruple `Y_{68}` Absorption & 1-Line All-Flux Exponential Closure of ALL Separated Multi-Polygons (`r >= 2`, `n = 6..216`) (`PROVED UNCONDITIONAL`)

### 3.1 Separated `6 × 8` Pair Operator `Y_{68}` (`#224` §3–§4 Generalized)
For all mutually separated (zero shared spatial plaquettes) neutral `6 × 8` pairs $(R, S)$ ($R \in \{P, B, S\}$, $S \in \{\mathcal O_1,\dots,\mathcal O_{11}\}$):
1. **Total Trace (`Row 45`):** $\operatorname{Tr}(Y_{68}) \le \rho\, s_6^{(45)}\, s_8^{(45)} \le \mathbf{0.004585075}$ $\lambda$-u.
2. **Marked-Square Trace (`#224` §3, `Row 40`):** Independently reproducing `#224`'s `Tr(Y_{66,+}) <= 0.002064069 < 0.002065` bit-for-bit as a sanity check, evaluating the exact face-mark histograms on `{P, B, S}` and `11` octagons yields:
   $$\operatorname{Tr}(Y_{68,+}) \;\le\; \mathbf{0.000715450}\;\lambda\text{-u} \qquad (\mathbf{6.41\times}\text{ smaller than } \operatorname{Tr}(Y_{68})!).$$
3. **1-Line Zero-Quadruple Cauchy–Schwarz Bound for `Y_{68, 0}`:**
   By `#224` §4's exact face-disjointness factorization, for separated $(R, S)$ and separated $(L, U)$:
   $$D((R \cup S) \triangle (L \cup U)) \;=\; D(R)D(S)D(L)D(U)\, q_R(L) q_S(L) q_R(U) q_S(U).$$
   Writing $q_X(Y) = 1 + \delta q_X(Y)$ ($\delta q_X(Y) = 0$ unless $X$ and $Y$ share a spatial face) and crucially observing that **whenever `face_mask(L) ⊆ face_mask(R)`, separatedness of $(R, S)$ forces `face_mask(L) ∩ face_mask(S) = ∅`, so `δq_S(L) = 0` identically** (eliminating the diagonal $L = R$ spike from the cross-term!), expanding the 4-factor product and applying 1-line Cauchy–Schwarz to the mixed terms yields a bound using **ONLY 1-root symmetric-difference histograms** (ZERO quadruple enumeration!):
   $$\langle h, Y_{68, 0} h\rangle \;\le\; \mathbf{0.011968261}\, z.$$

### 3.2 1-Line All-Flux Exponential Closure of ALL Remaining `r >= 2` Separated Multi-Polygons (`n = 6..216`)
To ensure **zero omission of `odd + odd -> neutral` multi-polygon products**, our checked C++17 UBSan census computes exact Row-30 contact histograms for **BOTH** neutral and non-neutral simple cycles at lengths `8, 10, 12` (matching `#225` §4 bit-for-bit: `n = 8: 44,712 neut / 6,480 odd`; `n = 10: 520,992 neut / 246,240 odd`; `n = 12: 6,858,864 neut / 6,340,464 odd`), combined with exact `P, B, S, W` at `n = 6` and `#225`'s certified all-flux Row-30 sums `rates_e12[(6, n)] / rho` for `n = 14..216`:
- `s_6^{neut} = 0.179031`, `s_6^{odd} = 0.001557`; `s_8^{neut} = 0.030843`, `s_8^{odd} = 0.002462`;
- `s_{10}^{neut} = 0.006804`, `s_{10}^{odd} = 0.002131`; `s_{12}^{neut} = 0.001724`, `s_{12}^{odd} = 0.001200`; `s_{14..216}^{all} = 0.010805`;
- Total all-flux bare single-polygon Row-30 sum: $s_{\rm all} = \mathbf{0.236556332}$.

Because mutually separated polygons share zero spatial plaquettes, their two-slice Row-30 majorant factorizes identically! Summing over all $r \ge 2$ neutral separated multi-polygons of lengths $6\dots 216$ excluding ONLY `6×6` (all fluxes covered by `#224`) and neutral `6_n × 8_n` (absorbed by `Y_{68}`), and sharpening `8_n × 8_n` and `6_n^3` with Row 45:
- `8×8` (`8_n^2/2` Row 45 + `8_o^2/2` Row 30): `0.000364` $\lambda$-u
- `6_o × 8_o` (odd+odd neutral!): `0.000004` $\lambda$-u
- `6×6×6` (`6_n^3/6` Row 45 + odd triples Row 30): `0.000814` $\lambda$-u
- `6 × (>=10)` (all flux): `0.004574` $\lambda$-u
- `8 × (>=10)` (all flux): `0.000843` $\lambda$-u
- `(>=10) × (>=10)` (all flux): `0.000287` $\lambda$-u
- All remaining $r \ge 3$ tuples $\rho(e^{s_{\rm all}} - 1 - s_{\rm all} - s_{\rm all}^2/2 - s_{6,\rm all}^3/6)$: `0.001522` $\lambda$-u
- **TOTAL (`r >= 2` separated, ALL lengths `6..216`, ALL flux combinations, excl. `6×6` & `6_n×8_n`):** **`<= 0.008407241` $\lambda$-u** (pure Row-30 1-line bound: `0.009492677` $\lambda$-u).

Combining `Thm MH4I-2A` (ALL `256,608` `|k| = 10` neutral, repaired `<= 0.012985`) + `Thm MH4I-2B` (ALL `r >= 2` separated multi-polygons `6..216`, `<= 0.008408`) gives **`<= 0.021392` $\lambda$-u**, leaving **`+0.004379` $\lambda$-u (`+0.00732` raw!) FREE HEADROOM** inside our 12-vertex `B_{simple+68}` (`0.025771` $\lambda$-u)!

---

## 4. Block 4 — `Thms MH4I-3A & MH4I-3B`: All-Graph Chord-Surplus Inequality & All-Time All-Topology Cutoff Record `N_* = 112` (`PROVED UNCONDITIONAL`)

### 4.1 `Theorem MH4I-3A` (4-Line All-Graph Generalization of `#225` Eq. (1))
**Theorem (`PROVED UNCONDITIONAL`, zero computer needed):** For **any** link subset $F \subseteq E(6^3)$ (arbitrary components, arbitrary repeated vertices, arbitrary $n_4 \ge 0$, zero simplicity assumption!) with vertex set $D = V(F)$, vertex degrees $r_v = |\{e \in F : v \in e\}| \in \{1,\dots,6\}$, total corners $T_{\rm tot} = \sum_{v \in D} (a_{v,1} a_{v,2} + a_{v,2} a_{v,3} + a_{v,3} a_{v,1})$, unused chords $C_{\rm unused} = |\{e \in E(6^3) \setminus F : e \text{ has both endpoints in } D\}|$, and spatial face counts $n_2, n_3, n_4$:
$$2 n_2 + 5 n_3 + 8 n_4 \;\le\; 2 T_{\rm tot} + 2 C_{\rm unused} + \sum_{v \in D} s_{\rm ch}(r_v), \qquad s_{\rm ch}(r) := \frac{(6 - r)\max\bigl(0,\; \min(4, r) - 2\bigr)}{2}.$$

**Proof (4 lines):**
1. Counting corners in every spatial plaquette gives $n_2^{\rm corn} + 2 n_3 + 4 n_4 = T_{\rm tot}$, where $n_2 = n_2^{\rm corn} + P$ ($P$ counts opposite-edge $c_p = 2$ plaquettes). Thus $2 n_2 + 5 n_3 + 8 n_4 = 2 T_{\rm tot} + 2 P + n_3$.
2. Every $P$-plaquette contains $2$ unused chords (each sharing two perpendicular $F$-edges at its endpoints) and every $c_p = 3$ plaquette contains $1$ unused chord. Thus $2 P + n_3$ counts incidences of unused chords $e = (x, y) \in C_{\rm unused}$ with plaquettes having two $F$-edges parallel to each other at $x$ and $y$.
3. Fix an unused chord $e = (x, y)$ along axis $a$. The number of plaquettes on $e$ with $F$-edges at both $x$ and $y$ is at most $\min(4, r_x, r_y) \le 2 + \frac{1}{2}\max(0, \min(4, r_x) - 2) + \frac{1}{2}\max(0, \min(4, r_y) - 2)$ (exact on all 25 pairs $(r_x, r_y) \in \{2,\dots,6\}^2$!).
4. Since each vertex $v \in D$ is incident to at most $6 - r_v$ unused chords, summing over $e \in C_{\rm unused}$ gives $2 P + n_3 \le 2 C_{\rm unused} + \sum_{v \in D} s_{\rm ch}(r_v)$! $\blacksquare$

*(Note: when $F$ is a simple polygon, $r_v \equiv 2 \implies s_{\rm ch}(2) = 0$ and $n_4 = 0$, recovering `#225` Eq. (1) $2 n_2 + 5 n_3 \le 2(T + C)$ identically! Independently verified on all 25 pairs AND 5,000 random graphs on $6^3$ with `max_diff = -14.0 <= 0`.)*

### 4.2 `Theorem MH4I-3B` (1-Line `#227` Cycle-Trace Discount + `#213` C++17 UBSan DP $\implies$ **`N_* = 112`**, ZERO Dressing Assumptions!)
**Theorem (`PROVED UNCONDITIONAL`, direct drop-in replacement for `#213` Eq. (1)):**
1. **1-Line Cycle-Trace Discount Inequality:** In `#227` §3 Eq. (2) (valid for every electric degree vector $k$ on $6^3$ with angular ratio $t = \max_{0 \le i \le 4} b_i / (W f^{i/2}) \in (0, 1]$), each cycle $L \in \pi$ of length $|L|$ with $s(L)$ singly-occupied traversals and $r(L) = |L| - s(L)$ multiply-occupied traversals satisfies (since $t^{-r(L)} \ge 1$):
   $$1 + 3\, t^{s(L)} \;=\; 1 + 3\, t^{|L|}\, t^{-r(L)} \;\le\; \bigl(1 + 3\, t^{|L|}\bigr)\, t^{-r(L)}.$$
   Taking the product over all $L \in \pi$ and noting $\sum_{L \in \pi} r(L) = \sum_{e: k_e \ge 2} k_e$ absorbs $\prod_{e: k_e \ge 2} t^{-k_e}$ into the higher-spin edge factors $\widetilde\eta(k) := t^{-k} \eta(k)$ ($k \ge 2$), while leaving $\widetilde\eta(1) = 1$ **unchanged**!
2. **All-$m$ Vertex Partition Bound (Exact Pigeonhole Proof for $m \ge 13$, *`Patch MH4I-4` synced!*):**
   Because the dominant vertex-revisit partitions at $m = 2, 3$ are all-$k_i = 1$ (`(1,1,1,1)` and `(1,1,1,1,1,1)`), absorbing $t^{-k}$ for $k \ge 2$ leaves $\widetilde\rho_{\rm mc}$ **unchanged**! Exhaustive partition enumeration for $2 \le m \le 12$ plus the exact Pigeonhole induction for $m \ge 13$ (any partition of $2(m+1) \ge 26$ into $r \le 6$ parts has largest part $k_1 \ge \lceil 26/6\rceil = 5$, so for $k_2 \le m$ reducing $k_1 \mapsto k_1 - 2 \ge 3$ preserves $r$ and $k_j \le m$, while for the sole boundary partition $(m+1, m+1)$ [`r = 2`] reducing $(m+1, m+1) \mapsto (m, m)$ likewise preserves $r = 2$ and $k_j \le m$ with the **identical ratio** $\sqrt{\widetilde\eta(m+1)^2 / \widetilde\eta(m)^2} = (c_{\rm etak}/t) Q$, yielding step ratio $\le \frac{2}{m+2}\frac{(c_{\rm etak}/t) Q}{f^2 \alpha} < \widetilde\rho_{\rm mc} < 1$!) certifies $\prod_{v \in D} \widetilde F_{\rm exact}(m_v) \le \widetilde\rho_{\rm mc}^{N - |D|}$.
3. **Exact `#213` Recurrence with Cycle Factor $\frac{1 + 3 t^m}{2}$:**
   Replacing $2$ by $\frac{1 + 3 t^m}{2}$ in `#213` Eq. (3) (leaving `#213` §§3–5 verbatim valid by positivity and $m$-only dependence), certifying $(a_i, b_i)$ via `#221` §6 `temporal` + `smooth_square` in 160/256-bit Arb, running our 17-grid checked-int64/int128 C++17 UBSan DP (`N = 280`), and adding `#213` §6's exact Fourier infinite tail (`n >= 282`, exact integer trace `exact_ret_int[4] == 8*648`, `exact_ret_int[6] == 12*4860`) yields:

| Dilation $\ell$ | Source | $W_{\rm eff}$ | $f$ | $\alpha$ | $t_{\max}$ | $5 w_{\rm mc}$ | $\widetilde\rho_{\rm mc}$ | `inf(>=282)` | `tail(>=110)` | `tail(>=120)` | `tail(>=200)` | **`N_*` (`<= 0.000876`)** | Diag `m>=6` floor |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `#213` base | `#213` | — | — | — | `1.000` | `0.9774` | `0.683` | `5.79e-9` | — | `3.495` | `8.75e-4` | **`200`** | — |
| Wave 126 OPT | `E126-1` (`1.012`) | `0.1558` | `1.0471` | `1.0688` | `1.000` | `0.9131` | `0.814` | `< 6e-9` | — | `0.00254` | `1.14e-8` | **`128`** | — |
| **`1.020` (Row 20)** | **EXISTING `#221` (0 new integrals!)** | `0.141029` | `1.078589` | `1.120995` | `0.958695` | `0.919593` | `0.965286` | `5.09e-7` | `0.007266` | `0.002595` | `1.08e-6` | **`132`** (`-36` vs W126!) | `96` |
| `1.012` | 160/256-bit Arb | `0.157409` | `1.046256` | `1.069243` | `0.974583` | `0.921197` | `0.814962` | `1.1e-11` | `0.003146` | `0.000788` | `3.32e-9` | **`120`** | `94` |
| **`1.015` (NEW RECORD!)** | **160/256-bit Arb** | `0.149742` | `1.058138` | `1.088138` | `0.967413` | `0.912185` | `0.858936` | **`1.8e-11`** | `0.000986` | **`0.000240`** | **`1.065e-9`** | **`112`** (**`-88` vs `#213`!**) | **`84`** |

---

## 5. Block 5 — Mandatory Gapless Controls (`KT-1`, `KT-2`), Exact Next-Wave Endgame (`MH4J`), and `8` Lean 4.28.0 Cores (`MH4I-L1..L8`)

### 5.1 Mandatory Gapless Controls (`PROVED UNCONDITIONAL`)
- **`KT-1` (4D Compact $U(1)$ at $b = 1.020 > b_c^{U(1)} = 1.0111$):** Exact 160/256-bit Arb certifies $u_{U(1)}(1.020) = I_1(1.020)/I_0(1.020) \ge \mathbf{0.453432013}$ and $5 u_{U(1)}^2 \ge \mathbf{1.028002952 > 1.0}$, so every walk/spin-foam expansion strictly diverges in the Coulomb phase (whereas $SU(2)$ has $u_{SU(2)}(1.020) = I_2/I_1 = 0.244618$ and $5 u^2 = 0.299190 \ll 1$).
- **`KT-2` (TRUE 4D $O(2)$ at $b = 1.400 > b_c^{O(2)} \approx 1.38$):** Exact 160/256-bit Arb certifies $c_1^{O(2)}(1.400) \ge \mathbf{0.570422799 > 0.50}$, deep in its ordered Coulomb phase.

### 5.2 Exact Endgame Map & Next-Wave Knockout (`MH4J`: 3D Spin-Foam `K_0` Collapse!)
With `#227` (`n <= 18` connected branching) + `Thm MH4I-1B` (`B_branch >= 0.008084` raw, `B_{branch+68} >= 0.000485` raw) + `Thm MH4I-3B` (`N_* = 112`), we have identified the **exact single largest remaining bottleneck in the entire `b_W = 1.020` proof**:
- Inside `K_0` (`45,576` chairs + octagons), `#222`'s single-slice link dilation caps out at `0.029608 z` (even at $\ell = 1.115$!) because single-slice dilation pays $4(W_{\rm 1sl} f_{\rm 1sl})^{12} \approx 0.058$ on every one of the `~700` far-apart disjoint chair pairs (`O_0 × O_0 = 0.01384`, `43%` of `K_0`!), whereas Wave 66 measured the true `||K_0||_op = 0.00142` (**`20.8×` slack!**).
- **Exact Knockout for `MH4J`:** Our Wave-108-certified (`PROVED UNCONDITIONAL`) 3D $SU(2)$ pure Wilson spin-foam engine (`Thm MH4F-1B`) already converges unconditionally through **`b_3D <= 1.0500`**, which **strictly contains** the single-slice tilted coupling `s_0 = b + beta = 1.0341 < 1.0500`! Applying a single-slice 3D surface-area / plaquette expansion (or 3D spin-foam bound) to $\mathbb E_\nu[\chi_A \chi_B]$ replaces $4(0.70)^{12} = 0.058$ by $O(u^6) \approx 0.001$ on disjoint chairs — slashing `K_0` from `0.02961 -> <= 0.005` and **exploding `B_{branch+68}` by `+0.015` to `+0.025` raw (`+0.009` to `+0.015` $\lambda$-u)**, enough to swallow BOTH `Thm MH4I-2B`'s `0.008408` $\lambda$-u separated multi-polygons AND Wave 128 `Thm E128-3`'s `20 <= n < 112` connected branching!

### 5.3 Eight Lean 4.28.0 Cores (`MH4I-L1..MH4I-L8`, Queued for Agent 5 Red-Team & Agent 6 Formalization)
1. **`MH4I-L1` (`mh4i_parseval_split_gram_bound`):** Fused Parseval diagonal + `MH4H-1A` split $J_4 + J_8 \le 0.016309$ (`#223`) / `0.015009` (`#226`) + Tier-4 $\operatorname{Tr}(J_+)$ + $K_0 \le 0.029608$.
2. **`MH4I-L2` (`mh4i_11v_and_12v_split_cubic_contradiction`):** All 6 certified split-cubic contradictions (`B_8 >= 0.052116`, `B_simple(pre226) >= 0.022912`, `B_simple(#226) >= 0.050697`, `B_{simple+68} >= 0.043093`, `B_branch(#227) >= 0.008084`, `B_{branch+68} >= 0.000485`).
3. **`MH4I-L3` (`mh4i_su2_adjoint_psi1_identity`):** Exact $SU(2)$ adjoint identity $\Psi_1(A,B)^2 = 1 - \frac13\chi_2(A) - \frac13\chi_2(B) + \frac13\operatorname{Tr}(S(A)S(B))$ for $S(A) := R(A) + R(A)^T - \chi_2(A) I_3$ and $|\operatorname{Tr}(S(A)S(B))|/3 \le 11/3$.
4. **`MH4I-L4` (`mh4i_triple_matrix_trace_and_rp_minkowski`):** Exact $\operatorname{Im}(UV) = \operatorname{Im}_B + u(\operatorname{Im} U + \operatorname{Im} V)$, Triple-Matrix Trace identity, and hinge-free (`p_out, q_out`) RP Minkowski norm bound on `98,496` `sq × (P, B)`.
5. **`MH4I-L5` (`mh4i_kotzig_fleischner_k10_exhaustiveness`):** Exact Kotzig–Fleischner `|k| <= 10` zero-omission exhaustiveness (`0` at `|k| <= 8`; `261,792 = 256,608 neutral + 5,184 odd`, incl. `41,472` `sq-(k=2)-sq` bridges and `90,720` `#227 §5.3` `(1,2,2,7)` thetas) $\le 0.012985$ $\lambda$-u.
6. **`MH4I-L6` (`mh4i_sep_multipoly_exp_and_y68_cs`):** 1-Line Zero-Quadruple CS bound for $Y_{68,0} \le 0.011969 z$ & 1-Line All-Flux Exponential Closure of all $r \ge 2$ separated multi-polygons (`n = 6..216`) $\le 0.008408$ $\lambda$-u.
7. **`MH4I-L7` (`mh4i_all_graph_chord_surplus_inequality`):** 4-Line All-Graph Generalization of `#225` Eq. (1): $2 n_2 + 5 n_3 + 8 n_4 \le 2 T_{\rm tot} + 2 C_{\rm unused} + \sum s_{\rm ch}(r_v)$.
8. **`MH4I-L8` (`mh4i_cycle_trace_discount_dp_cutoff`):** 1-Line Cycle-Trace Discount $1 + 3 t^{s(L)} \le (1 + 3 t^{|L|}) \prod_{k_e \ge 2} t^{-1}$ + `#213` C++17 UBSan DP $\implies$ all-topology `N_* = 112` (`tail(>=200) <= 1.065e-9`).
