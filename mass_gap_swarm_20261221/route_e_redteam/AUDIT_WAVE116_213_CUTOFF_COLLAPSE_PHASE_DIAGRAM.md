# Wave 116 Strategic Proactive Lab — Exact `#213` Cutoff-Collapse Phase Diagram (Pure Wilson `1.020/1.015/1.012` & 4D Heat-Kernel `0.850–1.070`)

**Author:** Agent 5 (Route E — Adversarial Red-Team & Counterexample Specialist)  
**Date:** 2026-12-26  
**Verifier:** [`verify_audit_wave116.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_wave116.py) $\to$ [`audit_wave116.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_wave116.json) (**`EXIT 0` in `13.777 s`**, C++17 `N = 240` DP verified against Python to `1.92e-16`, **ALL `4 / 4` external files bit-for-bit `(mtime_ns, sha256)` unchanged**, zero root writes)

---

## Executive Headlines

1. **Red-Team Combinatorial Trap Caught & Solved (`Obs E116-1`):** Naively forbidding `m = 4` words at $r = 0$ (or forcing $j \ge 2$ for $r > 0$) inside `#213` Eq. (3) **UNDERCOUNTS**! Marking a traversal on a figure-8 pair `(4, 4)` touching at 1 vertex pulls an `m = 4` word to the front at $r = 0$, so forbidding `m = 4` at $r = 0$ drops **100%** of 1-vertex-touching square pairs (and drops `40%` of `(4, 6)` touching pairs!). We prove and brute-force-verify the **exact zero-undercounting 2-stage convolution** $F^{\rm core}_n(\emptyset) = \sum_{n_1 + n_2 = n} (F^{\ge 6}_{n_1} * F^{(4,\text{no-iso})}_{n_2})$, tracking both Case 1 (`gamma_1` hits $S$ on $j \ge 1$ sites, $\le \min(5184, 96 r)$) and Case 2 (`gamma_1` misses $S$ and pairs with a touching partner `gamma_2` via exact `8 / 96 / 160` overlap census) with **ZERO** monotonicity assumptions on $F^{(4,\text{no-iso})}(r)$!
2. **Exact Step-Weight Target `w_*` for Closing `|k| >= 10` on Pure Wilson `b_W = 1.020` (`Obs E116-2`):**
   - **With `#195`'s factor `4` per closed word** (Rigorous Square-Peeled `#213`):
     $$\sum_{|k| \ge 10} \le 0.015 \;\Longleftrightarrow\; \mathbf{w_{\rm eff} \le 0.12310}, \qquad \sum_{|k| \ge 10} \le 0.005 \;\Longleftrightarrow\; \mathbf{w_{\rm eff} \le 0.11207}.$$
   - **With Coupled-Pair Schatten–Hölder (NO factor `4` per cycle, $\sum_{n\ge 10} \frac{c_n}{2n} w^n$):**
     $$\sum_{n \ge 10} \le 0.015 \;\Longleftrightarrow\; \mathbf{w_{\rm eff} \le 0.15224}, \qquad \sum_{n \ge 10} \le 0.005 \;\Longleftrightarrow\; \mathbf{w_{\rm eff} \le 0.13840}.$$
   - Comparing directly to Route C `Thm M3I-3F` & Route D `Thm MH4G-6B`: an unsplit link has $u (K_{0,6})^{1/6} = \mathbf{0.11511} \ll 0.15224$, and a 1-Gaussian matching-split link has $u (E_{11,6})^{1/6} = \mathbf{0.14838} < 0.15224$, yielding exact required active fractions $\theta_0^{\rm unsplit} \ge \mathbf{0.629}$ or $\theta_1^{\rm 1\text{-}HS} \ge \mathbf{0.948}$ on $n \ge 10$ simple cycles!
3. **160-Bit Certified Pure Wilson `b_W = 1.015` & `1.012` (`> b_c^{U(1)} = 1.0111`):** Dropping `b_W = 1.020 -> 1.015 -> 1.012` certifies `w <= 0.19548 -> 0.19434 -> 0.19362`, pulling the unpeeled `#213` cutoff down from `200 -> 190 -> 184` (`<= 0.001`) and `176 -> 166 -> 160` (`<= 0.015`), slashing `tail[200]` by **`3.36×`** (`0.000260`) and **`7.23×`** (`0.000121`)!
4. **STRIKE 2 BLOCKBUSTER — 4D $SU(2)$ Heat-Kernel $K_b$ (`Thm M3I-4A` + `#213` on $6^3$):**
   - **At `b_HK = 0.928` (`b_W^{\rm match} = 1.0113 > b_c^{U(1)} = 1.0111` — STRICTLY POST-COULOMB!):** `w_HK <= 0.15665` collapses the **100% UNCONDITIONAL, ZERO-EXTRA-PROOF UNPEELED `#213` CUTOFF** **`5×` FROM `200` STRAIGHT DOWN TO `N_* = 40`** (**$\sum_{|k|\ge 40} W_k^{\rm HK} \le \mathbf{0.012753}$**!!), and down to **`N_* = 30`** square-peeled / **`N_* = 26`** `(4,6)`-peeled!
   - **Honest Verdict on `|k| >= 6` / `|k| >= 8`:** `#213 + Thm M3I-4A` alone does **not** crush `|k| >= 6` (`sq-p t[6] = 0.794`, `t[8] = 0.507`, `t[10] = 0.371`) at `b_HK = 0.928` because $0.15665 > 0.12310$. **HOWEVER**, shrinking the finite window **`5×–7.7×`** (from `|k| < 200` to `|k| < 40` unpeeled / `< 26` peeled) PLUS the bare coupling advantage $(u_{\rm HK}(0.928)/u_W(1.020))^n = (0.811)^n$ (**`5×` smaller at $n = 8$, `8×` smaller at $n = 10$, `67×` smaller at $n = 20$!**) makes **4D Heat-Kernel `THEOREM TARGET Ω*` at `b_HK = 0.928` (`b_W^{\rm match} = 1.0113`) dramatically faster to close unconditionally than Pure Wilson `1.020`!**

---

## §1. Strike 1 — Pure Wilson `#213` Cutoff-Collapse Phase Diagram (`6^3`)

### §1.1 Exact 160-Bit Certified `#195 + #213` Unpeeled Thresholds (`b_W = 1.020, 1.015, 1.012 > b_c^{U(1)} = 1.0111`)

| $b_W$ | Certified `w` (`#195`, 160-bit) | Unpeeled `N*(<= 0.015)` | Unpeeled `N*(<= 0.005)` | Unpeeled `N*(<= 0.001)` | `tail[200]` | Gain vs `1.020` |
|---:|---:|---:|---:|---:|---:|---:|
| **`1.020`** | `0.19548` | `176` | `186` | `200` | `0.000875` | `1.00×` |
| **`1.015`** | `0.19434` | **`166`** | **`176`** | **`190`** | **`0.000260`** | **`3.36×`** |
| **`1.012`** | `0.19362` | **`160`** | **`170`** | **`184`** | **`0.000121`** | **`7.23×`** |

### §1.2 Exact Zero-Undercounting 2-Stage Square-Peeled Sweep (`N = 240` C++17 DP, `1.92e-16` vs Python)
*(Note: our chord-only `sq-p` / `(4,6)-p` bounds do not yet incorporate `#213` §5's affine prefix table, so for any $n$ one takes $\min(\text{sq-p}, \text{unpeeled } \#213)$! At $w \le 0.165$, where low-mid degrees $n \le 44$ dominate, square-peeling crushes `t[10]` by **`9×–10×`** and `(4,6)`-peeling by **`21×`**!)*

| Step weight $w$ | Unpeeled `N*(.015)` | Unpeeled `t[10]` | Rigorous Sq-Peeled `N*(.015)` | Sq-Peeled `t[10]` | Sq-Peeled `t[20]` | `(4,6)`-Peeled `N*(.015)` | `(4,6)`-Peeled `t[10]` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `0.19548` (`W 1.020`) | `176` | `889.24` | `min(228,176)=176` | `350.56` | `344.24` | `min(226,176)=176` | `137.49` |
| `0.18500` | `110` | `112.66` | `min(124,110)=110` | `17.02` | `14.19` | `min(116,110)=110` | `6.63` |
| `0.17500` | `74` | `26.99` | `72` | `3.044` | `1.751` | `66` | `1.255` |
| `0.16500` | `52` | `8.314` | **`44`** | `0.889` | `0.311` | **`38`** | `0.385` |
| `0.15664` (`HK 0.928`) | `40` | `3.430` | **`30`** | `0.371` | `0.081` | **`26`** | `0.166` |
| `0.15500` | `38` | `2.901` | **`28`** | `0.315` | `0.063` | **`24`** | `0.142` |
| `0.14500` | `30` | `1.073` | **`20`** | `0.120` | **`0.0128`** | **`16`** | `0.0559` |
| `0.13500` | `22` | `0.404` | **`16`** | `0.0468` | **`0.0025`** | **`12`** | `0.0224` |
| `0.12500` | `18` | `0.151` | **`12`** | `0.0180` | **`0.0005`** | **`10`** | **`0.0089`** |

*(Caveat for physical Wilson application: peeling isolated squares under `#207`'s $\prod (1 + w_{\rm sq} X_p Y_p)$ tilt multiplies the norm by $T/\lambda \le 1.1175$ and shifts the tilted `#195` step weight slightly from `0.19548 -> ~0.197–0.198`; the unpeeled `#213` column needs ZERO tilt!)*

---

## §2. Strike 2 — 4D $SU(2)$ Heat-Kernel $K_b$ (`Thm M3I-4A` + `#213` on $6^3$!)

We certified **`b_HK = 0.950`** (`b_W^{\rm match} = 1.0333`) directly via 210-bit pure-`arf` Linear-Stokes + Casimir bypass (`Q5 = 0.634`, `w_HK <= 0.16418`) alongside Route C Wave 114's `Thm M3I-4A` rows (`0.850, 0.928, 1.000, 1.040, 1.060, 1.070`), and evaluated **100% unconditional `#213` tails** directly from `data/wilson_occupied_tail.json["rows"]`:

| $b_{\rm HK}$ | $b_W^{\rm match} = b_{\rm HK} + \frac{1}{12}$ | Certified $w_{\rm HK}$ (210-bit) | **UNPEELED `N*(<= 0.020)`** *(100% Uncond.!)* | Unpeeled `t[10]` | Unpeeled `t[20]` | Unpeeled `t[40]` | **Sq-Peeled `N*(<= 0.020)`** | Sq-Peeled `t[6]` | Sq-Peeled `t[8]` | Sq-Peeled `t[10]` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0.850` | `0.9333` | `0.13019` | **`20`** | `0.2524` | **`0.01242`** | `0.000005` | **`12`** | `0.1552` | `0.0605` | `0.0296` |
| **`0.928`** | **`1.0113 > 1.0111`** | **`0.15665`** | **`40`** | `3.4331` | `0.83890` | **`0.012753`** | **`30`** | `0.7940` | `0.5068` | `0.3710` |
| **`0.950`** | **`1.0333`** | **`0.16418`** | **`50`** | `7.5995` | `2.68678` | `0.099534` | **`40`** | `1.3911` | `1.0103` | `0.8127` |
| **`1.000`** | **`1.0833`** | **`0.18059`** | **`90`** | `57.445` | `38.6316` | `7.948793` | `90` | `8.3639` | `7.6896` | `7.2660` |
| `1.040` | `1.1233` | `0.19364` | `158` | `579.70` | `527.344` | `305.6951` | `158` | `181.17` | `180.15` | `179.41` |
| `1.060` | `1.1433` | `0.20001` | `218` | `3025.97` | `2940.87` | `2356.68` | `218` | `2747.06` | `2745.81` | `2744.85` |
| `1.070` | `1.1533` | `0.20312` | `248` | `8378.99` | `8271.44` | `7333.66` | `248` | `18190.2` | `18188.8` | `18187.8` |

### Strategic Takeaway for the Swarm
1. **For Pure Wilson `THEOREM TARGET Ω*` (`b_W = 1.020` / `1.015`):** Pure single-link `#213` cannot reach `|k| = 10` even with exact square-peeling (`w_W = 0.19548` vs required `w_* = 0.12310`). Closing the remaining finite window `10 <= |k| <= 198` inside `#214`'s `B_final(<200) <= 0.04030` **MUST** use coupled-pair (no-factor-4) step weights reaching **`w_eff <= 0.15224`** (`<= 0.13840` for `<= 0.005`) — which is **within `2.5%`** of Route C/D's already-certified 1-Gaussian HS link weight `0.14838` (and easily beaten by unsplit links `0.11511`)!
2. **For 4D Heat-Kernel `THEOREM TARGET Ω*` (`b_HK = 0.928`, `b_W^{\rm match} = 1.0113 > b_c^{U(1)} = 1.0111`):** **UNPEELED `#213 + Thm M3I-4A` ALREADY CRUSHES THE ENTIRE `|k| >= 40` TAIL TO `0.012753` UNCONDITIONALLY** (with ZERO new proofs!), leaving ONLY the tiny finite window **`|k| <= 38`** at bare link weight $u_{\rm HK}(0.928) = 0.1984$ (which suppresses `n = 8..38` loops by **`5×–600×`** relative to Pure Wilson `1.020`!) — making `b_HK = 0.928` (`b_W^{\rm match} = 1.0113`) and `b_HK = 0.950` (`b_W^{\rm match} = 1.0333`) an **EXTREMELY** fast secondary closure target!
