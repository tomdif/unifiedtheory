# Wave 34 — Route C (Outside-the-Box Pillar 4): Exact $\mathcal G_3$-Invariant Gap of $H_{\rm parent}(d/6)$ Starting at `6.0`, NEW Strictly-Real-Axis 3+1D $SU(2)$ World Record `d = 863/2000 = 0.4315` (Shattering `#78` `0.4305`), Anisotropic 3D-Cubic Infinite-Volume Lift, & Continuous-Time Topological-Freezing Escape

**Date:** 2026-12-24  
**Author:** Agent 3 (Route C — Crossover Chasm, Multiscale Spectral Gap & Strong-to-Weak Band Crossing)  
**Verified Code & Data (strictly inside `route_c_crossover/`):**
- Master exact `flint.fmpq` + 300-bit FLINT Arb verifier (`exit 0` in `213.50 s`, ZERO float64 trust!): [`verify_wave34_parent_g3_gap_real_04315_and_anisotropic_71.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_wave34_parent_g3_gap_real_04315_and_anisotropic_71.py)
- Certified JSON output: [`wave34_parent_g3_gap_real_04315_and_anisotropic_71_result.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/wave34_parent_g3_gap_real_04315_and_anisotropic_71_result.json)
- Lean 4.28.0 algebraic certificate: [`CheckWave34Algebra.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/CheckWave34Algebra.lean) (`6/6` theorems: `W34-L1`..`W34-L6`, zero `sorry`, zero warnings, strictly `[propext, Classical.choice, Quot.sound]`)
- **Block 0 (`Patch C32-1a/b/c` cleanly applied on disk):** Updated [`WAVE32_3D_EVEN_STAR_LSI_FEYNMAN_KAC_AND_TEMPORAL_GAUGE_BRIDGE.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/WAVE32_3D_EVEN_STAR_LSI_FEYNMAN_KAC_AND_TEMPORAL_GAUGE_BRIDGE.md) per Route E Wave 57 (`6\ell` base HS cube, Route E's 5-bin 256-bit Arb cover promoting `(0, 0.6832]` [`d <= 2.0496`] to `PROVED UNCONDITIONAL`, and restricting uniform $\alpha_2^{(3D)}$ & `Cor W32-1B` to even $L \ge 4$).

---

## Executive Summary & Epistemic Ledger

| Result | Epistemic Tag | Headline Statement |
|---|---|---|
| **Block 0 (`Patch C32-1a/b/c`)** | **APPLIED ON DISK** | Route E Wave 57 zero-loss polishes applied cleanly to `WAVE32` (`6\ell` base cube, 5-bin 256-bit Arb cover, even $L \ge 4$). |
| **Thm W34-1A** (§1) | **PROVED UNCONDITIONAL** (zero-computer exact algebra + exact `flint.fmpq` linear supersolution + Lean `W34-L1`, `W34-L2`) | **Exact $\mathcal G_3$-Invariant Gap of $H_{\rm parent}(d/6)$ Starting at `6.0` — Breaking `Obs W33-2B`'s `6×–100×` Unprojected Loss!** Proves exact exhaustive 4-case Sector-1 return supremum $\beta_1 = \mathbf{1/24}$ (`(8,4): 1/24`, `(8,1): 39/1120`, `(6,0): 1/32`, `(8,0): 1/32`), yielding a **zero-computer weighted 2-sector gap**: `>= 5.9834` at `d = 0.10`, `>= 5.8536` at `0.20`, `>= 4.0894` at `0.404`, **`>= 3.9278` at `0.4183`** (**`4.48×` `Cor W32-1B`, `65.5×` `#77`!**), `>= 3.7733` at `0.4315`, `>= 2.9925` at `0.50`! At high $d \in [0.60, 0.74]$, an exact `flint.fmpq` linear $f_1$-only `#78` supersolution (`3,670–5,706` states, global $\rho < 0.999$) certifies `>= 1.95` (`0.60`), `>= 1.27` (`0.70`), **`>= 0.93` (`0.728`)**, **`>= 0.72` (`0.74`)**! Plugged back into Wave 33's FK/KP engine: **ideal $L^2$-RMS KP NOW self-consistently clears BOTH `0.4315` and `0.600` (`reach 0.6133 > 0.600`)**, while crude $L^\infty$ (`13/2`) stops at `d_inf* = 0.3769` (`2.24×` Wave 33's `0.1684`, proving the `5.96×` $L^\infty/L^2$ ratio is now the SOLE single-scale FK bottleneck!). `KT-1` 3+1D $U(1)$ fails at $d = 1/4 = 0.25$ (`3×` below $SU(2)$'s `0.75`). |
| **Thm W34-1B** (§2) | **PROVED UNCONDITIONAL** (100% exact `flint.fmpq` rational supersolution + Lean `W34-L3`, `W34-L4`) | **NEW UNCONDITIONAL ALL-VOLUME ($L_{\rm box} \ge 6$) 3+1D $SU(2)$ KOGUT–SUSSKIND MASS-GAP WORLD RECORD: `d = 863/2000 = 0.4315` (`b_Ham >= 0.656887`, `gap >= 0.026723`)!** Exploiting strictly-real-axis `g_R = (1 - \beta_1) f_1 + (1 - \beta_1)^2 f_2` ($\beta_1 \approx \alpha_{\rm R}(1-\beta_1)^3$, $\alpha_{\rm R} = x_0^2/192 = d^2/432$) cancels BOTH the $f_2$ remainder identically AND the `(4, 0, 1)` same-square return to $< 10^{-11}$, boosting $\alpha_{\rm R}^{\rm lin} > \alpha$ strictly! At OpenAI `#78`'s record `d = 0.4305`, certified gap jumps **`+80.21%`** (`0.161182 -> 0.290474`); at `d = 0.4183`, `1.239873 -> 1.270116`; and strictly real $d$ pushes `+0.0010` past `#78` cleanly through **`0.4310`** (`gap >= 0.107237`), **`0.4314`** (`gap >= 0.053480`), and **`0.4315`** (`slack >= +9.71e-5`, `gap >= 0.026723`)! |
| **Thm W34-2A** (§3.1) | **PROVED** (exact + 300-bit Arb + Lean `W34-L5`) + **OBSTRUCTION** (temporal-only counterexample) | **Exact Anisotropic 3D-Cubic Infinite-Spatial-Volume Lift (Zero $t \leftrightarrow x$ Swap!):** Proves exact reflection-positivity spatial doubling $R_t(T; 2 L_1) \le 2 R_t(T; L_1) + R_{x_1}(L_1; 2 T)$ and proves that combining finite-box temporal purity $R_t(T_0; (2 L_0)^3)$ (`Thm W33-1B`) with **spatial-axis 3D-cubic sparse purity** $R_s(L_0; 2 T_0, 2 L_0, 2 L_0) \le h_2(x_s)$ (using ONLY $x_1 \leftrightarrow x_2 \leftrightarrow x_3$ symmetry: 2 transverse spatial steps $\implies$ spatial gap $\ge (x_s - 2.01)/L_0$ for ALL $M \ge 2 L_0$!) rigorously bounds $d_{T_0, \infty} = p(T_0; \infty^3) - p(2 T_0; \infty^3)$ and feeds `WILSON_SPARSE_PURITY` §1 Bullet 2 & §3 directly! Also proves via an explicit 3D ordered-Ising counterexample ($R_t(L_0) = 4.12\times 10^{-9} \to R_t(2 L_0) = 0.6931$) that temporal-only $R_t(T_0; L_0^3)$ WITHOUT spatial purity cannot control $M \to \infty$. |
| **Thm W34-2B** (§3.2) | **PROVED** (exact Cov identity + 300-bit Arb + Lean `W34-L6`) + **PROVED CONDITIONALLY** (on AF $\chi_{\rm top}$ & Skellam $Q$) | **Exact Continuous-Time Topological-Freezing Escape of Two-Stage `Thm W33-1B`:** Extends Route D Wave 45 `Thm W45-1B` to continuous time: exact Stage-1 dilution $W_{\rm top}^{(1)}(s = 1) \le \frac{18\pi^4}{121}\frac{\sigma^2 d}{(L_t + \sigma)^2} = \frac{648\pi^4}{121}\frac{d}{(L_t + 6)^2} = \frac{521.662\, d}{(L_t + 6)^2}$ plunges exponentially on the physical light cone $L_t = A\xi_t = \frac{A}{\sqrt d} e^{\kappa_{\rm AF}\sqrt d}$ (`6.50×` margin at $b_{\rm Ham}=3.5$, **`56.3×`** at $b_{\rm Ham}=4.0$, **`526,900×`** at $b_{\rm Ham}=6.0$ even under 100% artificial freezing!), while **Stage 2** ($u \in [0, 1]$, $d \equiv 0$ on both $\sigma$-slabs, buffer BE curvature $\ge 1.3508$) **100% unlocks topological sectors**, and `KT-1` 3+1D $U(1)$ Maxwell still fails by **`> 100×`**. |

---

## §1. Block 1A — Exact $\mathcal G_3$-Invariant Gap of $H_{\rm parent}(d/6)$ Starting at `6.0` (`Thm W34-1A`)

### 1.1 Theorem W34-1A (`PROVED UNCONDITIONAL`, Exact `Fraction` + Exact `flint.fmpq` + Lean `W34-L1`, `W34-L2`)

For the 3D Greensite parent $H_{\rm parent}(d/6) = e^{f_1} L_{f_1} e^{-f_1}$ ($f_1 = \frac{d}{6} V$, $L_{f_1} = H_0 - \Gamma(f_1, \cdot)$) on any periodic 3-torus $L_{\rm box} \ge 6$, any nonconstant $\mathcal G_3$-invariant eigenfunction $L_{f_1}\psi = \gamma\psi$ ($\gamma \in [0, 6)$) satisfies $(I - \gamma H_0^{-1}) Q\psi = 2 B(f_1, Q\psi)$ with $x = \|f_1\|_W = \frac{2 d}{3}$ and $a = \frac{161}{208}$ (`WILSON_SPIN_GRADIENT` §4).

1. **Exact Exhaustive 4-Case Sector-1 Return Supremum $\beta_1 = \mathbf{1/24}$ (`W34-L1`, `W34-L2`):**
   Split $Q\psi = \psi_1 + \psi_{\ge 2}$ into Sector 1 (fundamental 4-squares $X_p$, $P = 4, K = 0, H_0 = 6$, norm $l$) and Sector $\ge 2$ ($H_0 \ge 9$, norm $h$).
   - By spin parity, $P_1 B(f_1, \psi_1) \equiv \mathbf{0}$ identically and $\|2 B(f_1, \psi_1)\|_W \le 2 a x\, l$.
   - By the linkwise triangle inequality (`W34-L2`), any input atom $v \in \text{Sector }\ge 2$ with $P_1 B(f_1, v) \neq 0$ must satisfy $P(v) \le 4 + 4 = 8$ and arise in $X_p \cdot X_q$ on $\mathbb Z^3$ ($L_{\rm box} \ge 5$, where two distinct squares share `0`, `1`, or `4` edges, and `0`-shared-edge squares share $\le 1$ vertex). Using exact multiplicity-1 projective norms $\|f\|_A = \|f\|_{L^2}\sqrt{\prod_e (n_e + 1)}$ (`\|X_p\|_A = 2`, `\|X_L\|_A = 4`, `\|\chi_2\|_A = 9`, `\|A_2\|_A = 3/26`; figure-8 triplet tensor vanishes by Schur's lemma!), the **complete exhaustive list** of Sector-1 return ratios $\beta_1(v) := \|P_1 B(f_1, v)\|_W / (x\|v\|_W)$ is:
     - **`(8, 4)` same-square adjoint $\chi_2(U_p)$:** $\beta_1 = \mathbf{1/24} = 0.041667$ (*global maximum!*),
     - **`(8, 1)` theta-loop $A_2$:** $\beta_1 = \mathbf{39/1120} = 0.034821$ (exact cancellation with $A_0$ via `#78` Eq. 209!),
     - **`(6, 0)` elementary 6-loop $X_L$ (flat or bent):** $\beta_1 = \mathbf{1/32} = 0.031250$ (exact $\Gamma_e(X_{p_1}, X_L)|_{X_{p_2}} = \frac34 X_{p_2}$ across 3 shared links $\times 2$ parent squares!),
     - **`(8, 0)` pair $X_p X_q$:** $\beta_1 = \mathbf{1/32} = 0.031250$.
   - **Zero-Computer Weighted 2-Sector Gap (`W34-L1`):** For any weight $c \ge 1$ on Sector 1 ($c\|P_1\| + \|P_{\ge 2}\|$), $c(1 - \gamma/6) l + (1 - \gamma/9) h \le 2 a x\, l + 2 x(1 + (c - 1)\beta_1) h$ yields, for EVERY $d \in (0, 3/4)$ and EVERY $c \ge 1$:
     $$\boxed{\gamma_{\mathcal G_3}\big(H_{\rm parent}(d/6)\big) \;\ge\; \sup_{c \ge 1} \min\!\left(6\left(1 - \frac{2 a x}{c}\right),\;\; 9\left(1 - 2 x\left(1 + \frac{c - 1}{24}\right)\right)\right).} \tag{1.1}$$

2. **Exact `flint.fmpq` Linear $f_1$-Only `#78` Supersolution (`W34-L2`, High $d \in [0.60, 0.74]$):**
   Because $C(\mathbf n) = \sum_e n_e(n_e+2) \ge 3 P + 2 K$ unconditionally (`W34-L2`), the rescaled kernel $R_\gamma(p, k) := \frac{9 p - 2 k}{9 p + 6 k}\cdot\frac{1}{1 - 2\gamma/(3 p + 2 k)}$ bounds $W/(C - 2\gamma)$ on ALL spin networks, and every encounter with $f_1$ ($q = 4$) lands in $P_{\rm out} \in [\max(4, p - 4),\, p + 4]$. Exhibiting an exact rational supersolution $V(p, k, t) \in \mathbb Q_{>0}$ on $4 \le p \le P_{\rm cut}$ ($V_{\rm ext} \equiv 1$ for $p > P_{\rm cut}$, boundary $V \le 1$ on $p \ge P_{\rm cut} - 4$, tail factor $\frac{2 x}{1 - 2\gamma/(3(P_{\rm cut}-2))} < 1$, and exact `flint.fmpq` check $(\mathcal T_{d,\gamma} V)(s)/V(s) \le \rho < 1$ across all `3,670–5,706` states!) certifies $\gamma_{\mathcal G_3}(H_{\rm parent}(d/6)) > \gamma$ with ZERO float trust all the way to $d = 0.74$ (just below the exact linear $W$-norm wall $d = 3/4 = 0.75$!).

#### Table 1.1 — Certified All-Volume ($L_{\rm box} \ge 6$) $\mathcal G_3$-Invariant Gap of $H_{\rm parent}(d/6)$ & Re-Evaluation of Single-Scale FK/KP (`verify_wave34.json`)

| $d$ | $b_{3D} = d/3$ | Method (Zero Float Trust) | **Certified $\gamma_{\mathcal G_3}(H_{\rm parent}) \ge$** | Boost vs `Cor W32-1B` | FK $d_{\rm KP}^*$ ($L^\infty = 13/2$) | FK $d_{\rm KP}^*$ (ideal $L^2$-RMS) |
|---:|---:|---|---:|---:|---:|---:|
| `0.1000` | `0.0333` | Zero-computer 2-sec ($c=37.33$) | **`5.983412`** | `6.0×` | `0.4399` | `1.0744` |
| `0.2000` | `0.0667` | Zero-computer 2-sec ($c=8.46$) | **`5.853610`** | `6.1×` | `0.4351` | `1.0626` |
| `0.3000` | `0.1000` | Zero-computer 2-sec ($c=2.33$) | **`5.200500`** | `5.6×` | `0.4101` | `1.0016` |
| `0.4040` | `0.1347` | Zero-computer 2-sec ($c=1.31$) | **`4.089380`** | `4.6×` | `0.3637` | `0.8882` |
| **`0.4183`** | `0.1394` | Zero-computer 2-sec ($c=5/4$, Lean `W34-L1`) | **`3.927806`** | **`4.48×`** (`65.5×` `#77`!) | `0.3564` | `0.8705` |
| `0.4315` | `0.1438` | Zero-computer 2-sec ($c=6/5$) | **`3.773349`** | `4.3×` | `0.3493` | `0.8532` |
| `0.5000` | `0.1667` | Zero-computer 2-sec ($c=1.03$) | **`2.992500`** | `3.5×` | `0.3111` | `0.7598` |
| **`0.6000`** | `0.2000` | Exact `fmpq` supersol (`3,670` states, $\rho \le 0.9988$) | **`1.950000`** | `2.4×` | `0.2512` | **`0.6133 > 0.600`**! |
| `0.7000` | `0.2333` | Exact `fmpq` supersol (`3,670` states, $\rho \le 0.9989$) | **`1.270000`** | `1.6×` | `0.2027` | `0.4950` |
| **`0.7280`** | `0.2427` | Exact `fmpq` supersol (`4,614` states, $\rho \le 0.9990$) | **`0.930000`** | `1.21×` | `0.1734` | `0.4236` |
| `0.7400` | `0.2467` | Exact `fmpq` supersol (`5,706` states, $\rho \le 0.9990$) | **`0.720000`** | `0.94×` | `0.1526` | `0.3727` |

- **Honest FK/KP Re-Evaluation:** Upgrading $\gamma_{\rm parent}$ from `0.8766` to `3.93` lifts self-consistent $L^\infty$ (`13/2`) FK/KP by **`2.24×`** (`0.1684 -> 0.3769`), while **ideal $L^2$-RMS KP NOW self-consistently clears BOTH `0.4315` AND `0.600` (`reach 0.6133 > 0.600`!)** — proving cleanly that replacing the `5.96×`-inflated $L^\infty$ norm (`6.5` vs RMS `1.0897`) by an $L^2$-controlled cluster bound is now the **sole remaining single-scale FK barrier**!
- **`KT-1` 3+1D $U(1)$ Control (`W34-L1`):** $H_0(\cos\theta_p) = 2\cos\theta_p$, $2 x_{U(1)} = 4 d \ge 1$ for all $d \ge 1/4 = 0.25$ (`3×` below $SU(2)$'s `0.75`).

---

## §2. Block 1B — Strictly-Real-Axis Upgrade of OpenAI `#78` to NEW World Record `d = 863/2000 = 0.4315` (`Thm W34-1B`)

### 2.1 Theorem W34-1B (`PROVED UNCONDITIONAL`, 100% Exact `flint.fmpq` + Lean `W34-L3`, `W34-L4`)

For **real $d > 0$** on every periodic spatial 3-torus $L_{\rm box} \ge 6$, put $x_0 = \frac{2}{3} d$, $\alpha_{\rm R} = \frac{x_0^2}{192} = \frac{d^2}{432}$, choose an exact rational $\beta_1 \in (0, 1)$ near the unique positive root of $\beta_1 = \alpha_{\rm R}(1 - \beta_1)^3$, and set
$$g_{\rm R} \;:=\; (1 - \beta_1) f_1 + (1 - \beta_1)^2 f_2, \qquad x_{\rm R} := (1 - \beta_1) x_0, \qquad y_{\rm R} := a x_{\rm R}^2, \qquad \alpha_{\rm R}^{\rm lin} := 1 - 2(x_{\rm R} + y_{\rm R}) > \alpha. \tag{2.1}$$
Because $2 B(f_1, f_2)|_{\text{Same, return }(4,0,1)} = -\alpha_{\rm R} f_1$ identically for real $d$ (verified from first principles: $\Gamma(X_p, \chi_2)|_{X_p} = +16 X_p$, $f_2|_{\text{same}} = -\frac{d^2}{1152}\chi_2 \implies 2 B(f_1, f_2|_{\text{same}})|_{X_p} = -\frac{d^2}{432} f_1$), bilinearity of $B$ yields (`W34-L3`):
$$R_{\rm R} \;:=\; f_1 + B(g_{\rm R}, g_{\rm R}) - g_{\rm R} \;=\; \big(\beta_1 - (1 - \beta_1)^3 \alpha_{\rm R}\big) f_1 \;+\; 2(1 - \beta_1)^3 B(f_1, f_2)^{\rm rest} \;+\; (1 - \beta_1)^4 B(f_2, f_2). \tag{2.2}$$
Simultaneously:
1. The $f_2$ remainder vanishes **identically** ($(1-\beta_1)^2 - (1-\beta_1)^2 = 0$);
2. The `(4, 0, 1)` source entry collapses from $2 x_0^3 / 384$ down to $|\beta_1 - (1-\beta_1)^3\alpha_{\rm R}| x_0 < 10^{-11} x_0$;
3. Since $(1-\beta_1)^3 x_0^3 = x_{\rm R}^3$ and $(1-\beta_1)^4 x_0^4 = x_{\rm R}^4$, EVERY `#78` §4–§6 bound applies **verbatim** with $x_0 \mapsto x_{\rm R}$, strictly larger linear margin $\alpha_{\rm R}^{\rm lin} > \alpha$, and `(4, 0, 1)` replaced by its $< 10^{-11}$ residual;
4. Because $d \in \mathbb R$, every Picard iterate of $u = Z_{\rm R} R_{\rm R}/(\alpha_{\rm R}^{\rm lin})^2 + Z_{\rm R} B(u, u)$ stays real and converges absolutely to a real eigenstate $e^f$ with $\|f\|_W \le \frac{1}{2} - \epsilon_{\rm R}$, $\epsilon_{\rm R} = \alpha_{\rm R}^{\rm lin}(\frac{1}{2} - u_*)$, and by `#78` §7 (`W34-L4`):
   $$\operatorname{gap}\big(H_{\rm KS}(d)\big) \;\ge\; \min\!\big(18\,\epsilon_{\rm R},\;\; 12\,\epsilon_{\rm R} + 12(1 - a)\, x_{\rm R}\big) \;>\; 0 \qquad (\forall\, L_{\rm box} \ge 6). \tag{2.3}$$

#### Table 2.1 — Exact `flint.fmpq` Certified Strictly-Real-Axis 3+1D $SU(2)$ Kogut–Susskind Mass-Gap Table (`verify_wave34.json`, `GRID = 10^{11}`, Zero Float Trust)

| Exact Real $d$ | $b_{\rm Ham} = \sqrt d$ (LB) | $(n, N, n_{\rm pair})$ | $u_*$ | Source $S$ (UB) | Nonlin Save (LB) | Slack (LB) | **Certified Gap (LB)** | Comparison vs `#78` |
|---|---:|---|---:|---:|---:|---:|---:|---|
| `4183/10000` (`0.4183`) | `0.646761` | `(7, 96, 4)` | `281/1000` | `0.20513606` | `0.00350927` | `+0.00041221` | **`1.270116`** | `+2.44%` over `#78`'s `1.239873` |
| **`861/2000` (`0.4305`)** | `0.656125` | `(10, 152, 6)` | `223/500` | `0.25498630` | `0.00796001` | `+0.00005771` | **`0.290474`** | **`+80.21%`** over `#78`'s `0.161182`! |
| `431/1000` (`0.4310`) | `0.656506` | `(10, 152, 6)` | `12/25` | `0.25736450` | `0.00815081` | `+0.00038632` | **`0.107237`** | `+0.0005` past `#78`! |
| `2157/5000` (`0.4314`) | `0.656810` | `(12, 192, 8)` | `49/100` | `0.25895687` | `0.00945085` | `+0.00039398` | **`0.053480`** | `+0.0009` past `#78`! |
| **`863/2000` (`0.4315`)** | **`0.656887`** | `(12, 200, 8)` | **`99/200`** | `0.25943818` | `0.00956032` | **`+0.00009713`** | **`0.026723`** (Lean `W34-L4`: `> 0.0267`) | **NEW WORLD RECORD (`+0.0010` past `#78`!)** |

*(Note: Strictly real-axis cancellation fails on $d = iy$! On `KT-1` 3+1D $U(1)$, real-axis cancellation reaches only `d ~ 0.1347`, remaining `3.20×` below $SU(2)$ and `7.6×` below $d_c^{U(1)} \approx 1.02$.)*

---

## §3. Block 2 — Anisotropic 3D-Cubic Infinite-Volume Spatial Lift (`Thm W34-2A`) & Continuous-Time Topological-Freezing Escape (`Thm W34-2B`)

### 3.1 Theorem W34-2A (`PROVED` + Honest Counterexample, 300-Bit Arb + Lean `W34-L5`) — Anisotropic Infinite-Spatial-Volume Lift Without $t \leftrightarrow x$ Swap

On any anisotropic periodic 4-torus $(T; L_1, L_2, L_3)$ with strictly positive temporal transfer $T_t = e^{-H_{\rm KS}} \succeq 0$ and strictly positive spatial transfers $S_j \succeq 0$ ($j = 1, 2, 3$, e.g. temporal-gauge lattice at any $\epsilon > 0$ and its $\epsilon \to 0^+$ limit), define $R_t(T; \mathbf L) := 2\log Z(T; \mathbf L) - \log Z(2 T; \mathbf L)$ and $R_{x_1}(L_1; T, L_2, L_3) := 2\log Z(T; L_1, L_2, L_3) - \log Z(T; 2 L_1, L_2, L_3)$.

1. **Exact Anisotropic Spatial Doubling Identity (`W34-L5`):** From spatial power monotonicity $Z(T; 2 L_1) = \operatorname{Tr}(S_1(T)^{2 L_1}) \le Z(T; L_1)^2$, taking logarithms gives unconditionally:
   $$\boxed{R_t(T;\, 2 L_1, L_2, L_3) \;\le\; 2\, R_t(T;\, L_1, L_2, L_3) \;+\; R_{x_1}(L_1;\, 2 T, L_2, L_3).} \tag{3.1}$$
2. **Honest Temporal-Only Obstruction (`OBSTRUCTION`):** Knowing ONLY a single-box temporal bound $R_t(T_0; L_0^3) \ll 1$ WITHOUT spatial-axis purity CANNOT control larger spatial boxes $M \to \infty$. *Counterexample:* a 3D ordered Ising model coupled in continuous time ($\gamma(L) = e^{-c L^2}$, $c = 1/4$): at $L_0 = 4, T_0 = 20/\gamma(4) = 1091.96$, $R_t(T_0; 4^3) = 4.12\times 10^{-9} \ll 1$, yet at $M = 2 L_0 = 8$, $R_t(T_0; 8^3) = 0.693147 \approx \log 2$ and $\gamma(M) \to 0$!
3. **Exact 3D-Cubic Infinite-Spatial-Volume Lift (Zero $t \leftrightarrow x$ Swap!, `W34-L5`):** Because continuous-time 3+1D Kogut–Susskind retains **exact 3D spatial permutation symmetry $x_1 \leftrightarrow x_2 \leftrightarrow x_3$**, applying `WILSON_SPARSE_PURITY` §2 along the **3 spatial axes ONLY** at fixed $T = 2 T_0$ requires ONLY **2** transverse spatial increments per cycle (`(1 + 1/L)(x - 2.002/L) >= 2.01 + (1 + 1/L)(x - 2.01)` for all $L \ge 1000, x \ge 11$, certified in 300-bit Arb + Lean `W34-L5`!). Consequently, if at $(T_0, L_0)$ ($L_0 \ge 1000$) BOTH:
   - temporal purity $R_t(T_0; (2 L_0)^3)$ is bounded via `Thm W33-1B`, AND
   - spatial-axis purity satisfies $R_s(L_0; 2 T_0, 2 L_0, 2 L_0) \le h_2(x_s)$ ($x_s \ge 11$, which at small $\epsilon > 0$ is itself bounded by the spatial-plane `#71` two-seam criterion!),
   then $z_{\rm sp}(M; 2 T_0, M, M) - 1 \le e^{-(x_s - 2.01) M / L_0}$ for ALL $M \ge 2 L_0$, bounding the **infinite-spatial-volume** temporal increment unconditionally by dyadic-cube telescoping along $M_k = 2^k (2 L_0)$ (using transverse reflection positivity $z_{\rm sp}(M_k; 2 T_0, 2 M_k, M_k) \le z_{\rm sp}(M_k; 2 T_0, M_k, M_k)^2$, applied via `Patch C34-1` from Route E Wave 61):
   $$\boxed{d_{T_0, \infty} \;:=\; p(T_0; \infty^3) - p(2 T_0; \infty^3) \;\le\; \frac{R_t\big(T_0; (2 L_0)^3\big)}{16 T_0 L_0^3} \;+\; \sum_{k=0}^\infty \frac{3\, e^{-2^{k+1}(x_s - 2.01)}}{32\cdot 8^k\, T_0 L_0^3} \;<\; \frac{R_t\big(T_0; (2 L_0)^3\big)}{16 T_0 L_0^3} \;+\; \frac{3\, e^{-2(x_s - 2.01)}}{31\, T_0 L_0^3}.} \tag{3.2}$$
   Feeding $d_{T_0, \infty} \le e^{-m T_0 + o(T_0)}$ directly into `WILSON_SPARSE_PURITY` §1 Bullet 2 & §3 (which requires ONLY temporal reflection positivity + spatial translation invariance — ZERO $t \leftrightarrow x$ swap!) excludes **all energies in $(0, m)$ in every periodic-cube local limit**!

### 3.2 Theorem W34-2B (`PROVED` Exact Identity + `PROVED CONDITIONALLY` on AF $\chi_{\rm top}$, 300-Bit Arb + Lean `W34-L6`) — Continuous-Time Topological-Freezing Escape of Two-Stage `Thm W33-1B`

Connecting Wave 33's zero-$1/\epsilon$-blowup two-stage `Thm W33-1B` ($\sigma = 6$, budget $W_\lambda^{(1)} + W_\lambda^{(2)} \le 2\eta_{11} = 3.3403\times 10^{-5}$) directly to Route D Wave 45's `Thm W45-1B`:
1. **Stage 1 ($s \in [0, 1]$) Exact Continuous-Time Dilution (`W34-L6`):** By exact continuous-time time-translation invariance on $\mathbb R/(2(L_t + \sigma)\mathbb Z)$ and $b_{\rm Ham} = \sqrt d$ ($d\frac{\partial}{\partial d}\log\chi_{\rm top}(\sqrt d) = \frac{1}{2} b_{\rm Ham}(-4\kappa_{\rm AF}) = -2\kappa_{\rm AF}\sqrt d$):
   $$\operatorname{Cov}_1\!\big(H_{\rm seam}^{(0)} + H_{\rm seam}^{(1)},\; \varphi(Q^2)\big) \;=\; \frac{\sigma}{L_t + \sigma}\, d\,\frac{\partial}{\partial d}\mathbb E_1[\varphi(Q^2)] \;\Longrightarrow\; W_{\rm top}^{(1)}(s = 1) \;\le\; \frac{18\pi^4}{121}\,\frac{\sigma^2 d}{(L_t + \sigma)^2} \;=\; \mathbf{\frac{648\pi^4}{121}\,\frac{d}{(L_t + 6)^2}}. \tag{3.3}$$
   Along the physical light cone $L_t = A\,\xi_t(b_{\rm Ham}) = \frac{A}{\sqrt d}\,e^{\kappa_{\rm AF}\sqrt d}$ ($A = 10$), $\frac{d}{L_t^2} = \frac{d^2}{A^2} e^{-2\kappa_{\rm AF}\sqrt d} \to 0$ exponentially (`W34-L6`):
   - $b_{\rm Ham} = 3.00$ ($d = 9.00$): $W_{\rm top}^{(1)} \le 4.09\times 10^{-5}$ (`0.82×` budget at $A=10$; clears for $A \ge 12$);
   - **$b_{\rm Ham} = 3.50$ ($d = 12.25$):** $W_{\rm top}^{(1)} \le \mathbf{5.14\times 10^{-6}}$ (**`6.50×` margin even under 100% freezing!**);
   - **$b_{\rm Ham} = 4.00$ ($d = 16.00$):** $W_{\rm top}^{(1)} \le \mathbf{5.94\times 10^{-7}}$ (**`56.3×` margin!**);
   - **$b_{\rm Ham} = 6.00$ ($d = 36.00$):** $W_{\rm top}^{(1)} \le \mathbf{6.34\times 10^{-11}}$ (**`526,900×` margin!**).
2. **Stage 2 ($u \in [0, 1]$) Complete Topological Unlocking:** Throughout Stage 2, the two $\sigma$-slabs ALREADY have **$d \equiv 0$** (pure-electric open-like buffer of duration $\tau(u) \ge 6 \to \infty$ with certified buffer Bakry–Émery curvature $\ge 1.350815$!), so topological charge winds freely across both seams with **ZERO** instanton-shrinking barrier ($W_{\rm top}^{(2)} \equiv 0$!), while `KT-1` 3+1D $U(1)$ Maxwell still fails `Thm W33-1B` by **`101×–299×`**!
