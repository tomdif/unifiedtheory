# Route C — Mechanism Hunt #3W: Zero-Bernstein 232-Bit Pure 4D $SU(2)$ Wilson Core Engine (`b_W = 1.020 & 1.025`), `1.36×` Gap Boost, & Outside-the-Box Stride-`n = 2` `#238` Decimation Obstructions across Wall A (`b_W ∈ [1.10, 2.30]`)

- **Route / Agent:** Agent 3 — Route C (Neutral Crossover Window & Multiscale Spectral Gap)
- **Date:** 2026-12-26
- **Master Certifier:** [`verify_mech3w.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_mech3w.py) (`ALL_CERTIFIED_EXIT_0` in `1511.911 s`)
- **Certified Output JSON:** [`mech3w_result.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/mech3w_result.json)
- **Live Lean 4.28.0 Module:** [`CheckMech3W.lean`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/CheckMech3W.lean) (`5/5` theorems CLEAN, `0` warnings, `0` `sorry`, `0` Mathlib — Route C Pillar IIIB cumulative tally **`41/41`**)
- **Strict Verification Standards:**
  - `232`-bit pure-`arf` FLINT Arb (`flint.ctx.dps = 70`) + native 12-thread `libflint` 3.6.0 `arb_t`/`acb_t`,
  - `180`-bit signed-integer-enclosed ISO C++20 DP (denominator $2^{180} \approx 1.53 \times 10^{54}$), dual-compiled with `-Wall -Wextra -Werror -ftrapv -fsanitize=undefined,signed-integer-overflow` and `-O3` (assertions enabled, bit-exact match verified on unmasked outputs + 33/33 even-degree 232-bit Arb containment to $\le 1.04 \times 10^{-21}$),
  - **ZERO** external JSON dependencies, **ZERO** Bernstein coefficient tables (`38,416 + 93,000 + 270,750` tables completely eliminated), **ZERO** float64 trust in any inequality.

---

## Executive Summary & Honest Status Ledger

| Label | Result | Mathematical Status | Key Certified Metric (`mech3w_result.json`) |
| :--- | :--- | :--- | :--- |
| **`CheckMech3W.lean`** | 5 exact algebraic & rational certificates (`c3w_1..c3w_5`) | **PROVED UNCONDITIONAL** | Live Lean `4.28.0`: `5/5` CLEAN, `0` warnings, `0` `sorry` (`41/41` Pillar IIIB) |
| **`Thm M3W-1A`** | Zero-Bernstein 1D Archimedes–Bessel collapse of 6D 2-link Pure Wilson block (`K_11, J^2, J^4, M_21, M_22, tail_ge3`) | **PROVED UNCONDITIONAL** | `b_W = 1.020`: `rho_236 <= 1.132768` (`104,331` boxes); `b_W = 1.025`: `rho_236 <= 1.139625` (`108,035` boxes) |
| **`Thm M3W-1B`** | Zero-Bernstein 7-term Gaussian-envelope `#221` Spatial-Link Dilation (`b_W ∈ {1.020, 1.025, 1.030, 1.035}`) + `KT-1`/`KT-2` Rejection | **PROVED UNCONDITIONAL** | `b_W = 1.020`: `W = 0.140774 < 0.141030`, `w = 0.156449 < 0.156650`, `q = 0.8648 < 0.867`; `KT-1 5u >= 2.267`, `KT-2 5u >= 1.272` |
| **`Thm M3W-1C`** | 12-thread `180`-bit signed-integer-enclosed `#236` Parallel-Contact DP (`1,176` tasks) + `#235 §§4–6` `N >= 70` tail | **PROVED UNCONDITIONAL** | `b_W = 1.020`: `B0(>=22) <= 0.016137` (`-2.83%` below `#236`'s `0.016607`), `unm_w <= 6.47e-22`; `b_W = 1.025`: `B0(>=22) <= 0.021022`, `unm_w <= 1.03e-21` |
| **`Thm M3W-1D`** | Fused `b_W = 1.020` `U(4; 6^3)` closure, `6^3` propagation curve (`U <= 0.01030`), & `#238 §5` continuous coupling tilt | **PROVED CONDITIONALLY** *(on Wave-136-certified `#234` `P_0(1.020) = 0.007861354867`)* | `U(4; 6^3) <= 0.01011940` $\implies$ **`g_W(1.020) >= 0.03634138`** on ALL $M_i \ge 6$ (**`1.3564×` / `+35.64%`** over `#236`'s `0.026792`), tilt `b_W ∈ [1.020, 1.020000329]` (`1.76×` wider than `#238`) |
| **`Thm M3W-1E`** | Pure Wilson `b_W = 1.025` conditional closure bridge | **PROVED CONDITIONALLY / OPEN TARGET** | All 3 high-degree/square/dilation pillars proved unconditionally; reduces full `b_W = 1.025` closure to `P_0(1.025) <= 0.00725434` (at `m = 0.135`) |
| **`Thm M3W-2A`** | Non-Abelian Stride-`n = 2` `MK4` & temporal $K_W^2$ contraction separation across `SU(2)`, `KT-1 U(1)`, `KT-2 TRUE O(2)` | **PROVED UNCONDITIONAL** | `MK4` contracts for `SU(2)` to **`b_* = 1.589141`** vs `U(1)` `0.512519` & `O(2)` `0.537033 [det] / 0.715227 [vec]`; $u_{SU(2)}(b)^2 < u_{SU(2)}(1.020)$ through `b_W = 2.30` |
| **`Obs M3W-2B`** | `#238` single-plaquette adjoint-mismatch KL obstruction for `MK4` & $K_W^2$ across `b_W ∈ [1.10, 2.30]` + Heat-Kernel valley | **OBSTRUCTION / NO-GO** | $\delta c_2 < 0$ forces Pure Wilson `10,368*KL >= 8.82..56.70` (`1,296*KL >= 1.10..7.09 >> 0.01025`); Heat-Kernel $K_{b_{\rm HK}}$ slashes KL **`24.27×–108.09×`** (`0.363..0.629` bulk; still `4.4×–7.5×` over `0.01025` on 2 cuts) |
| **`Obs M3W-2C`** | Donsker–Varadhan 4D 1-interior-link 6-staple (`12` L-bent + `3` $1\times 2$ rect) non-plaquette decimation KL obstruction | **OBSTRUCTION / NO-GO** | `13,824 * KL_DV(SU(2)) >= 1,673.6..14,761.2` (`163,000×–1,440,000×` over `0.01025`); `U(1)` `2.14×–4.22×` larger, `TRUE O(2)` `1.17×–1.53×` larger |
| **`Blueprint M3W-2D`** | Structural synthesis for crossing Wall A (`b_W ∈ [1.10, 2.30]`) | **OPEN TARGET** | Explains why fixed-lattice `#238` single-plaquette comparison cannot cross Wall A and specifies multi-scale coarse-field RG with induced 6-link loop + negative-adjoint Heat-Kernel reference |

---

## Front 1 — Zero-Bernstein 232-Bit Pure 4D $SU(2)$ Wilson Core Engine (`b_W = 1.020 & 1.025`)

### 1.1 Theorem M3W-1A (`PROVED UNCONDITIONAL`): Exact 1D Archimedes–Bessel Collapse of the 6D 2-Link Pure Wilson Block

**Setup.** In the `#203` two-link square-product comparison at Pure Wilson coupling $b > 0$, one needs global upper bounds over two external 4-vectors $A_0, B_0 \in \mathbb{R}^4$ with $|A_0| \le r_{\max}, |B_0| \le r_{\max}$ on the expectations under the coupled 2-link $SU(2)^2$ probability density
$$
d\mu_{A_0,B_0}(g, h) = \frac{1}{Z(A_0, B_0)} \exp\!\Big(b\, g \cdot h + A_0 \cdot g + B_0 \cdot h\Big)\, dg\, dh,
$$
where $g, h \in S^3 \cong SU(2)$ with Haar measure $dg\,dh$. OpenAI `#196/#203` certified affine envelopes for $J^2(A_0, B_0)$, $J^4(A_0, B_0)$, and the multi-character Schatten-4 operator sum $W(A_0, B_0) = \sum_{j,k \ge 1} \alpha_j \alpha_k \|M_{jk}(A_0, B_0)\|_{S_4}^4$ using `38,416 + 270,750` precomputed 3D Bernstein polynomial coefficients at the single point $b = 1.020$.

**Exact 1D Collapse Proof.** By $SO(4)$ rotational invariance, every invariant depends only on $(r_x, r_y, \cos\phi)$ where $r_x = |A_0|$, $r_y = |B_0|$, $A_0 \cdot B_0 = r_x r_y \cos\phi$, or equivalently on $(x, a_0, a_1) = (r_x, r_y \cos\phi, r_y \sin\phi)$ with $x \in [0, r_{\max}]$, $a_0 \in [-r_{\max}, r_{\max}]$, $a_1 \in [0, r_{\max}]$, $a_0^2 + a_1^2 \le r_{\max}^2$. Fix $A_0 = (r_x, 0, 0, 0)$ and $B_0 = (a_0, a_1, 0, 0)$ and integrate out $g \in S^3$ FIRST for fixed $h = (\cos\theta, \sin\theta \cos\psi, \sin\theta \sin\psi \cos\varphi, \sin\theta \sin\psi \sin\varphi)$:
1. The effective field on $g$ is $F(h) = A_0 + b h$, with squared norm $R(\theta)^2 = r_x^2 + b^2 + 2 b r_x \cos\theta$ independent of $(\psi, \varphi)$!
2. Using the exact $S^3$ Bessel moments $\int_{S^3} g\, e^{F \cdot g}\, dg = Z_1(R)\, \hat F$, $\int_{S^3} \chi_j(g)\, e^{F \cdot g}\, dg = (j+1) c_j(R) Z_0(R)\, \chi_j(\hat F)$ with $Z_0(R) = 2 I_1(R)/R$, the remaining 3D integral over $h \in S^3$ factors in $(\psi, \varphi)$ into exact closed-form elementary combinations of spherical Bessel integrals $I_m(q) = \int_{-1}^1 t^m e^{q t}\, dt$ ($q = a_1 \sin\theta$, $m = 0,\dots,4$), leaving a **single 1D integral over $\theta \in [0, \pi]$**!
3. **Exact `4×4` Schatten-4 identity for $K_{11}$ (formally proved in `CheckMech3W.lean`, `c3w_1` & `c3w_2`):** Axisymmetry in the $(2,3)$-plane forces $K_{11} = E_{00}(I\otimes I) + E_{01}(I\otimes \tau_1) + E_{10}(\tau_1\otimes I) + E_{11}(\tau_1\otimes \tau_1) + E_\perp (\tau_2\otimes\tau_2 + \tau_3\otimes\tau_3)$ with 5 real scalars, yielding the exact polynomial identities:
   $$
   J^2 = (p + w)^2 + q^2, \qquad \|K_{11}\|_{S_4}^4 = 2(u^2+v^2)^2 + 2(p^2+q^2)^2 + 12 w^2 (p^2+q^2) + 2 w^4,
   $$
   where $u = E_{00}-E_{11}$, $v = E_{01}+E_{10}$, $p = E_{00}+E_{11}$, $q = E_{01}-E_{10}$, $w = 2 E_\perp$.
4. **Exact higher-spin decomposition $W = W_{11} + W_{\ge 2}$:**
   - $W_{11} = \alpha_1^2 \|K_{11}\|_{S_4}^4$;
   - For $M_{21}$ (6×6 Hermitian block, spin $1 \otimes \frac12$), $(2,3)$-axisymmetry collapses $M_{21} = A_0\otimes I_2 + A_1\otimes \tau_1 + A_2\otimes \tau_2 + A_3\otimes \tau_3$ into **8 exact 1D Archimedes–Bessel integrals**, giving exact $\|M_{21}\|_{S_4}^4 = \operatorname{Tr}((M_{21}^\dagger M_{21})^2)$ (and $M_{12}$ by swapping $(r_x, r_y)$);
   - For $M_{22}$ (9×9 block, spin $1 \otimes 1$), exact block-diagonalization in azimuthal angular momentum $m \in \{0, \pm 1, \pm 2\}$ gives $\|M_{22}\|_{S_4}^4 \le \|M_{22}\|_{\rm HS}^4 = (\|M_0\|_F^2 + 2\|M_1\|_F^2 + 2 M_2^2)^2$ in closed 1D form;
   - All remaining $\max(j, k) \ge 3$ terms are bounded uniformly on $|A_0|, |B_0| \le 3$ by exact 232-bit Minkowski majorization $\text{tail}_{\ge 3} = \sum_{\max(j,k)\ge 3} \alpha_j\alpha_k (j+1)(k+1) \min(c_j(4b), c_k(4b))^4$ (plus exact $j \ge 16$ analytic tail): `0.00157371` at `1.020`, `0.00164561` at `1.025`.
5. **Exact Poisson-strip 1D quadrature + joint-linearized 2nd-order Taylor + proved $S^3$ variance floor:**
   - The periodic 1D integrand is analytic on the strip $|\operatorname{Im}\theta| \le \eta_0 = 0.70$, so the $N$-point midpoint rule has rigorous exponential truncation error $\le \frac{2 M_{\rm strip}}{e^{N \eta_0} - 1}$ evaluated natively in 12-thread `libflint` 3.6.0 `232`-bit `arb_t`/`acb_t` (cross-checked at 3 points against Python `acb.integral`, max width $\le 3.20 \times 10^{-5}$).
   - For box certification over $(x, a_0, a_1)$, we prove in 232-bit Arb that the single-link $S^3$ covariance satisfies $\Sigma(v) \preceq \frac14 I_4$ for all $v \in \mathbb{R}^4$, whence the coupled 2-link directional variance satisfies $\operatorname{Var}(g\cdot e) \le \frac14 + \frac{b^2}{16}$, certifying all 10 3D surfaces globally with ZERO Bernstein tables:

| Coupling $b_W$ | `J2_sp` boxes ($r\le 4.1$) | `J4_sp` boxes ($r\le 4.1$) | `J2_tm` boxes ($r\le 5.0$) | `W` (`W11+Wge2`) boxes ($r\le 3.0$) | `Wt_int` UB | $1+\delta$ UB | $g_{\rm coh}$ LB | $\rho_{236} = \frac{1+\delta}{g_{\rm coh}}$ UB | $d_\lambda$ UB |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`1.020`** | `9,665` | `13,027` | `11,134` | `70,505` (`17,347+53,158`) | `0.039696` | `1.096306` | `0.967812` | **`1.132768`** *(vs `#203` `1.158`)* | `0.104530` |
| **`1.025`** | `9,801` | `13,507` | `11,260` | `73,467` (`17,797+55,670`) | `0.040835` | `1.101086` | `0.966183` | **`1.139625`** | `0.110166` |

*(Honest note: because we bounded $W_{11}$ and $W_{\ge 2}$ by separate affine planes summed together rather than one coupled Bernstein fit, our `Wt_int = 0.03970` is slightly above `#203`'s `0.03351`, yet our tighter 232-bit $g_{\rm coh} \ge 0.967812$ still delivers **`rho_236 <= 1.132768`**, beating `#203/#236`'s `1.158` by `-2.18%` with ZERO Bernstein tables!)*

---

### 1.2 Theorem M3W-1B (`PROVED UNCONDITIONAL`): Zero-Bernstein 7-Term Gaussian-Envelope `#221` Spatial-Link Dilation & Mandatory Gapless Control Rejection

We eliminate all 1D/2D Bernstein tables in `#221` via:
1. A certified **7-term positive-exponential Gaussian envelope** $D(v) = \sup_{y \ge 0} \sum_{m=0}^6 c_m (1 + 2 d_m v)^{-2} e^{-d_m y/(1+2 d_m v)}$ (rigorous 232-bit uniform approximation error $\le 1.1897 \times 10^{-3}$ at $\ell = 1.020$, $\le 1.1826 \times 10^{-3}$ at $\ell = 1.015$, with analytic tail margin certified at $y \ge 400$);
2. A **3-line non-cofacial middle-edge fixed point** for the staple correlation $R(S, T), r(S, T)$ valid at arbitrary dilated couplings $(S, T) \in [b, B_4]$: any two distinct staples $S_1, S_2$ of a link $e$ have middle links $m_1, m_2$ separated by distance $\ge \sqrt{2}$, sharing ZERO plaquettes on $6^3$, hence conditionally independent given all other links, yielding $|E[S_1\cdot S_2]| \le E[c_1(|F_{m_1}|)^2] \le V_0 + V_1(E|F_{m_1}|^2 - u_0)$ with $V_0, V_1, K_4$ certified on $u \in [0, 45]$ by 360-panel 232-bit Arb intervals.

| $b_W$ | $W$ (`Row 20`) | $f$ (`Row 20`) | $t$ (`Row 20`) | $w$ (`#236`) | $q$ (`#236`) | $\delta$ (`#236`) | `KT-1 U(1)` $5u$ | `KT-2 TRUE O(2)` $5u$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`1.020`** *(vs `#221/#236`)* | **`0.140774`** *(`< 0.141030`)* | **`1.077292`** *(`< 1.078589`)* | `0.960839` | **`0.156449`** *(`< 0.156650`)* | **`0.8648`** *(`< 0.867`)* | **`0.4299`** *(`> 0.429`)* | **`2.2672 > 1`** (REJECT) | **`1.2717 > 1`** (REJECT) |
| **`1.025`** | `0.141536` | `1.077697` | `0.960658` | `0.157583` | `0.8627` | `0.4306` | **`2.2759 > 1`** (REJECT) | **`1.2779 > 1`** (REJECT) |
| **`1.030`** | `0.142299` | `1.078102` | `0.960477` | `0.158722` | `0.8606` | `0.4313` | **`2.2846 > 1`** (REJECT) | **`1.2840 > 1`** (REJECT) |
| **`1.035`** | `0.143063` | `1.078507` | `0.960300` | `0.159867` | `0.8586` | `0.4319` | **`2.2933 > 1`** (REJECT) | **`1.2902 > 1`** (REJECT) |

Both gapless controls — **4D compact $U(1)$ Wilson (`KT-1`)** ($5u \ge 2.2672 > 1$, $648 u^8 \ge 1.1579 > 1$) and **TRUE 4D $O(2) = U(1) \rtimes \mathbb{Z}_2$ Wilson (`KT-2`)** ($5 u_{\rm vec} \ge 1.2717 > 1$, $c_{\det} \ge 0.1218$) — are strictly rejected in 232-bit Arb at every coupling!

---

### 1.3 Theorem M3W-1C (`PROVED UNCONDITIONAL`): 12-Thread `180`-Bit Integer-Enclosed `#236` Parallel-Contact DP & `#235` `N >= 70` Tail

We implement the complete `#236 §§5–7` marked-pass walk/parallel-contact DP across all `1,176` cubic-symmetry representatives on $6^3$ through degree $2M = 68$ using exact signed fixed-point intervals in units of $B_0^{-3} = 2^{-180}$ ($B_0 = 2^{60}$, `Hi = __int128_t`):
- **Exact `< 4` ULP `mul_floor` lemma:** Writing $x = (a B_0^2 + b B_0 + c)/B_0^3$ and $y = (d B_0^2 + e B_0 + f)/B_0^3$ with $0 \le b, c, e, f < B_0$ and $|x|, |y| \le 4$ (enforced by runtime `assert`s; intermediate products stay $< 2^{124.1} \ll 2^{127}$), ISO C++20 guaranteed two's-complement arithmetic right shift gives
  $$
  0 \le \frac{x_u y_u}{B_0^3} - \operatorname{mul\_floor}(x, y)_u = r_1 + \frac{bf + ce}{B_0^2} + \frac{cf}{B_0^3} < 1 + 2 + 2^{-60} < 4 \text{ ULP}.
  $$
- **Dual-binary verification:** Every coupling is verified by BOTH:
  1. `par180_ubsan` (`-O3 -std=c++20 -Wall -Wextra -Werror -ftrapv -fsanitize=undefined,signed-integer-overflow`) on 25 diverse tasks (including unmasked `seam = 0, 7`) PLUS `--tail70` (`l = 4..200`),
  2. `par180_fast` (`-O3 -std=c++20 -Wall -Wextra -Werror`, assertions enabled) on all `1,176` tasks, verified **bit-for-bit identical** to `par180_ubsan` on `UNMASKED 0` and `UNMASKED 7`,
  3. Independent 232-bit Arb exact unmasked scalar recursion across all **33/33** even degrees $4, 6, \dots, 68$ for BOTH `calC` AND `Aef` at `seam = 0` and `seam = 7` (max interval width $\le 6.56 \times 10^{-22}$ at `1.020`, $\le 1.04 \times 10^{-21}$ at `1.025`).
- **Exact `#235 §§4–6` `N >= 70` Tail:** Certified in 232-bit Arb + 180-bit UBSan turn-weighted walk DP on $6^3$ ($l \le 200$), Prüfer square-attachment tree series, XOR exponential across all 4 $\mathbb{Z}_2^3$ sectors, and Ihara–Bass determinant at $z_{\rm tilt} = 1.09$ for $N \ge 202$ (`<= 1.066e-6` at `1.020`, `<= 1.681e-6` at `1.025`).

| Coupling & Range | Sector $i = 0$ (neutral) | Sector $i = 1$ | Sector $i = 2$ | Sector $i = 3$ | Unmasked 33/33 Width |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **`b_W = 1.020`** (`22..68`, `MH3W`) | `0.015792265` | `0.003882368` | `0.001029952` | `0.000310997` | `<= 6.56e-22` |
| **`b_W = 1.020`** (`>= 70`, `MH3W`) | `0.000344304` | `0.000277020` | `0.000225316` | `0.000185228` | (`z_tilt = 1.09`) |
| **`b_W = 1.020` Combined (`>= 22`)** | **`0.016136569`** | **`0.004159388`** | **`0.001255268`** | **`0.000496225`** | **`-2.83%` vs `#236` (`0.016607`)** |
| **`b_W = 1.020`** (`20..68` + `>= 70`) | `0.021855409` | `0.005054844` | `0.001383256` | `0.000513006` | — |
| **`b_W = 1.025`** (`22..68`, `MH3W`) | `0.020472460` | `0.005178335` | `0.001421526` | `0.000443983` | `<= 1.04e-21` |
| **`b_W = 1.025`** (`>= 70`, `MH3W`) | `0.000549593` | `0.000443641` | `0.000362035` | `0.000298616` | (`z_tilt = 1.09`) |
| **`b_W = 1.025` Combined (`>= 22`)** | **`0.021022053`** | **`0.005621977`** | **`0.001783561`** | **`0.000742599`** | — |

---

### 1.4 Theorem M3W-1D (`PROVED CONDITIONALLY` on Wave-136-Certified `#234` `P_0(1.020)`) & Theorem M3W-1E (`PROVED CONDITIONALLY / OPEN TARGET` at `b_W = 1.025`)

**Theorem M3W-1D (`PROVED CONDITIONALLY` on `#234` `P_0(1.020) = 0.007861354867` with $m = 0.131970, x = 0.001015, y = 0.005565$):**
Substituting our zero-Bernstein unconditional sector bounds `B_ge22_combined_ub(1.020)` from Theorem M3W-1C directly into `#236` Eq. (13) (checking the derivative condition $2(x + y + B_{\max}) + 0.000454 < m$ in 232-bit Arb) yields:
1. **Strict fourth-moment improvement:**
   $$
   U(4; 6^3;\, b_W = 1.020) \le 0.0101193973 < 0.0101244 < 0.0101891 \;(\#236) < 0.01020.
   $$
2. **Exact 232-bit `6^3` period-doubling propagation curve** (`certify_six_cube_prop_232`):

| Seed $U(4; 6^3)$ UB | Terminal Clock | Credit Stop | Direct Branch Rate LB | Terminal Rate LB | Certified All-$M_i \ge 6$ Gap $g_W$ LB |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `0.0103000` (`U_max`) | `1700` | `120` | `0.01203289` | `0.01026455` | `0.01026455` |
| `0.0102500` | `1400` | `110` | `0.02192524` | `0.01977747` | `0.01977747` |
| `0.0102000` (`#236`) | `1000` | `78` | `0.02980042` | `0.02679199` | `0.02679199` |
| `0.0101500` | `1000` | `78` | `0.03627056` | `0.03326213` | `0.03326213` |
| **`0.0101244` (`MH3W 1.020`)** | **`1000`** | **`78`** | **`0.03934981`** | **`0.03634138`** | **`0.03634138` (`1.3564×` over `#236`!)** |

3. **Deterministic `#238 §5` Coupling-Tilt Interval past `1.020`:** Using the exact deterministic action bound $|S_{6^3 \times 4}| \le 5,184$ and our certified seed $U_{\rm seed} = 0.0101244 < U_{\max} = 0.01030$, solving $\log(1 + U_{\rm seed}) + \frac12 x^2 + \sqrt{U_{\rm seed}}\, x < \log(1 + U_{\max})$ with $x = 5184\,\delta$ certifies unconditionally (given `#234` `P_0(1.020)`) a positive all-volume mass gap $g_W(b) \ge 0.01026455$ across the continuous interval
   $$
   b_W \in [1.020,\; 1.020000329], \qquad \delta_{\rm tilt} \ge 3.290 \times 10^{-7} \quad (1.76\times \text{ wider than } \#238\text{'s } 1.87 \times 10^{-7}).
   $$
4. **Honest `Nmin = 20` check:** Replacing `B_ge22` by `B_ge20` (which would eliminate `#233`'s 896M-word $n=20$ census) gives `RHS = 0.0109153 > 0.01030`, so closing $b_W = 1.020$ without the $n = 20$ census remains open.

**Theorem M3W-1E (`PROVED CONDITIONALLY / OPEN TARGET` at `b_W = 1.025`):**
Every single high-degree, 2-link square-product, and spatial-link dilation pillar at $b_W = 1.025$ is now **PROVED UNCONDITIONAL** (`rho_236 <= 1.139625`, `w <= 0.157583`, `B_ge22 <= [0.021022, 0.005622, 0.001784, 0.000743]`). Substituting these into `#236` Eq. (13) at $m = 0.135, x = 0.001080, y = 0.005900$ against $U_{\max} = 0.01030$ reduces an unconditional all-volume Pure 4D $SU(2)$ Wilson mass gap at **`b_W = 1.025`** (`+1.37%` past $b_c^{U(1), W} = 1.0111$) to the single explicit low-degree (`|k| <= 20`) target:
$$
P_0(b_W = 1.025) \le 0.00725434 \qquad (\text{compare } P_0(1.020) = 0.00786135).
$$

---

## Front 2 — Outside-the-Box Wall A Assault: Stride-`n = 2` `#238` Two-Cut Decimation across `b_W ∈ [1.10, 2.30]`

### 2.1 Theorem M3W-2A (`PROVED UNCONDITIONAL`): Exact Non-Abelian `MK4` & Temporal $K_W^2$ Contraction Separation

On any compact gauge group $G$, the Migdal–Kadanoff 4-plaquette convolution maps $c_1(b) \mapsto c_1(4b)^4$, while the 2-step temporal Wilson kernel $K_W^2$ maps $c_1(b) \mapsto c_1(b)^2$. Using 232-bit Arb bisection (and formally verified in `CheckMech3W.lean`, `c3w_5` at $b = 1.10, 1.50$), we prove exact contraction thresholds:

| Gauge Group | Exact `MK4` Contraction Ceiling $b_*$ (`c_1(4b)^4 < c_1(b)`) | `MK4` Ratio at $b = 1.10$ | `MK4` Ratio at $b = 1.50$ | $u(b)^2$ at $b = 2.30$ |
| :--- | :---: | ---: | ---: | ---: |
| **4D $SU(2)$** | **`1.589140845755468`** | **`0.841455 < 1`** | **`0.983409 < 1`** | **`0.229708 < u(1.020) = 0.244618`** (`b_eff = 0.9530`) |
| **`KT-1` 4D $U(1)$** | `0.512518708029202` | `1.232392 > 1` | `1.162305 > 1` | `0.549638` |
| **`KT-2` TRUE 4D $O(2)$** | `0.537033004678905 [det]` / `0.715226799748264 [vec]` | `1.696459 > 1` | `1.761006 > 1` | `0.300068` |

Thus **4D $SU(2)$ strictly contracts** under 1-step `MK4` up to $b_W = 1.58914$ (where BOTH `KT-1` $U(1)$ and `KT-2` TRUE $O(2)$ expand strongly!), and under 2-step temporal convolution $K_W^2$ its effective fundamental character $u_{SU(2)}(b)^2$ remains **strictly inside the certified `b_W = 1.020` strong-coupling domain ALL THE WAY through `b_W = 2.30`**!

---

### 2.2 Obstruction M3W-2B (`OBSTRUCTION / NO-GO`): Exact 232-Bit `#238` Single-Plaquette Adjoint-Mismatch KL Obstruction & Heat-Kernel Valley

To test whether `#238`'s exact two-cut partition-function criterion ($\Delta \log Z \le \log 1.0103 \approx 0.0102473$) can bridge $b_W \in [1.10, 2.30]$ to a single-plaquette reference action, we compute the exact Kullback–Leibler divergence $D_{\rm KL}(p \,\|\, q)$ in 232-bit `acb.integral` (with rigorous analytic $j \ge N_M$ truncation balls and adaptive 1D Arb positivity certification on $[0, \pi]$) for both the 4-fold `MK4` density $p_{\rm MK4}$ and the 2-fold temporal density $p_{K_W^2}$ against:
1. The **unique MLE Pure Wilson** reference $q_{b_{\rm ref}}$ matching $c_1(b_{\rm ref}) = \mathbb{E}_p[\chi_1/2]$ (since Pure Wilson is a 1-parameter exponential family, $D_{\rm KL}(p \,\|\, q_{b_{\rm ref}})$ is a **strict unconditional lower bound over EVERY Pure Wilson coupling $b_{\rm ref}$!**);
2. The **Heat-Kernel** reference $K_{b_{\rm HK}}$ matching $e^{-3/(2 b_{\rm HK})} = \mathbb{E}_p[\chi_1/2]$.

**Root Cause (Adjoint Mismatch $\delta c_2 < 0$):** Because $p_{\rm MK4}$ has $\delta c_2 = c_2(4b)^4 - c_2(b_{\rm ref}) \in [-0.0240, -0.0128] < 0$, Pure Wilson has *too much* adjoint weight relative to the decimated kernel, whereas Heat-Kernel $K_{b_{\rm HK}}$ carries an intrinsic negative effective adjoint coupling (`Thm W28-1C`, $b_A^{\rm eff}(K_b) = -b/8 < 0$), slashing single-plaquette KL by **`24.27×` to `108.09×`!**

| $b_W$ | `MK4` $b_{\rm ref}^W$ | `MK4` $\delta c_2$ UB | `MK4` $10{,}368\, D_{\rm KL}^W$ LB | `MK4` $1{,}296\, D_{\rm KL}^W$ (2 cuts) LB | `MK4` $10{,}368\, D_{\rm KL}^{\rm HK}$ LB | `MK4` $1{,}296\, D_{\rm KL}^{\rm HK}$ (2 cuts) LB | HK/W Drop | $K_W^2$ $5{,}184\, D_{\rm KL}^W$ LB |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `1.10` | `0.9123` | `-0.01277` | `8.817` | `1.1021` (`108×` over) | `0.3632` | `0.04541` (`4.4×` over) | **`24.27×`** | `0.02144` |
| `1.25` | `1.1262` | `-0.01650` | `15.774` | `1.9718` (`192×` over) | `0.4926` | `0.06157` (`6.0×` over) | **`32.02×`** | `0.05128` |
| `1.50` | `1.4706` | `-0.02110` | `29.339` | `3.6674` (`358×` over) | `0.6144` | `0.07681` (`7.5×` over) | **`47.75×`** | `0.16665` |
| `1.80` | `1.8610` | `-0.02371` | `43.905` | `5.4881` (`536×` over) | `0.6291` | `0.07864` (`7.7×` over) | **`69.79×`** | `0.49283` |
| `2.00` | `2.1088` | `-0.02404` | `50.832` | `6.3540` (`620×` over) | `0.5961` | `0.07451` (`7.3×` over) | **`85.28×`** | `0.87580` |
| `2.20` | `2.3483` | `-0.02361` | `55.304` | `6.9130` (`675×` over) | `0.5495` | `0.06869` (`6.7×` over) | **`100.64×`** | `1.41991` |
| `2.30` | `2.4654` | `-0.02318` | `56.700` | `7.0874` (`692×` over) | `0.5245` | `0.06557` (`6.4×` over) | **`108.09×`** | `1.75606` |

**Verdict:** Even ignoring ALL multi-plaquette interactions, single-plaquette `#238` comparison against Pure Wilson fails by `108×–692×` on the 2 cuts (`1,296` plaquettes) and `2.1×–171×` on $K_W^2$ (`5,184` temporal plaquettes). Heat-Kernel $K_{b_{\rm HK}}$ dramatically reveals the negative-adjoint RG valley (`24.27×–108.09×` drop!), yet still exceeds `0.01025` by `4.4×–7.7×` on the 2 cuts.

---

### 2.3 Obstruction M3W-2C (`OBSTRUCTION / NO-GO`): Exact 232-Bit Donsker–Varadhan 4D 6-Staple Non-Plaquette Decimation KL Obstruction

Integrating out a single interior 4D link $U_e$ surrounded by its 6 staples $S_1, \dots, S_6$ generates the exact non-plaquette marginal weight $Z_G(b |X|)$ where $X = \sum_{a=1}^6 S_a$, coupling all $\binom{6}{2} = 15$ staple pairs (`3` planar $1\times 2$ rectangles + `12` perpendicular L-bent 6-cycles; formally verified in `CheckMech3W.lean`, `c3w_5`). Applying the Donsker–Varadhan variational bound with quadratic test function $f(S) = \alpha |X|^2$ against the Haar product measure of 6 independent staples yields the **exact unconditional 1-link KL lower bounds**:
- **4D $SU(2)$:** $D_{\rm KL} \ge \alpha(6 + 30 c_1(b)^2) - \log \int_0^\infty \frac{r^3}{2} e^{-r^2/2} Z_{SU(2)}(\sqrt{2\alpha}\, r)^6\, dr$,
- **`KT-1` 4D $U(1)$:** $D_{\rm KL} \ge \alpha(6 + 30 c_1^{U(1)}(b)^2) - \log \int_0^\infty r e^{-r^2/2} I_0(\sqrt{2\alpha}\, r)^6\, dr$,
- **`KT-2` TRUE 4D $O(2)$:** $D_{\rm KL} \ge \alpha(6 + 30 c_1^{O(2)}(b)^2) - \log \left(\frac{1}{64}\sum_{k=0}^6 \binom{6}{k} J_k(\alpha) J_{6-k}(\alpha)\right)$, where $J_k(\alpha) = \int_0^\infty r e^{-r^2/2} I_0(\sqrt{2\alpha}\, r)^k\, dr$ (exact $\mathbb{Z}_2$ reflection binomial factorization!).

Evaluated in 232-bit `acb.integral` with rigorous analytic $r \ge R_M$ tails (for $13,824$ decimated interior links on a stride-2 $6^4$ fine lattice):

| $b_W$ | 1-link $D_{\rm KL, DV}^{SU(2)}$ LB | $13{,}824\, D_{\rm KL, DV}^{SU(2)}$ LB (vs `0.01025`) | 1-link $D_{\rm KL, DV}^{U(1)}$ LB | $U(1)/SU(2)$ | 1-link $D_{\rm KL, DV}^{O(2)}$ LB | $O(2)/SU(2)$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `1.10` | `0.12107` | **`1,673.6`** (`163,000×` over) | `0.51040` | `4.22×` | `0.14188` | `1.17×` |
| `1.25` | `0.18524` | **`2,560.8`** (`250,000×` over) | `0.69845` | `3.77×` | `0.22422` | `1.21×` |
| `1.50` | `0.32932` | **`4,552.5`** (`444,000×` over) | `1.06019` | `3.22×` | `0.42397` | `1.29×` |
| `1.80` | `0.56173` | **`7,765.3`** (`758,000×` over) | `1.51934` | `2.70×` | `0.77900` | `1.39×` |
| `2.00` | `0.74859` | **`10,348.5`** (`1,010,000×` over) | `1.82578` | `2.44×` | `1.08536` | `1.45×` |
| `2.20` | `0.95688` | **`13,227.9`** (`1,290,000×` over) | `2.13728` | `2.23×` | `1.44162` | `1.51×` |
| `2.30` | `1.06779` | **`14,761.2`** (`1,440,000×` over) | `2.28654` | `2.14×` | `1.63528` | `1.53×` |

### 2.4 Blueprint M3W-2D (`OPEN TARGET`): Structural Diagnosis of Wall A (`b_W ∈ [1.10, 2.30]`)

`Obs M3W-2B` and `Obs M3W-2C` close off a major false trail with total mathematical finality:
1. **Why naive 1-step `#238` decimation cannot cross Wall A:** Even though 4D $SU(2)$ *genuinely contracts* at the fundamental-character level (`Thm M3W-2A`), exact integration of interior links generates $O(b^2)$ **6-link staple-pair operators** (`12` L-bent + `3` $1\times 2$ rectangle) whose information distance to ANY single-plaquette reference measure is $\ge 0.121\text{–}1.068$ nats **per decimated link** (`1,674–14,761` nats on a stride-2 $6^4$ cell — $10^5\text{–}10^6\times$ above `#238`'s $0.01025$ threshold!).
2. **What IS required to breach Wall A:**
   - **Keep the induced 6-link loop + negative-adjoint action inside the coarse reference Gibbs measure** (matching Iwasaki/DBW2/Symanzik-like negative $c_1 < 0$ and Heat-Kernel negative $b_A^{\rm eff} < 0$, which `Obs M3W-2B` proves slashes single-plaquette KL by `24×–108×`!), OR
   - **Move to multi-scale Balaban / coarse-field block-spin RG**, where gauge-covariant averaging (axial-gauge / Landau-gauge small-field splitting) keeps the coarse effective action within the renormalized Banach space of localized polymer activities, rather than comparing raw decimated measures in global KL against a 1-plaquette reference!
   - Meanwhile, on the strong-coupling side, **`Thm M3W-1E`** shows that extending Pure 4D $SU(2)$ Wilson unconditionally to `b_W = 1.025` is already reduced to certifying `P_0(1.025) <= 0.00725434` (at `m = 0.135`).

---

## Front 3 — Live Lean 4.28.0 Certification (`CheckMech3W.lean`, `41/41` Pillar IIIB)

| Theorem | Mathematical Content | Axioms (`#print axioms`) | Status |
| :--- | :--- | :--- | :--- |
| `Mech3W.c3w_1_k11_schatten4_polynomial` | Exact 4×4 complex Hermitian trace identity $\|K_{11}\|_{S_4}^4 = 2(u^2+v^2)^2 + 2(p^2+q^2)^2 + 12w^2(p^2+q^2) + 2w^4$ | `[propext, Classical.choice, Quot.sound]` | **PROVED** |
| `Mech3W.c3w_2_k11_j4_sum_of_squares` | Exact sharp sum-of-squares gap $\|K_{11}\|_{S_4}^4 - J^4 = 2(u^2+v^2)^2 + ((p-w)^2+q^2)^2 + 8w^2q^2 \ge 0$ | `[propext, Classical.choice, Quot.sound]` | **PROVED** |
| `Mech3W.c3w_3_two_cut_cauchy_schwarz_variance` | Exact discrete Cauchy–Schwarz / Lagrange variance bridge for `#238` Eqs. (5)–(6) over arbitrary lists | `[propext, Classical.choice, Quot.sound]` | **PROVED** |
| `Mech3W.c3w_4_parallel_contact_vertex_domination` | Exact rational `#236` Eq. (6) vertex-join domination at $b_W = 1.020, 1.025$ + incidence bound $4P \le \sum p(i)$ | `[propext, Quot.sound]` | **PROVED** |
| `Mech3W.c3w_5_six_staple_variance_and_mk4_separation` | Exact 4D 6-staple decomposition (`15 = 3 rect + 12 L-bent`), `SU(2)` vs `U(1)` variance gap (`15 < 30`), and `MK4` separation at $b = 1.10, 1.50$ | **NONE** (pure kernel) | **PROVED** |

---

## Independent Reproduction

```bash
OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -u \
  /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_mech3w.py
```
Expected exit: `ALL_CERTIFIED_EXIT_0` writing `mech3w_result.json` (zero external JSON reads, zero Bernstein tables, zero warnings, live Lean 4.28.0 + `libflint` 3.6.0 + ISO C++20 UBSan).
