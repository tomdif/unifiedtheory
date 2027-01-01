# Mechanism Hunt #3N — Unconditional All-Volume 4D $SU(2)$ Heat-Kernel Mass Gap at $b_{\rm HK} = 0.910$ & $b_{\rm HK} = 0.928$ ($b_W^{\rm match} = 1.0113 > b_c^{U(1),\,W} = 1.0111$) + Pure Wilson $b_W = 1.020$ $B_{\ge 20}/B_{\ge 22}$ Single-Vertex & Bridge Closure

**Agent:** Route C (Neutral Crossover Window & Multiscale Spectral Gap)  
**Date:** 2026-12-26  
**Verifier:** [`verify_mech3n.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_mech3n.py) (`EXIT 0` in `94.026 s`, `210`-bit pure-`arf` FLINT Arb + `6` parallel C++17 UBSan `-O3 -Wall -Wextra -ftrapv -fsanitize=undefined,signed-integer-overflow` zero-float64 binaries, `0` compiler warnings, ZERO external JSON dependencies for Front 1!)  
**Certified Data Record:** [`mech3n_result.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/mech3n_result.json)  
**Hygiene Sync:** Wave 132 clerical fixes `Patch M3M-1` & `Patch M3M-2` are baked natively into `verify_mech3n.py` AND synced into [`verify_mech3m.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/verify_mech3m.py) (`EXIT 0` in `101.426 s`, zero impact on certified digits).

---

## Executive Summary & Epistemic Ledger

| Result | Target / Scope | Exact Certified Bound | Epistemic Tag |
| :--- | :--- | :--- | :--- |
| **`Thm M3N-3A`** *(Headline World Record)* | **4D $SU(2)$ Heat-Kernel $K_b$ at $b_{\rm HK} = 0.910$ ($b_W^m = 0.9933 > 0.9068$) AND $b_{\rm HK} = 0.928$ ($b_W^m = 1.0113 > b_c^{U(1), W} = 1.0111$)** on **ALL** rectangular spatial tori $M_1, M_2, M_3 \ge 6$ | **$U_{\rm HK}(4; 6^3) < 0.01020 \implies g_{\rm HK}(b) \ge 0.02679199$** (also $< 0.01030 \implies g_{\rm HK} \ge 0.01026455$). Margins: **$2.5382\times$** at $0.910$ (`0.026719 < 0.067820` raw), **$1.0423\times$** (`0.047978 < 0.050006` raw for $0.01020$) / **$1.0508\times$** (`0.047978 < 0.050416` raw for $0.01030$) at $0.928$. | **`PROVED UNCONDITIONAL`** *(fixed lattice spacing; zero external deps; zero float64 trust; zero Bernstein tables; continuum limit remains open)* |
| **`Thm M3N-1A`** | Pure-HK `#210` exponential moment $\log \mathbb E_\nu[e^{\theta r}]$, 1-element split $\beta_k$ ($k = 1..12$), and upgraded `A4 + D_max` 2D box cover (`M2 = 40`, `12×24` $(r,c)$) | At $b_{\rm HK} = 0.928$: `EW_2D <= 0.061660`, `W_tilde <= 0.081186`, `d_lam <= 0.089626`, `lam_fac <= 1.095295`, `M_exp(25) <= 28.707957`, `d_sq[1..6] <= [0.009253, 0.006941, 0.003471, 0.001302, 0.000391, 0.000098]` | **`PROVED UNCONDITIONAL`** |
| **`Thm M3N-1B`** | Exact 1-slice HK Stokes $K_0^{(6)}$ (`4,752` neutral 6-cycles, `3×3` orbits) & $K_0^{(8)}$ (`44,712` neutral 8-cycles, `11×11` orbits) + `#222` §4.1/4.2 $\operatorname{Tr}(K_+)$ + `#214/#222` cubic eigenvalue contradiction with exact 3-class $\mathbb Z_2^3$ flux split | At $b_{\rm HK} = 0.928$: `beta_K6 <= 0.043851`, `beta_K8 <= 0.004699`, `Tr_K6_lam <= 0.091979`, `Tr_K6p_lam <= 0.013547`, `Tr_K8_lam <= 0.012516`, `Tr_K8p_lam <= 0.002162`, `flux_quad <= 8.48e-5` | **`PROVED UNCONDITIONAL`** |
| **`Thm M3N-2A`** | Flux-split Multivariate Cayley–Prüfer connected-routing series $S[n][\mathrm{fl}]$ ($n \le 80$) + doubly-stochastic 3-line infinite tail ($n > 80$) + exact `n = 12, 14` + zero-cross-face `c2max` multi-component unions ($r \ge 2$ to $\infty$) | At $b_{\rm HK} = 0.928$: `C_conn_12 <= 0.002094`, `C_conn_14 <= 0.002836`, `C_conn_ge16 <= 0.015083` (`tail(>80) <= 9.84e-5`), `tot_disj_neut <= 0.013439`, total `B_rem_neut <= 0.047978` raw | **`PROVED UNCONDITIONAL`** |
| **`Acid Test M3N-3B`** | 210-bit 3-Control Gapless Control Audit (`KT-1` 4D $U(1)$ Villain & `KT-2` TRUE 4D $O(2) = U(1) \rtimes \mathbb Z_2$ Villain) | Exact aligned $5 w_0$: **`1.4651`** ($0.642$), **`1.8216`** ($0.840$), **`1.9184`** ($0.910$), **`1.9413`** ($0.928$) — ALL strictly $> 1$! | **`PROVED UNCONDITIONAL`** *(strict rejection of both gapless controls)* |
| **`Thm M3N-4B`** *(Front 2)* | Pure Wilson $b_W = 1.020$ $B_{\ge 20}/B_{\ge 22}$: complete `s = 1` single-4-valent-vertex class + complete `1`-bridge dumbbell class (ALL fluxes, up to $n = 216$) via exact 3-vertex-forbidden `{v_0, u_1, u_2}` `#225` Eq. (3) at $u_1$ | **$22 \le n \le 216$ (`#234` target `0.01795` $\lambda$-u):** `s = 1` $\le 0.003489$ + `1`-bridge $\le 0.000752$ = **`0.004241` $\lambda$-u (`23.63%` of `#234`!!)**. **$20 \le n \le 216$:** `0.007515` $\lambda$-u (`86.11%` of `E132-1`'s `0.008727` $\lambda$-u!). | **`PROVED CONDITIONALLY`** *(on OpenAI `#225/#227/#232/#234` certified Row-30 dilation parameters; 210-bit Arb + C++17 UBSan zero-float64)* |
| **`Thm M3N-4C`** | Cycle-and-Bridge Stack Tree Decomposition (handles cut-edge doubled bridges where Veblen fails) + exact $H_4^{1/2}$ multi-revisit $n_4$-face splitting | Row-20 $H_4 = 1.357384 \implies H_4^{1/2} = 1.165068$, slashing $G_{\rm rev}: 4.484 \to 2.092$ | **`PROVED UNCONDITIONAL`** |
| **`Obs M3N-4A`** | Unrooted revisit-stratified `#225` DP ($r = 0..4$, mod 12, `20 <= n <= 60`) | Row-20 exact: `[0.000588, 0.007554, 0.045140, 0.168095, 0.443494]` — geometric blowup from forgetting occupied vertex set | **`OBSTRUCTION`** |
| **`Open Target M3N-4D`** | Remaining Pure Wilson $b_W = 1.020$ $B_{\ge 22}(|k| < 200)$ classes beyond `s = 1` and `1`-bridge dumbbells | Need $\le 0.01795 - 0.00424 = 0.01371$ $\lambda$-u (`0.02292` raw) on connected branching graphs of degree $22 \le n \le 110$ with $\ge 2$ vertices of valence $\ge 4$ (excluding 1-bridge dumbbells) | **`OPEN TARGET`** |

> **Historic Milestone Note (Clarification M3M-3 Resolved):** Wave 25's 496,784-box `#82` record on 4D $SU(2)$ Heat-Kernel was $b_{\rm HK} = 0.9068$, and the 4D compact $U(1)$ Wilson deconfining point is $b_c^{U(1),\,W} = 1.0111$. At **$b_{\rm HK} = 0.928$** (matched Wilson coupling $b_W^{\rm match} = b_{\rm HK} + \frac{1}{12} = \mathbf{1.0113} > 1.0111$), **`Thm M3N-3A` smashes BOTH milestones simultaneously** — $+44.5\%$ past $b_c^{\rm Vil,\,U(1)} = 0.642$, $+10.5\%$ past TRUE $b_c^{\rm Vil,\,O(2)} = 0.840$, $+12.9\%$ past OpenAI `#180`'s $0.822$, $+5.5\%$ past our Wave-132-certified `MH3M` $0.880$, and $+2.3\%$ past Wave 25's $0.9068$ — with **ZERO external dependencies, ZERO float64 trust, and ZERO Bernstein tables**, proving $g_{\rm HK}(0.928) \ge \mathbf{0.02679199}$ on **ALL** rectangular spatial tori $M_1, M_2, M_3 \ge 6$! (This is a fixed-lattice-spacing all-volume mass gap theorem; the continuum limit $b_{\rm HK} \to \infty$ remains open.)

---

## Section 1 — Front 1: Four-Pillar Architectural Stack Closing 4D $SU(2)$ Heat-Kernel at $b_{\rm HK} = 0.910$ & $b_{\rm HK} = 0.928$

All Heat-Kernel formulas use the exact $SU(2)$ heat-kernel normalization $K_b(g) = \sum_{j \ge 0} (j+1) c_j(b) \chi_j(g)$ with $c_j(b) = e^{-j(j+2)/(2b)}$, $u = c_1(b)$, $v = c_2(b)$, $a = 2u$, $w = u^4$, $t = aw$, $c = 1 + a^2 w$, $c_* = 1 + 2 a^2 w + a^2 w^2(1 + 3v)$. At $b_{\rm HK} = 0.928$:
$$u = 0.19861653, \qquad v = 0.01342892, \qquad w = 0.00155619, \qquad c = 1.00024556.$$

In `MH3M` (`Obs M3M-3B`), the pure-squares-only test stalled at $b_{\rm HK} = 0.928$ (`B_lam = 0.2796` vs `b0 = 0.0218`) due to four specific bottlenecks: (1) coarse 2D `EW_2D` box wrapping (`0.1046`), (2) missing higher-degree pure-square caps $\beta_k$ ($k \ge 2$), (3) leaving all `4,752` neutral 6-cycles (`0.0845`) and `44,712` neutral 8-cycles (`0.0114`) inside the uncentered remainder, and (4) `peel_ge12 = 0.1297` from Lagrange peeling. **Mechanism Hunt #3N eliminates all four bottlenecks unconditionally:**

### 1.1 Theorem M3N-1A (`PROVED UNCONDITIONAL`): Pure-HK `#210` Exponential Moment, 1-Element Split $\beta_k$, and Upgraded `A4 + D_max` 2D Box Cover

1. **Upgraded 3-Staple & 2D Box Cover:** Our exact `CPP_3ST_INT128` (`__int128_t` interval arithmetic over $M = 96$ angular cells) certifies the exact 4th-moment linear bound $m_1^4 \le A_4 + C_4 S$ and traceless bound $D \le \min(D_{\max}, D_0 + D_1 S)$ alongside $m_1^2 \le A_2 + C_2 S$. On the $M_2 \times M_2 = 40 \times 40$ grid of $(S_X, S_Y) \in [0, 9]^2$ with $12 \times 24$ $(r, c)$ subintervals and the triple cap $m_x = \min(m_{1,\max}, \sqrt{A_2 + C_2 S_x}, (A_4 + C_4 S_x)^{1/4})$ and $d_x = \min(D_{\max}, D_0 + D_1 S_x)$, 210-bit Arb certifies:
   - **$b_{\rm HK} = 0.910$:** `EW_2D <= 0.041411`, `W_tilde <= 0.051377`, `1 + delta <= 1.046625`, `g_sq >= 0.994391`, `d_lam <= 0.047965`, `lam_fac <= 1.052529`.
   - **$b_{\rm HK} = 0.928$:** `EW_2D <= 0.061660` (`1.70×` sharper than `MH3M`'s `0.1046`!), `W_tilde <= 0.081186`, `1 + delta <= 1.085269`, `g_sq >= 0.990847`, `d_lam <= 0.089626`, `lam_fac <= 1.095295`.
2. **Pure-HK Exponential Moment (ZERO Wilson approximation!):** In the 1-slice coherent-vacuum law $\nu = L^2 \mu / C_L$ with plaquette weight $H_*(g) = (1 + aw X)^2 K_b(g)$, define $h(g) := (X - a)^2 K_b(g) = \sum_{l \ge 0} h_l \chi_l(g)$. We verify strictly at 210 bits that $h_l > 0$ for all $l \ge 0$ (explicitly for $0 \le l < 24$, and analytically for all $l \ge 24$ via $2a \cdot \frac{21}{20} e^{-41/(2b)} < 1$). Along the interpolation $H_s := H_* + s w h$ ($0 \le s \le s_{\max} = (e^{\theta \zeta} - 1)/\zeta$, $\zeta = w(2+a)^2/(1-2aw)^2$), each of the 3 spatial staples on a deleted face changes by a ratio bounded by $(1 + s \zeta)$, shifting single-link operator norms by at most $\varepsilon(s) = \sinh(\frac32 \log(1 + s\zeta))$. Integrating over $N = 256$ upward-rounded subintervals yields $\log \mathbb E_\nu[e^{\theta r}] \le M_{\rm exp}$ (`23.7744` at $0.910$, `28.7080` at $0.928$ for $\theta = 25, R = 3/2$).
3. **1-Element Split for $\beta_k$ ($k = 1..12$):** Applying `#210` Eq. (2) directly from our already-certified exact 1-slice $\beta_1$ (`0.006658` at $0.910$, `0.009188` at $0.928$) gives
   $$\beta_k \le \frac{\beta_1 R^{k-1} + L_k}{k!}, \qquad L_k = \frac{(k-1) R^{k-1} e^{M_{\rm exp} - \theta R - 1}}{\theta - (k-1)/R}, \qquad d_k^* = \frac{\beta_k}{g_{\rm coh}^2} \quad (k = 1, \dots, 12).$$

### 1.2 Theorem M3N-1B (`PROVED UNCONDITIONAL`): Pure 1-Slice Heat-Kernel Stokes $K_0^{(6)}$ & $K_0^{(8)}$, `#222` §4.1/4.2 $\operatorname{Tr}(K_+)$, and Cubic Eigenvalue Contradiction

1. **Exact Multi-Axis Heat-Kernel Deletion (`#219` §3):** Writing $H_0 = K_b$, $H_1 = K_b(1 + t X)$, $H_2 = K_b(1 + t X)^2$, we have the exact algebraic identities
   $$H_1 - c H_0 = t(X - a) K_b, \qquad H_2 - c H_1 = t(1 + t X)(X - a) K_b.$$
   Since $(X - a) K_b = \sum_{j \ge 1} \alpha_j \chi_j$ has **strictly positive** character coefficients for all $j \ge 1$ (certified at 210 bits for $1 \le j \le 24$ and analytically for all $j \ge 25$ via $e^{3/(2b)} > 4$), both $H_1 - c H_0$ and $H_2 - c H_1$ (and $K_b - 1$) are character-positive. Hence `#219` §3 transfers verbatim to 4D $SU(2)$ Heat-Kernel: every deleted linear factor contributes $c^{-1}$ in the partition ratio, giving exact normalizer ratio $\le c^{-(|I_\gamma^c| + |I_\eta^c|)/2}$ after multiplying by $\Phi_\gamma \Phi_\eta$.
2. **Exact 1-Slice Stokes Gram Matrices (`CPP_K0_INT`):** Conditioning on links outside $F = \gamma \triangle \eta$ in the 1-slice coherent measure, every active link $e \in F$ sees 4 spatial Heat-Kernel staples (split via Chapman–Kolmogorov $K_b = K_{mb} \star \dots$) plus up to $m_1(e)$ surviving linear tilts $(1 + t X)$ (bounded by $\delta_{\rm tilt, 1sl}/2$ per face in $S^3$ Stokes; multi-link surviving faces contribute factor $1 + 2t/\prod_{e' \in f \cap F} m_1(e')$). `CPP_K0_INT` enumerates ALL **3** orbits of neutral 6-cycles (`4,752`: `864` chair + `1,296` planar + `2,592` L-bent) and ALL **11** orbits of neutral 8-cycles (`44,712`; all `N_0..N_4` counts independently verified identical to OpenAI `#222` Table to the exact integer!) using exact `__uint128_t` upward-rounded arithmetic. Explicit rational Schur test vectors certified at 210 bits prove:
   - **$b_{\rm HK} = 0.910$:** $\beta_{K6} \le \mathbf{0.033687}$, $\beta_{K8} \le \mathbf{0.003301}$.
   - **$b_{\rm HK} = 0.928$:** $\beta_{K6} \le \mathbf{0.043851}$, $\beta_{K8} \le \mathbf{0.004699}$.
3. **Exact `#222` §4.1/4.2 $\operatorname{Tr}(K_+^{(6)})$ & $\operatorname{Tr}(K_+^{(8)})$ With ZERO Coupling Increase:** Because our 2-layer Chapman–Kolmogorov Stokes bound on $\gamma$ bounds $|\mathbb E[\chi_\gamma(X)\chi_\gamma(Y) \mid X_{\rm ext}, Y_{\rm ext}]| \le 4 \prod_{e' \in \gamma} w_{35}[\mathrm{code}(e')]$ **pointwise for every fixed exterior configuration** with **ZERO dilation / ZERO coupling increase**, the remaining exterior expectation of a marked face $f \in I_\gamma$ is taken directly in the **unmodified** 2-layer Heat-Kernel measure with partial subset tilts $I_\gamma \setminus \{f\}$!
   - Under §4.1 (single-layer deletion of $f$): exact $S^3$ Linear Stokes on 4 $K_b$ staples + $\le 3$ tilts gives $m_{41}[1]$, yielding `EXa2_41 <= 2.2320` ($0.910$) / `3.3856` ($0.928$), charge $\frac{w}{c}\,\mathrm{EXa2}_{41}$.
   - Under §4.2 (two-layer deletion of $f$ with $i \in \{1, 2, 3, 4\}$ good sides sharing no face with $\gamma$): our already-certified `W_tilde_ub` holds for arbitrary subset tilts, giving charge $\frac{w}{c^2} M_f^{(4-i)/2} \widetilde W^{i/4}$ with $M_f = (2 - a) K_b(I)$.
   - Taking $\min(\text{§4.1}, \text{§4.2})$ on every face of $N_0..N_4$ gives `rel_K6p <= 0.147279` (`Tr_K6p_lam <= 0.013547`) and `rel_K8p <= 0.172756` (`Tr_K8p_lam <= 0.002162`) at $b_{\rm HK} = 0.928$.
4. **Cubic Eigenvalue Contradiction (`t = 1` Derivative, ZERO $G_i^*$ Enlargement, Exact 3-Class $\mathbb Z_2^3$ Flux Split):** On the neutral sector ($c = 0$), taking slope $f_i = i p$ ($i = 1..12$, tail slope $13p$ for $i \ge 13$) pairs cleanly with the $t = 1$ derivative $\sum_h \sum_{i=1}^{648} i x_i \le e^{K_{\rm int}} K_{\rm int} / g_{\rm sq} = d_{\rm lam}$. Inserting the `K6` segment $(r_6, \beta_{K6})$ and `K8` segment $(r_8, \beta_{K8})$ in strict increasing slope order produces a 16-vertex lower convex polygon verified strictly ($X_v^3 < Y_v$ and $H_*^3 < Y_v + m(H_* - X_v)$) at every vertex in 210-bit Arb. On the 7 nontrivial $\mathbb Z_2^3$ sectors, exact $B_3$ axis-permutation symmetry gives $\sum_{c \neq 0} \operatorname{Tr}(R_c^2) \le \frac{B_{{\rm odd},1}^2}{3} + \frac{B_{{\rm odd},2}^2}{3} + B_{{\rm odd},3}^2$ (`8.48e-5` at $0.928$!).

### 1.3 Theorem M3N-2A (`PROVED UNCONDITIONAL`): Flux-Split Multivariate Cayley–Prüfer Series, Exact $n = 12, 14$, and Zero-Cross-Face Multi-Component Unions

1. **Connected Routings ($n \ge 16$ to $\infty$):** For any connected union of $r \ge 1$ closed walks of lengths $m_1, \dots, m_r \ge 4$ ($\sum m_i = n$), $|V_{\rm occ}| \le n - (r - 1)$, so $\sum_v (m_v - 1) = n - |V_{\rm occ}| \ge r - 1$. Pinning a spanning tree $T$ on $\{1, \dots, r\}$ on the $6^3$ torus and summing over all labelled trees by Cayley's formula yields the exact $\mathbb R[\mathbb Z_2^3][[z]]$ majorant
   $$C_{\rm conn}[n][\mathrm{fl}] \le \frac{1}{n} [z^n]\, S(z)[\mathrm{fl}], \qquad S(z) = \sum_{m \ge 4} m W_1[m]\, z^m \exp\!\big(m (\rho_{\rm cert}/216)\, S(z)\big),$$
   computed exactly through $N_{\rm CP} = 80$ via 8-point Walsh–Hadamard Transform (`WHT8`) in 210-bit Arb using zero-float64 doubly-stochastic walk DP `CPP_FLUX_WALK_INT` (independently verified against exact closed-walk counts $4, 45, 844, 18680, 423209$ for $n = 4, 6, 8, 10, 12$). Because the transition matrix is doubly stochastic, $\max_s \sum_{\rm fl} \mathrm{exact}_m[s][\mathrm{fl}]$ is non-increasing in $m$, giving the 3-line fixed-point infinite tail $\sum_{n > 80} C_{\rm conn}[n] \le x_{\rm tail} / (82 r_{\rm tail}^{82}) \le \mathbf{9.84 \times 10^{-5}}$ at $b_{\rm HK} = 0.928$!
2. **Exact Zero-Float64 $n = 12$ and $n = 14$ Connected Partitions (`CPP_EXACT_12_14_INT`):** All 4 even partitions of $12$ (`W1[12]`, `(6,6)_tch`, `(4,8)_tch`, `(4,4,4)_tch`) and all 4 even partitions of $14$ (`W1[14]`, `(6,8)_tch`, `(4,10)_tch`, `(4,4,6)_tch`) are enumerated exhaustively in `__uint128_t` upward-rounded arithmetic (recording BOTH exact `w35` and `c2max` weights across all 4 flux classes!), slashing connected `n = 12` to `0.002094` and connected `n = 14` to `0.002836` at $b_{\rm HK} = 0.928$.
3. **Zero-Omission Vertex-Disjoint Multi-Component Unions ($r \ge 2$ to $\infty$):** Every vertex-disjoint union of $r \ge 2$ non-square components ($|C_i| \ge 6$) is partitioned disjointly into:
   - `(6, 6)_disj` (exact `CPP_EXACT_12_14_INT`: `0.001491`),
   - `(6, 8)_disj = P68_DISJ + P6_44_DISJ` (exact `CPP_EXACT_12_14_INT`: `0.001317`),
   - `(6, 10)_disj` (exact `#232` Eq. (3) with $s_6 = 6, J_6 \le 20, j_{10} \le 40, F = F_{\rm cr}$ on neutral×neutral + `c2max` 8-flux convolution on odd×odd: `0.001392`),
   - `(6, >=12)_disj` (exact `#232` Eq. (3) with $F = F_{\rm half}$ against `C_conn^(c2max)` on neutral×neutral + `c2max` on odd×odd: `0.002539`),
   - `(>=8, >=8)_disj` (exact zero-cross-face `c2max` 8-flux convolution: `0.003867`),
   - ALL $r \ge 3$ unions to $\infty$ (exact 8-flux `WHT8` of $\exp(\hat S_{\rm tot}) - 1 - \hat S_{\rm tot} - \frac12 \hat S_{\rm tot}^2$: `0.002833`).

### 1.4 Theorem M3N-3A (`PROVED UNCONDITIONAL`) — Complete Certified Numerical Table & 3-Control Acid Test

| Quantity (210-bit pure-`arf` Arb, exact upper/lower bounds) | $b_{\rm HK} = 0.910$ ($b_W^m = 0.9933$) | $b_{\rm HK} = 0.928$ ($b_W^m = 1.0113 > 1.0111$) |
| :--- | ---: | ---: |
| `s8_ns_neut` (`648` $j=2$ sq + `3888` $j=2$ $\theta$ + `6480` fig-8 $\Psi$) | `0.005264` | `0.007280` |
| `s10_neut` (`520,992` simple + `256,608` non-simple incl. `(4,6)_tch`) | `0.004816` | `0.007247` |
| `C_conn_12_neut` (`W1[12] + P66_tch + P48_tch + P444_tch`) | `0.001283` | `0.002094` |
| `C_conn_14_neut` (`W1[14] + P68_tch + P410_tch + P446_tch`) | `0.001660` | `0.002836` |
| `C_conn_ge16_neut` (Cayley–Prüfer `16..80` + infinite tail `>80`) | `0.007338` | `0.015083` |
| `total_disj_neut` (ALL $r \ge 2$ vertex-disjoint unions to $\infty$) | `0.006358` | `0.013439` |
| **Total Neutral Complement `B_rem_neut_raw_ub`** | **`0.026719`** | **`0.047978`** |
| **Allowed `B_allow_neut_raw_lb` for $U < 0.01020$ ($g_{\rm HK} \ge 0.026792$)** | **`0.067820` (`2.5382×`)** | **`0.050006` (`1.0423×`)** |
| **Allowed `B_allow_neut_raw_lb` for $U < 0.01030$ ($g_{\rm HK} \ge 0.010265$)** | **`0.068290` (`2.5559×`)** | **`0.050416` (`1.0508×`)** |
| Final Contradiction `rhs_ub` vs `U_target = 0.01020` | `0.004922 < 0.010200` | `0.009916 < 0.010200` |
| Final Contradiction `rhs_ub` vs `U_target = 0.01030` | `0.004940 < 0.010300` | `0.009957 < 0.010300` |
| `KT-1` 4D $U(1)$ Villain exact aligned $5 w_0$ (MUST fail $> 1$) | **`1.9184 > 1` (REJECTED)** | **`1.9413 > 1` (REJECTED)** |
| `KT-2` TRUE 4D $O(2)$ Villain exact aligned $5 w_0$ (MUST fail $> 1$) | **`1.9184 > 1` (REJECTED)** | **`1.9413 > 1` (REJECTED)** |

*(At $b = 0.642$ and $b = 0.840$, `KT-1` $U(1)$ Villain and `KT-2` TRUE $O(2)$ Villain likewise fail strictly $> 1$: `1.4651` and `1.8216`, respectively.)*

---

## Section 2 — Front 2: Pure Wilson $b_W = 1.020$ $B_{\ge 20}/B_{\ge 22}$ Single-Vertex & 1-Bridge Closure

Following OpenAI `#232` (`B_{\ge 20} \le 0.00638` $\lambda$-u), Wave 132 `Upgrade E132-1` (`0.008727` $\lambda$-u), and the brand-new `#233/#234` (`WILSON_SHORTEST_RETURNS.md` + `WILSON_ADJOINT_DETOURS.md`: **`B_{\ge 22}(|k| < 200) \le 0.03002` raw = `0.01795` $\lambda$-u**, having closed $n = 20$ and neutral degree 10), Block 5 of `verify_mech3n.py` attacks the connected branching classes $n \ge 20$ / $n \ge 22$ using our exact zero-float64 `__uint128_t` `#225` DP (`CPP_WILSON_225_INT`, independently verified to reproduce OpenAI `#225`'s all-flux sum `0.000915916` vs `0.000915917`!).

### 2.1 Theorem M3N-4B (`PROVED CONDITIONALLY` on OpenAI `#225/#227/#232/#234` Row-30 Parameters)

**Setup & Zero-Loophole Proof of Rooted Old-Vertex Charging:**
1. **3-Vertex-Forbidden `#225` Eq. (3) at $u_1$:** For the second lobe $C_b$ rooted at $v_0$ avoiding the old vertex set $O = V(C_a) \setminus \{v_0\}$ (or $O = V(C_a)$ at $v$ for a 1-bridge dumbbell), we run exact `#225` §3 backward DP forbidding `{v_0, u_1, u_2}` on BOTH branches (`R_S` for straight $u_2 = (2,0,0)$, `R_T` for turned $u_2 = (1,1,0)$) up to $n = 216$. Combining the 5 non-reverse candidates $\{R_S, F R_T, F R_T, F R_T, F R_T\}$ at $u_1$ via `#225` Eq. (3) — $P_{\rm second}[b] = 3 A^2 \max_{1 \le l \le 5} F^{5-l} \sum_{j=1}^l y_j$ — rigorously charges **100% of chords from $u_1, u_2, \dots, u_{b-1}$ to $V(C_b) \cup O$** (completely closing the $u_1$ old-vertex chord loophole!). For the first lobe $C_a$ (no old vertices), exact histograms `S6, S8, S10` give exact `P_first[6, 8, 10]` (verified strictly below the DP bound!) and `3 A^2(R_S + 4 F R_T)` bounds $a \ge 12$.
2. **`s = 1` Single-4-Valent-Vertex Class ($V(C_a) \cap V(C_b) = \{v_0\}$, all edges $k_e = 1$):**
   - At $v_0$, $C_a$ occupies 2 of the 6 directions, leaving only 4 available directions for $C_b$ ($\frac{4}{6} = \frac{2}{3}$ of $P_{\rm second}[b]$).
   - Every cross-face NOT incident to $v_0$ has $m_f = 2$ and BOTH chords in $V(C_b) \setminus \{v_0\}$, hence is $100\%$ charged by $P_{\rm second}[b]$.
   - Every corner face at $v_0$ containing one edge of $C_a$ and one edge of $C_b$ ($\le 4$ faces) satisfies $m_f \le 3$ (since $V(C_a) \cap V(C_b) = \{v_0\}$ forbids the opposite corner from belonging to both!) with worst-case upgrade $\le g_{30}/(f_{30} F^{1/2})$ (or $g_{30}/F^{3/2}$ when $a = 4$).
   - Root chords at $v_0$: ZERO when $a = 4$ (square $p$'s opposite corner is at distance 2); at most 2 unused edges forming $\le 4$ half-charged cross-faces ($F^{4/2} = F^2$) when $a \ge 6$ — cancelling $F^{-2}$ in $g_{30}^4/(f_{30}^4 F^2)$ to leave $(g_{30}/f_{30})^4$!
   - When $a = 4$, `#227` Eq. (4) pays $W_{30}^4 h_{30} D_{30} \cdot \frac43 (1 + 3 t_{30}^b)$ (explicitly retaining $h_{30}$ in $B$!).
3. **`1`-Bridge Dumbbell Class ($k_e = 2$ bridge $e = (u, v)$, $C_a$ at $u$, $C_b$ at $v$, $V(C_a) \cap V(C_b) = \emptyset$):**
   - Bridge $e$ occupies 1 of 6 directions at $u$ and $v$, so $C_a$ and $C_b$ each use $\le 5/6$ of $P_{\rm first}[a]$ and $P_{\rm second}[b]$ (and only 8 of 12 squares at $u$ avoid $e$).
   - All 4 faces containing $e$ satisfy $m_f \le 3$ (since $V(C_a) \cap V(C_b) = \emptyset$) with worst upgrade $g_{30}/F^{1/2}$ ($\implies g_{30}^4/F^2$). At $v$, at most 3 unused edges form $\le 6$ half-charged root-chord faces ($\implies F^3$), giving combined face factor $g_{30}^4 F$.
   - `#227` §5.3 pays $W_{30}^2 R_{2,30} \cdot W_{30}^4 h_{30} D_{30} \frac43 (1 + 3 t_{30}^b)$ ($a = 4$) or $W_{30}^2 R_{2,30} \cdot \frac{16}{3}$ ($6 \le a \le b$).

**Certified Bounds (210-bit Arb + C++17 UBSan zero-float64, ALL fluxes combined):**

| Branching Subclass | $20 \le n \le 216$ ($\lambda$-u) | $22 \le n \le 216$ ($\lambda$-u) |
| :--- | ---: | ---: |
| `s = 1` Case 1 ($a = 4$, $b = n - 4$, traceless $\Psi$) | `0.001006` | `0.000478` |
| `s = 1` Case 2 ($6 \le a \le b$, full 2D invariant space) | `0.005179` | `0.003011` |
| `1`-Bridge Dumbbell ($a = 4$ + $6 \le a \le b$, unique unit feature) | `0.001330` | `0.000752` |
| **Combined `s = 1` + `1`-Bridge Total (ALL fluxes)** | **`0.007515`** (`86.11%` of `E132-1`) | **`0.004241`** (**`23.63%` of `#234`'s `0.01795`!!**) |

### 2.2 Theorem M3N-4C (`PROVED UNCONDITIONAL`), Obstruction M3N-4A (`OBSTRUCTION`), and Open Target M3N-4D

- **`Thm M3N-4C` (`PROVED UNCONDITIONAL`):** Every connected admissible spin-network support admits a **Cycle-and-Bridge Stack Tree Decomposition** (splitting off doubled cut-edges / bridges before Veblen simple-cycle decomposition, fixing the Veblen failure on dumbbells!), and every multi-revisit $n_4$ plaquette splits its excess factor $H_4 = h / f^4$ as $H_4^{1/2}$ across its $\ge 2$ repeated vertices (at Row 20: $H_4 = 1.357384 \implies H_4^{1/2} = 1.165068$, slashing $G_{\rm rev}: 4.484 \to 2.092$).
- **`Obs M3N-4A` (`OBSTRUCTION`):** Exact zero-float64 mod-12 revisit-stratified `#225` DP ($r = 0..4$, $20 \le n \le 60$) gives `[0.000588, 0.007554, 0.045140, 0.168095, 0.443494]` (Row-20 exact) and `[0.000454, 0.002302, 0.005457, 0.008108, 0.008557]` (Row-30 bare), proving that unrooted revisit stratification cannot close $r \ge 2$ because forgetting the occupied vertex set allows revisits at probability $1$ instead of $n/216$ ($\sim 11\times$ overcount per revisit).
- **`Open Target M3N-4D` (`OPEN TARGET` — Final Piece for Pure Wilson $b_W = 1.020$!):** With `s = 1` and `1`-bridge dumbbells consuming only **`0.004241` $\lambda$-u (`23.63%`)** of `#234`'s `0.01795` $\lambda$-u budget, the **ONLY** remaining piece to close Pure Wilson $b_W = 1.020 > b_c^{U(1), W} = 1.0111$ unconditionally is bounding connected branching graphs of degree $22 \le n \le 110$ with $\ge 2$ vertices of strand valence $\ge 4$ (excluding 1-bridge dumbbells) below **`0.01371` $\lambda$-u (`0.02292` raw)** — naturally attacked by **skeleton-rooted** `#225` path-tree decomposition (extending `Thm M3N-4B`'s exact $v_0$-rooted methodology to $s = 2, 3, \dots$ vertices, paying the true $O(n/216)$ vertex-collision factor instead of $O(1)$)!

---

## Section 3 — Independent Paranoid Self-Audit Checklist

1. **Zero external dependencies (Front 1):** Verified — `verify_mech3n.py` reads zero files outside itself; all 6 C++17 UBSan binaries compile cleanly from embedded source with `-O3 -Wall -Wextra -ftrapv -fsanitize=undefined,signed-integer-overflow` (`0` warnings, `0` runtime traps).
2. **Exact Combinatorial Cross-Checks:**
   - All 11 `K8` orbits + `864` chair orbit `N_0..N_4` counts reproduced OpenAI `#222` Table (`WILSON_LOOP_ORBITS.md` lines 41–52) to the exact integer.
   - `CPP_FLUX_WALK_INT` uniform-weight counts reproduced exact `6^3` closed walk counts `4, 45, 844, 18680, 423209` for $n = 4, 6, 8, 10, 12$.
   - `CPP_WILSON_225_INT` reproduced OpenAI `#225` certified all-flux sum (`0.000915916` vs `0.000915917`).
   - `CPP_HIST_LOW_INT` brute-force `audit_k_le_8` confirmed `0` omitted supports for $|k| \le 8$ and matched `#227` Table counts (`256,608` neutral, `5,184` odd) at $|k| = 10$.
3. **Wave 132 Hygiene Sync:** Both `Patch M3M-1` (full `X2H`/`h_diag` sums) and `Patch M3M-2` (`2/14 < rho_arb`) are baked into `verify_mech3n.py` AND synced into `verify_mech3m.py` (`EXIT 0`).
4. **Workspace Isolation:** Zero files modified outside `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover/`.
