# Route E — Wave 107 Nuclear Red-Team Audit & `THEOREM TARGET Ω*` Closure Check

**Date:** 25 December 2026  
**Auditor:** Agent 5 (Route E — Adversarial Red-Team & Counterexample Specialist)  
**Targets Audited:**
1. **OpenAI `#195`:** [`WILSON_ALTERNATING_LINKS.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_ALTERNATING_LINKS.md) + [`UnifiedTheory/Audit/WilsonAlternatingLinks.lean`](file:///Users/thomasdifiore/unifiedtheory/UnifiedTheory/Audit/WilsonAlternatingLinks.lean) (`13` theorems) + [`scripts/wilson_alternating_links.py`](file:///Users/thomasdifiore/unifiedtheory/scripts/wilson_alternating_links.py) + [`scripts/wilson_recent_returns.cpp`](file:///Users/thomasdifiore/unifiedtheory/scripts/wilson_recent_returns.cpp) + [`data/wilson_alternating_links.json`](file:///Users/thomasdifiore/unifiedtheory/data/wilson_alternating_links.json)
2. **OpenAI `#194`:** [`WILSON_BAND_SPECTRUM.md`](file:///Users/thomasdifiore/unifiedtheory/WILSON_BAND_SPECTRUM.md) + [`scripts/wilson_band_spectrum.py`](file:///Users/thomasdifiore/unifiedtheory/scripts/wilson_band_spectrum.py) + [`data/wilson_band_spectrum.json`](file:///Users/thomasdifiore/unifiedtheory/data/wilson_band_spectrum.json) (including §7 audit of Route B `MH2C §3.3`)
3. **Strategic Closure Analysis (`Q1`, `Q2`, `Q3`)** for closing `THEOREM TARGET Ω*` ($b_W > b_c^{U(1)} = 1.0111$) across Routes A–D

**Verification Artifacts (strictly inside `route_e_redteam/`, zero external writes):**
- [`verify_audit_wave107.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_wave107.py) (`EXIT 0` in `3.366s`, `6/6` external file `mtime_ns` + `sha256` signatures asserted unchanged)
- [`audit_wave107.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_wave107.json)

---

## Executive Scorecard

| Target | Verdict | Patches / Errata | Lean 4.28.0 Status |
|---|---|---|---|
| **OpenAI `#195` `WILSON_ALTERNATING_LINKS.md`** | **`FULL PASS`** (`PROVED UNCONDITIONAL`) | `0` KILLs, `0` patches | **`13 / 13` `GREEN-LIT`** (`[propext, Classical.choice, Quot.sound]`, `0` forbidden tokens) |
| **OpenAI `#194` `WILSON_BAND_SPECTRUM.md`** | **`FULL PASS`** (`PROVED UNCONDITIONAL` §§1–5, 7–8; `CONDITIONAL` §6 on `SYM27` as stated) | `0` KILLs, `0` OpenAI patches; **`Patch MH2C-3`** (diagnostic prose only on Route B `MH2C §3.3` line 169; `0` impact on `Thms MH2C-1..5` or `MH2C-1..6`) | N/A |
| **Cumulative Audited OpenAI Coverage** | **`100%` of `#1–#195`** (`0` KILLs) | — | **`3,695 / 3,695`** cumulative Red-Team-cleared zero-`sorry` theorems (`+13`) |

---

## 1. Target 1 — Forensic Audit of OpenAI `#195` (`WILSON_ALTERNATING_LINKS.md` + `WilsonAlternatingLinks.lean`)

### 1.1 Live Read-Only Lean 4.28.0 Audit (`13 / 13` `GREEN-LIT`)
- Executed strictly read-only `LEAN_PATH=$(lake env printenv LEAN_PATH) lean -j 1 UnifiedTheory/Audit/WilsonAlternatingLinks.lean` followed by `lean -j 1 --stdin` `#print axioms` on all 13 declarations (`task-7644`, `EXIT 0` in `11s`).
- **All `13 / 13` theorems** (`neighbor_young`, `fixed_neighbor`, `add_square`, `linear_allocation`, `scaled_chord`, `start_row`, `column_bound`, `alternating_bound`, `return_action`, `visit_price`, `even_rate`, `five_rate`, `four_rate`) depend **strictly** on `[propext, Classical.choice, Quot.sound]`.
- Comment-stripped forbidden-token scan in `verify_audit_wave107.py`: **`0` hits** of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`.

### 1.2 Line-by-Line Mathematical Audit (§§1–6)
1. **§1 Open Two-Slice Law & Temporal Gauge Fixing (Eqs. 1–2):**
   - Verified algebraically: $\operatorname{Tr}(H^2)/Z_2 = \mathbb E_P[D(X, Y)] = \sum_k W_k$ with $W_k = \frac{d_k}{Z_2}\sum_a \sum_{l,b} d_l (\mathbb E_\mu[\Psi_{l,b}\Psi_{k,a}])^2 \ge 0$, and $(\sum_k W_k)/t_2 - 1 = Z_2\operatorname{Tr}(H^2)/Z_4 - 1 = \operatorname{Tr}(C_2)/t_2$, matching Route A `Theorem MH1D-1` Eq. (1.3) identically.
   - Because the slab is **open** in time (one layer of temporal links forming a forest of disjoint single-edge trees), the periodic spatial gauge transformation $Y_e \mapsto U_{t,x}^{-1} Y_e U_{t,y}$ on the top slice eliminates ALL temporal links ($U_t \equiv I$) without any spatial periodicity obstruction and without altering $\mu(Y)$ or gauge-invariant $\Psi_{k,a}(Y)$.
2. **§2 Four-Coloring on Even Tori ($M_i \ge 4$) & `LEFT`/`RIGHT` on $5^3$:**
   - Verified cleanly on $4^3$ and $6^3$ (`torus_geometry` in `audit_wave107.json`): the bitwise XOR coloring $(a = (0, 2, 3), w_{ij})$ assigns all 4 distinct colors to every spatial plaquette, and every pair of distinct cofacial links shares **at most 1 face** (`max_faces_shared_by_link_pair = 1`).
   - Verified explicitly why $M_i \ge 4$ is sharp: on $2^3$ (`L2_violation_demo`), all faces are 4-colored yet parallel links share **2 faces** (`max_faces_shared_by_link_pair = 2`), doubling the off-class coupling and breaking $|z_i| \le 5 - r_i$ with unit-weight neighbors.
   - Decoded all `78` edges of `LEFT` and `78` edges of `RIGHT` on $5^3$: disjoint, spatially independent ($\le 1$ per spatial face), exact bipartite degree histogram `{3: 16, 4: 60, 5: 80}` in $A = \text{LEFT}_X \cup \text{RIGHT}_Y$ (and identically in $C$ by time reversal). Since the 750-element group of translations $\times$ axis permutations acts transitively on all $375$ unoriented spatial links of $5^3$, averaging the geometric mean of Eq. (7) over spatial isometries yields the exact exponents $(16/375, 60/375, 80/375)$ in Eq. (8).
3. **§3 Joint Radial Bound Without a Product-Law Assumption (Eqs. 3–7):**
   - **Conditional structure (Eq. 4):** Conditioning on $T$ (and exterior $(A \cup C)^c$) fixes EVERY field $H_j$ ($j \in T^{\rm opp}$), hence fixes $m_j = u(b|H_j|)$ while rendering $\{x_j : j \in T^{\rm opp}\}$ conditionally independent with $\mathbb E_{\rm opp}[x_j] = m_j \hat H_j$ and $\mathbb E_{\rm opp}[|x_j - \mathbb E_{\rm opp}[x_j]|^2] = 1 - m_j^2$. Weighted Cauchy with weights $(a_i, v_j)$ gives $\mathbb E_{\rm opp}[|H_i|^2] \le X_i + \sum_{j \sim i} L_{ij} R_j \le Y_i + \sum_{j \sim i} L_{ij} R_j$.
   - **Convexity & generalized 5-factor Hölder (Eqs. 5–6):** For $0 \le p_i \le 2/5$, $\alpha = 5 p_i / 2 \in [0, 1]$, so convexity of $t \mapsto e^{t R_i}$ on $[0, 2]$ plus Eq. (6) on $x \in [0, 25]$ gives $e^{5 p_i R_i} \le 1 + 5 p_i d_i(|H_i|^2 - Y_i)$, hence $\mathbb E_{\rm opp}[e^{5 p_i R_i}] \le \exp(5 p_i d_i \sum_{j\sim i} L_{ij} R_j)$. Because each opposite spin enters at most $5$ factors, integrating out the independent opposite spins one by one via 5-factor Hölder (verified numerically across `300` random 5-regular bipartite non-product factor models in `audit_wave107.json`, `max_ratio = 0.2318 <= 1`) contracts the weights to $p'_j = \sum_{i\sim j} p_i d_i L_{ij} \le \frac{1}{3} \max_i p_i$. Iterating on the finite graph with $|R_i| \le 1$ proves Eq. (5) for arbitrary fixed exterior.
   - **Arbitrary multiplicities (Eq. 7):** Using $u(t)^5 \le 0.00781\,t^2$ and $c_k(t) \le u(t)(0.62)^{k-1}$ with $0.62 < Q_i < 1$, applying 5-factor Hölder to $\prod_{i\in S} m_i$ yields $p_j = \sum_{i\in S, i\sim j} L_{ij}/(5 Y_i) < 2/5$ by Eq. (3), closing Eq. (7) unconditionally.
4. **§4–§5 Walk Expansion & Integer Return Certificate (Eqs. 8–10):**
   - Verified Schur's lemma factorization $\mathbb E[D_{k/2}(g) \mid A^c] = c_k(b|H_i|) D_{k/2}(\hat H_i)$ (valid even at $|H_i| = 0$ since $c_k(0) = \delta_{k,0}$), Cauchy–Schwarz over multiplicity $a$, and the exact edge-to-vertex allocation: $(k+1)! c_k(b) \le (b/2)^k$ holds term-by-term for all $k \ge 0, b > 0$, $b/(4u(b))$ is strictly increasing by decreasing power-series ratio $2/(j+2)$, and nonbacktracking pairings force $k_e \le m_v$ at every vertex (so at $m_v = 2$ at most two incident degree-2 links occur, giving $\frac{2}{3} q^2 = 0.68267 \le 0.683 = \rho$; at $m_v \ge 3$, $(2.1)^m/(m+1)! \le (2/3)^{m-1} < \rho^{m-1}$).
   - Audited `scripts/wilson_recent_returns.cpp` line-by-line: `#ifdef NDEBUG #error`, `-ftrapv` signed-overflow trapping, exact 128-bit ceiling quotient `q = ceil(a * 10^6 / v[j])`, and verified the exact step count $n - R$ (steps $R, R+1, \dots, n-1$ weighted by $K$, **excluding** the unique closing step $x_{n-1} \to x_0$, and mod-$L$ wraparound used strictly on cubic tori $4^3, 5^3$ while general even tori use $L = 100$ lifted $\mathbb Z^3$ returns).
   - **Bit-exact live read-only replay (`verify_audit_wave107.py`):** Replayed `even_colors()`, `odd_neighbors()`, `base_check()` + `graph_check()` at **both 160-bit and 256-bit Arb**, AND live `-O3 -ftrapv` C++ compilation/execution inside `TemporaryDirectory()` (`50,469` states at `R=10`; `1,235,466` states at `R=12, L=5`), matching `data/wilson_alternating_links.json` **100% bit-for-bit**:
     - Even tori ($\ge 4$, $B = 1.055$): `w_up = 0.203536515 <= 0.20355`, `h_up = 4.899331028`, `rate = 0.99725883 < 0.997259 < 1`.
     - $5^3$ ($B = 1.020$): `w_up = 0.205275498 <= 0.20529`, `h_up = 4.860369309`, `rate = 0.99778522 < 0.997786 < 1`.
     - $4^3$ ($B = 1.073$): `w_up = 0.207687735 <= 0.20770`, `h_up = 4.809326891`, `rate = 0.99889720 < 0.998898 < 1`.

---

## 2. Strategic Closure Analysis (`Q1`, `Q2`, `Q3`) for `THEOREM TARGET Ω*`

### Q1 — Can `#195` Eq. (7) Plug Directly Into `#143 WILSON_EXTERIOR_TRANSFER`?
**NO — Exact Structural Obstruction Isolated:**
- `#143 WILSON_EXTERIOR_TRANSFER` (proving $b \le 0.842$) bounds the **single-slice** 1-tick transfer $D_f$ via single-slice feature masses $d_k \mathbb E_\mu[\sum_a \Psi_{k,a}(X)^2]$ (named "exterior" because of `#141`'s exterior-conditioned moments on one slice, not $\wedge^2 T$).
- On a single spatial slice $\mu$, integrating link $X_e$ in $\Psi_{k,a}(X)^2$ involves the **second moment** $D_{k_e/2}(X_e) \otimes D_{k_e/2}(X_e)$, which at $k_e = 1$ contains the **trivial singlet** ($\chi_1(X_e S)^2 = 1 + \chi_2(X_e S)$): its conditional expectation satisfies $\mathbb E_\mu[\chi_1(X_p)^2 \mid X_e^c] = 1 + c_2(b|H_e|) \ge 1$ (`1.4319` at aligned $5b$, $b = 1.02$), so **zero** $Q_5$ saving is available on 1 slice!
- By contrast, `#195` operates on the **2-slice open law** $P = D\mu^{\otimes 2}/Z_2$, where $\Psi_{k,a}(X)$ and $\Psi_{k,a}(Y)$ depend on **separate** variables $(X_e, Y_e)$: integrating $I_X$ in $\Psi(X)$ and $J_Y$ in $\Psi(Y)$ acts linearly on $D_{k/2}$, earning the extra $\sqrt{Q_5} \approx 0.8067$ step discount that propels `#195` from `0.842` past `1.0111` to `1.020 / 1.055 / 1.073`.
- Likewise, the unnormalized 2-copy exterior square $\wedge^2(H^m/Z_m)$ blows up as $\alpha_0^{-2} \asymp e^{+4 c_{\rm bdry} L^3}$ (`MH1D` Prop. 1.1), and normalizing by $t_m^2$ lands back on `#195` Eq. (2) / `Theorem MH1D-1`.

### Q2 — Closing `#195` Eq. (2) / `Theorem MH1D-1` on $4^3, 5^3, 6^3$ & The **`6^3` Even-Torus Upgrade**
1. **BLOCKBUSTER DISCOVERY — Switch the `THEOREM TARGET Ω*` Seed from $5^3$ to $6^3$ (160-Bit Arb Certified):**
   Using pure 160-bit FLINT Arb plain integer-period propagation (`WILSON_SWARM_BRIDGE` Eq. 2, even **before** any credit steps!), we certified the exact propagation thresholds across $4^3, 5^3, 6^3$ (`audit_wave107.json`):

   | Seed Box & Clock | Certified Plain $U(t_0; s_0^3)$ | $\operatorname{Tr}(C_2)/t_2$ Budget ($\sqrt{U_0}$ for $t_0=4$; $U_0$ for $t_0=2$) | Per-Plaquette Budget | Certified Plain Gap $g_{\rm lb}$ ($\forall M_i \ge s_0$) | `#195` Rate at $b=1.020$ |
   |---|---:|---:|---:|---:|---|
   | $4^3$ ($t_0 = 2$) | `0.02500` | `0.02500` (linear via `MH1D-1` Eq. 1.4!) | `1.302e-4` | `0.07825` | `< 0.999` (has `48` len-4 Polyakov) |
   | $5^3$ ($t_0 = 4$) | `0.00248` (`0.002679` w/ credits) | `0.04980` (`0.05176` w/ credits) | `1.328e-4` | `0.05210` | `0.997786` (odd, `75` len-5 Polyakov) |
   | **$6^3$ ($t_0 = 4$)** | **`0.00850`** (`3.43×` larger!) | **`0.09220`** (plain; `~0.100+` w/ credits!) | **`1.423e-4` (`+7.1%` larger!)** | **`0.03943`** ($\forall M_i \ge 6 \implies$ inf.-vol.!) | **`0.957682` (`19.11×` faster decay!!)** |

   **Why $6^3$ dominates $5^3$ for closing `THEOREM TARGET Ω*` at $b = 1.020$ (and up to $1.055$!):**
   - **Uniform 4-coloring:** Because $6$ is even, `#195` covers $50\%$ of links (vs $41.6\%$ on $5^3$), dropping the $b = 1.020$ walk rate from `0.997786` to a 160-bit Arb certified **`0.957682`** (`v=0.635, Y=13.065, d=0.01500, Q5=0.63855, w=0.19547`) — a **`19.11×` faster tail decay per step** (`0.9577^{100} = 0.0133` vs `0.9978^{100} = 0.801`)!
   - **Larger per-plaquette budget:** Volume grows by $(6/5)^3 = 1.728\times$ ($648$ vs $375$ plaquettes), while the plain $\operatorname{Tr}(C_2)/t_2$ ceiling grows by `1.851×` (`0.09220` vs `0.04980`), leaving `0.09220 - 0.05372 = 0.03847` for $I - P_4$ (even before credit steps!).
   - **Zero length-4 or length-5 Polyakov loops:** Every wrapping Polyakov loop on $6^3$ has length $\ge 6$ (killing the $75$ length-5 loops present on $5^3$!).
2. **Exact Centering Obstruction (Why Naive 2-Copy $(X - X')$ Fails):**
   - On $5^3$ at $b = 1.020$, `#195`'s uncentered upper comparison gives $4 \cdot 375 w^4 = 2.6642$ (so disconnected multi-squares alone contribute $e^{2.6642} - 1 - 2.6642 = 10.692$, vs $t_2 \sim 1.5$–$2.0$), $4 \cdot 75 w^5 = 0.1094$ (vs true $300 u^{10} \approx 2.30 \times 10^{-4}$, `475×` loose), and $4 \cdot 2250 w^6 = 0.6737$.
   - Writing $\operatorname{Cov}_P(\Psi(X), \Psi(Y)) = \frac{1}{2}\mathbb E_{P^{\otimes 2}}[(\Psi(X)-\Psi(X'))(\Psi(Y)-\Psi(Y'))]$ and pulling $|\cdot|$ inside before integrating **destroys disconnected cancellation**: on our explicit 2-plaquette independent-$X,Y$ toy model (`audit_wave107.json`), `true_cov = 0.0`, uncentered $W_k = 0.05729$, while the naive 2-copy $|\cdot|$ bound explodes to `7.9428` (**`138.6×` worse than uncentered $W_k$!**).
   - **Actionable Blueprint for Routes A/C/D** (now live-confirmed by `#196 WILSON_TWO_SLICE_SQUARE.md`, which just landed at `11:11 AST` bounding $\operatorname{Tr}(P_4 C_2 P_4)/t_2 \le 0.03109$ on $5^3$ via pair deletion!): Pair-deletion centering MUST subtract means on each short-loop component ($n = 4, 5, 6, \dots$) BEFORE taking absolute values, while using `#195`'s exponential bound (ideally on **$6^3$** with `rate = 0.9577`!) strictly for the high-degree / connected-long-loop tail.

### Q3 — Evaluating `#195` on `KT-1` 4D $U(1)$ and 4D $SU(2)$ Heat-Kernel $K_b$
1. **Q3(a) — `KT-1` 4D Compact $U(1)$ Fails `#195` by `> 2×` (160-Bit Arb Certified):**
   - Because $u_{U(1)}(t) = I_1(t)/I_0(t) \approx t/2$ is $2\times$ steeper than $SU(2)$'s $I_2(t)/I_1(t) \approx t/4$, 160-bit Arb certifies $\kappa_{U(1)} \ge 0.042340$ (**`5.423×`** larger than $SU(2)$'s peak `0.007808`).
   - Even if we **generously grant $U(1)$ $SU(2)$'s non-Abelian repeat discount** ($h = 4.899331028$, which $U(1)$ lacks because it has no $1/(m_v+1)!$ Haar pairing suppression!), `#195` passes at `B = 0.500` (`rate = 0.98372`), is **unconditionally refuted by `B = 0.550`** (`rate_lb >= 1.05753 > 1` using only Eq. (3)'s universal $Y > 10$ lower bound!), and fails catastrophically at $b_c^{U(1)} = 1.0111$ with **`rate_lb >= 2.02900`** (**`>= 2.07069`** at $U(1)$'s true nonbacktracking $h = 5$)!
2. **Q3(b) — 4D $SU(2)$ Heat-Kernel $K_b$: Subtle Counterexample + Non-Wilson Repair Reaching $b_{\rm HK} \approx 1.099$ ($b_W^{\rm matched} \approx 1.182$):**
   - **Refutation of verbatim Eq. (7) on $K_b$:** Because $\log K_b(g h_r^{-1})$ is nonlinear (strictly concave in $\cos\theta$), the explicit zero-field 5-tuple $(I, I, e^{2\pi i/3\sigma_3}, e^{-2\pi i/3\sigma_3}, -I)$ has $|H| = |\sum_{r=1}^5 h_r| = 0$ yet strictly nonzero conditional mean $m_{\rm HK} = (-0.000843, 0, 0, 0)$ at $b_{\rm HK} = 1.00$ (`-0.001101` at `1.05`, `-0.002088` at `1.20`), refuting verbatim $m_{\rm HK}^5 \le \kappa |H|^2$. Furthermore, $\mathbb E_{\nu_{\rm HK}}[D_{k/2}(g)]$ fails to be a scalar multiple of a unitary for $k \ge 2$.
   - **Clean 2-Part Non-Wilson Repair (`k_e = 1` + Casimir Bypass for `k_e >= 2`):**
     1. At $k_e = 1$ (fundamental spin-$1/2$), quaternion linearity $\mathbb H \cong \mathbb R^4$ guarantees $\mathbb E_\nu[D_{1/2}(g)] = |\mathbb E_\nu[g]| D_{1/2}(\widehat{\mathbb E_\nu[g]})$ **identically for EVERY action on $SU(2)$**, and replacing $\kappa |H|^2$ by $\kappa_0 + \kappa_2 |H|^2$ ($\kappa_0 = 10^{-5}$) strictly shrinks column weights $p_j$.
     2. Leave ALL $k_e \ge 2$ links **unintegrated** (factor $1$ instead of $Q_5^{k/2}$): $K_b$'s quadratic Casimir decay $c_k^{\rm HK}(b)/u_{\rm HK}(b)^k = e^{-k(k-1)/(2b)}$ absorbs the missing $Q_5^{-k/2}$ automatically across the entire post-Coulomb window (`r_2 = 0.947..0.966 <= 1.024`, `r_3 = 0.320..0.385 <= 1.158`)!
   - **Full 4D Non-Coplanar $SU(2)^5$ Scan (`2,560`-node Hopf $S^3$ quadrature, cross-checked to `< 1e-8`):** Note that coplanar 5-tuples slightly underestimate the worst-case $m_{\rm HK}(|H|)$ (`0.9959` vs `1.0011` at $b_{\rm HK} = 1.10$)! Full 4D non-coplanar $SU(2)^5$ results:
     - $b_{\rm HK} = 0.95$ ($b_W^{\rm matched} = 1.0333$): `u_HK = 0.20619`, `Q5 = 0.54193`, **`rate = 0.74367 << 1`** (`r_2 = 0.966`, `r_3 = 0.320`).
     - $b_{\rm HK} = 1.00$ ($b_W^{\rm matched} = 1.0833$): `u_HK = 0.22313`, `Q5 = 0.57458`, **`rate = 0.82865 << 1`** (`r_2 = 0.960`, `r_3 = 0.343`).
     - $b_{\rm HK} = 1.05$ ($b_W^{\rm matched} = 1.1333$): `u_HK = 0.23965`, `Q5 = 0.60569`, **`rate = 0.91378 << 1`** (`r_2 = 0.955`, `r_3 = 0.366`).
     - $b_{\rm HK} = 1.10$ ($b_W^{\rm matched} = 1.1833$): `rate = 1.00111` (ceiling **$b_{\rm HK} \approx 1.099 \iff b_W^{\rm matched} \approx 1.182$** — `+16.9%` past $b_c^{U(1)} = 1.0111$!). *(Full interval-certified proof on $K_b$ requires certifying $\sup_{SU(2)^5}(m_{\rm HK}^5 - \kappa_2 |H|^2) \le \kappa_0$.)*

---

## 3. Target 2 — Forensic Audit of OpenAI `#194` (`WILSON_BAND_SPECTRUM.md`) & `Patch MH2C-3`

### 3.1 Line-by-Line Mathematical Audit (§§1–8)
- **§§1–2 (Eqs. 1–5):** Verified every step of the common-space isometries $I, J$ on $\sigma = \pi\otimes\lambda + q_A\otimes\kappa$, Eq. (4) multiplication identities, Hölder affinity bound $k^3 \le (\mathbb E[\sqrt{D_1}])^2 l$ ($p = 3/2, q = 3$), Cauchy–Schwarz $\ge z(n)/z(n-4w) = 1/u$, and Hellinger triangle inequality Eq. (3) $\|I(Q^a/\sqrt{z(n)})I^* - J M J^*\|_{\rm HS} \le \sqrt{2(1-1/u)} + \sqrt{2\delta} = \epsilon$.
- **§3 (Eqs. 6–7):** Verified $p' = \sum_{j=1}^K c_j \alpha_j \otimes \beta_j \le K \nu$, variational operator norm $\|Q^a/\sqrt{z(n)}\|_{\rm op} = 1/\sqrt{z(n)} \ge (1-\delta)/\sqrt{K} \implies z(n) \le K/(1-\delta)^2$, and log-convexity secant inequality Eq. (7) $\log u \le \frac{4w}{n - n_0}\log z(n_0)$.
- **§§4–5 (Eqs. 8–12):** Verified orthogonal positive/negative split $\|A - B_+\|_{\rm HS}^2 + \|B_-\|_{\rm HS}^2 \le \epsilon^2$, Hoffman–Wielandt Eq. (8a), Minkowski–Cauchy Eq. (8b) ($\le 2\epsilon$), MVT divided-difference contraction power bound Eq. (10) ($\|I Q^t I^* - J S^{t/a} J^*\|_{\rm HS} \le (t/a)e_0$), trace-norm split Eq. (11), and multi-cut insertion telescoping Eq. (12).
- **§6 (Eqs. 13–14):** Properly tagged as conditional on `SYM27 EXACT_FLOW` / `REVERSE_TV` / `FINITE_READOUT`, with $q_v = \lceil c_0 r(1+v)^2 \rceil$ closing the dyadic collar sum cleanly.
- **Bit-exact live read-only replay (`verify_audit_wave107.py`):** Replayed `counterexamples()` and all `210` seeded band-spectrum tests (`rng = default_rng(2512261)`) in memory with zero external writes, matching `data/wilson_band_spectrum.json` **100% bit-for-bit** (`n = 210`, `negative = 69`, `direct_max_error = 2.455813e-13`, all 3 representative rows exact to `< 1e-12`).

### 3.2 Audit of `#194 §7` Critique of Route B `MH2C §3.3` & **`Patch MH2C-3`**
- **OpenAI `#194 §7` is 100% mathematically right:** Line 169 of [`MECHANISM_HUNT2C_APE2_RP_COARSERP_AND_RUNNING_CASCADE.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/MECHANISM_HUNT2C_APE2_RP_COARSERP_AND_RUNNING_CASCADE.md#L169) asserts $\rho(A; B') \le T(A; B')$, which is **FALSE** even for a $2\times 2$ positive-definite symmetric transfer matrix! At $p = 10^{-3}, \rho = 9/10$, exact rational arithmetic confirms $\rho = 9/10$ while $T = 2\rho p(1-p) = 8991/5000000 = 0.0017982$ (**`500.50×` smaller than $\rho$**), with $M^{1/a}$ entrywise positive and positive-definite for all tested $a \in \{1, 2, 3, 5, 10\}$.
- **Bonus Red-Team Incomparability Proof (`audit_wave107.json`):** Taking $k = 10$ i.i.d. copies of a symmetric 2-state chain with $\rho_1 = 1/2$, Witsenhausen tensorization gives $\rho(A^{10}; B^{10}) = 0.5000$ while $T(A^{10}; B^{10}) = 0.6040 > \rho$ (`1.208×` larger) — proving $\rho$ and $T$ are genuinely incomparable in **both** directions.
- **Blast Radius on Route B `MH2C` — `ZERO` on All Proved Theorems & Lean Cores:**
  - Line 169 occurs exclusively inside `EMPIRICAL DIAGNOSTIC` Experiment 3C. None of the five proved theorems (`Thms MH2C-1A/1B, MH2C-2, MH2C-3, MH2C-4, MH2C-5`) and none of the six Lean cores (`MH2C-1..6`) use $\rho \le T$.
  - **`Patch MH2C-3 (Diagnostic Clarification, Zero Loss to Theorems):** Edit line 169 of `MECHANISM_HUNT2C` §3.3 to remove `<= T(A; B')`, replacing it with the true relation $T(A; B') \ge 2|\operatorname{Cov}(F, G)|/(\operatorname{osc}(F)\operatorname{osc}(G))$ and explicitly noting that a finite 4-observable $\hat\rho_{\rm can}$ bounds $\rho$ from **below** (giving an **upper** bound on the coarse spectral gap $-\log\rho$, never a lower bound on the gap).

---

## 4. Queue Note for Wave 108
During this audit (`11:11 AST`), OpenAI dropped `#196 WILSON_TWO_SLICE_SQUARE.md` (centering the complete elementary-square block $P_4$ on $5^3$ at $b = 1.020$: $\operatorname{Tr}(P_4 C_2 P_4)/t_2 \le 0.03109$, reducing `THEOREM TARGET Ω*` to $\operatorname{Tr}((I-P_4)C_2(I-P_4))/t_2 \le 0.02067$). Together with our **`6^3` even-torus upgrade** above (`rate = 0.9577`, `19.11×` faster decay, `0.03847` plain $I - P_4$ budget, zero len-5 Polyakov loops), `#196–#199` + `MH3G`/`MH4F` are ready for immediate Wave 108 audit!
