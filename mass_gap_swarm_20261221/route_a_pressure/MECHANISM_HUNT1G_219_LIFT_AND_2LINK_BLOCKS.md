# Mechanism Hunt #1G: Unconditional `#219` Cubic Lift (8-Vertex & 9-Vertex All-$|k|=6$ Chair Absorption), Zero-Omission `#221` Multi-Component & Cycle Demolition through $n = 12$, and Contact-Aware `#221` Walk Algebra at $b_W = 1.020$

**Author:** Agent 1 (Route A — Dyadic Pressure, Transfer-Matrix & Cluster-Expansion Theorist)  
**Date:** 2026-12-26  
**Status:** **4 / 4 Blocks Certified (`EXIT 0` in `13.53 s`)** — 160-Bit & 256-Bit Pure-`arf` FLINT 3.6.0 Arb (`< 10^{-12}` 160-vs-256-bit agreement across all cubic certificates; zero `float64` trust in certified assertions; zero `scipy`/`cvxpy`; zero external writes)  
**Primary Certifier:** [`mechanism_hunt1g_219_lift_and_2link_blocks.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mechanism_hunt1g_219_lift_and_2link_blocks.py) $\to$ [`mech1g_result.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mech1g_result.json)  
**Block 0 Red-Team & `#220` Hygiene Sync:** Wave 121 `Patch MH1F-1` (`#215` §4 positive-density shortcut enlargement replacing invalid `1 + 4w`), `Patch MH1F-2` (`1,890` same-axis `6-wind × 6-wind` neutral split), AND OpenAI `#220` ([WILSON_DRESSED_UNITS.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_DRESSED_UNITS.md)) `Patch MH1F-3` (exact $D$-units vs $\lambda$-units vs equiv raw conversion, retracting the erroneous $D$-vs-raw comparison) are **100% synced** across [`mechanism_hunt1f_b_left_closure.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mechanism_hunt1f_b_left_closure.py), [`mech1f_result.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mech1f_result.json), and [`MECHANISM_HUNT1F_B_LEFT_OMEGA_STAR.md`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1F_B_LEFT_OMEGA_STAR.md). Every dressed bound in `MH1G` uses strict `#220` $\lambda$-units ($\frac{1.080704}{0.967086}\, d_f M = 1.117485\, d_f M$) and equivalent raw charge ($\times 1.67219$).

---

## 0. Executive Summary & Honest Status Ledger

OpenAI `#219` ([WILSON_MAGNETIC_HEXAGONS.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_MAGNETIC_HEXAGONS.md)) activated Wave 118 `Theorem E118-1` unconditionally at $b_W = 1.020 > b_c^{U(1)} = 1.0111$ on $6^3$ (`B_final(<200) <= 0.05805` raw, `B_oct(<200) <= 0.02940` raw, zero operator-norm assumption on the complement), and OpenAI `#221` ([WILSON_LINK_DILATION.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_LINK_DILATION.md)) introduced spatial-link dilation integrating 100% of active spatial links simultaneously ($\theta = 1$, bounding all `864` dressed chairs to `0.019392` $\lambda$-units, leaving `0.02562` raw in `#219`).

**Honest Bottom Line:** `THEOREM TARGET Ω*` ($U(4; 6^3; 1.020) < 0.01030 \implies g_{\rm lattice} \ge 0.0102$ on all rectangular sides $\ge 6$) remains an **`OPEN TARGET`** on the remaining multi-component / non-simple / $|k| \ge 14$ finite window below $200$. In **`MECHANISM_HUNT1G`**, we prove **FOUR** unconditional theorems in 160-bit & 256-bit pure-`arf` FLINT Arb that (i) slash `#219`'s $d_{\rm hex}^*$ and $\operatorname{Tr}(J_{\rm hex,+})$ unconditionally via exact 4-channel $SU(2)$ Peter–Weyl theory and 100% tower-property depth-$k$ conditioning, (ii) **absorb ALL `864` chairs into a 9-vertex cubic envelope** — closing **100.000% of ALL `|k| = 6` cycles on $6^3$** (`4,860 / 4,860`) and doubling `#221`'s remaining allowance (`0.02562 -> 0.05275` raw, **`2.06×`**!), (iii) demolish **ALL simple cycles through $n = 12$ (`13,770,588` cycles!)** and **ALL `11,313,594` 2-component `6×6` pairs** using a new `#221` §6 multi-component angular factorization, and (iv) establish the exact pairwise-edge majorant ($\tilde f_{20} = 1.10668$) and 160-bit Arb 150-state Perron–Frobenius 4-step Markov spectral radius (`0.72762`, or `0.69210` without 4-squares!) for contact-aware `#221` walks:

| Result | Claim Status | Headline Certified Statement (`b_W = 1.020`, `6^3`, 160/256-bit pure-`arf` FLINT Arb, `#220` units) |
|---|---|---|
| **Thm MH1G-1A/B** *(Sharpened `#219` `d_hex*` & Tower-Property `Tr(J_hex,+)`)* | **`PROVED UNCONDITIONAL`** | Exact 4-channel $SU(2)$ Peter–Weyl deleted-face diagonal (`planar <= 1.00289`, `bent <= 1.03751`, **`3.82×–3.96×`** smaller than `#219`'s `3.9674`!) + $B_1 = b + 2t$, $\operatorname{err}_1(9)$ $\implies$ **$d_{\rm hex}^* \le \mathbf{0.0189103}$** (`1.329×` sharper than `0.025138`). Strict closed-star depth-$k$ ($k = 0..3$) tower-property `#203` §5B recursion $\implies$ **$\operatorname{Tr}(J_{\rm hex,+}) \le \mathbf{0.013680}$ $\lambda$-u** (`1.337×` sharper than `0.018287`). |
| **Thm MH1G-1C** *(8-Vertex `#219` Lift — ZERO Op-Norm on $B$!)* | **`PROVED UNCONDITIONAL`** | Exact same scope as `#219`: **`#214` $B_{\rm final}(<200) \ge \mathbf{0.068953}$ raw (`0.041235` $\lambda$-u, `+18.8%` vs `#219`, `1.71×` vs `#214`)**; **`#215` $B_{\rm oct}(<200) \ge \mathbf{0.040297}$ raw (`0.024099` $\lambda$-u, `+37.0%` vs `#219`, `3.34×` vs `#215`)**. |
| **Thm MH1G-1D** *(9-Vertex Magnetic Absorption of ALL `864` Chairs — 100% of `|k|=6` Closed!)* | **`PROVED UNCONDITIONAL`** | Exact chair magnetic Gram **$d_{\rm chair}^* \le \mathbf{0.0180891}$** (`diag_chair <= 1.12773`) + `#221` Eq. (3) trace $\le 0.019392$ $\lambda$-u + tower-property **$\operatorname{Tr}(J_{\rm chair,+}) \le \mathbf{0.002228}$ $\lambda$-u** (`price = 0.11488`, ALL `630` faces `n=4`!) $\implies$ **`#214+CHAIRS` $B_{\rm no\,chair}(<200) \ge \mathbf{0.052748}$ raw (`0.031544` $\lambda$-u, `2.06×` above `#221`'s `0.02562`!)**, **`#215+CHAIRS` $B_{\rm oct,no\,chair}(<200) \ge \mathbf{0.024005}$ raw (`0.014356` $\lambda$-u)**. |
| **Thm MH1G-2** *(Zero-Omission `#221` Cycles through $n=12$ & ALL `11.31M` `6×6` Pairs)* | **`PROVED UNCONDITIONAL`** | Exact `#221` §6 multi-component factorization (`Lem MH1G-2.1`): ALL `17,496` `#215`-uncovered $n=8$ octagons $\le \mathbf{0.008604}$ $\lambda$-u (all `44,712`: `0.027277`); ALL `520,992` contractible $n=10$ $\le \mathbf{0.005501}$ $\lambda$-u (**combined `0.014106 < 0.014356` fits strictly inside `9v #215+CHAIRS`!**); ALL `13,199,328` simple $n=12$ (`6,858,864` contractible $\le \mathbf{0.001291}$ $\lambda$-u, **`0` neutral winding!**, `6,340,464` odd-flux winding $\le 0.000710$ $\lambda$-u $\implies \mathbf{1.68 \times 10^{-7}}$ flux quad!); ALL `11,313,594` `6×6` pairs (10 families incl. chairs) $\le \mathbf{0.014932}$ $\lambda$-u neutral (`rect × rect = 0.000840`, **`6.93×`** sharper than `MH1F`!) + `5.78 × 10^{-9}` flux quad! |
| **Thm MH1G-3** *(Contact-Aware `#221` Walk Algebra, 4-Step Markov & `K_corner`)* | **`PROVED UNCONDITIONAL`** + `EMPIRICAL DIAGNOSTIC` | (A) Pairwise-edge majorant $\tilde f = \max(f, g^{1/3}, h^{1/6})$ ($\tilde f_{20} = \mathbf{1.106678}$): $f^{n_2} g^{n_3} h^{n_4} \le \tilde f^{\sum_{e_1\sim e_2} 1}$ on all $\mathbb Z^3$ graphs; (B) 160-bit Arb 150-state Collatz–Wielandt Perron–Frobenius: Row 40 **$\lambda_{\rm all} \le \mathbf{0.727624}$** ($w = \mathbf{0.14552}$), Row 45 no-4-sq **$\lambda_{\rm nosq} \le \mathbf{0.692099}$** ($w = \mathbf{0.13842} \ll 0.15224$); (C) 3-line geometric-mean $\min(\#213, \#221)$ global vertex-corner LP: **$w_{\rm eff} \le \mathbf{0.188670}$** ($5w \le 0.94335$ vs `0.97740`); (D) exact $A=B=0$ 4-link `K_corner`: $\|K_c\|_{\rm op} \le \mathbf{0.1185704}$, $(\operatorname{Tr}|K_c|^6)^{1/12} \le \mathbf{0.3464067}$ ($u\cdot\text{that} \le \mathbf{0.084737}$); (E) empirical `6^3` NB-walk root `0.719–0.755` ($m = 10..50$). |
| **Thm MH1G-4** *(3-Control Acid Test & Lean Cores `A28-1..A28-5`)* | **`PROVED UNCONDITIONAL`** | **100% REJECTED** in 160-bit Arb: `KT-1` 4D $U(1)$ at $1.020$ ($648 u^4 \ge 27.39$, $864 u^6 \ge 7.51$), `KT-2` TRUE 4D $O(2)$ at $1.350$ ($648 u^4 \ge 8.16$, $864 u^6 \ge 1.22$), `MH5B-2` ($648 c_2^4 \ge 524.81$). Five Lean 4.28.0 cores `A28-1..A28-5` specified. |

---

## 1. Theorem MH1G-1: Sharpened `#219` Cubic Lift (`8`-Vertex) & Unconditional Magnetic Absorption of ALL `864` Chairs (`9`-Vertex) (`PROVED UNCONDITIONAL`)

### 1.1 Exact 4-Channel $SU(2)$ Peter–Weyl Deleted-Face Diagonal & $B_1 = b + 2t$ Bound (`d_hex* <= 0.0189103`)

Let $r = p \triangle q$ be a 6-link planar rectangle or bent hexagon sharing interior link $g = p \cap q$, with $U, V \in SU(2)$ the holonomies of $p, q$, $B_r^\pm = \operatorname{Tr}[(U - uI)(V - uI)^{(*)}] = 2\big((u_0 - u)(v_0 - u) \pm \vec u \cdot \vec v\big)$ where $U = u_0 I + i\vec u \cdot \vec\sigma$, $V = v_0 I + i\vec v \cdot \vec\sigma$, and $\Phi_r = \prod_{f \notin I_r}\frac{\sqrt c}{1 + t X_f}$ (`#219` §2).

**Lemma 1.1 (`A28-1` — Exact 4-Channel $SO(3)$ Identity).** *For all $(u_0, \vec u), (v_0, \vec v) \in S^3$ and $u \in \mathbb R$,*
$$(B_r^\pm)^2 v(U) v(V) \;=\; g_1(U) g_1(V) \;+\; g_2(U) g_2(V) \;\pm\; 2\,\vec h(U)\cdot\vec h(V) \;+\; 4\,T(U) : T(V),$$
*where $g_1(U) = 2(u_0 - u)^2 v(U)$, $g_2(U) = \frac{2}{\sqrt 3}(1 - u_0^2) v(U)$, $\vec h(U) = 2(u_0 - u)\vec u\, v(U)$, and $T_{ab}(U) = (u_a u_b - \frac13|\vec u|^2 \delta_{ab}) v(U)$.*

**Exact Closed-Form Bessel Expansions (Zero Numerical Quadrature):** With $d_m = (m+1)c_m(b)$, $K_1(l) = d_{l-1} + d_{l+1}$ ($K_1(0) = d_1$), and $K_2(l) = d_{l-2} + d_l + d_{l+2}$ ($K_2(0) = d_2$, $K_2(1) = d_1 + d_3$):
1. **Channel 1 & 2 (Class functions):** $g_1(U) = \sum_{l\ge 0} \alpha^{(1)}_l \chi_l(U)$ and $g_2(U) = \sum_{l\ge 0} \alpha^{(2)}_l \chi_l(U)$ with
   $$\alpha^{(1)}_l = \frac12\Big((1+4u^2)d_l + K_2(l) - 4u K_1(l)\Big), \qquad \alpha^{(2)}_l = \frac{1}{2\sqrt 3}\big(3 d_l - K_2(l)\big).$$
2. **Channel 3 (Spin-1 vector):** $h_a(U) = \sum_{l\ge 1}\beta_l\operatorname{Tr}(J_a^{(l)} D^{(l)}(U))$ with $\operatorname{Tr}(J_a^{(l)} D^{(l)}(U(\theta,\hat n))) = \frac{1}{2i}\hat n_a \chi_l'(\theta)$, $\sin\theta\,\chi_l'(\theta) = \frac{l}{2}\chi_{l+1} - \frac{l+2}{2}\chi_{l-1}$, trace-norm bound $\|J_3^{(l)}\|_1 = \lfloor(l+1)^2/4\rfloor$, and
   $$\beta_l = \frac{4}{l(l+2)}\left[\frac{l}{2}\Big(\frac12 K_1(l+1) - u d_{l+1}\Big) - \frac{l+2}{2}\Big(\frac12 K_1(l-1) - u d_{l-1}\Big)\right].$$
3. **Channel 4 (Spin-2 traceless quadrupole):** $T_{ab}(U) = \sum_{l\ge 2}\tau_l\operatorname{Tr}(Q_{ab}^{(l)} D^{(l)}(U))$ with $Q_{zz}^{(l)} = 2((J_3^{(l)})^2 - \frac{l(l+2)}{12})$, Frobenius bound $\sqrt{3/2}\|Q_{zz}^{(l)}\|_1$, and
   $$\tau_l = \frac{6}{(l-1)l(l+2)(l+3)}\left[-\frac{l(l-1)}{12} d_{l+2} + \frac{(l-1)(l+3)}{6} d_l - \frac{(l+2)(l+3)}{12} d_{l-2}\right].$$
   *(Independent 64-node Gauss–Legendre Parseval check matches all four closed-form series to `1.000000000000`!)*

**Exact Deleted-Face Cancellation & $k = 3$ Cross-Term Linearity:**
- In $\mathbb E_\nu[\Phi_r^2 (B_r^\pm)^2]$, $\Phi_r^2 = \prod_{f \notin I_r}\frac{c}{(1+tX_f)^2}$ **exactly cancels** $(1+tX_f)^2$ in $H_2(X_f) = v(X_f)(1+tX_f)^2$ on every $f \notin I_r$ (leaving pure Wilson $H_0 = v$ on all 3 staples of every outer link $e \in r$, with **zero** $t$-shift, **zero** $\operatorname{err}(9)$, and **zero** $\phi^{40}$ penalty!). Deleting $p, q$ and reducing $H_2 \to H_0$ on $f \notin I_r \cup \{p, q\}$ incurs partition ratio $\le c^{-|I_r^c|} \le 1$ by `#219` §3.
- In the scalar cross-terms $g_i(U) g_i(V) = a_{i,0}^2 + a_{i,0}(g_i(U) - a_{i,0}) + a_{i,0}(g_i(V) - a_{i,0}) + (g_i(U)-a_{i,0})(g_i(V)-a_{i,0})$, the two linear terms depend on only **one** face ($p$ or $q$) and therefore integrate **all $k = 3$ outer links** of that face even for bent pairs! Only the quadratic remainder uses $k = 2$ on bent pairs ($k = 3$ on planar pairs).
- For $l \ge 16$, every channel weight is bounded by $5(l+1)\frac{(b/2)^{l-2}}{(l-2)!}$ with ratio $< \frac{18}{17}\frac{0.51}{15} < \frac12$, giving total tail $\le 170\frac{(b/2)^{14}}{14!} \le 1.571 \times 10^{-13}$.
- With 2,048-interval Arb 3-staple moments at pure $b$ ($g_{3, b} \le 0.0121026$):
  $$\text{diag}_{\rm planar} \;\le\; \mathbf{1.002892}, \qquad \text{diag}_{\rm bent} \;\le\; \mathbf{1.037512} \qquad (\text{vs. } \#219\text{ } 3.9674,\;\mathbf{3.82\times\text{–}3.96\times}\text{ sharper!}).$$

**Exact $B_1 = b + 2t$ & $\operatorname{err}_1(9)$ Refinement on Off-Diagonal Pairs ($r \neq r'$):**
- For ANY chosen outer link $e \in r$, every one of its 3 remaining staples $f \ni e$ touches $r$, so $f \notin I_r$ **always**. Thus $\Phi_r$ cancels at least one linear factor $(1 + t X_f)$ from $H_2$, leaving at most $H_1 = v(1 + t X_f)$ (coupling $\le B_1 := b + 2t$, NOT $B_2 = b + 4t$!) with half-width log-ratio replacement error $\operatorname{err}_1(k) = \sinh(k(2t)^2 / (4(1-2t)))$.
- Re-running `#219` §4's full $3888 \times 3888$ magnetic matrix with $B_1$, $\operatorname{err}_1(9)$, $g_{3, B_1} \le 0.0121974$, and Cauchy–Schwarz diagonal caps $(\text{diag}_{\rm planar}, \sqrt{\text{diag}_{\rm planar}\text{diag}_{\rm bent}}, \text{diag}_{\rm bent})$ certifies in 160-bit & 256-bit Arb:
  $$M_{\rm hex}^{\rm new} \;=\; \begin{pmatrix} 4.71133 & 19.77136 \\ 9.88568 & 55.33818 \end{pmatrix} \;\;(\text{vs. } \#219 \begin{pmatrix} 7.90460 & 20.93349 \\ 10.46675 & 75.76861 \end{pmatrix}), \qquad \boxed{d_{\rm hex}^* \;\le\; \mathbf{0.0189103}} \;\;(\mathbf{1.329\times}\text{ sharper than } 0.025138).$$

### 1.2 100% Tower-Property Strict Closed-Star Depth-$k$ Recursion (`Tr(J_hex,+) <= 0.013680`, `Tr(J_chair,+) <= 0.002228`)

In `#219` §5 Eq. (5), to respect `#219` line 138's uniformity requirement with **zero** sign-pull bug (`Patch MH1F-1`-immune!) and **zero** averaging invalidity:
- Let $E_{\rm forb}$ be the exact set of spatial links on which the nonnegative polygon contraction $X \ge 0$ depends: $E_{\rm forb} = \text{staple\_expand}(\partial r)$ for planar/bent (`#219` §5 integrates $\partial r$ first), and $E_{\rm forb} = \gamma$ (just the 6 links of the chair!) for chairs using `#221` §6's nonnegative $(\chi_\gamma(X)^2 + \chi_\gamma(Y)^2)/2$.
- For any face $f \in I_r$ whose $k$-fold closed-star neighborhood $B_k(f)$ (spatial plaquette-sharing + vertex-incident edges, covering both spatial and temporal-rung staples) is **100% disjoint** from $E_{\rm forb}$, $X$ is $\mathcal F_{B_k(f)^c}$-measurable. By the **tower property of conditional expectation**:
  $$\mathbb E_\pi\big[X \cdot |\operatorname{cond}_f|\big] \;=\; \mathbb E_\pi\Big[X \cdot \mathbb E_\pi\big[|\operatorname{cond}_f| \;\big|\; \mathcal F_{B_k(f)^c}\big]\Big] \;\le\; W_{\rm depth}(k)\cdot \mathbb E_\pi[X],$$
  where $W_{\rm depth}(k)$ is computed from $k$ steps of `#203` §5B starting from worst-case boundary $(R_0, r_0, M_0, N_0, P_0, H_0) = (1, 1, 1, 1, 1, 1)$ (using strictly previous-step $(R, r)$ inside $M', N', H'$ to prevent any radius leakage!).
- Certifying $V(x) = 0.35 + 0.0175(x - 10.321) > c_1(\sqrt x)^2$ across `4,096` Arb intervals on $[0, 38]$ (min slack $+0.001162$) and $c_1(\sqrt x)^4 < 0.0119 x$ across `2,048` intervals on $(0, 64]$ yields:
  $$W_{\rm depth}(0..3) \;=\; \big[\mathbf{0.123319},\; \mathbf{0.056428},\; \mathbf{0.042444},\; \mathbf{0.038135}\big] \qquad (\mathbf{3.23\times}\text{ smaller at depth } 3!).$$
- Exact `6^3` closed-star counts:
  - Planar (`628`): `(1,k0):6, (2,k0):24, (3,k0):42, (4,k0):138, (4,k1):168, (4,k2):140, (4,k3):110` $\implies$ `price = 0.392113` (vs `#219` `0.506247`);
  - Bent (`630`): `(1,k0):4, (2,k0):28, (3,k0):28, (4,k0):124, (4,k1):160, (4,k2):148, (4,k3):138` $\implies$ `price = 0.357866` (vs `#219` `0.480925`);
  - Chair (`630`, ALL `n = 4` since $f$ is integrated first holding $\gamma$ fixed, and `#221` §8 explicitly permits deleting $f \in I_\gamma$): `(4,k0):60, (4,k1):126, (4,k2):162, (4,k3):282` $\implies$ `price = 0.114880`!
- Multiplying into `#219`'s trace weights and `#221` Eq. (3)'s chair trace ($\le 0.0193914$ $\lambda$-u):
  $$\boxed{\operatorname{Tr}(J_{\rm hex,+}) \;\le\; \mathbf{0.013680}\text{ }\lambda\text{-u}\;\;(\mathbf{1.337\times}\text{ sharper than } 0.018287), \qquad \operatorname{Tr}(J_{\rm chair,+}) \;\le\; \mathbf{0.002228}\text{ }\lambda\text{-u}.}$$

### 1.3 Exact Chair Magnetic Gram Norm (`d_chair* <= 0.0180891`) & 4 Certified Cubic Envelopes (`8`-Vert & `9`-Vert)

For the `864` chairs on $6^3$, NO faces are deleted in $\mathbb E_\nu[\Phi_{C_0}\Phi_{C_1}\chi_{C_0}\chi_{C_1}]$ (partition cost $\le 1$ by `#219` §3). Exhaustive enumeration certifies exact pairwise plaquette-disjoint link counts `{diag: 1, 2: 3, 4: 24, 5: 6, 6: 830}`:
- On `diag`: $\Phi_{C_0}^2$ leaves pure $H_0 = v$ on all 12 staples of the 3 alternating links of $C_0$, giving $\mathbb E[\chi_{C_0}^2] = 1 + \mathbb E[\chi_2(W_{C_0})] \le 1 + 3 c_2(4b)^3 \le \mathbf{1.127727}$.
- On off-diagonal pairs with $k \in \{2, 4, 5, 6\}$ chosen links: every staple of every chosen link touches $C_0$ or $C_1$ (at most $H_1$, coupling $\le B_1$), and replacing all $4k$ staples by $v e^{tX}$ adds at most $4\operatorname{err}_1(4k)$ ($\le 0.000296$ at $k = 6$) to $|\mathbb E[\chi_{C_0}\chi_{C_1}]|$. Exact 4-staple pairwise $L^4$ moments (`mh.weight` on the 36 staple pairs of skew and antipodal chair edges, trivially bounding the single overlapping pair `-1` by `1`) yield `row_chair <= 80.7475` and **$d_{\rm chair}^* \le \mathbf{0.0180891}$**.

Plugging $(d_{\rm hex}^*, \operatorname{Tr}(J_{\rm hex,+}))$ (8-vertex, exact `#219` scope) and $(d_{\rm hex}^*, d_{\rm chair}^*, \operatorname{Tr}(J_{\rm hex,+}), \operatorname{Tr}(J_{\rm chair,+}))$ (9-vertex, separate slopes $q_{\rm hex} < q_{\rm chair}$ via `A28-2`) into 160-bit **and** 256-bit Arb certifies **FOUR** unconditional zero-op-norm remainder budgets (all agreeing to `< 10^{-12}` between 160 and 256 bits):

| Certificate (ZERO Op-Norm on $B$!) | Crisp Rational Parameters $(p, q_{\rm hex}, q_{\rm chair}, m, \text{slope})$ | Cost UB | Certified Allowance (Raw) | Certified Allowance ($\lambda$-u) | Gain vs Prior Record |
|---|---|---:|---:|---:|:---:|
| **`8-Vert #214`** *(exact `#219` scope)* | `(.00740, .00534, —, .15370, .26140)` | `0.003882` | **`0.068953`** | **`0.041235`** | **`+18.8%`** vs `#219` (`0.058065`); `1.71×` vs `#214` |
| **`8-Vert #215`** *(exact `#219` 2-ear scope)* | `(.00830, .00578, —, .15680, .29350)` | `0.006439` | **`0.040297`** | **`0.024099`** | **`+37.0%`** vs `#219` (`0.029424`); `3.34×` vs `#215` |
| **`9-Vert #214 + ALL 864 CHAIRS`** *(100% of `\|k\|=6` closed!)* | `(.00830, .00599, .02332, .16500, .29320)` | `0.005009` | **`0.052748`** | **`0.031544`** | **`2.06×`** vs `#221` (`0.025620`) |
| **`9-Vert #215 + ALL 864 CHAIRS`** *(100% `\|k\|=6` + `27,216` octs closed!)* | `(.00930, .00648, .02440, .16850, .32890)` | `0.007793` | **`0.024005`** | **`0.014356`** | Absorbs ALL `864` chairs + `27,216` octs with **`0.014356` $\lambda$-u** still free! |

---

## 2. Theorem MH1G-2: Zero-Omission `#221` Demolition of ALL Simple Cycles through $n = 12$ (`13,770,588` Cycles!) & ALL `11,313,594` 2-Component `6×6` Pairs (`PROVED UNCONDITIONAL`)

**Lemma 2.1 (`A28-3` — Multi-Component `#221` §6 Angular Factorization).** *For any $c$ edge-disjoint simple fundamental cycles $A_1, \dots, A_c$ on $6^3$ and any row $(g, h, \{a_d, b_d\})$ of `#221`,*
$$u^{\sum_{r=1}^c |A_r|}\,\mathbb E_{\pi_I}\!\left[\prod_{r=1}^c \chi_{A_r}(X)\chi_{A_r}(Y)\right] \;\le\; g^{n_3} h^{n_4}\prod_{r=1}^c \left(\prod_{e \in A_r} a_{d(e)} + 3\prod_{e \in A_r} b_{d(e)}\right).$$
*Proof.* Apply $2\big(\prod_r \chi_{A_r}(X)\big)\big(\prod_r \chi_{A_r}(Y)\big) \le \prod_r \chi_{A_r}(X)^2 + \prod_r \chi_{A_r}(Y)^2$. Expand $\prod_{r=1}^c \chi_{A_r}^2 = \prod_{r=1}^c (1 + \chi_{2, A_r}) = \sum_{S \subset \{1..c\}} \prod_{r \in S}\chi_{2, A_r}$. Because $A_1, \dots, A_c$ are pairwise edge-disjoint, each active link $e \in \bigcup_r A_r$ has its own independent temporal Gaussian in `#221` §6, producing $G_2(s_e) D_2(\widehat\mu_e)$ for $e \in \bigcup_{r \in S} A_r$ and $G_0(s_e)$ otherwise. Taking $|\operatorname{Tr}\prod_{e \in A_r} D_2(\widehat\mu_e)| \le 3$ for each $r \in S$ and applying `#221` §6's repeated Cauchy–Schwarz separately to each of the $2^c$ summands yields $\sum_{S} \prod_{r \in S}(3\prod_{e\in A_r} b_{d(e)})\prod_{r \notin S}(\prod_{e \in A_r} a_{d(e)}) = \prod_r (\prod_{e \in A_r} a_{d(e)} + 3\prod_{e \in A_r} b_{d(e)})$. $\square$

Exhaustive enumeration on $6^3$ in 160-bit pure-`arf` Arb (choosing the optimal `#221` row per contact signature, exact `#220` $\lambda$-units $= \frac{1.080704}{0.967086}\, d_f M$) certifies:

| Exhaustive Dressed Family (`sq^k × ...`, `b_W = 1.020`, `6^3`) | Exact Count | $\mathbb Z_2^3$ Flux | Certified $\lambda$-Units UB | Equiv Raw Charge | Notes / Comparison |
|---|---:|:---:|---:|---:|---|
| **ALL $n = 8$ simple contractible** *(zero deletions)* | `44,712` | Neutral | `0.027277` | `0.045613` | `1.34×` sharper than `MH1F` (`0.036451`) |
| **`#215`-uncovered $n = 8$** *(`16,200` + `1,296` $2\times 2$ sq)* | **`17,496`** | Neutral | **`0.008604`** | **`0.014388`** | Matches Wave 124 to 6 digits! |
| **ALL $n = 10$ simple contractible** | **`520,992`** | Neutral | **`0.005501`** | **`0.009200`** | `5.35×` sharper than `MH3J`! |
| **Subtotal: `17,496` uncov $n=8$ + ALL `520,992` $n=10$** | `538,488` | Neutral | **`0.014106`** | `0.023587` | **STRICTLY `< 0.014356` (`9v #215+CHAIRS`!)** |
| **ALL $n = 12$ simple contractible** | **`6,858,864`** | Neutral | **`0.001291`** | **`0.002158`** | `4.26×` smaller than $n = 10$! |
| **ALL $n = 12$ simple winding (neutral)** | **`0`** | Neutral | **`0.000000`** | **`0.000000`** | Simple $n=12$ cannot wrap twice! |
| **ALL $n = 12$ simple winding (odd flux)** | **`6,340,464`** | Odd | `0.000710` | **`1.68 × 10^{-7}`** quad | Vanishes in `#214` Eq. (7) flux quadrature! |
| `rect × rect` (`Lem 2.1`) | `804,168` | Neutral | **`0.000840`** | `0.001404` | **`6.93×`** sharper than `MH1F` (`0.005824`)! |
| `rect × L-bent` + `L-bent × L-bent` (`Lem 2.1`) | `6,438,528` | Neutral | `0.010797` | `0.018054` | `4.32×` sharper than `MH1F` (`0.046672`)! |
| `chair × (rect, L-bent, chair)` (`Lem 2.1`) | `3,577,824` | Neutral | `0.003296` | `0.005511` | `chair × chair` (`358,560`) = **`0.000195`**! |
| `6-wind × 6-wind` (cons. neutral) | `5,778` | Neutral | `2.13 × 10^{-7}` | `3.56 × 10^{-7}` | `77×` sharper than `MH1F`! |
| **Subtotal Neutral ALL `6×6` Pairs (`7` families)** | **`10,826,298`** | Neutral | **`0.014932`** | **`0.024970`** | `3.52×` sharper than `MH1F` (incl. chairs!) |
| `6-wind × (rect, L-bent, chair)` (`3` families) | `487,296` | Odd | `0.000132` | **`5.78 × 10^{-9}`** quad | Vanishes in `#214` Eq. (7) flux quadrature! |

---

## 3. Theorem MH1G-3: Contact-Aware `#221` Walk Algebra, 160-Bit Arb 4-Step Markov Spectral Radius, Global $\min(\#213, \#221)$ Bound & Exact `K_corner` (`PROVED UNCONDITIONAL` + `EMPIRICAL DIAGNOSTIC`)

1. **Part 3A — Exact Pairwise-Edge Face-Contact Majorant (`A28-4`, `PROVED UNCONDITIONAL`):**
   On any spatial plaquette $p$ with $m_p \in \{1, 2, 3, 4\}$ active edges in $F$, the number of unordered cofacial edge pairs is $\binom{m_p}{2} \in \{0, 1, 3, 6\}$. Setting $\tilde f_\ell := \max(f_\ell, g_\ell^{1/3}, h_\ell^{1/6})$ certifies across every row of `#221` (with **Row 20 $\tilde f_{20} = \mathbf{1.106678}$**, Row 30 `1.168426`, Row 40 `1.237018`):
   $$f_\ell^{n_2}\, g_\ell^{n_3}\, h_\ell^{n_4} \;\le\; \tilde f_\ell^{\,n_2 + 3 n_3 + 6 n_4} \;=\; \prod_{\substack{\{e_1, e_2\} \subset F \\ e_1 \sim_{\rm plq} e_2}} \tilde f_\ell \qquad \text{for EVERY subgraph } F \subset E(\mathbb Z^3)!$$

2. **Part 3B — Exact 160-Bit Arb 4-Step Local-Contact Markov Spectral Radius (`A28-5`, `PROVED UNCONDITIONAL`):**
   Tracking the last 3 non-backtracking step directions (`150` states) and charging exact incremental local contacts $(f, g/f, h/g)$ (plus repeat factor `0.782` on a 4-square closure), we construct an explicit integer-scaled positive Perron vector $v \in \mathbb Z_{>0}^{150}$ and certify $\max_i (M v)_i / v_i \le \lambda_{\rm ub}$ entry-by-entry in 160-bit pure-`arf` Arb (Collatz–Wielandt, zero `float64` eigenvalue trust!):
   - **Row 40 (including 4-squares):** $\rho(M_{\rm all}^{(40)}) \le \mathbf{0.727624}$ (**$w = 0.145525 < 0.15224$!**);
   - **Row 45 (excluding 4-squares):** $\rho(M_{\rm nosq}^{(45)}) \le \mathbf{0.692099}$ (**$w = 0.138420 \ll 0.15224$!**);
   - **Row 20 (all):** $\rho(M_{\rm all}^{(20)}) \le \mathbf{0.763009}$.
   - **Empirical Non-Local Contact Diagnostic (`EMPIRICAL DIAGNOSTIC` — NOT used in any proof):** Averaging `#221` Eq. (1) over 2,000 random NB walks on $6^3$ gives $(\mathbb E[(5W)^m f^{n_2} g^{n_3} h^{n_4} 0.782^{m-|D|}])^{1/m} = \mathbf{0.7187}$ ($m=10$), $\mathbf{0.7301}$ ($m=14$), $\mathbf{0.7389}$ ($m=20$), $\mathbf{0.7449}$ ($m=30$), $\mathbf{0.7549}$ ($m=50$), showing non-local contacts add only $+0.027$ even at $m = 50$!

3. **Part 3C — Exact 3-Line Geometric-Mean $\min(\#213, \#221)$ Vertex-Corner LP Across ALL Graphs (`PROVED UNCONDITIONAL`):**
   Using the exact incidence identities $2 n_{2o} + 2 n_{2a} + 3 n_3 + 4 n_4 \le 4|F| = 2\sum_{v\in D} d_v$ and $n_{2a} + 2 n_3 + 4 n_4 = \sum_{v \in D} C_v$ (where max perpendicular corners $C_v$ at even-degree vertex multiplicity $m_v \ge \lceil d_v/2\rceil$ are $(d_v, m_v, C_v) \in \{(1,1,0),(2,1,1),(3,2,3),(4,2,5),(5,3,8),(6,3,12)\}$) together with $\min(\text{Bound}_{\#213}, \text{Bound}_{\#221}) \le \text{Bound}_{\#213}^{1-\theta}\text{Bound}_{\#221}^\theta$ at Row 20, $\theta = 0.58$, certifies across **100% of ALL graphs on $\mathbb Z^3$** (all spins, all windings, zero exclusions):
   $$w_{\rm eff} \;\le\; \mathbf{0.188670}, \qquad 5 w_{\rm eff} \;\le\; \mathbf{0.943349} \qquad (\text{vs. } \#213\text{ } 0.977400,\;\mathbf{2.5\times}\text{ faster exponential decay!}).$$

4. **Part 3D — Exact Closed-Form 160-Bit Arb 2-Slice 4-Link `K_corner` at $A = B = 0$ (`PROVED UNCONDITIONAL`):**
   Integrating out the shared corner link $x_1$ via $z = y_1 x_1^*$ reduces the marginal on $(X, Y) = (x_1 x_2, y_1 y_2)$ at $A = B = 0, U_{\rm rel} = I$ to $Z_0 = \sum_{l\ge 0}(l+1)^2 c_l(b)^4 \ge 1.014347$, yielding exact Bell-basis singular values $s_{\rm sing} = \mathbb E[\tau(XY^*)] \le \mathbf{0.1185704}$ (confirming Wave 122 `Obs E122-2`'s `0.11709`!) and $s_{\rm trip} = |p - q| \le \mathbf{0.0640344}$, hence:
   $$(\operatorname{Tr}|K_{\rm corner}|^6)^{1/12} \;\le\; \mathbf{0.3464067}, \qquad u\cdot(\operatorname{Tr}|K_{\rm corner}|^6)^{1/12} \;\le\; \mathbf{0.0847373} \;\ll\; 0.12310.$$

---

## 4. Theorem MH1G-4: Mandatory 3-Control Acid Test & Five Lean 4.28.0 Cores (`A28-1..A28-5`) (`PROVED UNCONDITIONAL`)

### 4.1 Mandatory 3-Control Acid Test (160-Bit Pure-`arf` FLINT Arb)

| Gapless Control | Parameters | Certified Lower Bound (`648` sq / `864` chair) | Budget | Verdict |
|---|---|---:|---:|:---:|
| **`KT-1`** *(4D $U(1)$ Wilson, Coulomb phase)* | $b = 1.020 > b_c^{U(1)} = 1.0111$ | $u \ge 0.453432 \implies 648 u^4 \ge \mathbf{27.392},\; 864 u^6 \ge \mathbf{7.509}$ | `0.069 / 0.019` | **100% REJECTED** |
| **`KT-2`** *(TRUE 4D $O(2) = U(1)\rtimes\mathbb Z_2$)* | $b = 1.350$ (Coulomb phase) | $u \ge 0.334991 \implies 648 u^4 \ge \mathbf{8.160},\; 864 u^6 \ge \mathbf{1.221}$ | `0.069 / 0.019` | **100% REJECTED** |
| **`MH5B-2`** *($0.2\cos\theta + 10\cos 2\theta$)* | Bessel conv., tail $< 10^{-25}$ | $c_1 \le 0.192369, c_2 \ge 0.948652 \implies 648 c_2^4 \ge \mathbf{524.81}$ | `0.00045` | **100% REJECTED** |

### 4.2 Five Lean 4.28.0 Scalar / Algebraic Cores (`A28-1..A28-5`) for Agent 6

1. **`A28-1` (4-Channel $SO(3)$ Algebraic Identity):** For all $u, u_0, v_0 \in \mathbb R$ and $\vec u, \vec v \in \mathbb R^3$, $(2(u_0-u)(v_0-u) \pm 2\vec u\cdot\vec v)^2 = 4(u_0-u)^2(v_0-u)^2 + \frac43|\vec u|^2|\vec v|^2 \pm 8(u_0-u)(v_0-u)(\vec u\cdot\vec v) + 4\sum_{a,b}(u_a u_b - \frac13|\vec u|^2\delta_{ab})(v_a v_b - \frac13|\vec v|^2\delta_{ab})$ (pure `ring`!).
2. **`A28-2` (9-Vertex Separate-Slope Cubic Envelope):** With two extra neutral trace blocks $(J_0^{\rm hex}, J_+^{\rm hex})$ and $(J_0^{\rm ch}, J_+^{\rm ch})$ at slopes $q_{\rm hex}, q_{\rm ch} \le m$, if the sorted 9-vertex polygon satisfies $X_v^3 \le Y_v$ and $H_*^3 \le Y_v + m(H_* - X_v)$ at every vertex (plus terminal segment to $H_*$), then $z^4 \le z Y + m r_h$ and summing charges $q_{\rm hex}\operatorname{Tr}(J^{\rm hex}) + (m - q_{\rm hex})\operatorname{Tr}(J_+^{\rm hex}) + q_{\rm ch}\operatorname{Tr}(J^{\rm ch}) + (m - q_{\rm ch})\operatorname{Tr}(J_+^{\rm ch})$.
3. **`A28-3` (Multi-Component Angular Factorization):** For real $x_1, \dots, x_c, y_1, \dots, y_c$, $2(\prod_r x_r)(\prod_r y_r) \le \prod_r x_r^2 + \prod_r y_r^2$, and $\prod_{r=1}^c (a_r + 3 b_r) = \sum_{S \subset \{1..c\}} (\prod_{r \in S} 3 b_r)(\prod_{r \notin S} a_r)$.
4. **`A28-4` (Pairwise-Edge Face-Contact Majorant & Geometric-Mean Interpolation):** For $f, g, h \ge 1$ and $\tilde f = \max(f, g^{1/3}, h^{1/6})$, $f^{n_2} g^{n_3} h^{n_4} \le \tilde f^{n_2 + 3 n_3 + 6 n_4}$; and for $A, B \ge 0, \theta \in [0, 1]$, $\min(A, B) \le A^{1-\theta} B^\theta$.
5. **`A28-5` (Collatz–Wielandt Perron–Frobenius Upper Bound):** If $M \in \mathbb R_{\ge 0}^{N \times N}$, $v \in \mathbb R_{>0}^N$, and $(M v)_i \le \lambda v_i$ for all $i$, then by induction $(M^k v)_i \le \lambda^k v_i$ for all $k \in \mathbb N$.

---

## 5. Exact Honest Remaining Target Ledger for `MH1H` (`OPEN TARGET`)

What remains to close `THEOREM TARGET Ω*` ($U(4; 6^3; 1.020) < 0.01030 \implies g_{\rm lattice} \ge 0.0102$ on all sides $\ge 6$) completely unconditionally?
1. **Already Closed / Fits Inside `9-Vert #215+CHAIRS` (`0.014356` $\lambda$-u):**
   - `100%` of `|k| = 4` (`sq^k`), `100%` of `|k| = 6` (`4,860 / 4,860`: `rect`, `L-bent`, `chair`, `6-wind`), `100%` of `|k| = 8` (`27,216` in `#215` + `17,496` via `#221` = `0.008604` $\lambda$), `100%` of simple contractible `|k| = 10` (`520,992` = `0.005501` $\lambda$; sum = `0.014106 < 0.014356` $\lambda$!), plus ALL `13,199,328` simple `|k| = 12` cycles (`0.001291` $\lambda$ neutral + `1.68 × 10^{-7}` odd-flux quad).
2. **Exact Remaining Unclosed Pieces (`OPEN TARGET` for `MH1H`):**
   - **Piece 1 (Centered `6×6` Pairs):** Uncentered `10.83M` neutral `6×6` pairs cost `0.014932` $\lambda$-u (`0.01080` from `rect/L-bent × L-bent`); subtracting the `sq × rect` / `sq × sq` pieces already in `#214`'s $Q$ (using $\chi_r = B_r + u(X_p + X_q) - 2u^2$ or absorbing `6×6` into the cubic envelope!) should slash `0.01493 -> ~0.002` $\lambda$-u!
   - **Piece 2 (Contact-Aware `#221`-`#213` Hybrid Recurrence on $14 \le |k| < 200$ + Non-Simple $|k| = 8, 10, 12$):** Combine our exact pairwise-edge majorant (`Thm MH1G-3A`, $\tilde f_{20} = 1.10668$) + 4-step local-contact Markov base (`Thm MH1G-3B`, `0.7276` vs `0.9774`!) into a `#213` §5-style affine-edge prefix C++ recurrence tracking non-local cofacial edge contacts (`tilde_f^{c_nl} <= 1 + 0.1656 c_nl`) alongside site revisits (`0.782` / `0.683`), aiming to prove $\sum_{|k| \ge 14,\; \text{rem}} W_k \le 0.003$ $\lambda$-u!
   - **Piece 3 (Even More Room via `#215` + `17,496` Octagons in Cubic Envelope):** Moving `n = 8` (`1,296` $2\times 2$ squares + `10,368` $n_3 = 1$ octagons) into the cubic envelope — or slightly shifting target coupling to $b_W = 1.015 > 1.0111$ — opens another `~0.015–0.025` $\lambda$-u of margin!
