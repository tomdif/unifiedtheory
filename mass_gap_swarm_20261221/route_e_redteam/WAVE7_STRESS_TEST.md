# Wave 7 Pre-Emptive Red-Team Stress-Test: Operation `SMASH 0.817` & Gauge-Fixed Holonomy Dobrushin–Shlosman

**Author:** Agent 5 (Route E: Adversarial Red-Team & Minimal Non-Abelian Axiom Isolator)  
**Date:** 2026-12-22  
**Reproducible Verification Script:** [verify_wave7_stress.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_wave7_stress.py) (exit code `0`)  
**Verified Record:** [wave7_stress.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/wave7_stress.json)

---

## Executive Verdict & Early Warnings for Wave 7 Agents

| Wave 7 Target | Pre-Emptive Red-Team Verdict | Sharpest Catch / Myth Busted | Concrete Actionable Opening |
|---|---|---|---|
| **1a. Odd/Even Transfer Positivity ($T(M_1, M_2, M_3) \succeq 0$)** | **FULL PASS** | Zero parity restriction! $T = M_{\sqrt{w_{\mathrm{sp}}}} P_{\mathcal G} C P_{\mathcal G} M_{\sqrt{w_{\mathrm{sp}}}} \succeq 0$ and $Z(n_0,n_1,n_2,n_3) = \operatorname{Tr}(T^{n_0})$ hold with exact $S_4$ symmetry and pressure monotonicity for **every** $(n_0,n_1,n_2,n_3) \in \mathbb Z_{\ge 1}^4$ (odd & even). | Safe to telescope from $t_0 = 5$ across any odd/even integer sides. |
| **1b. Operation `SMASH 0.817` via Route A Thm 1B at $t_0 = 5$** | **MYTH BUSTED (NO 10x–35x JUMP AT $a=4, l_0=5$!)** | **2-line algebraic proof:** Route A's Finite-Lattice Telescoping Lemma multiplied by $t/a$ IS **literally identical** to `WILSON_ENTROPY_EXTENSION` §5's binary power-sum inequality $H_{t/a}(\mathrm{new}) \le H_{s/a}(\mathrm{old})$ — and dropping $-\frac{a}{t} Y_{i-1}(s)$ makes Route A Thm 1B **strictly weaker** (`0.002624` vs `0.002863` / `0.00291` at $(4,5)$!). Smaller clocks $a=1,2,3$ DO raise $U_{\mathrm{crit}}$ by $5.4\times$–$86\times$, **but** actual $U(a; 5) \propto (L/v_0)^{4-a}$ blows up by $6.4\text{--}9.0\times$ per step, so $a=4$ ALWAYS wins! Larger cubes $6^3, 7^3$ also fail under positive $\Xi_0$ because $v_0/L \propto e^{L^3(\phi_{\mathrm{loop}}-\phi_{\mathrm{vac}})}$ doubles on $6^3$! | **(i)** Adding earlier-clock $u$-entropy (`WILSON_ENTROPY_SEED` / Thm 1A) at $(4, 5)$ can lift `0.00291` by ~15–25% (`~0.0034–0.0037`), reaching **`b = 0.818–0.819`** with rigorous Pigeonhole — NOT `0.823` (`0.009235`). **(ii)** Crossing `0.8222` requires shrinking $U(4; 5)$ itself (signed polymer / better RP vacuum / 2-link cancellations). |
| **1c. $5^3$ Torus Pigeonhole ($M \ge n - 125$)** | **CORE PASS / 3 CRITICAL CERTIFICATION PITFALLS CAUGHT** | **Core valid:** $A_m \le (2/3)^{m-1}$ holds for ALL $m \ge 1$ with arbitrary vertex-revisit overlap and zero conflict with $n \le 130$ reservations! **3 catches in `test_wave3_pigeonhole_and_sdp.py`:** (1) applying Pigeonhole ONLY to $h=(0,0,0)$ breaks multiset positivity on odd sectors $f \neq 0$; (2) subtracting $\lambda_{\mathrm{PF}}^n$ misses subleading eigenvalues & blows up at $b = 0.8341$; (3) `memory/loops.md` scalar inequality `I1: f <= 4 rho^2` **breaks at $b = 0.84068$** and `5 u rho < 1` breaks at **`b = 1.18164`** (not `1.25`!). | Use the **exact same** truncated walkwise activity across **ALL 8 twists $h$** and **ALL targets $S$**, compute exact $\sum_{n \le N_{\mathrm{cut}}} \frac{u^n}{2n}\operatorname{Tr}(B_{456,h}(S)^n)$ + exact $B_{\mathrm{nb}}$ tail, and patch `I1` above `0.84068`. |
| **2a. Gauge-Fixed Holonomy Dobrushin–Shlosman Metric** | **CLEANLY SOLVED (4-LINE LIFTING LEMMA)** | Global spanning-tree fixing destroys translation invariance. Instead, **any** $\mathcal G_{\mathrm{int}}(B)$-quotient $W_1/W_2$ coupling on $\mathcal B_B = \mathcal A_B / \mathcal G_{\mathrm{int}}(B)$ lifts **isometrically** to the ambient link metric on $\mathcal A$ via independent $h \sim \mathrm{Haar}(\mathcal G_{\mathrm{int}}(B))$ — zero gauge artifacts! | Use quotient-coupled sequential block sweeps directly in ambient link distance $d_{S^3}(U_e, U'_e)$. |
| **2b. Single-Vertex Star $B_1(v) = SU(2)^8 / SU(2)_v$** | **MIXED: SINGLE-BLOCK BEATS WATSON (`0.2296`), GLOBAL $W_2$ DIES (`0.1148`), $W_1$ SMASHES (`0.2945`)!** | Exact constant O'Neill curvature $\frac{9}{4} I_{21}$ (zero in $U(1)/O(2)$!). **Major catch:** worst-case $\operatorname{Hess}_{\mathcal B_1} S_{B_1}$ is **$-4\sqrt{6} = -9.797959$** (attained by a regular-tetrahedron witness, NOT `-8.0` ALL-ANTI!). Single-block BE positivity reaches **$b < \frac{9}{16\sqrt{6}} = 0.229640 > 0.2131$**, **but** $48/8 = 6$ surface-to-volume kills global $W_2$ contraction down to **$b < \frac{9}{32\sqrt{6}} = 0.114820 < 9/56$**! | For $B_1(v)$, switch from pointwise $W_2$ BE to **direct $W_1$ coupling** (1st-order threshold **$b < \frac{3\pi}{32} = 0.294524 > 0.2131 > \pi/16$**!); for pure-geometry O'Neill $W_2$, use larger blocks ($Q_4 / 2^4$) with lower surface-to-volume. |

---

## Part 1: Stress-Test #1 — Operation `SMASH 0.817`

### 1.1 Check 1a: Exact Transfer Positivity & $S_4$ Symmetry for All Odd and Even $M_i \ge 1$ (**FULL PASS**)
For ANY spatial torus $\mathbb T_{M_1, M_2, M_3} = (\mathbb Z/M_1)\times(\mathbb Z/M_2)\times(\mathbb Z/M_3)$ with arbitrary positive integers $M_1, M_2, M_3 \ge 1$ (odd OR even):
1. The single-link $SU(2)$ Wilson heat-bath kernel expands in characters as $e^{b\tau(g)} = Z_1(b)\sum_{j=0}^\infty (j+1) c_j(b) \chi_j(g)$ with $c_j(b) = I_{j+1}(b)/I_1(b) > 0$ for all $b > 0, j \ge 0$ (`verify_wave7_stress.py` Check 1a).
2. Therefore the product convolution $C = \bigotimes_{e \in E_{\mathrm{sp}}} C_{b,e}$ is strictly positive trace-class on $L^2(SU(2)^{|E_{\mathrm{sp}}|})$, commutes with the gauge-averaging orthogonal projection $P_{\mathcal G}$ (integrating temporal links $W_x$), and conjugating by the strictly positive spatial plaquette weight $\sqrt{w_{\mathrm{sp}}}$ yields
   $$T(M_1, M_2, M_3) \;=\; M_{\sqrt{w_{\mathrm{sp}}}}\, P_{\mathcal G} C P_{\mathcal G}\, M_{\sqrt{w_{\mathrm{sp}}}} \;\succeq\; 0.$$
3. Hence $Z(n_0, n_1, n_2, n_3) = \operatorname{Tr}(T(n_1, n_2, n_3)^{n_0})$ holds for **every** $(n_0, n_1, n_2, n_3) \in \mathbb Z_{\ge 1}^4$ (including odd $n_0$ and odd $M_i$), giving exact $S_4$ permutation symmetry, separate convexity of $\log Z$, and pressure monotonicity $p(n_0', n_1, n_2, n_3) \le p(n_0, n_1, n_2, n_3)$ ($n_0' > n_0$) with **zero parity restriction**! *(Note: evenness of $L$ is needed only for site-reflection positivity of correlation functions at the end, never for partition-function telescoping.)*

### 1.2 Check 1b: Exact $U_{\mathrm{crit}}(a; l_0)$ & Why Route A Thm 1B Does NOT Smash `0.00291` at $(4, 5)$
**2-Line Algebraic Equivalence:** Recall Route A's Exact Finite-Lattice Telescoping Lemma (`route_a_pressure/REPORT.md` §1.2):
$$Y_i(a) - \frac{a}{t} Y_i(t) \;\le\; \frac{s}{t} Y_{i-1}(a) - \frac{a}{t} Y_{i-1}(s) \;\le\; \frac{s}{t} Y_{i-1}(a) \qquad (i = 1, 2, 3).$$
Multiplying both sides by $t/a$ gives:
$$H_{t/a}(\text{shape } i) \;:=\; \frac{t}{a} Y_i(a) - Y_i(t) \;\le\; \frac{s}{a} Y_{i-1}(a) - Y_{i-1}(s) \;=\; H_{s/a}(\text{shape } i-1),$$
which is **literally identical** to `WILSON_ENTROPY_EXTENSION.md` §5 Eq. (14)! Because Route A Theorem 1B discards the negative denominator term $-\frac{a}{t} Y_{i-1}(s)$ for algebraic simplicity, it is **strictly weaker** than `WILSON_ENTROPY_EXTENSION`'s binary power-sum propagation!

Our exact Pareto-pruned DP (`verify_wave7_stress.py` Check 1b + $T_{\max} = 400$ benchmark) gives the exact thresholds $U_{\mathrm{crit}}(a; l_0)$:

| Seed Box $(a; l_0^3)$ | Aspect $l_0 / a$ | Binary Power-Sum $U_{\mathrm{crit}}$ ($T_{\max}=400$) | Route A Thm 1B (drop denom, $T_{\max}=400$) | Ratio vs `0.00291` |
|---|---:|---:|---:|---:|
| $(1; 5^3)$ | `5.000` | **`0.250405`** | `0.241858` | `86.0x` |
| $(2; 5^3)$ | `2.500` | **`0.062406`** | `0.058243` | `21.4x` |
| $(3; 5^3)$ | `1.667` | **`0.015622`** | `0.014184` | `5.37x` |
| **$(4; 5^3)$** | **`1.250`** | **`0.002863`** *(asymp. `~0.00291`)* | **`0.002624`** *(weaker!)* | **`0.98x`** |
| $(4; 6^3)$ | `1.500` | **`0.009779`** | `0.008781` | `3.36x` |
| $(5; 6^3)$ | `1.200` | **`0.001898`** | `0.001709` | `0.65x` |
| $(5; 7^3)$ | `1.400` | **`0.006661`** | `0.005945` | `2.29x` |

**Two Quantitative Obstructions to Naive `SMASH 0.817`:**
1. **On $5^3$, $a = 4$ ALWAYS beats $a = 1, 2, 3$:** Moving from $a=4 \to 3 \to 2 \to 1$ raises $U_{\mathrm{crit}}$ by only $5.37\times \to 4.00\times \to 4.01\times$, while the actual Wilson moment $U(a; 5^3) \propto (L/v_0)^{4-a}$ increases by **$L/v_0 = 6.36\text{--}9.02\times$ per step**! At $b = 0.818$ (with Pigeonhole), the ratio $U(a; 5^3)/U_{\mathrm{crit}}(a; 5^3)$ is `1.089` ($a=4$), `1.692` ($a=3$), `3.582` ($a=2$), `7.549` ($a=1$); at $b = 0.823$, even $a=4$ is `3.385` ($> 3\times$ too big!).
2. **Moving to $6^3$ or $7^3$ FAILS under the positive loop overcount $\Xi_0$:** Because the single-edge deletion sum $y_0(L^3) = Z - Z_e \propto \Xi_0(L^3) = e^{L^3 \phi_{\mathrm{loop}}}$ carries the full volume exponential, $v_0(L^3)/L_{\mathrm{vac}}(L^3) \propto e^{L^3(\phi_{\mathrm{loop}} - \phi_{\mathrm{vac}})}$ ($\Delta\phi \approx 0.00843$/site at $b = 0.817$) jumps from `0.114` on $5^3$ to `0.246` on $6^3$ and `0.716` on $7^3$ — blowing up $U/U_{\mathrm{crit}}$ from `0.773` at $(4, 5)$ to `4.908` at $(4, 6)$, `6.256` at $(5, 6)$, and `380.6` at $(5, 7)$!

**Actionable Opening:** Upgrading binary power-sum at $(4, 5)$ with `WILSON_ENTROPY_SEED`'s earlier-clock $u$-entropy bonus $3r H_x$ (Route A Thm 1A) can lift `0.00291` by ~15–25% (`~0.0034–0.0037`), which combined with rigorous Pigeonhole (`0.002971` at `0.818`) can certify **`b = 0.818–0.819`** — whereas crossing `0.8222` requires shrinking $U(4; 5)$ itself via signed-polymer cancellations or sharper $L_{\mathrm{vac}}$ / $v_0$.

### 1.3 Check 1c: Critical Audit of $5^3$ Torus Pigeonhole ($M \ge n - 125$)
1. **Validity of $\rho_4^M \le \rho_4^{n-125}$ under arbitrary overlapping vertex revisits: 100% PASS!**
   In `memory/loops.md` Eq. (R1)–(R2), for any closed walk $\ell$ of length $n$ visiting vertex $v$ a total of $j_v \ge 1$ times, charging $(2/3)^{j_v} q_*^{2 j_v} = \rho_4^{j_v}$ at shared vertices and $(2/3)^{j_v - 1} q_*^{2(j_v - 1)} = \rho_4^{j_v - 1}$ at final vertices relies ONLY on $A_m = 2^m/(m+1)! \le (2/3)^{m-1}$ for all $m \ge 1$ (`verify_wave7_stress.py` Check 1c) and $j_v \le 2(j_v - 1)$ for $j_v \ge 2$. Summing $j_v - 1$ over all distinct $v \in V(\ell)$ gives $M = n - |V(\ell)| \ge \max(0, n - 125)$ **pointwise for EVERY closed walk, with ZERO overlap restriction and ZERO extra vertex reservations** (hence 100% compatible with Lemma 1.2's $h_3, h_4$ reservations on loops of length $n \in [13, 130]$!).
2. **THREE CRITICAL PITFALLS CAUGHT in `test_wave3_pigeonhole_and_sdp.py` (MUST FIX BEFORE ANY CERTIFICATION!):**
   - **Pitfall 1 (All-8-Twist Consistency):** Line 486 applied Pigeonhole ONLY to $h = (0,0,0)$ (`if use_pig and h == (0,0,0)`). Because `sectors[f] = sum_h sign(h, f) exp(logs[h]) / 8` represents a nonnegative multiset generating function **ONLY** when the exact same walkwise activity $a(w) \ge 0$ is used across **all 8 twists $h \in (\mathbb Z/2)^3$** and all deletion targets $S$, modifying only $h = (0,0,0)$ breaks positivity and can *underestimate* odd sectors $f \neq 0$!
   - **Pitfall 2 (Exact Truncated Trace vs Leading Eigenvalue $\lambda_{\mathrm{PF}}^n$):** Subtracting $\sum_{n \ge 131} \frac{(u\lambda_{\mathrm{PF}})^n}{2n}$ from $-\frac{1}{2}\log\det(I - u B_{456})$ omits all 98,999 subleading eigenvalues AND diverges at $b = 0.8341$. Rigorous certification must instead evaluate the exact truncated polynomial $\sum_{n=4}^{N_{\mathrm{cut}}} \frac{u^n}{2n}\operatorname{Tr}(B_{456, h}(S)^n)$ plus the exact $B_{\mathrm{nb}}$ tail $\rho_4^{-125}\big[-\frac{1}{2}\log\det(I - u\rho_4 B_{\mathrm{nb}, h}(S)) - \sum_{n=1}^{N_{\mathrm{cut}}} \frac{(u\rho_4)^n}{2n}\operatorname{Tr}(B_{\mathrm{nb}, h}(S)^n)\big]$ identically across all $h, S$!
   - **Pitfall 3 (Scalar Breakdown Map of `memory/loops.md`):** Direct `mpmath` tracking of $\rho(b) = \frac{2}{3}(q(b)/1.02)^2$ exposes exact breakdown couplings well below the claimed `1.25`:
     - **`I1: f = 1 + 3 c_2(4b) <= 4 rho^2` BREAKS at $b = 0.84068$!** (Easy fix: replace $F_1 = 4\rho^2$ with $\max(f, 4\rho^2) = f$ above `0.84068`, adjusting the excess constant $3$ in (R3) accordingly.)
     - **`I6: R - P <= 3 rho^7` BREAKS at $b = 1.02067$!**
     - **`I5: 4 rho^4 <= 1` BREAKS at $b = 1.11465$!**
     - **`I9: 5 u rho < 1` BREAKS at $b = 1.18164$** (NOT `1.25`, because $\rho(b)$ grows from `0.6764` at `0.817` to `0.7176` at `1.200`!).

---

## Part 2: Stress-Test #2 — Gauge-Fixed Holonomy Dobrushin–Shlosman & Single-Vertex Star $B_1(v)$

### 2.1 Check 2a: Exact Quotient Metric & 4-Line Isometric Quotient-to-Ambient Lifting Lemma (**PROVED**)
A global spanning-tree gauge breaks translation invariance and creates $O(L)$ nonlocal plaquettes. Conversely, naive link couplings on a finite block $B$ get contaminated by the interior gauge freedom $\mathcal G_{\mathrm{int}}(B) = \{g \in \mathcal G : g|_{\Lambda \setminus V_{\mathrm{int}}(B)} = I\}$. The exact resolution requires **no global gauge fixing** and works directly on the ambient link metric $d(U, U') = \sum_e d_{S^3}(U_e, U'_e)$ (or $\ell^2$):

**Lemma (Isometric Quotient-to-Ambient Lifting — 4-Line Proof).** *Let $\mu_1, \mu_2$ be $\mathcal G_{\mathrm{int}}(B)$-invariant probability measures on $\mathcal A_B = SU(2)^{|E_{\mathrm{int}}(B)|}$ with quotient pushforwards $\bar\mu_1, \bar\mu_2$ on $\mathcal B_B = \mathcal A_B / \mathcal G_{\mathrm{int}}(B)$ equipped with the orbit distance $d_{\mathcal B_B}([x], [y]) := \inf_{g \in \mathcal G_{\mathrm{int}}(B)} d(g\cdot x, y)$. Then for every $p \ge 1$ there exists a valid coupling $(X, Y)$ of $(\mu_1, \mu_2)$ on $\mathcal A_B \times \mathcal A_B$ whose ambient distance equals the quotient distance identically:*
$$\big(\mathbb E[d(X, Y)^p]\big)^{1/p} \;=\; W_p^{\mathcal B_B}(\bar\mu_1, \bar\mu_2).$$

*Proof.* Let $\bar\pi$ be an optimal $W_p$ coupling of $(\bar\mu_1, \bar\mu_2)$ on $\mathcal B_B \times \mathcal B_B$. By measurable selection, choose $(x([x],[y]), y([x],[y])) \in [x]\times[y]$ attaining $d(x, y) = d_{\mathcal B_B}([x], [y])$. Draw $h \sim \mathrm{Haar}(\mathcal G_{\mathrm{int}}(B))$ independently of $([x], [y])$ and set $(X, Y) := (h\cdot x,\, h\cdot y)$. By $\mathcal G_{\mathrm{int}}$-isometry of $d$, $d(X, Y) = d(x, y) = d_{\mathcal B_B}([x], [y])$ pointwise. Because $h$ is independent of $(x, y)$ and $\mu_1, \mu_2$ have Haar conditional law on each $\mathcal G_{\mathrm{int}}$-orbit, $\mathbb E[\phi(X)] = \int \bar\mu_1(d[x]) \int \phi(h\cdot x)\,dh = \int \phi\,d\mu_1$, and identically for $Y$. $\square$

Consequently, sequential block-Glauber sweeps over blocks $B$ (updating $U_{\mathrm{int}}$ via the lifted optimal quotient coupling on $\mathcal B_B$) run directly in the **standard ambient link metric** with zero interior-gauge artifacts, while single-link boundary perturbations $e_0 \in E_{\mathrm{bdy}}(B)$ act purely through the gauge-covariant boundary corner holonomies $W_{ij}$!

### 2.2 Check 2b: Exact Single-Vertex Star $B_1(v) = SU(2)^8 / SU(2)_v$ Benchmarks (**THEOREM + PRE-EMPTIVE OBSTRUCTION**)
The 4D single-vertex star $B_1(v)$ consists of $V_{\mathrm{int}} = \{v\}$, 8 radial links $E_{\mathrm{int}} = \{e_1,\dots,e_8\}$, 24 plaquettes forming the octahedral graph $K_{2,2,2,2}$ on the 8 radial links (each radial link belongs to 6 plaquettes), and 48 exterior boundary links (2 per plaquette). On the even-vertex sublattice of $\mathbb Z^4$, the blocks $\{B_1(v) : v \text{ even}\}$ partition $E(\mathbb Z^4)$ disjointly, and every link $e_0 \in E(\mathbb Z^4)$ lies in the boundary of **exactly 6** even blocks ($48/8 = 6$).

1. **Exact Constant O'Neill–Faddeev–Popov Curvature (Zero Singular Orbits!):**
   Here $d_U : \mathfrak{su}(2)_v \to \mathfrak{su}(2)^8$ is $\xi \mapsto (\xi,\dots,\xi)$, so $d_U^* d_U \equiv 8 I_3$ and $M_e \equiv \frac{1}{8} I_3$ for all $e=1,\dots,8$. By Agent 2 Wave 3 Theorem W3-1A:
   $$\operatorname{Ric}_{\mathcal B_1} - \operatorname{Hess}_{\mathcal B_1}(\log\mathcal J_1) \;=\; \operatorname{Ric}_{S^3} + P_{\mathcal H}\!\left(\bigoplus_{e=1}^8 \big(\operatorname{Tr}(M_e) I_3 - M_e\big)\right) P_{\mathcal H} \;=\; \left(2 + \frac{1}{4}\right) I_{21} \;=\; \mathbf{\frac{9}{4}\, I_{21}}.$$
   In **4D $U(1)$ and 4D $O(2)$**, this geometric curvature is **identically $0$**!

2. **Exact Global Minimum of $\operatorname{Hess}_{\mathcal B_1} S_{B_1}(U; W)$ — Regular-Tetrahedron Theorem (`verify_wave7_stress.py` Check 2):**
   For every horizontal vector $X = (X_1,\dots,X_8) \in \mathcal H_{21}$ ($\sum_{i=1}^8 X_i = 0$, $\|X\|_2 = 1$) and arbitrary boundary holonomies $W = (W_{ij}) \in SU(2)^{24}$:
   - On each 2-link plaquette $(i, j) \in E(K_{2,2,2,2})$, writing $P_{ij} = U_i W_{ij} U_j^{-1} = (p_0, \mathbf p_v) \in S^3$:
     $$X^{\mathsf T} H_{ij}(P_{ij}) X \;=\; p_0|X_i - X_j|^2 + 2(X_i \times X_j)\cdot \mathbf p_v \;\ge\; -\sqrt{|X_i - X_j|^4 + 4|X_i \times X_j|^2},$$
     where $|X_i - X_j|^4 + 4|X_i\times X_j|^2 = (|X_i|^2 + |X_j|^2)^2 + 4|X_i|^2|X_j|^2 - 4(|X_i|^2+|X_j|^2)(X_i\cdot X_j)$.
   - **ALL-ANTI ($W_{ij} = -I$)** gives only $-L(K_{2,2,2,2}) \succeq -8\, I_{21}$ (which IS exact in pure 1D $U(1)$ since $\sum c_{ij}(X_i - X_j)^2 \ge -\sum(X_i-X_j)^2 \ge -8\|X\|^2$!).
   - **Non-abelian frustrated optimum (EXACT):** Putting $X_{+\mu} = X_{-\mu} = v_\mu/\sqrt{8}$ along the 4 vertices $\{v_0,v_1,v_2,v_3\}$ of a **regular tetrahedron** in $\mathbb R^3$ ($v_a\cdot v_b = -1/3$) with $P_{ij}$ at geodesic angle $\arccos(-\sqrt{2/3}) = 144.74^\circ$ achieves the global L-BFGS minimum:
     $$\inf_{W \in SU(2)^{24}} \lambda_{\min}\!\big(\operatorname{Hess}_{\mathcal B_1} S_{B_1}(U; W)\big) \;=\; \mathbf{-4\sqrt{6} \;=\; -9.7979589711}$$
     (while a planar-square witness in a $U(1) \subset SU(2)$ subgroup achieves $-(4 + 4\sqrt{2}) = -9.6568542495$).
   - **Consequence for Single-Block O'Neill–Bakry–Émery Positivity:**
     $$\operatorname{Ric}_{\mathcal B_1} - \operatorname{Hess}_{\mathcal B_1}(\log\mathcal J_1) + b\operatorname{Hess}_{\mathcal B_1} S_{B_1} \;\succeq\; \left(\frac{9}{4} - 4\sqrt{6}\, b\right) I_{21} \;\succ\; 0 \quad \forall\, b \;<\; \mathbf{\frac{9}{16\sqrt{6}} = 0.229640},$$
     which **strictly beats BOTH global 4D LSI (`9/56 = 0.1607`) AND the global Watson ceiling (`0.2131`)**, and vanishes identically for 4D $U(1)$ and 4D $O(2)$!

3. **Pre-Emptive Obstruction on $B_1(v)$ Global $W_2$ Contraction vs. Sharp $W_1$ Opening:**
   - **Global $W_2$ Contraction Obstruction on $B_1(v)$:** Moving all 48 boundary links along a simultaneous geodesic gives mixed boundary-to-interior Hessian norm $\ge 4\sqrt{6}\, b$ across the 6 even blocks touching each link, so the global $W_2$ contraction condition $4\sqrt{6}\, b < \frac{9}{4} - 4\sqrt{6}\, b$ collapses back to **$b < \frac{9}{32\sqrt{6}} = 0.114820 < \frac{9}{56} = 0.1607$**! Thus $B_1(v)$'s high surface-to-volume ratio ($48/8 = 6$) defeats naive worst-case $W_2$ Dobrushin–Shlosman!
   - **Sharp Positive Opening #1 (Direct $W_1$ Coupling on $B_1(v)$):** By our 4-line Lifting Lemma, switching from worst-case $W_2$ BE curvature to direct thermal $W_1$ coupling on $B_1(v)$ replaces single-link $s=1$'s 18 exterior links per link with $6 \times 2 = \mathbf{12}$ link-sensitivities (because 1 of the 3 neighboring links per plaquette is updated *inside* $B_1(v)$!), raising the 1st-order Dobrushin–Shlosman threshold by **$1.5\times$** from $s=1$'s $\pi/16 = 0.19635$ to **$b < \frac{3\pi}{32} = \mathbf{0.294524}$** (smashing both `9/56 = 0.1607` AND Watson `0.2131`!).
   - **Sharp Positive Opening #2 (Pure-Geometry O'Neill $W_2$):** To beat `9/56` via *pure* O'Neill–Bakry–Émery $W_2$ contraction (zero $U(1)$ false positives!), Agent 2 must reduce the surface-to-volume ratio using larger blocks ($Q_4$ / $2^4$) or replace worst-case pointwise `-4\sqrt{6}` with thermal-averaged / Kato–Ricci curvature bounds!
