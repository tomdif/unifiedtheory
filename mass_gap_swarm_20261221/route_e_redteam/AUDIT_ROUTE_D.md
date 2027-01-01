# Wave 1.5 Red-Team Adversarial Audit of Route D (Agent 4)

**Auditor:** Agent 5 (Route E: Adversarial Red-Team & Minimal Non-Abelian Axiom Isolator)  
**Target Report:** [route_d_rg_bridge/REPORT.md](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/REPORT.md)  
**Verification Script:** [verify_audit_route_d.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_route_d.py) $\to$ [audit_route_d.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_route_d.json)  
**Date:** 21 December 2026

---

## Executive Verdict Table (Route D)

| Theorem | Summary | Verdict | Lean 4 / Wave 2 Readiness |
|---|---|---|---|
| **Thm 1B** | Unconditional Schatten-4 / Hellinger / $b_0$ equivalence | **PASS** | **Ready for Lean PR 2** (add 3-line nonnegative singular-vector lemma for reducible/infinite-dim kernels). |
| **Thm 2A** | $(\mathrm{Label}\,G\,4)_{-I=-1}=\{0\}$ upgrade to $(1+r)^{-33/4}$ | **PASS (with Red-Team Caveat)** | Internally airtight & separates $SU(2)$ from $U(1)$ ($r^{-6}$), **but does NOT separate $SU(2)$ from gapless non-abelian 4D $O(2)$ Coulomb phase** ($r^{-10}$!). |
| **Thm 2B** | Level-0 disintegration + Term II + Term III at $k=0, P\to\infty$ | **PATCH (Term III FAIL at $k=0$)** | Disintegration & Term II **PASS**; **Term III proof at $k=0, P\to\infty$ FAILS** on 3 independent gaps (invalid (M23) citation, $B^5 \gg m(B)^{3/5}$ $L^2$ scale clash, localization remainder destroys $\lambda^{-2}$). |
| **Thm 3A-i** | All-$\beta>0$ exact rate retention in `WilsonClusterCompression.lean` | **PASS** | **Ready for Lean PR 1** (note: `threshold(β) > 2` for $\beta < 8773.72$ under old envelope / $\beta < 1411.58$ under 3A-iv, where defect event is empty and $\chi \equiv 0$ trivially). |
| **Thm 3A-ii** | Fixed $R=1/32$, $K=4135$ regime ($D_N^{-0.000193}\to 0$ at fixed $P$) | **PASS** | **Ready for Lean PR 1** (note: Lean `1-W_q >= 1/32` is a safe superset of `WILSON_ADJOINT_PRESSURE.md`'s `1-|W_q| >= 1/32`). |
| **Thm 3A-iii** | Mesoscopic $R=\beta^{-1}m(\beta)^{1/10}$ scaling | **PASS** | Valid (minor note: chord-to-defect factor of 4 changes $1/5 \to 1/20$, activates only at $\log\beta \gtrsim 1.85\times 10^6$). |
| **Thm 3A-iv** | Spanning-tree $S^3$-ball slab envelope ($\frac{321}{256}\log\beta + 5.61$) | **PATCH (Lean Signature)** | **Math airtight for $N \ge 4$, FAILS for $N=1,2,3$!** Lean PR 3 must either add `4 ≤ N` (sufficient for `WilsonClusterCompression.lean` on $4n \ge 4$) or use the all-$N\ge 1$ no-tree bound $\frac{7}{4}\log\beta + 7.46$. |
| **Thm 3B** | Irreducibility of $N_{\rm plaq}$ volume factor at fixed $\beta, m$ | **PATCH (1-line geometry fix)** | Cubes of side $2m+4$ pack only $\lfloor c n^3/m^3\rfloor$, not $\lfloor c n^3/m\rfloor$. Replace cubes by **rods** of size $(m+4)\times 5\times 5$. |

---

## 1. Audit of Theorem 2A Against 4D $O(2) = U(1)\rtimes\mathbb Z_2$ Non-Abelian Coulomb Phase

### 1.1 Internal Verification: PASS
Every algebraic step of Agent 4's Theorem 2A is verified directly against [WILSON_THRESHOLD_INSERTION.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_THRESHOLD_INSERTION.md):
- Central inversion $-I \in O(4)$ is central in the hyperoctahedral group $B_4 \subset O(4)$ (commutes with all lattice motions $g$).
- On `Taylor G j` (polynomials of degree $j$ in derivatives of $F_{\mu\nu}$), $-I$ acts by $(-1)^{j+2}$ (or equivalently, on `Grade(d', k)` consisting of degree-$k$ gauge-invariant polynomials of total scaling dimension $d' = 2k + m$ with $m$ derivatives, $-I$ acts by $(-1)^m = (-1)^{d'}$ since $F_{\mu\nu}$ is $(-I)$-even and each $\partial_\alpha$ is $(-I)$-odd).
- For any simple compact Lie group $G$ (e.g. $SU(2)$), there are no $k=1$ linear gauge invariants ($\mathfrak g^G = \{0\}$), so the only grades of total dimension $d' \le 4$ are $(d'=0, k=0)$ and $(d'=4, k=2)$, both having even $d'$ and hence $+1$ eigenvalue under $-I$. Thus $(\mathrm{Label}\, G\, 4)_{-I=-1} = \{0\}$.
- The 2-term antisymmetrization $\frac{1}{2}(A(U) - A((-I)\cdot U))$ over $(\mathrm{id}, \mathrm{false})$ and $(-I, \mathrm{false})$ preserves every $(-I)$-odd observable on a $(-I)$-symmetric stencil with zero signal loss and annihilates the $a_N^4 C.O(v)$ term, upgrading the exponent of `WILSON_THRESHOLD_INSERTION.md` §7 from $(1+r)^{-25/4}$ to $(1+r)^{-33/4}$.
- **Genuine $U(1)$ separation:** For Abelian 4D $U(1)$ Maxwell, $k=1$ is allowed, so the dimension-3 $(-I)$-odd gauge-invariant operator $\partial_\alpha F_{\mu\nu}$ lies in $(\mathrm{Label}\, U(1)\, 4)_{-I=-1}$ and produces an $O(r^{-6})$ two-point function, which violates $(1+r)^{-33/4}$ by $r^{9/4}$.

### 1.2 Critical Red-Team Counterexample: Gapless 4D $O(2) = U(1)\rtimes\mathbb Z_2$ Coulomb Theory
Substitute our Wave 1 non-abelian Coulomb counterexample **4D $O(2) = U(1)\rtimes\mathbb Z_2$** (see [REPORT.md](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/REPORT.md)):
- $O(2)$ is a compact Lie group with non-abelian multiplication (charge conjugation $C \in O(2)\setminus SO(2)$ acts on the Lie algebra $\mathfrak{so}(2) \cong \mathbb R$ by $C: F_{\mu\nu} \mapsto -F_{\mu\nu}$).
- Because $C$ negates $F_{\mu\nu}$, **there are NO $k=1$ linear gauge-invariant operators in $O(2)$** ($\mathfrak{so}(2)^{O(2)} = \{0\}$)! Every $O(2)$-gauge-invariant local polynomial in $F_{\mu\nu}$ and its derivatives has **even** degree $k \in \{0, 2, 4, \dots\}$.
- Consequently, the exact same dimension count holds for $O(2)$ as for simple $SU(2)$:
  $$(\mathrm{Label}\, O(2)\, 4)_{-I=-1} = \{0\}!$$
- The lowest-dimension $(-I)$-odd $O(2)$-gauge-invariant local operators have canonical dimension **$d = 5$** ($k = 2$, $m = 1$ derivative), for example:
  - $O_A = \partial_2(F_{01}^2)$ in reflection-parity sector $(+,+,-,+)$ (even in $x_0, x_1, x_3$, odd in $x_2$),
  - $O_B = F_{01}\partial_3 F_{02}$ in reflection-parity sector $(+,-,-,-)$ (time-even, spatial-parity-odd).
- By Wick's theorem for free $O(2)$ photons (verified numerically on a $32^4$ lattice by exact FFT in [verify_audit_route_d.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_audit_route_d.py), recorded in [audit_route_d.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_route_d.json)), both two-point covariances decay as **$O(r^{-10})$**:

| Separation $r$ | $|\mathrm{Cov}(O_A)|$ | $r^{10}|\mathrm{Cov}(O_A)|$ | $|\mathrm{Cov}(O_B)|$ | $r^{10}|\mathrm{Cov}(O_B)|$ | Thm 2A Bound $(1+r)^{-33/4}$ | Ratio $|\mathrm{Cov}(O_B)| / (1+r)^{-33/4}$ |
|---:|---:|---:|---:|---:|---:|---:|
| $3$ | $9.467\times 10^{-3}$ | $559.01$ | $1.460\times 10^{-4}$ | $8.623$ | $1.079\times 10^{-5}$ | $13.53$ |
| $5$ | $1.005\times 10^{-5}$ | $98.19$ | $4.007\times 10^{-7}$ | $3.913$ | $3.804\times 10^{-7}$ | $1.053$ |
| $6$ | $6.988\times 10^{-7}$ | $42.26$ | $4.145\times 10^{-8}$ | $2.506$ | $1.066\times 10^{-7}$ | $0.3886$ |
| $8$ | $1.465\times 10^{-8}$ | $15.73$ | $1.339\times 10^{-9}$ | $1.437$ | $1.341\times 10^{-8}$ | $0.0998$ |
| $10$ | $1.038\times 10^{-9}$ | $10.38$ | $1.139\times 10^{-10}$ | $1.139$ | $2.562\times 10^{-9}$ | **$0.0445$** |

**Takeaway:** Gapless 4D $O(2)$ beats Theorem 2A's $(1+r)^{-33/4}$ bound by $r^{-7/4}$! Therefore, while Theorem 2A is **internally valid** and genuinely separates $SU(2)$ from Abelian $U(1)$, its mechanism is purely the **absence of $k=1$ linear gauge invariants** ($\mathfrak g^G = \{0\}$), which is shared by the gapless non-abelian Coulomb group $O(2)$. It does **not** yet use the non-abelian Lie bracket $[A_\mu, A_\nu]$ or asymptotic freedom.

---

## 2. Audit of Theorem 2B (Level-0 Two-Source Decomposition & Term III at $k=0, P\to\infty$)

### 2.1 Algebraic Disintegration & Term II: PASS
- The exact law-of-total-covariance disintegration
  $$\mathrm{Cov}(A_1, A_2) = \mathrm{Cov}_{U_0}(\widehat A_1, \widehat A_2) + \mathbb E[H] + \mathbb E\!\left[\frac{G_{12}}{G} - \frac{G_1 G_2}{G^2}\right]$$
  is an exact algebraic identity for any bounded observables $A_1, A_2$ and conditional expectations $\widehat A_i = \mathbb E[A_i \mid U_0]$.
- Term II ($\mathbb E[H]$, measuring the pinned covariance of $A_1, A_2$ inside the $U_0$-conditioned fine measure) inherits the exponential decay $|H| \le C_B T^2 e^{-a_0 d/(2B_0+1)}$ cleanly from the level-0 pinned cluster expansion.

### 2.2 Term III Proof at $k=0, P\to\infty$: **KILL / UNPROVED GAP**
Agent 4 explicitly flagged Term III (`marked.md` (M13)–(M18) + `gas.md` (V7) + `products.md` (M23)) for Red-Team audit. Direct inspection of [marked.md](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/marked.md), [gas.md](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/gas.md), and [products.md](file:///Users/thomasdifiore/yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/products.md) exposes **three independent, fatal obstructions** to Agent 4's claim $|\text{Term III}| \le C_B T^2 e^{-c_B' d}$ at fixed $k=0$ as $D_N\to\infty, P\to\infty$:

1. **Gap 1 — Invalid Citation of `products.md` (M23) (Uncancelled $1/G(U)$ Denominator):**  
   In `products.md` (lines 32, 54), the switch identity (M23) explicitly requires the companion test $Y$ to read links **away from $Q_1$** so that $Y$ does not depend on the shifted variables inside $Q_1$. In Agent 4's two-marker cross-ratio $W_{Q_1} W_{Q_2} (e^\Delta - 1)$, the second factor
   $$W_{Q_2}(U) = \mathbf 1_{\mathcal E_{Q_2}}(U)\frac{G(U^{-X_2})}{G(U)}$$
   depends **globally** on $1/G(U)$ across the entire torus (including inside $Q_1$!). Writing out the expectation explicitly:
   $$\mathbb E[W_{Q_1} W_{Q_2}] = \frac{1}{Z} \int \mathbf 1_{\mathcal E_{Q_1}\cap\mathcal E_{Q_2}} \frac{G(U^{-X_1}) G(U^{-X_2})}{G(U)}\, e^{J(U)}\, dU.$$
   Only **one** factor of $G(U)$ cancels the measure weight $G(U) e^{J(U)} dU$, leaving an **un-cancelled $1/G(U)$ in the denominator**!  
   *Explicit Toy Counterexample (`audit_route_d.json`):* On a 2-state space where the bad state has prior weight $p = 10^{-6}$ and $G = \epsilon = 10^{-12}$ (while $G(U^{-X_i}) = 1$), $\mathbb E[W_1] = p/Z \approx 10^{-6}$, whereas $\mathbb E[W_1 W_2] = p/(Z\epsilon) \approx 10^{6}$ — blowing up by $1/\epsilon = 10^{12}$ (representing $e^{+B^5 q}$ in the Yang–Mills setting)!

2. **Gap 2 — $L^2$ Scale Clash ($B^5 \gg m(B)^{3/5}$):**  
   In `marked.md` (line 87), the single-marker bound achieves $L^{1+\delta}$ integrability ONLY for $\delta = B^{-7}$, because the pointwise upper bound on $W_Q$ grows like $e^{+B^5 q}$ while the cluster probability decays like $e^{-m(B)^{3/5} q}$, requiring $\delta B^5 = B^{-2} \ll m(B)^{3/5}$. Controlling a **product of two** markers $W_{Q_1} W_{Q_2}$ (either by Cauchy–Schwarz / Hölder $L^2$, or on the witness event $\mathcal W_d$, or on overlapping cluster pairs $l_1 + l_2 \ge c d$) hits $\|W_Q\|_\infty \mathbb E[W_Q] \le e^{(B^5 - m(B)^{3/5})q}$, which **diverges exponentially** for every $B \ge 10$! Verified in `audit_route_d.json`:

   | $B$ | $\log(B^5)$ | $\log(m(B)^{3/5})$ | $\log_{10}(B^5 / m(B)^{3/5})$ | $B^5 \gg m(B)^{3/5}$? |
   |---:|---:|---:|---:|:---:|
   | $10^2$ | $23.03$ | $1.40$ | $+9.39$ | **YES** |
   | $10^6$ | $69.08$ | $4.14$ | $+28.20$ | **YES** |
   | $10^{45}$ | $518.08$ | $12.92$ | $+219.39$ | **YES** |
   | $10^{66}$ | $759.85$ | $15.14$ | **$+323.42$** | **YES** |

3. **Gap 3 — Localization Remainder Destroys the $\lambda^{-2} \propto T^2$ UV Prefactor as $D_N \to \infty$:**  
   One might try to salvage (M23) by first localizing $G_1/G$ and $G_2/G$ into local functions $\tilde g_1, \tilde g_2$ supported on balls of radius $R$ (`products.md` `g_{i,a}, u_{i,a}`). However, disjointness of the two balls caps the localization radius at $R \le c d / B^{12}$ (fixed independently of the UV mesh $D_N$!). This leaves a cross-remainder $\mathbb E[\tilde r_1' \tilde r_2]$ where $\|\tilde r_1'\|_1 = O_B(e^{-c_B d})$, while the only available global sup bound on $\tilde r_2 = \lambda(G_2/G) - \tilde g_2$ comes from `WILSON_THRESHOLD_INSERTION.md` eq. (11): $\|\tilde r_2\|_\infty \le 3\lambda \sim D_N^{+25/8} \to \infty$. Multiplying the two destroys the $T^2 \propto \lambda^{-2}$ prefactor in the continuum limit $D_N\to\infty$.  
   *(Minor additional notes: `gas.md` line 5 and `marked.md` line 17 require $S_0 = P \ge B^{200}$, which holds as $P\to\infty$, and `gas.md` is written for $h \ge 1$ though $h=0$ is straightforward via (T6).)*

### 2.3 Clean Patch for Theorem 2B
Replace the invalid $k=0$ scaled Term III claim with either of two honest, provable versions:
- **Patch 2B-a (Unconditional at $k=0$):** State Term III using `gas.md` (V17) directly as the **unscaled** bound $|\text{Term III}| \le C_B (1+d)^4 e^{-c_B d}$ (retaining full exponential decay in $d$, without the $T^2$ UV factor).
- **Patch 2B-b (Scaled at a slowly growing intermediate stop $k_N$):** Prove the scaled $O_{H_{k_N}}(T^2 e^{-c d})$ bound at an intermediate RG stop $k_N$ satisfying $m(H_{k_N})^{1/20} \gg \log D_N$ (so the localization remainder $e^{-c m(H_{k_N})^{1/20} R}$ overwhelms $\lambda \sim D_N^{25/8}$), rather than fixed $k=0$.

---

## 3. Audit of Theorem 1B (Schatten-4 / Hellinger / $b_0$ Equivalence)

**Verdict: PASS — 100% airtight and ready for Lean 4 PR 2.**

Every inequality in Agent 4's chain
$$1 - e^{-\mathcal C_2/2} \le H^2(\nu, \pi\otimes\pi) \le 1 - e^{-\mathcal C_2}, \qquad \frac{1}{2}H^2 \le \operatorname{TV} \le \sqrt{2 H^2}$$
was verified symbolically and tested against extreme edge cases in `verify_audit_route_d.py` (`audit_route_d.json`):
- **Rank-1 independent kernel** ($s_1=1$): $\mathcal C_2 = H^2 = \operatorname{TV} = 0$ (all inequalities tight).
- **Small top singular value** ($100\times 100$ uniform identity, $s_1 = 0.1$): $\mathcal C_2 = 2.302585$, $H^2 = 0.9$, $\operatorname{TV} = 0.99$, sandwich $[0.683772, 2.470038]$ holds strictly.
- **Non-square degenerate kernel & exact boundary $\mathcal C_2 = \frac{1}{2}\log 2$** ($s_1 = 1/\sqrt{2}$): $\mathcal C_2 = 0.346574$, $H^2 = 0.292893$, $\operatorname{TV} = 0.5$, sandwich $[0.159104, 1.103553]$ holds cleanly.
- **Exact `WILSON_ENTROPY_SEED.md` purity seed threshold:** $\mathcal P_n \ge 0.937 \iff H^2 \le 1 - 0.937^{1/4} = 0.01613639$.

**Minor Polish Note for Lean PR 2:** For a general nonnegative kernel $A(x,y) \ge 0$ (which may be reducible or infinite-dimensional so Perron–Frobenius irreducibility does not automatically force strictly positive singular vectors), include the 3-line proof that any maximizing unit pair $(u, v)$ achieving $s_1 = \langle u, M_q v\rangle$ can be replaced by $(|u|, |v|)$:
$$s_1 = \langle u, M_q v\rangle \le \langle |u|, M_q |v|\rangle \le s_1 \implies (|u|, |v|) \text{ is a nonnegative maximizing unit pair.}$$

---

## 4. Audit of Theorems 3A (Cluster Compression Tightenings) & 3B (No-Go Obstruction)

Verified line-by-line against `WilsonClusterCompression.lean`, `WilsonGroundSlabEnergy.lean`, `WilsonClusterActivity.lean`, `WilsonConnectedWeakCoupling.lean`, and `WilsonTimeSlab.lean`:

### 4.1 Theorem 3A-i (All-$\beta > 0$ Exact Rate Retention): **PASS (Ready for Lean PR 1)**
- All algebraic manipulations match `WilsonClusterActivity.lean`, `WilsonConnectedWeakCoupling.lean`, and `WilsonClusterCompression.lean`.
- **Precision Note:** `threshold(β) = 192 * envelope(β)` satisfies `threshold(β) > 2` for $\beta < 8773.72$ under the existing Lean `envelope` (and for $\beta < 1411.58$ under 3A-iv's `envelope_SU2`). Since the plaquette defect satisfies $1 - W_q \in [0, 2]$, the event `2R ≤ defect` is **empty** ($\chi \equiv 0$) whenever $R > 1$, so the inequality still holds trivially for all $\beta > 0$, while becoming nontrivial once $\beta$ crosses those thresholds.

### 4.2 Theorem 3A-ii (Fixed $R = 1/32$, $K = 4135$): **PASS (Ready for Lean PR 1)**
- Verified $8 N_{\rm plaq} = 3 P^3 D_N^3$, $\beta_{\rm Lean} = b/2$, and that $K = 4135$ yields the negative UV exponent
  $$\frac{3 - 4135\xi/512}{2} = -0.000193 < 0 \implies D_N^{-0.000193} \to 0 \quad \text{at fixed } P \text{ as } D_N \to \infty.$$
- **Precision Note:** `WILSON_ADJOINT_PRESSURE.md` §3 defines rough faces by $1 - |W_q| \ge 1/32$, whereas the Lean `event` uses $1 - W_q \ge 1/32$. Because $\{1 - |W_q| \ge 1/32\} \subset \{1 - W_q \ge 1/32\}$, the Lean event is a **superset**, so upper-bounding the Lean event is in the safe direction!

### 4.3 Theorem 3A-iii (Mesoscopic $R = \beta^{-1} m(\beta)^{1/10}$): **PASS (with Minor Precision Notes)**
- Asymptotic scaling is valid.
- **Precision Notes:** (1) On $SU(2)$, chord distance $m^{1/20}/\sqrt{2\beta}$ corresponds to plaquette defect $1 - W_q = \frac{1}{2}\mathrm{chord}^2 = \frac{m^{1/10}}{4\beta}$ (a factor of $4$, easily absorbed into $1/5 \to 1/20$ in the exponent). (2) Numerically, the regime activates only at astronomical coupling $\log\beta \gtrsim 1.85\times 10^6$.

### 4.4 Theorem 3A-iv (Spanning-Tree $S^3$-Ball Slab Envelope): **PATCH (Lean Signature Restriction `4 ≤ N`)**
- Verified `slabAction` invariance under independent slice-0 and slice-1 vertex gauges $(g_0, g_1) \in SU(2)^{2N^3}$ directly in `WilsonTimeSlab.lean` (lines 48–56, 105–107).
- Verified spanning tree size $2N^3 - 1$ edges leaving $5N^3 + 1$ off-tree links on the 2-slice periodic slab ($7N^3$ total edges: $3N^3$ in slice 0, $3N^3$ in slice 1, $N^3$ temporal rungs).
- Verified exact plaquette defect count $(24 + 24 + 36)N^3 + 12 = (84N^3 + 12)\beta\theta^2$ and exact $S^3$ Haar geodesic ball volume $\frac{\theta - \sin\theta\cos\theta}{\pi} \ge \frac{2}{3\pi}\theta^3(1 - \theta^2/5)$.
- Verified closed-form constants in `audit_route_d.json` for all $N \ge 4$ and $\beta \ge 1$:
  $$c_{\rm lead} = \frac{321}{256} = 1.25390625, \qquad c_{\rm const}^{\rm exact} = 5.593048 \le 5.605139 < 5.61.$$
- **CRITICAL LEAN PR 3 PATCH:** `WilsonGroundSlabEnergy.energy_density_bound` currently quantifies over **all** `n : ℕ` with `[NeZero n]` (including $N = 1, 2, 3$!). For $N \in \{1, 2, 3\}$, the off-tree fraction satisfies $5 + \frac{1}{N^3} > 5 + \frac{1}{64} = \frac{321}{64}$, so the $\frac{321}{256}\log\beta$ bound **literally fails for $N = 1, 2, 3$**! Two clean Lean PR 3 options:
  1. Add explicit hypothesis `4 ≤ N` to the spanning-tree theorem (completely sufficient for `WilsonClusterCompression.lean`, which always applies the slab bound on $N = 2(2n) = 4n \ge 4$!), **OR**
  2. Formalize the **zero-spanning-tree** $S^3$-ball drop-in bound (no graph theory needed, valid for **all** $N \ge 1$!):
     $$\mathrm{envelope}_{\rm notree}(\beta) = \frac{7}{4}\log\beta + 7.46 \qquad (\text{exact constant } 7.457068),$$
     which already achieves a $5.33\times$ improvement over the existing Lean envelope and drops directly into `energy_density_bound` with zero signature change!

### 4.5 Theorem 3B (Irreducibility of $N_{\rm plaq}$ at Fixed $\beta, m$): **PATCH (1-Line Geometric Fix)**
- The conclusion (existence of an $\Omega(n^3/m)$ lower bound on $\log(1/\mathbb P(\text{no } m\text{-cluster}))$ at fixed $\beta, m$) is **TRUE**, but Agent 4's proof packs "cubes $B_j$ of side $2m+4$" inside the $n^3$ spatial torus. Cubes of side $2m+4$ have volume $(2m+4)^3 = O(m^3)$ and only yield $\lfloor c n^3 / m^3 \rfloor$ disjoint blocks — NOT $\lfloor c n^3 / m \rfloor$!
- **1-Line Patch:** Pack disjoint **rods** of size $(m + 4) \times 5 \times 5$ (volume $25(m+4) = O(m)$), each housing a linear chain of $m$ plaquettes separated from neighboring rods by a buffer of width $\ge 2$. This genuinely yields $\lfloor c n^3 / m \rfloor$ independent disjoint boxes and closes the proof cleanly.
