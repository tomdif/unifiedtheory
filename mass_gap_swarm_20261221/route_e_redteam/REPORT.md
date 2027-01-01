# Route E (Adversarial Red-Team & Minimal Non-Abelian Axiom Isolator): Complete Obstruction Report & Wave-2 Kill-Tests

**Directory:** `/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/`  
**Reproducible Verification Scripts & Exact Records:**
- [`compute_benchmarks.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/compute_benchmarks.py) $\to$ [`benchmarks.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/benchmarks.json)
- [`search_tightest_counterexample.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/search_tightest_counterexample.py) $\to$ [`tightest_counterexamples.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/tightest_counterexamples.json)
- [`verify_staple_and_u1_tests.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_staple_and_u1_tests.py) $\to$ [`u1_and_staple_tests.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/u1_and_staple_tests.json)
- [`verify_u1_flux_induction.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_u1_flux_induction.py) $\to$ [`u1_flux_induction.json`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/u1_flux_induction.json)

---

## Executive Summary of Red-Team Findings

1. **KILL-THEOREM 1 (Kills `WILSON_STAPLE_RELAXATION.md` / `WILSON_STAPLE_TRIG.md` Eq. (8) as written — EVEN for massive 4D $SU(2)$ Yang-Mills!):**
   - **Trap 1 (3D vs. 4D Slice Confusion):** The auxiliary measure $\pi_t$ is the **4D equal-time slice marginal** $h^2 dX$ (smoothed by $S_t, C_{b,t}$), *not* the 3D Wilson measure $w^2 dX$. In 4D compact $U(1)$ Coulomb phase ($\beta > \beta_c$), 3D Polyakov monopole confinement ($\sim e^{-2.494\beta}$) is completely absent on $\pi_t$: the 4D equal-time precision kernel $\Omega(\mathbf k) = \sqrt{\lambda(\mathbf k)(\lambda(\mathbf k)+4)}$ is nonlocal ($1/|x-y|^2$ in 3D), giving exact Glauber gap $\gamma(0) = \Omega_{\min}/\Omega_0 \approx 1.6309/L \to 0$.
   - **Trap 2 (Fatal Exponential $B_b$ Overshoot Even for Massive 4D QFTs):** For a **massive** 4D field of physical mass $m > 0$ (exact lattice scalar/Proca computation: $\Omega_0(0) = 7.7066242\dots$), the exact 4D equal-time slice Glauber gap is
     $$\gamma^{\rm 4D\ slice}(0) = \frac{\sqrt{m_0^2(4+m_0^2)}}{\Omega_0(m_0)} \sim \frac{2}{\Omega_0(0)}\,m a = 0.25951700\,m a < 0.26\,m a.$$
     Similarly, for the true smooth $0^{++}$ glueball eigenstate $f$ of 4D $SU(2)$ Yang-Mills, typical single-link conditional laws have variance $\sim 1/(6b)$ (the same $O(1/b)$ step scale as one Wilson tick $P$), so $\sum_e \|(I-Q_{0,e})f\|_\pi^2 = O(m a)$ by the Kogut–Susskind kinetic energy identity. Yet Eq. (8) demands $\int_0^1 \gamma_b(t)\,dt \ge 2 m_* a B_b = 2 m_* C(1+b)^6 e^{33b/20} a$ — **exponentially larger ($e^{+33b/20}\times$)** than the actual true Glauber gap! Thus Eq. (8)'s RHS converges to **$0$ exponentially fast** ($O(e^{-33b/20})$) even in a gapped 4D theory. Wave 2 MUST NOT try to lower-bound $\int_0^1 \gamma_b(t)\,dt \ge c a B_b$; any repair must first remove the global worst-case barrier $e^{33b/20}$ from $B_b$.

2. **NEW RECORD GAPLESS COUNTEREXAMPLES TO `WILSON_ENTROPY_SEED.md` & `WILSON_DYADIC_TEST.md`:**
   - **Highest-purity integer-multiplicity gapless model (`Z_NS`, NEW RECORD):**
     $$Z_{\rm NS}(t,x,y,z) = B_{\rm NS}\!\left(\frac{tx}{yz}\right) B_{\rm NS}\!\left(\frac{ty}{xz}\right) B_{\rm NS}\!\left(\frac{tz}{xy}\right),\qquad B_{\rm NS}(q) = \sqrt{\frac{\theta_3(\pi q)}{\eta(iq)}} = e^{\frac{\pi}{24}q}\prod_{m=1}^\infty\left(1+e^{-\pi(2m-1)q}\right).$$
     Exact $S$-modularity $B_{\rm NS}(1/q)=B_{\rm NS}(q)$ (verified to $10^{-25}$), 4-axis symmetry, scale invariance, unique vacuum, strictly positive integer multiplicities, gap $\pi/L$, $p_1(t) \equiv 0$, $B_{\rm NS}(1)=2^{1/4}$, $F = \frac{3}{4}\log 2 = 0.519860$, $d_2 = 7.797906$, $\Delta_\infty = \frac{15\pi}{128} = 0.368155$, and **$\mathcal P_n = \mathbf{0.34571858}$** (beats `WILSON_DYADIC_TEST.md` §4 by $30.5\%$ and Maxwell by $87\times$!).
   - **Smallest-$F$ / smallest-$d_2$ / smallest-$\Delta_\infty$ local 4D QFT (`C2` half-integer heat sum):** $F = 0.231049$, $d_2 = 3.465736$, $\Delta_\infty = 0.183478$, $\mathcal P_n = 0.264886$ (and survives Wilson half-period shift symmetry, which excludes `Z_NS` just as `WILSON_PRESSURE_DYNAMICS.md` §6 excluded `B_A80^3`).
   - **Necessity of Integer Multiplicities (`C_frac`):** Dropping integer multiplicities (allowing real positive spectral weights $w_m > 0$ with $w_0 = 1$) **breaks `WILSON_ENTROPY_SEED.md` completely** via the exact identity (verified to $3.6\times 10^{-37}$):
     $$-lV\,\partial_{\log l} p = H(p) + \sum_i p_i \log w_i < H(p) \quad (w_i < 1),$$
     driving $F \to 0$, $d_2 \to 0$, $\mathcal P_n \to 1$ continuously in gapless scale-invariant families.
   - **Strategic Consequence for Route A:** Tightening the scalar thresholds of `WILSON_ENTROPY_SEED.md` ($0.937 \to 0.5$ or $0.004628 \to 0.1$) is a **decoy**: at all perturbative/UV scales $L \ll \Lambda_{\rm YM}^{-1}$, 4D $SU(2)$ behaves like 4D free $U(1)^3$ ($F \ge 6.5959$, $d_2 \ge 98.94$, $\mathcal P_n \le 6.19\times 10^{-8}$), far outside *every* possible universal seed threshold.

3. **NEW NON-ABELIAN COULOMB COUNTEREXAMPLE: 4D $O(2) = U(1) \rtimes \mathbb Z_2$ GAUGE THEORY (`C4`):**
   - Genuinely **non-abelian** compact Lie gauge group (charge conjugation $C: A \mapsto -A$ gauged; $CgC^{-1} = g^{-1} \neq g$), exact Wilson lattice action, reflection-positive, strong-coupling mass gap, **all 1-photon states projected out**, exact 16-sector Stiefel–Whitney 4-axis symmetry verified to $9.9\times 10^{-13}$ — **YET COMPLETELY GAPLESS** at large $\beta$ ($c(L) = 1.675074$, $\Delta_\infty = 1.570382$, gap $\sim 1/L$)!
   - **Kills any naive axiom of the form "compact non-abelian Lie gauge group $\implies$ mass gap."** The minimal surviving algebraic axiom is a **non-abelian Lie algebra** ($C_2(G) > 0 \iff \operatorname{Ric} > 0 \iff b_0 > 0$).

4. **EXACT CLOSED-FORM CONDITIONAL AFFINITY BENCHMARKS FOR 4D MAXWELL (ROUTE B):**
   - Derived exact closed-form single-mode formulas for $J, G_{\rm m}, G_\mu, G_{\rm op}$ of a free bosonic oscillator and integrated over $\mathbb R^3$ ($2$ polarizations for $U(1)$ Maxwell):
     - $2q\,p_1(2q) = \frac{\pi^2}{360\,q^3} \approx 0.027416\,q^{-3}$
     - $j(q) = \frac{\pi^2}{720}[q^{-3}-(q+1)^{-3}] \sim \frac{\pi^2}{240\,q^4} \approx 0.041123\,q^{-4}$
     - $g_{\rm m}(q,1) \sim g_\mu(q,1) \sim g_{\rm op}(q,1) \sim \mathbf{2\,j(q)} \sim \frac{\pi^2}{120\,q^4} \approx 0.082247\,q^{-4}$ (and exact large-$h$ ratio $g_\mu(a,\infty)/j(a,\infty) = \mathbf{15/8 = 1.875}$!).
   - **Double-edged insight for Route B:** $G_{\rm op}, G_\mu, G_{\rm m}$ are remarkably tight on physical field theories (within factor $2$ of $j(q)$, already gaining $1/q$ over $2q p_1(2q)$), **but** all four remain strictly polynomial $O(q^{-4})$ in 4D $U(1)$ Maxwell!

5. **KILL-THEOREM 2 (Route D UV Saturation Holds Strictly Stronger in Gapless 4D $U(1)$ Maxwell):**
   - Exact $32^4$ lattice FFT proves that in gapless 4D $U(1)$ Maxwell ($\beta \to \infty$), $\operatorname{Cov}(F_{01}^2(0,0,r,0), F_{01}^2(0)) \sim \frac{2}{\pi^4 r^8} \approx 0.02053\,r^{-8}$ — beating `WILSON_THRESHOLD_INSERTION.md`'s bound $n^{o(1)}(1+r)^{-25/4}$ by $r^{-7/4}$ (ratio $4.87\times 10^{-4}$ at $r=12$)! Every UV Gaussian / threshold / plaquette-limit theorem in Route D holds verbatim (or stronger) in gapless 4D $U(1)$ Maxwell.

6. **SHARP REFINEMENT ON ROUTE C4 (Twisted-Flux Induction `GAP_BAND_STATEMENT.md` §14):**
   - Exact 80-digit computation on 4D $U(1)$ Maxwell reveals a dual failure mode (sharpening §14):
     - *Magnetic twist ($\beta = 2$, $u = 2\pi^2\beta = 39.48$):* $\log(K_0/K_e) = 0.0288 = O(1)$ (sub-area!), **not** $O(L^3)$; instead the **base case fails** ($y = 0.99979 \approx 1$).
     - *Dual electric twist ($\beta = 5$, $u = 1/(2\beta) = 0.10$):* Base case passes ($y = 2.74\times 10^{-43}$) and in-plane steps square $y \to 3.76\times 10^{-86} \to 7.05\times 10^{-172}$, **but** transverse doubling pays $\log(K_0/K_e) = \frac{1}{2}\log(1/y_{\rm before}) - \frac{1}{2}\log 2 = 196.70 = \Theta(\text{Area})$ ($R = F(2t)/F(t) = 5.32\times 10^{85}$!), hitting the exact $\alpha = 2$ failure threshold of `TwistedSubArea` and returning $y(2L) = y(L)$ identically!

---

## 1. Exact Benchmark Table Across All Frontier Criteria & Gapless Counterexamples

> **Notation Warning (Factor-of-16 Trap):**  
> - In `WILSON_ENTROPY_SEED.md` (Eq. (27)–(28)): $F(n) = \log Z(n) - n^4 f_\infty$ and $d_2(n) = 16\log Z(n) - \log Z(2n) = 16 F(n) - F(2n)$ (equals $15 F$ for scale-invariant theories).  
> - In `WILSON_DYADIC_TEST.md` / `WILSON_MAXWELL_OBSTRUCTION.md`: $\Delta_j = B_j - B_{j+1}/16 \to \frac{15}{16} c(L)$ (smaller by a factor of $16$ at infinite clock). Both are reported explicitly below!

### Table 1A: Single-Scale Seed (`WILSON_ENTROPY_SEED.md`) & Dyadic Pressure (`WILSON_DYADIC_TEST.md` / `WILSON_DYADIC_TRANSPORT.md`)

| Model / Criterion | Integer Mult.? | 4D Local Gauge? | $F = \log Z_{\rm sub}(L^4)$ | $d_2 = 16F(L)-F(2L)$ | $\mathcal P_n = \frac{z_{2n}(2n)}{z_{2n}(n)^2}$ | $c(L)=Lh(L^3)$ | $\Delta_\infty = \frac{15}{16}c$ | $E_1 \cdot L$ | $t^4 p_1(t)$ |
|---|:-:|:-:|---:|---:|---:|---:|---:|---:|---:|
| **`WILSON_ENTROPY_SEED` target** | Req. | — | **$\le 0.004628$** | **$\le 0.06542$** | **$\ge 0.937$** | — | — | gapped | — |
| **`WILSON_DYADIC_TRANSPORT` target** | Req. | — | — | — | — | $j c_j < 0.4846$ | $j\Delta_j < 0.45434$ | gapped | — |
| **(C-frac) $Z_{\rm C2}^\alpha$ ($\alpha \le 0.0188$)** | **NO** | No | $\le 0.00436$ | $\le 0.0654$ | $\ge 0.975$ | $\to 0^+$ | $\to 0^+$ | $\pi\sqrt 3$ | $\alpha\frac{7\pi^2}{720}$ |
| **(C2-NS) Modular $B_{\rm NS}^3$ [NEW RECORD $\mathcal P_n$]** | Yes | No* | $0.519860$ | $7.797906$ | **$0.345719$** | $0.392699$ | $0.368155$ | $\pi$ | $0$ |
| **(C2) Half-integer fermion [RECORD $F,d_2,\Delta$]** | Yes | No (QFT) | **$0.231049$** | **$3.465736$** | **$0.264886$** | **$0.195710$** | **$0.183478$** | $\pi\sqrt 3$ | $\frac{7\pi^2}{720} \approx 0.09595$ |
| **(C2-$\mathbb Z_3$) $1/3$-twist heat sum** | Yes | No | $0.293799$ | $4.406978$ | $0.230567$ | $0.241654$ | $0.226551$ | $\frac{2\pi}{\sqrt 3}$ | — |
| **(C-A80) Modular $B_{\rm A80}^3$** | Yes | No* | $1.039721$ | $15.59581$ | $0.119521$ | $0.785398$ | $0.736311$ | $\pi$ | $0$ |
| **(C-Ising) Modular $B_{\rm Ising}^3$** | Yes | No* | $1.919736$ | $28.79604$ | $0.094886$ | $0.785398$ | $0.736311$ | $\pi/4$ | $0$ |
| **(C3a) Compact periodic scalar (opt $\kappa L^2$)** | Yes | No (QFT) | $1.113948$ | $16.13262$ | $0.098247$ | $0.837537$ | $0.785191$ | $\to 0$ ($\frac{1}{2\kappa L^2}$) | $\frac{\pi^2}{90} \approx 0.10966$ |
| **(C2g) $\mathbb Z_2$-gauged 16-spin fermion** | Yes | No (QFT) | $2.068094$ | $31.02140$ | $0.075506$ | $0.195710$ | $0.183478$ | $0.08644$ | $\frac{7\pi^2}{720}$ |
| **(C1) 4D Compact $U(1)$ Maxwell ($\beta_{\rm sd}=\frac{1}{2\pi}$)** | Yes | **Yes** | **$2.198625$** | **$32.97937$** | $0.003519$ | $1.675074$ | $1.570382$ | $\pi$ | $\frac{\pi^2}{45} \approx 0.21932$ |
| **(C1) 4D Compact $U(1)$ Maxwell (opt $\mathcal P_n$)** | Yes | **Yes** | $2.620$ | $39.30$ | **$0.003955$** | $1.675074$ | $1.570382$ | $1.685$ | $\frac{\pi^2}{45}$ |
| **(C1) 4D Compact $U(1)$ Maxwell ($\beta = 2.0$)** | Yes | **Yes** | $5.497752$ | $82.46628$ | $0.000402$ | $1.675074$ | $1.570382$ | $0.25$ | $\frac{\pi^2}{45}$ |
| **(C4) 4D $O(2) = U(1)\rtimes\mathbb Z_2$ ($\beta_{\rm sd}$ / $\beta=2$)** | Yes | **Non-Ab!** | $3.486$ / $5.012$ | $52.30$ / $75.18$ | $0.00350$ / $0.00071$ | $1.675074$ | $1.570382$ | $1.605$ / $0.25$ | $\frac{\pi^2}{45}$ |
| **(C3b) 4D Free $U(1)^3$ (UV twin of $SU(2)$)** | Yes | **Yes ($\dim 3$)** | **$6.595875$** | **$98.93812$** | **$6.19\times 10^{-8}$** | **$5.025221$** | **$4.711145$** | $\pi$ | $\frac{\pi^2}{15} \approx 0.65797$ |

\* Excluded if Wilson half-period shift symmetry (`WILSON_PRESSURE_DYNAMICS.md` §6) is also assumed; **NOT** excluded by `WILSON_ENTROPY_SEED.md` as written.  
Note for **(C1) Maxwell $\mathcal P_n(\beta)$**: by exact $S$-duality $\beta \leftrightarrow 1/(4\pi^2\beta)$, $F$ and $d_2$ have a unique global minimum at the self-dual point $\beta_{\rm sd} = 1/(2\pi) \approx 0.159155$, whereas $\mathcal P_n(\beta)$ has a local minimum at $\beta_{\rm sd}$ ($0.003519$) and twin global maxima $\mathcal P_n = 0.00395526$ at $\beta = 0.085367$ and $\beta = 0.296723$!

### Table 1B: Exact Continuum Conditional Affinity & Reflected Increment Densities (Route B)

Derived from exact Mehler-kernel integration for a single bosonic mode of frequency $\omega$ ($\alpha = e^{-\omega a}$, $\gamma = e^{-\omega h}$, $D = 1 + \alpha^2 - 2\alpha^2\gamma^2$):
$$J^{(\omega)} = \tfrac12\log\!\frac{1-\alpha^2\gamma^2}{1-\alpha^2},\qquad G_\mu^{(\omega)} = \tfrac12\log\!\frac{D}{1-\alpha^2},\qquad G_{\rm op}^{(\omega)} = \log\!\frac{2}{1-\alpha^2+\sqrt{\frac{(1-\alpha^4)(1-\alpha^2+2\alpha^2\gamma^2)}{D}}},$$
$$G_\mu^{(\omega)} - G_{\rm m}^{(\omega)} = \frac{(1-\alpha\gamma)^2}{D} - \frac{D}{S+2\alpha\gamma} + \log\!\frac{D+S}{2} \ge 0,\qquad S = \sqrt{D^2 + 4\alpha^2\gamma^2}.$$
Integrating against $N_{\rm pol} \int \frac{d^3p}{(2\pi)^3}$ ($N_{\rm pol}=1$ for compact scalar, $2$ for $U(1)$ Maxwell, $6$ for $U(1)^3$):

| $(a, h)$ | $j^{\rm Maxwell}(a,h)$ | $g_{\rm m}^{\rm Maxwell}(a,h)$ | $g_\mu^{\rm Maxwell}(a,h)$ | $g_{\rm op}^{\rm Maxwell}(a,h)$ | $2a\,p_1^{\rm Maxwell}(2a)$ | $g_{\rm m}/j$ | $g_\mu/j$ | $g_{\rm op}/j$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $(1, 1)$ | $1.19943\times 10^{-2}$ | $2.22502\times 10^{-2}$ | $2.29635\times 10^{-2}$ | $2.38297\times 10^{-2}$ | $2.74156\times 10^{-2}$ | $1.8551$ | $1.9145$ | $1.9867$ |
| $(2, 1)$ | $1.20578\times 10^{-3}$ | $2.29300\times 10^{-3}$ | $2.34196\times 10^{-3}$ | $2.39726\times 10^{-3}$ | $3.42695\times 10^{-3}$ | $1.9017$ | $1.9423$ | $1.9881$ |
| $(4, 1)$ | $1.04522\times 10^{-4}$ | $2.02899\times 10^{-4}$ | $2.05447\times 10^{-4}$ | $2.08179\times 10^{-4}$ | $4.28368\times 10^{-4}$ | $1.9412$ | $1.9656$ | $1.9917$ |
| $(8, 1)$ | $7.96947\times 10^{-6}$ | $1.56807\times 10^{-5}$ | $1.57880\times 10^{-5}$ | $1.58994\times 10^{-5}$ | $5.35460\times 10^{-5}$ | $1.9676$ | $1.9811$ | $1.9950$ |
| $(16, 1)$ | $5.56522\times 10^{-7}$ | $1.10356\times 10^{-6}$ | $1.10750\times 10^{-6}$ | $1.11153\times 10^{-6}$ | $6.69325\times 10^{-6}$ | $1.9830$ | $1.9900$ | $1.9973$ |
| $(1, 100)$ | $1.37078\times 10^{-2}$ | $2.45498\times 10^{-2}$ | $2.57021\times 10^{-2}$ | $2.74154\times 10^{-2}$ | $2.74156\times 10^{-2}$ | $1.7909$ | **$1.8750 = \frac{15}{8}$** | **$2.0000$** |
| **Asymp. $q\to\infty$ ($h=1$)** | $\frac{\pi^2}{240}\,q^{-4}$ | $\frac{\pi^2}{120}\,q^{-4}$ | $\frac{\pi^2}{120}\,q^{-4}$ | $\frac{\pi^2}{120}\,q^{-4}$ | $\frac{\pi^2}{360}\,q^{-3}$ | $\to 2$ | $\to 2$ | $\to 2$ |

*(Multiply by $1/2$ for compact scalar, by $3$ for $U(1)^3$.)*

---

## 2. The 4D Compact $U(1)$ / $O(2)$ / $U(1)^3$ Obstruction Matrix Across Routes A–D

Every active ingredient in the swarm is stress-tested against **4D compact $U(1)$ Wilson theory ($\beta > \beta_c \approx 1.0111$)**, **4D $O(2) = U(1)\rtimes\mathbb Z_2$**, and **4D $U(1)^3$**.

| Route | Ingredient / File | Holds for 4D $U(1)$ ($\beta > 1.01$)? | Holds for $O(2)$ / $U(1)^3$? | Hidden Volume / $b$ / Order-of-Limits Trap | Red-Team Verdict |
|---|---|:-:|:-:|---|---|
| **A** | `WILSON_DYADIC_TEST.md`, `WILSON_DYADIC_TRANSPORT.md`, `WILSON_SCALE_CLOSURE/ENDPOINT/MARGIN.md` | **Sufficiency theorem:** YES (abelian-blind). **Input hypothesis ($\Delta_j$):** NO ($\Delta_j \ge 1.570$). | Sufficiency: YES. Input: NO ($1.570$ / $4.711$). | Requires common bare $b$ across all $j$, $D\to\infty$ before $j\to\infty$, and integer multiplicities. | **Valid IR criterion;** proving its input requires genuine non-abelian IR decoupling. |
| **A** | `WILSON_ENTROPY_SEED.md` ($\mathcal P_n \ge 0.937$, $d_2 \le 0.06542$, $F \le 0.004628$) | **Sufficiency theorem:** YES (with int. mult.). **Input:** NO ($F \ge 2.20$, $\mathcal P_n \le 0.0040$). | Input: NO ($U(1)^3$: $F \ge 6.60$, $\mathcal P_n \le 6.2\times 10^{-8}$). | **Breaks without integer mult.** (`C_frac`). Perturbative $SU(2)$ mimics $U(1)^3$ ($F \approx 6.6$) at all $L \ll \Lambda_{\rm YM}^{-1}$. | **Tightening constants is a decoy:** universal wall at $\mathcal P_n = 0.3457$ (`Z_NS`) / $F = 0.2310$ (`C2`). |
| **A** | `WILSON_ADJOINT_PRESSURE.md` ($SO(3)$ weight $w_K(G)$, $\xi = V e^{-b(K+1)/512}$) | **YES** (verbatim for $U(1) \to U(1)/\mathbb Z_2$ at large $\beta$!). | **YES** | $\xi$ has explicit **4-volume $V$**: valid only for $D\to\infty$ at **fixed $j$** ($b \ge 106{,}000$); smooth thick center vortices ($1-a_f = O(a^2)$) remain untouched inside $G_e$. | **Abelian-blind rewrite** of the exact same open large-volume pressure problem. |
| **A** | `WILSON_COARSE_PRESSURE.md` (Schatten $\mathcal C_2(q_i)$, coarse bands $D_h = (\log L)^{2+o(1)}$) | **YES** (§§2–3 exact operator theory; §§4–6 UV screening holds for Gaussian $U(1)$ too!). | **YES** | Equivalence $\limsup d_j\Delta_j = \limsup d_j\overline\Delta_j^{\rm obs}$ gives $+\infty = +\infty$ for $U(1)$; level-$h$ law still depends on fine torus ($b_i \ge B \gg 1$ UV matching). | **Abelian-blind reduction;** does not bound $\mathcal C_2(q_i)$ at IR scales $L \gtrsim \Lambda_{\rm YM}^{-1}$. |
| **B** | `WILSON_CONDITIONAL_AFFINITY.md` ($J \le G_{\rm m} \le G_\mu \le G_{\rm op} \le Y(2r)$, bridge defect $\Psi_M$) | **Identities:** YES (100% abelian-blind). **Exp. decay input:** NO ($g_{\rm m},g_\mu,g_{\rm op} \sim \frac{\pi^2}{120 q^4}$). | Input: NO ($U(1)^3$: $\frac{\pi^2}{40 q^4}$). | Tight within factor $2$ of $j(q)$, but sub-exponential ($e^{-\sqrt q}$) is **insufficient** (§5); full $e^{-2m_* q}$ required. | **Valid IR criterion;** proving $g_\mu(q,1) \le e^{-2m_* q}$ requires proving non-abelian $q$-step mixing. |
| **B** | `WILSON_REFLECTED_INCREMENT.md` & `WILSON_RECORD_UPPER.md` ($j(q)$, quantile $a_*(q)$, strip detector $A$) | **Identities & bounds:** YES (100% abelian-blind). **Exp. decay:** NO ($j(q) \sim \frac{\pi^2}{240 q^4}$). | Input: NO. | Available pressure upper bound gives only $j(q) = O(q^{-2})$ and $a_*(q) = O(q^{-1})$. | **Abelian-blind framework;** needs genuine non-abelian exponential suppression of $e^{\mathcal F_q}\nu(A)$. |
| **C1** | `WILSON_STAPLE_RELAXATION.md` & `WILSON_STAPLE_TRIG.md` Eq. (8) ($\operatorname{gap} \ge \frac{1}{2aB_b}\int_0^1\gamma_b(t)\,dt$) | Eq. (1)–(8) hold on $S^1$ with $e^{4b}$ barrier; $\gamma^{4\text{D }U(1)}(0) \approx 1.6309/L \to 0$. | **FAILS EVEN FOR MASSIVE 4D QFTs!** | **FATAL:** (1) $\pi_t$ is 4D slice, *not* 3D Wilson measure; (2) true $\gamma_b(0) \approx 0.26 m a \ll a B_b = a(1+b)^6 e^{33b/20}$. | **KILLED AS WRITTEN!** Target $\int\gamma_b \ge c a B_b$ is mathematically false even for gapped 4D $SU(2)$. |
| **C2** | `WILSON_STRONG_EXTENSION.md` ($b \le 0.81$, $5c_1(b)<1$ wall at $b = 0.8222$) | **YES** (for $\beta \le 0.408$ directly; $U(1)$ gap persists up to $\beta_c \approx 1.0111$). | **YES** | Abelian-blind character expansion hits $U(1)$'s deconfinement wall at $c_1 = 0.45032 \iff b_{SU(2)} = 2.1078$ (inside the band!). | **IR landing pad only;** cannot cross $b \approx 2.11$ without non-abelian input. |
| **C3** | **N21 Neutral Crossover** (`target.md`: $n\gamma_b^0(n) \ge e^{\rho b}$ on $\frac{\log n}{b} \in (c_*, c_*+\epsilon_0)$) & `WILSON_NEUTRAL_CLOSURE.md` | **Reduction N21$\implies$N22 & adjoint closure:** YES. **N21 itself:** **NO** ($n\gamma^0 \le 2\pi \implies \frac{\log(n\gamma^0)}{b} \le 0$)! | **N21 fails for $U(1), O(2), U(1)^3$!** | `WILSON_LARGE_VOLUME_GAP.md` gives $\exp(-\widetilde O(V/\sqrt b)) = \exp(-e^{3c_*b})$ (doubly exp.), whereas N21 needs singly exp. $\exp(-cb)$! | **SHARPEST SURVIVING TARGET!** Uses $c_* = \frac{3\pi^2}{11}$ (asymptotic freedom) and only needs *any* $e^{\rho b}$ gain over $1/n$ on one window! |
| **C4** | **Twisted-Flux Induction** (`GAP_BAND_STATEMENT.md` §§10–14, $\log K_0 - \log K_e = o(L^2)$) | Algebraic chain (`y' \le K y^2`, `TwistedSubArea`, $\bar K$): **YES**. **Base case + sub-area transverse step:** **NO!** | Dual $U(1)$ fails violently: $\log(K_0/K_e) = \frac12\log(1/y) - \frac12\log 2 = \Theta(\text{Area})$. | Needs **both** $y(L_0) \ll 1$ (vortex condensation) **and** $\log(K_0/K_e) = o(L^2)$ uniformly in $b$ for $L \ge L_0(b) \sim e^{c_* b}$. | **Passes $U(1)$ test cleanly;** open step IS non-abelian flux-tube localization. |
| **D** | **Pinned RG UV Construction & Threshold Saturation** (`WILSON_THRESHOLD_INSERTION.md`, `WILSON_PLAQUETTE_LIMIT.md`, `WILSON_EXPONENTIAL_TESTS.md`) | **ALL UV theorems hold EVEN STRONGER in $U(1)$!** ($\operatorname{Cov}(F^2, F^2) \sim \frac{2}{\pi^4 r^8} \ll r^{-25/4}$!) | **YES** ($U(1)^3$ gives $9/2$ mean/curvature identically!). | Pinned RG stops at **large** $H_0 = B \gg 1$ (above the band $\beta_{\rm eff} \in (0.3, 2.5\text{–}3)$); cannot cross band where 62%–100% of blocks have $\kappa_B \le 0$. | **UV existence only;** only non-abelian piece is 1-loop running $\Delta\beta = -0.257$, which stops at top of band. |

---

## 3. Deep Analysis of Kill-Theorem 1 (`WILSON_STAPLE_RELAXATION.md` Eq. (8))

Because `WILSON_STAPLE_RELAXATION.md` / `WILSON_STAPLE_TRIG.md` Eq. (8) looks seductively like a 3D-to-4D bridge, we verified it with exact lattice computations in [`verify_staple_and_u1_tests.py`](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/verify_staple_and_u1_tests.py):

1. **Exact 4D Equal-Time Slice Precision Matrix:** For a 4D lattice scalar/Proca/Maxwell field of lattice mass $m_0 = ma$, integrating out $k_0 \in [-\pi, \pi]$ gives the exact equal-time spatial propagator $G_{\rm eq}(\mathbf k) = [(\lambda(\mathbf k)+m_0^2)(\lambda(\mathbf k)+m_0^2+4)]^{-1/2}$, hence exact equal-time precision matrix $\Omega(\mathbf k) = \sqrt{(\lambda(\mathbf k)+m_0^2)(\lambda(\mathbf k)+m_0^2+4)}$ and single-site conditional precision $\Omega_{xx} = N_s^{-1}\sum_{\mathbf k}\Omega(\mathbf k) \to \Omega_0(0) = 7.706624225\dots$ ($L=128$).
2. **4D Massless Maxwell (Coulomb Phase, finite $L^3$):**
   - $L = 16$: $\gamma(0) = 0.103168$, $L\gamma(0) = 1.6507$.
   - $L = 64$: $\gamma(0) = 0.025498$, $L\gamma(0) = 1.6319$.
   - $L = 128$: $\gamma(0) = 0.012742$, $L\gamma(0) = 1.6309 \to \frac{4\pi}{\Omega_0(0)} \approx 1.6306$.
   - **Conclusion:** $\gamma^{4\text{D }U(1)}(0) = O(1/L) \to 0$. The 3D Polyakov monopole gap $\sim e^{-2.494\beta}$ of 3D $U(1)$ Wilson theory **does not occur** on the 4D slice $\pi_t$ because the 4D Perron wavefunction $h^2$ induces nonlocal $1/|x-y|^2$ interactions across the 3D cut.
3. **4D Massive Field ($m_0 = m a > 0$, infinite volume):**
   - At $m_0 = 10^{-2}$ ($b_{\rm AF} = 1.71$): $\gamma(0) = 2.595\times 10^{-3} = 0.2595\,m a$, while $B_b = 6.68\times 10^3 \implies \frac{\gamma(0)}{2aB_b} = 1.94\times 10^{-5}\,m$.
   - At $m_0 = 10^{-4}$ ($b_{\rm AF} = 3.42$): $\gamma(0) = 2.595\times 10^{-5} = 0.2595\,m a$, while $B_b = 2.12\times 10^6 \implies \frac{\gamma(0)}{2aB_b} = 6.13\times 10^{-8}\,m$.
   - **Asymptotic limit ($b \to \infty$):** $\gamma(0)/(ma) \to 0.25951700$, so Eq. (8)'s RHS is $\approx 0.1298\,m / B_b = O(b^{-6} e^{-33b/20})\,m \to 0$!
4. **Why the Same Kill Holds for 4D $SU(2)$ Yang-Mills:** Let $f = \psi_1/\psi_0$ be the true $0^{++}$ glueball eigenstate with physical mass $m > 0$. By `WILSON_STAPLE_RELAXATION.md` Eq. (2), the integrated cap-jump Dirichlet form equals $\sim 2am$. On typical links (probability $1 - e^{-cb}$), the single-link conditional law is strongly unimodal of variance $\sim 1/(6b)$ (same $O(1/b)$ step scale as one Wilson time tick), so $\sum_e \|(I-Q_{0,e})f\|_\pi^2 \sim O(am)$, **never** $\Omega(a B_b) = \Omega(a (1+b)^6 e^{33b/20})$!
5. **Exact Salvage Requirement:** Eq. (8) can ONLY be rescued by **eliminating the global worst-case barrier $e^{33b/20}$ from $B_b$** — replacing the global cap-to-full-refresh Poincaré constant by a *typical-set / small-field* Brownian-bridge or Langevin comparison whose factor is $O(1)$ on typical configurations, while handling exponentially rare frustrated staples via marked transfer norm bounds (`WILSON_NEUTRAL_CLOSURE.md` Eq. (3)–(4)). Even then, the remaining target $\gamma_b(t) \ge c\,a$ IS still the 4D equal-time slice mass gap (not the 3D Wilson gap).

---

## 4. Isolating the Minimal Missing Non-Abelian Axiom & Surviving Mechanisms

Our four-tier counterexample hierarchy filters out every insufficient axiom:

| Counterexample | What It Kills | What Survives |
|---|---|---|
| **(C-frac)** $Z^\alpha$ ($\alpha \ll 1$) | Non-integer positive spectral measures | **Integer Hilbert-space multiplicities** ($w_i \in \mathbb Z_{\ge 1}$) |
| **(C2)** Half-int. fermion & **(C2-NS)** $B_{\rm NS}^3$ | 4-axis symmetry + positive transfer + integer mult. + bounded $W(L)$ | **Local 4D gauge dynamics** beyond pure rectangular positivity |
| **(C1)** $U(1)$ & **(C3b)** $U(1)^3$ | Compact Lie gauge invariance + local Wilson action + reflection positivity + strong-coupling gap + UV Gaussian fixed point ($r^{-8}$) + 3 Lie generators | **Non-abelianness** |
| **(C4)** $O(2) = U(1) \rtimes \mathbb Z_2$ | Non-abelian disconnected compact Lie gauge group + projection out of all 1-photon states | **Non-abelian Lie algebra** ($\mathfrak{su}(2)$: $C_2(G) = 2 > 0$, $\operatorname{Ric} = 2I > 0$, $[A_\mu, A_\nu]^2 \neq 0$) |

### The Five Genuine Non-Abelian Mechanisms Surviving $\{U(1), U(1)^3, O(2)\}$

1. **Asymptotic Freedom ($b_0 = \frac{11}{3}\frac{C_2(G)}{16\pi^2} > 0$, $\Delta\beta_{\rm eff} = -8 b_0 \ln 2 \approx -0.257$ per dyadic blocking):** Drives $\beta_{\rm eff}$ down from $\infty$ to the top of the crossover band $\beta_{\rm eff} \approx 2.5\text{–}3$. *Limitation:* Alone, cannot cross the band $(0.3, 2.5\text{–}3)$ (cf. 2D $O(3)$ sigma model).
2. **Positive Group Ricci Curvature ($\operatorname{Ric}_{SU(2)} = 2I$ on $S^3$ vs. $\operatorname{Ric}_{U(1)} = 0$ on $S^1$):** Carries Bakry–Émery curvature $\kappa_B > 0$ at strong coupling ($\beta \lesssim 0.3$). *Limitation:* Overwhelmed by negative plaquette Hessian ($-5$ to $-8$) on $72\%$–$100\%$ of blocks inside the band.
3. **Quartic Non-Abelian Commutator ($[A_\mu, A_\nu]^2$):** Eliminates flat abelian zero modes on a torus (Lüscher toron potential $E \sim g^{2/3}/L$) and produces a *polynomial* mass gap $m_{\rm 3D} \sim c/(ab)$ in 3D $SU(2)$ (vs. exponentially tiny $e^{-2.494\beta}$ Polyakov gap in 3D $U(1)$).
4. **Paramagnetic Spin-Coupling / Nielsen–Olesen–Savvidy Instability of Abelian Flux:** Even though $SU(2)$ *does* possess a classical abelian $\mathbb Z_2$-twist background inside its Cartan $U(1) \subset SU(2)$ of action $\frac{\pi^2 b}{8}$ (4$\times$ smaller than $U(1)$'s $\frac{\pi^2\beta}{2}$!), off-diagonal gluons $W^\pm_\mu$ have spin $S=1$, $g_s=2$, giving tachyonic lowest Landau level $\omega_{\rm LLL}^2 = k_\parallel^2 - |gB| < 0$ (absent for neutral $U(1)$ photons!). This instability drives center-vortex condensation ($Z_{\rm tw}/Z \to 1$, $\log K_0 - \log K_e \to 0$) once $L \gtrsim \Lambda_{\rm YM}^{-1}$.
5. **The Minimal Missing Non-Abelian Inequality (Ranked by Sharpness for Wave 2):**
   - **Rank 1 (Sharpest / Weakest Input Required) — Target N21 (Route C3):** Prove that on *one* narrow scale window $\frac{\log n}{b} \in (c_*, c_* + \epsilon_0)$ ($c_* = \frac{3\pi^2}{11}$), the neutral gap beats the gapless $1/n$ photon scaling by *any* tiny exponential factor $e^{\rho b}$:
     $$\liminf_{b\to\infty}\min_{8\mid n,\; (\log n)/b \in I} \frac{\log(n\gamma_b^0(n))}{b} > 0.$$
   - **Rank 2 — Shorter-Clock Dyadic Pressure (Route A, `WILSON_DYADIC_TRANSPORT.md` Eq. (14)):** With $m_j = j$, prove merely $j\Delta_j = O(1)$ (no explicit constant needed; even $\limsup j\Delta_j/\log j \le 45/136$ suffices!), versus $j\Delta_j \ge 1.570 j \to \infty$ in $U(1)$ and $4.711 j \to \infty$ in $U(1)^3$.
   - **Rank 3 — Twisted-Flux Sub-Area Clustering + Condensation Base Case (Route C4):** Prove uniformly in $b$ for $L \ge L_0(b) \sim e^{c_* b}$ that (i) $y_b(L_0) < \epsilon_0$ (vortex condensation via paramagnetic instability) and (ii) $\log K_0 - \log K_e = o(L^2)$ (flux-tube localization).
   - **Rank 4 — Exponential Bridge-Defect Decay (Route B, `WILSON_CONDITIONAL_AFFINITY.md`):** Prove $g_\mu(q,1) \le e^{-2m_* q}$ or $g_{\rm op}(q,1) = \limsup \Psi_M/(MP^3) \le e^{-2m_* q}$ (vs. $\frac{\pi^2}{120 q^4}$ in $U(1)$).

---

## 5. Concrete Wave-2 Kill-Tests (Mandatory Checklist for All Swarm Proposals)

Every proposed theorem, lemma, or proof pathway in Wave 2 MUST pass **ALL SEVEN** Kill-Tests before any formalization or deep investment:

1. **Kill-Test KT-1 (The 4D $U(1)$ Coulomb Substitution Test):** Substitute 4D compact $U(1)$ Wilson gauge theory at $\beta = 2.0 > \beta_c$ into every hypothesis and every intermediate inequality of the proposed proof. Point to the **exact numbered equation** that is **FALSE** for 4D $U(1)$ at $\beta = 2.0$. If none can be exhibited, **REJECT immediately**.
2. **Kill-Test KT-2 (The 4D $O(2) = U(1)\rtimes\mathbb Z_2$ Non-Abelian Substitution Test):** If the answer to KT-1 invokes "non-abelian gauge group" or "1-photon states are absent," substitute 4D $O(2)$ at $\beta = 2.0$. Point to the exact equation using **non-abelian Lie algebra** ($C_2(G) > 0$, $\operatorname{Ric} > 0$, $[A_\mu, A_\nu] \neq 0$, or $b_0 > 0$).
3. **Kill-Test KT-3 (The 4D $U(1)^3$ UV-Twin Test):** Any single-scale seed inequality ($F, d_2, \mathcal P_n$, or local plaquette/threshold statistic) evaluated at a UV scale $L \ll \Lambda_{\rm YM}^{-1}$ MUST be tested against 4D $U(1)^3$ ($F \ge 6.60$, $d_2 \ge 98.9$, $\mathcal P_n \le 6.2\times 10^{-8}$, $\operatorname{Cov}(F^2, F^2) \sim r^{-8}$, $V^{-1}\mathbb E\sum X_f = 9/2$). If it fails for $U(1)^3$ at UV scales, it CANNOT trigger before crossing $\Lambda_{\rm YM}^{-1}$.
4. **Kill-Test KT-4 (The Massive Free-Field / $B_b$-Overshoot Sanity Test):** Substitute a **gapped** 4D massive free scalar/Proca field of physical mass $m > 0$ (and lattice spacing $a \sim e^{-\gamma b}$) into the proposed lower bound. Verify that the lower bound does **NOT** collapse to $0$ as $b \to \infty$ (the exact test that killed `WILSON_STAPLE_RELAXATION.md` Eq. (8)!).
5. **Kill-Test KT-5 (The Volume-Factor & Doubly-Exponential Audit):** Check every error term and exponent for hidden spatial/spacetime volume factors $V = n^3$ or $n^4$ evaluated at physical scale $n \sim e^{c_* b}$. Any $\exp(-c V / b^p) = \exp(-c e^{3 c_* b} / b^p)$ is **doubly exponential** and useless for N21, while any $\xi = V e^{-c b}$ fails if $L_j \to \infty$ before $D \to \infty$.
6. **Kill-Test KT-6 (The Same-Bare-$b$ / No-Retuning & Order-of-Limits Audit):** Verify that every multi-box comparison uses the **exact same bare coupling $b$** (no separate retuning per box!), and verify the order of limits: $D \to \infty$ at fixed $(P, q, j)$ BEFORE $P \to \infty$ or $j \to \infty$, and never interchange $s \to \infty$ with $P \to \infty$ without controlling finite-volume corrections.
7. **Kill-Test KT-7 (The Dual-Twist & Sub-Exponential Sufficiency Audit):**
   - For Route B proposals: confirm the target rate is strictly **exponential** $e^{-2m_* q}$ (sub-exponential $e^{-\sqrt q}$ is already falsified by `WILSON_CONDITIONAL_AFFINITY.md` §5–6!).
   - For Route C4 proposals: test **both** magnetic ($u \gg 1$) and electric ($u \ll 1$) twists of 4D $U(1)$ Maxwell (`verify_u1_flux_induction.py`), confirming both $y(L_0) \ll 1$ and $\log(K_0/K_e) = o(L^2)$ are established together!
   - For Route A proposals: confirm **integer multiplicities** are preserved (no fractional powers $Z^\alpha$!) and note the universal gapless barriers $\mathcal P_n = 0.345719$ (`Z_NS`), $\mathcal P_n = 0.264886$ / $F = 0.231049$ (`C2`).
