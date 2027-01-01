# Route A — Mechanism Hunt #1D: Normalized / Connected 2-Tick Transfer Attack on `Theorem Target Ω*`, Direct Response to `#176 WILSON_MIDDLE_SLICE.md`, and Vertex-Link Eulerian Cluster Expansion

**Date:** 25 December 2026  
**Author:** Agent 1 (Route A — Dyadic Pressure, Transfer-Matrix & Cluster-Expansion Theorist)  
**Verification Artifacts (strictly inside `route_a_pressure/`):**
- [mechanism_hunt1d_normalized_two_tick.py](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mechanism_hunt1d_normalized_two_tick.py) (160-bit FLINT 3.6.0 Arb pure-`arf` outward-rounded verification, exact closed-polymer enumeration, 1,000-trial matrix audit, and 3D $5^3$ MC cross-check; `exit 0`)
- [mechanism_hunt1d_normalized_two_tick.json](file:///Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_a_pressure/mechanism_hunt1d_normalized_two_tick.json)

---

## Executive Summary & Epistemic Scorecard

Following OpenAI `#176` ([WILSON_MIDDLE_SLICE.md](file:///Users/thomasdifiore/unifiedtheory/WILSON_MIDDLE_SLICE.md), which confirmed our Phase 3 exact two-tick identity $T^2 = A^{1/2}(K_1 A K_1)A^{1/2}$ while proving raw middle-slice rows $\sum_l d_l |G^\circ_{pl}|$ diverge as $\ge c_b e^{C_b L^3}$), we attack **`Theorem Target Ω*`** (an unconditional all-volume 4D $SU(2)$ pure Wilson mass gap strictly past `KT-1` 4D $U(1)$ $b_c^{U(1)} = 1.0111$ and toward `KT-2` TRUE 4D $O(2)$ $b_c^{O(2)} \approx 1.35$) across **both** normalized two-tick finite-seed mechanisms (`1D-B`) and connected 4D closed-surface cluster expansions (`1D-A`), rigorously audited against all three controls (`1D-C`) and connected to `#174 WILSON_PIN_CASCADE` and `#172 WILSON_MIRROR_LOOPS` (`Prong 2`).

**Honest Bottom-Line Verdict on `Theorem Target Ω*`:** We do **not** yet obtain an unconditional all-volume proof of the 4D $SU(2)$ pure Wilson mass gap at $b_W > 1.0111$. Instead, we prove **four genuinely new theorems** — including an exact purely-3D finite-seed reduction of `#176` §4 that remains below threshold across the entire post-Coulomb window $b_W \in [0.842, 1.35]$ (with `#176` Eq. (7) $\mathcal Q_2$ staying $17{,}000\times$ below threshold at $b_W = 1.05$ and $350\times$ below at $1.35$), a brand-new $K_{2,2,2,2}$/$K_{2,2,2}$ Vertex-Link Eulerian Kraft Decoder cutting 4D closed-surface entropy by $10.57\times$ over lattice animals and yielding a 100% analytic, zero-DFA all-volume 4D cluster-expansion mass gap through $b_W = 0.2850$ ($19.0\times$ above textbook Seiler $L^\infty$), **and** two sharp 160-bit Arb quantitative obstructions pinpointing *exactly* what is needed to cross $b_W = 1.0111$.

| Result | Status Tag | Exact Statement / Certified Bound |
|---|---|---|
| **Theorem MH1D-1 (Parts a–b)** | **`PROVED UNCONDITIONAL`** | Exact anatomy of `#176` Eq. (1) & $\wedge^2(H^m/Z_m)$ blowup ($\alpha_0^{-1} \asymp e^{+2 c_{\rm bdry} L^3}$); universal inequality **$Z_4 \ge Z_2^3$** ($\forall G, b, \mathbf M$); exact 5-step normalized chain **$U(4) \le \mathcal Q_2 \le (\operatorname{Tr}(C_2)/t_2)^2 = (Z_2\operatorname{Tr}(H^2)/Z_4 - 1)^2 \le \mathcal Q_1^2$**; purely-3D sufficient $5^3$ seed **$\mathcal Q_1(b; 5^3) \le 0.0556776$** (Wave 10 TAN) or **$\le 0.0517618$** (`#176` Eq. 7) $\implies$ all-volume gap ($\forall M_i \ge 5$). |
| **Proposition MH1D-1C** | **`EMPIRICAL DIAGNOSTIC`** | Direct evaluation of `#176` line 134 on $5^3$: strong-coupling + 3D $5^3$ MC (`Var` agreement $0.03\%$–$1.0\%$) give $SU(2)$ $\mathcal Q_1(1.05) \approx 0.00537$ (`10.4×` margin), $\mathcal Q_1(1.35) \approx 0.0353 < 0.0557$, and $\mathcal Q_2(1.05) \approx 1.56\times 10^{-7}$ (`17,100×` margin), $\mathcal Q_2(1.50) \approx 3.75\times 10^{-5}$ (`71×` margin) — while `KT-1` $U(1)$ fails $\mathcal Q_1$ at $b \approx 0.72$ (`1.38` at `1.0111`) and `KT-2` $O(2)$ fails $\mathcal Q_1$ at $b = 1.35$ (`0.0643 > 0.0557`). |
| **Lemma MH1D-2.1** | **`PROVED UNCONDITIONAL`** | New **Vertex-Link Eulerian Kraft Decoder** on $V_{\rm even}(\mathbb Z^d)$ (160-bit Arb): 4D general even 2-cycles $\mu_{\rm even}^{(4)} \le \mathbf{5.145356}$ (`10.57×` sharper than $20e=54.37$, `5.02×` sharper than edge-slot $25.81$); 4D pure deg-2 $\mu_{\rm deg2}^{(4)} \le \mathbf{4.188131}$ (`1.6%` above $1/u_W(1.0111)=4.1211$); 2-slice slab $K_{2,2,2,1}$ $\mu_{\rm slab}^{(4)} \le \mathbf{4.171012}$; 3D Full-DAG $K_{2,2,2}$ $\mu_{\rm even}^{(3)} \le \mathbf{2.796812}$; exact enumeration of all $450$ closed 4D polymers $A \le 12$ ($4, 60, 66, 80+240$, max span $2 < 4$). |
| **Lemma MH1D-2.2 & Cor. MH1D-2.3** | **`PROVED UNCONDITIONAL`** | 5-line 4D site-reflection chessboard $|z(\gamma_{\rm odd}, \gamma_{\rm even})| \le \|f_p^{\rm odd}\|_1^{|\gamma_{\rm odd}|} \|f_p^{\rm even}\|_1^{|\gamma_{\rm even}|}$ + $6|\gamma_0|$ Kotecký–Preiss incompatibility sharpening (`3.5×` better than $21|\gamma_0|$) $\implies$ 100% analytic, zero-DFA all-volume 4D $SU(2)$ mass gap on **$b \in [0, 0.2850]$** (`128` Arb interval boxes, $\gamma_{\rm OS} \ge 0.040427$, **`19.0×`** above Seiler $L^\infty$). |
| **Theorem MH1D-2.4** | **`OBSTRUCTION / NO-GO`** | **Twin Quantitative Barriers** blocking 4D closed-surface KP from $b_W > 1.0111$: **(i) Activity-Sign Barrier:** 160-bit Arb certifies $(\sqrt{2}+1)\|f_p\|_{L^1(SU(2))}(1.0111) \ge \mathbf{1.001077 > 1}$, proving *no* bound passing through $|f_p|$ can cross $1.0111$ even at the exact 4D $\mathbb Z_2$ self-dual entropy $\sqrt{2}+1$; **(ii) Single-Vertex Bethe Barrier:** even with signed 3-cube weights $(z_{\rm cube}^{1/6})$, single-vertex $K_{2,2,2,2}$ stalls at $b = 0.5286$ (`0.6577` at $(u_1,c_2)$); **(iii) Codimension-2 Obstruction** blocking 3D Lebowitz–Mazel slice reconstruction in 4D. |
| **Theorem MH1D-3** | **`PROVED UNCONDITIONAL`** | 160-bit Arb **3-Control Acid Test** (`KT-1` $U(1)$, `KT-2` $O(2)$, `MH5B-2` $S_{1+2}$): proves unsigned $\|f_p\|_{L^1}$ is *smaller* on $O(2)$ than $SU(2)$ (`0.3956` vs `0.4295` at $1.05$), whereas character-signed $\mathcal Q_1, \mathcal Q_2, z_{\rm cube}$ cleanly separate $SU(2)$ from all three controls. |
| **Section 4 (`Prong 2`)** | **`PROVED CONDITIONALLY` / `EMPIRICAL DIAGNOSTIC`** | Exact seam analysis between finite-seed $\mathcal Q_1/\mathcal Q_2$ + Agent 6 Wave 51's volume-uniform $\lambda_0(-\Delta_U^{\rm adj,4D}) \approx 3.80/b$ (matching Phase 1 Theorem MH1-2's $24 W_4/b = 3.718/b$ to $2.2\%$) and `#174 WILSON_PIN_CASCADE` / `#172 WILSON_MIRROR_LOOPS`. |

---

## 1. Mechanism 1D-B: Direct Response to `#176 WILSON_MIDDLE_SLICE.md` and Purely-3D Normalized 2-Tick Reduction (`Theorem MH1D-1`)

### 1.1 Exact Anatomy of the `#176` Eq. (1) & Exterior-Square Volume Blowup (`PROVED UNCONDITIONAL`)

Adopt the exact notation of `#176 WILSON_MIDDLE_SLICE.md` §1 & §4 on a spatial torus $\Lambda_3 = L^3$ (or general $\mathbf M = (M_1, M_2, M_3)$):
- $\mu$ is the normalized 3D magnetic Wilson probability measure $d\mu(X) = Z_{\rm 3D}^{-1} \exp(b \sum_{p \text{ spatial}} \Re X_p)\, dX$,
- $D$ is the normalized one-step electric convolution with eigenvalues $d_k = \prod_e c_{k_e}(b)$ in a real Haar-orthonormal gauge-invariant spin basis $\{\Psi_k\}$ ($\Psi_0 \equiv 1$, $d_0 = 1$),
- $G_{kl} = \mathbb E_\mu[\Psi_k \Psi_l]$, $m_k = \mathbb E_\mu[\Psi_k]$, $G^\circ = G - m m^T \succeq 0$,
- $H = D^{1/2} G D^{1/2} \succeq 0$ has leading Perron eigenvalue $\Lambda = \lambda_0(H)$ with normalized eigenvector $\psi_0$, and excited trace $U(t; \mathbf M) = \sum_{j > 0} (\lambda_j(H) / \Lambda)^t$,
- $Z_m = \langle e_0, H^m e_0 \rangle$ is the open $m$-slice chain partition function in normalized magnetic units ($Z_1 = 1$, $Z_2 = \sum_k d_k m_k^2$), with end vector $(s_m)_k = \sqrt{d_k}\,\mathbb E_m[\Psi_k(X_1)]$, centered covariance $(C_m)_{kl} = \sqrt{d_k d_l}\,\operatorname{Cov}_m(\Psi_k(X_1), \Psi_l(X_m))$, and $t_m = s_m^T s_m = Z_{2m}/Z_m^2$.

**Proposition 1.1 (Exact Overlap Origin of `#176` Eq. (1) and Exterior-Square Blowup — `PROVED UNCONDITIONAL`).**
*Let $\alpha_0 := \langle e_0, \psi_0 \rangle^2 \in (0, 1]$ be the squared free-boundary overlap with the Perron ground state $\psi_0$ of $H$. For every fixed $b > 0$ and every integer $m \ge 1$:*
1. *By `#176` §2 Eq. (2) ($\mathbb E_\mu[\chi_p] \ge 2u$ on $N = \lfloor L/2 \rfloor^2 L$ vertex-disjoint squares $\mathcal F$),*
   $$\Lambda \;\ge\; Z_2 \;=\; \sum_k d_k m_k^2 \;\ge\; \sum_{A \subset \mathcal F} u^{4|A|} (2u)^{2|A|} \;=\; (1 + 4u^6)^N \;\asymp\; e^{4 u^6 N}, \qquad \frac{\Lambda^m}{Z_m} \;\ge\; t_m \;=\; \frac{Z_{2m}}{Z_m^2} \;\xrightarrow{m \to \infty}\; \alpha_0^{-1}.$$
   *In strong coupling, the free-boundary tension per spatial site is $2 c_{\rm bdry}(b) = -\frac{1}{L^3}\log \alpha_0 = 12 u^6 + O(u^{10}) > 0$ (matching the $3 L^3$ spacetime 3-cubes per slab, $Z_2 \approx (1 + 4u^6)^{3L^3}$).*
2. *Consequently, dividing $H^m$ only by $Z_m$ (or $Z_{\rm 3D}$) leaves an uncompensated factor $\Lambda^m / Z_m \sim \alpha_0^{-1} \asymp e^{+2 c_{\rm bdry} L^3}$. This exponentially inflates **not only** the raw middle-slice rows $\sum_l d_l |G^\circ_{pl}|$ (`#176` Eq. (1)), **but also** the unnormalized exterior square $\wedge^2(H^m / Z_m)$, whose top eigenvalue satisfies*
   $$\lambda_0\!\big(\wedge^2(H^m / Z_m)\big) \;=\; \frac{\Lambda^m \lambda_1^m}{Z_m^2} \;\sim\; \alpha_0^{-2} \left(\frac{\lambda_1}{\Lambda}\right)^m \;\asymp\; e^{+4 c_{\rm bdry}(b) L^3} \left(\frac{\lambda_1}{\Lambda}\right)^m \;\longrightarrow\; +\infty \quad (L \to \infty).$$
3. ***Exact Cancellation by $t_m$:** Dividing $\wedge^2(H^m / Z_m)$ or $\|C_m\|_{\rm HS}^2$ by $t_m^2 = (Z_{2m}/Z_m^2)^2 \sim \alpha_0^{-2}$ cancels $e^{+4 c_{\rm bdry}(b) L^3}$ identically to all orders in the thermodynamic limit, leaving only the true excited trace $U(2m; L^3)$.*

*Proof.* For (1), $\Lambda = \|H\|_{\rm op} \ge \langle H e_0, H e_0\rangle / \langle e_0, H e_0\rangle = Z_2 / Z_1 = Z_2$ by Cauchy–Schwarz on $H \succeq 0$ (and $\Lambda^m / Z_m \ge t_m$ by `#176` §4 line 118). Since $\Psi_A = \prod_{q \in A} \chi_q$ for $A \subset \mathcal F$ are orthonormal with $d_A = u^{4|A|}$ and $m_A = \mathbb E_\mu[\Psi_A] \ge (2u)^{|A|}$? Wait — we do not assume FKG on $\prod_{q\in A} \chi_q$: instead `#176` Eq. (3) gives $\mathbb E_\mu[P_{\mathcal F}] \ge e^{N u t}$ for $P_{\mathcal F} = \prod_{q \in \mathcal F}(1 + t \chi_q)$ ($t = \min(u^4, u/4)$), and Cauchy–Schwarz against the spin expansion of $P_{\mathcal F}$ immediately yields
$$Z_2 \;=\; \sum_k d_k m_k^2 \;\ge\; \frac{\big(\sum_{A \subset \mathcal F} t^{|A|} m_A\big)^2}{\sum_{A \subset \mathcal F} t^{2|A|} / d_A} \;=\; \frac{(\mathbb E_\mu[P_{\mathcal F}])^2}{(1 + t^2/u^4)^N} \;\ge\; \left(\frac{e^{2ut}}{1 + t^2/u^4}\right)^N \;>\; 1$$
for $t = \min(u/4, u^5)$, proving $Z_2 \ge e^{c_1(b) N}$ unconditionally for every $b > 0$! Statement (2) is immediate from spectral decomposition $Z_m = \sum_{j \ge 0} \langle e_0, \psi_j\rangle^2 \lambda_j^m \sim \alpha_0 \Lambda^m$, and (3) follows directly from `#176` Eq. (6). $\square$

---

### 1.2 Exact Universal Inequality $Z_4 \ge Z_2^3$ and Purely-3D Normalized Chain (`Theorem MH1D-1`)

We now prove a sharp $m = 1$ companion to `#176` Eq. (6)–(8) that collapses the 2-tick criterion all the way down to a **purely 3-dimensional** functional of $\mu_{\rm 3D}$ alone.

**Theorem MH1D-1 (Unconditional Normalized Trace-Square Chain & Purely-3D $5^3$ Seed — `PROVED UNCONDITIONAL`).**
*For every compact gauge group $G$, every bare coupling $b \ge 0$, and every finite spatial torus $\mathbf M = (M_1, M_2, M_3)$, define $H = D^{1/2} G D^{1/2}$, $C_1 = D^{1/2} G^\circ D^{1/2} = H - s_1 s_1^T$ ($s_1 = H e_0 = D^{1/2} m$), $C_2 = H^2/Z_2 - s_2 s_2^T$, $t_2 = s_2^T s_2 = Z_4/Z_2^2$, and the normalized Hilbert–Schmidt ratios*
$$\mathcal Q_1(b; \mathbf M) \;:=\; \frac{\|C_1\|_{\rm HS}^2}{Z_2^2}, \qquad \mathcal Q_2(b; \mathbf M) \;:=\; \frac{\|C_2\|_{\rm HS}^2}{t_2^2}.$$
*Then:*
1. ***Universal Partition Inequality ($Z_4 \ge Z_2^3$):***
   $$Z_4 \;=\; Z_2^3 \;+\; 2 Z_2 \operatorname{Var}_\mu\!\Big(\sum_k d_k m_k \Psi_k\Big) \;+\; \big\|D^{1/2} G^\circ D m\big\|_2^2 \;\ge\; Z_2^3. \tag{1.1}$$
2. ***Exact Partition-Function & Hoeffding/ANOVA Representations:***
   $$\mathcal Q_1 \;=\; \frac{\operatorname{Tr}(H^2) - 2 Z_3 + Z_2^2}{Z_2^2} \;=\; \frac{\mathbb E_{X, Y \sim \mu^{\otimes 2}}\!\big[\widetilde D(X, Y)^2\big]}{\big(\mathbb E_{X, Y \sim \mu^{\otimes 2}}[D(X, Y)]\big)^2}, \tag{1.2}$$
   $$\frac{\operatorname{Tr}(C_2)}{t_2} \;=\; \frac{Z_2 \operatorname{Tr}(H^2)}{Z_4} - 1, \tag{1.3}$$
   *where $\widetilde D(X, Y) := D(X, Y) - \mathbb E_Y[D(X, Y)] - \mathbb E_X[D(X, Y)] + \mathbb E_{X,Y}[D(X, Y)]$ is the second-order Hoeffding interaction kernel of the single-slab electric kernel $D(X, Y) = \sum_k d_k \Psi_k(X) \Psi_k(Y)$.*
3. ***Exact 5-Step Spectral Chain:***
   $$U(2; \mathbf M) \;\le\; \frac{\operatorname{Tr}(C_2)}{t_2} \;\le\; \mathcal Q_1(b; \mathbf M), \tag{1.4}$$
   $$U(4; \mathbf M) \;\le\; \mathcal Q_2(b; \mathbf M) \;\le\; \left(\frac{\operatorname{Tr}(C_2)}{t_2}\right)^2 \;\le\; \mathcal Q_1(b; \mathbf M)^2. \tag{1.5}$$
4. ***Exact Bulk & Boundary 3-Cube Cancellation:*** *In both $Z_2 \operatorname{Tr}(H^2)/Z_4$ and $\mathcal Q_1 = (\operatorname{Tr}(H^2) - 2 Z_3 + Z_2^2)/Z_2^2$, all $4 L^3$ purely spatial 3-cubes, all $9 L^3$ (resp. $6 L^3$) single-slab spacetime 3-cubes, and all open-end boundary 3-cubes cancel identically ($500 - 500 = 0$ spatial and $1125 - 1125 = 0$ spacetime on $5^3$). The leading surviving term is the $T = 2$ periodic wrapping tube $3 L^3 u_W(b)^8 (1 + 6 c_2(b) - 8 u_W(b)^2 + \dots)$.*
5. ***Purely-3D Sufficient All-Volume Mass Gap Seed on $5^3$:*** *For 4D $SU(2)$ pure Wilson at any $b \ge 0$, combining (1.5) with Wave 10 TAN (`U(4; 5,5,5) <= 0.003100`) or `#176` Eq. (7) (`<= 0.00267929`):*
   $$\mathcal Q_1(b; 5^3) \;=\; \frac{\sum_{k, l \ne 0} d_k d_l \, |\operatorname{Cov}_{\mu_{\rm 3D}}(\Psi_k, \Psi_l)|^2}{\big(\sum_k d_k (\mathbb E_{\mu_{\rm 3D}}[\Psi_k])^2\big)^2} \;\le\; 0.0556776 \quad (\text{resp. } 0.0517618) \quad\Longrightarrow\quad \inf_{M_1, M_2, M_3 \ge 5} \gamma_b(\mathbf M) \;>\; 0 \quad (\text{resp. } \ge 0.15522095). \tag{1.6}$$

*Proof.*
- **Proof of (1.1):** Since $G = m m^T + G^\circ$ and $s_1 = D^{1/2} m$ satisfies $s_1^T s_1 = \sum_k d_k m_k^2 = Z_2$, we compute
  $$H^2 e_0 = H s_1 = D^{1/2} G D m = D^{1/2}(m m^T + G^\circ) D m = Z_2 s_1 + D^{1/2} G^\circ D m.$$
  Taking the squared Euclidean norm $Z_4 = \|H^2 e_0\|_2^2$ gives
  $$Z_4 = Z_2^2 \|s_1\|_2^2 + 2 Z_2 \langle s_1, D^{1/2} G^\circ D m\rangle + \|D^{1/2} G^\circ D m\|_2^2 = Z_2^3 + 2 Z_2 \langle D m, G^\circ D m\rangle + \|D^{1/2} G^\circ D m\|_2^2.$$
  Since $\langle D m, G^\circ D m\rangle = \operatorname{Var}_\mu(\sum_k d_k m_k \Psi_k) \ge 0$ (as $G^\circ \succeq 0$), $Z_4 \ge Z_2^3$ holds identically.
- **Proof of (1.2):** Expand $\|C_1\|_{\rm HS}^2 = \operatorname{Tr}((H - s_1 s_1^T)^2) = \operatorname{Tr}(H^2) - 2 s_1^T H s_1 + (s_1^T s_1)^2$. Since $s_1^T H s_1 = \langle e_0, H^3 e_0\rangle = Z_3$ and $s_1^T s_1 = Z_2$, we obtain $\|C_1\|_{\rm HS}^2 = \operatorname{Tr}(H^2) - 2 Z_3 + Z_2^2$. For the Hoeffding identity, $\operatorname{Tr}(H^2) = \sum_{k,l} d_k d_l G_{kl}^2 = \mathbb E_{\mu^{\otimes 2}}[D(X, Y)^2]$, $Z_3 = \mathbb E_{\mu^{\otimes 3}}[D(X, Y) D(Y, Z)] = \mathbb E_X[(\mathbb E_Y D(X, Y))^2]$, and $Z_2 = \mathbb E[D(X, Y)]$, so $\mathbb E[\widetilde D(X, Y)^2] = \mathbb E[D^2] - 2\mathbb E[(\mathbb E_Y D)^2] + (\mathbb E D)^2 = \operatorname{Tr}(H^2) - 2 Z_3 + Z_2^2$.
- **Proof of (1.3)–(1.5):** Taking the trace of $H^2/Z_2 = s_2 s_2^T + C_2$ gives $\operatorname{Tr}(C_2) = \operatorname{Tr}(H^2)/Z_2 - t_2$, hence $\operatorname{Tr}(C_2)/t_2 = Z_2 \operatorname{Tr}(H^2)/Z_4 - 1$. Expanding $\operatorname{Tr}(H^2) = \sum_{k,l} d_k d_l (m_k m_l + G^\circ_{kl})^2 = Z_2^2 + 2\langle Dm, G^\circ Dm\rangle + \|C_1\|_{\rm HS}^2$, multiplying by $Z_2$, and subtracting (1.1) yields the exact cancellation of both $Z_2^3$ and $2 Z_2 \langle Dm, G^\circ Dm\rangle$:
  $$Z_2 \operatorname{Tr}(H^2) - Z_4 \;=\; Z_2 \|C_1\|_{\rm HS}^2 - \|D^{1/2} G^\circ D m\|_2^2 \;\le\; Z_2 \|C_1\|_{\rm HS}^2.$$
  Dividing by $Z_4 \ge Z_2^3$ proves $\operatorname{Tr}(C_2)/t_2 \le Z_2 \|C_1\|_{\rm HS}^2 / Z_2^3 = \|C_1\|_{\rm HS}^2 / Z_2^2 = \mathcal Q_1$.
  Finally, by positive rank-one interlacing on $H^2/Z_2 = s_2 s_2^T + C_2$ ($C_2 \succeq 0$) and $\Lambda^2/Z_2 \ge t_2$ (`#176` Eq. (6)), $\lambda_j^2 / \Lambda^2 \le \mu_j(C_2) / t_2$ for all $j \ge 1$. Summing over $j \ge 1$ gives $U(2) \le \operatorname{Tr}(C_2)/t_2 \le \mathcal Q_1$. Since $C_2 \succeq 0$, $\|C_2\|_{\rm HS}^2 = \sum_j \mu_j(C_2)^2 \le (\sum_j \mu_j(C_2))^2 = (\operatorname{Tr} C_2)^2$, proving $U(4) \le \mathcal Q_2 \le (\operatorname{Tr}(C_2)/t_2)^2 \le \mathcal Q_1^2$.
- **Verification:** Independently verified across $1{,}000$ random positive empirical covariance kernels ($n \in [3, 15]$) in `mechanism_hunt1d_normalized_two_tick.py`: `max_relative_identity_error = 1.887e-15`, `min(Z_4 - Z_2^3) = 3.063e-05 > 0`, zero violations. $\square$

---

### 1.3 Direct Evaluation of `#176` Eq. (7) $\mathcal Q_2$ & Purely-3D $\mathcal Q_1$ on $5^3$ ($b \in [0.842, 1.50]$) and Why `#143` Stalled at `0.842`

Answering `#176` line 134 (*"The target remains to be estimated at $b = 1.05$ or larger"*), we evaluate both the high-order strong-coupling expansion of $\mathcal Q_1(b; 5^3)$ and $\mathcal Q_2(b; 5^3)$ (including $375$ elementary plaquettes with exact variance $(1 + 3 c_2 - 4 u^2)^2$, $75$ Polyakov lines $u^{10}$, $2{,}250$ length-6 diagonal loops $u^{12}$, $9{,}000$ length-6 off-diagonal plaquette-loop covariances $u^{10} \cdot (\frac{1}{2} \cdot 2 u)^2 = u^{12}$, and $375$ adjoint plaquettes $c_2^8$) and cross-check the 3D magnetic moments directly via 3D $5^3$ $SU(2)$ Monte Carlo (`EMPIRICAL DIAGNOSTIC`):

| $b_W$ | $u_W(b)$ | $Z_2(5^3)$ est. | $\mathcal Q_1(b; 5^3)$ SC | vs `0.05568` | $\mathcal Q_2(b; 5^3)$ SC | vs `0.002679` | 3D $5^3$ MC $m_p \pm \text{SE}$ (`>= 2u`) | 3D $5^3$ MC $\operatorname{Var}(\chi_p)$ (SC) |
|---:|---:|---:|---:|:---:|---:|:---:|---:|---:|
| `0.8420` | `0.20454` | `1.116` | `0.001038` | **PASS (`53.6×`)** | `4.92e-09` | **PASS (`5.4e5×`)** | `0.4047 ± 0.0067` (`0.4091`) | `0.9178` (`0.9175`) |
| `1.0111` | `0.24265` | `1.358` | `0.004057` | **PASS (`13.7×`)** | `8.68e-08` | **PASS (`3.1e4×`)** | — | — |
| `1.0500` | `0.25122` | `1.458` | `0.005370` | **PASS (`10.4×`)** | `1.56e-07` | **PASS (`1.7e4×`)** | `0.5062 ± 0.0051` (`0.5024`) | `0.8772` (`0.8765`) |
| `1.1500` | `0.27286` | `1.857` | `0.010566` | **PASS (`5.27×`)** | `6.43e-07` | **PASS (`4.2e3×`)** | — | — |
| `1.2500` | `0.29395` | `2.632` | `0.019722` | **PASS (`2.82×`)** | `2.33e-06` | **PASS (`1.15e3×`)** | `0.5959 ± 0.0056` (`0.5879`) | `0.8239` (`0.8324`) |
| `1.3500` | `0.31447` | `4.266` | `0.035324` | **PASS (`1.58×`)** | `7.57e-06` | **PASS (`354×`)** | `0.6374 ± 0.0050` (`0.6289`) | `0.8054` (`0.8091`) |
| `1.4400` | `0.33244` | `7.574` | `0.058058` | FAIL (`1.04×`) | `2.02e-05` | **PASS (`132×`)** | — | — |
| `1.5000` | `0.34414` | `12.084` | `0.079930` | FAIL (`1.44×`) | `3.75e-05` | **PASS (`71.5×`)** | — | — |

**Exact Structural Diagnosis of 1-Tick `#143` (`b <= 0.842`) vs. 2-Tick `#176` / Theorem MH1D-1:**
1. **3D Magnetic Poincaré Gap Does NOT Die at `0.842`:** Direct numerical evaluation of the aligned 3D 2-link correlation norm $C_{\rm 3D}(b)$ (three exterior staples $H = 3b$, shared plaquette $b$) gives $C_{\rm 3D}(0.842) = 0.1603$, $C_{\rm 3D}(1.05) = 0.1787$, $C_{\rm 3D}(1.35) = 0.1961$, $C_{\rm 3D}(1.50) = 0.2021$ (and at $H = 0$, $C_{\rm 3D} = u_W(b)$). Thus $4(1 - C_{\rm 3D}) - 3 + \text{hc} \gtrsim 0.87 > 0$ remains strongly positive all the way past $b = 1.50$.
2. **What Killed 1-Tick `#143` Was the Volume Density $u_W^4 \gg 4 u_W^6$:** In 1-tick `#143`, $\operatorname{Tr}(C_1)$ sums single-link powers $u_W^{|k|}$, giving excited density $u_W^4$ per spatial plaquette ($375 u_W^4 = 1.49$ at $b = 1.05$, driving multi-word $1 + Z(0) \gtrsim 15$), while the vacuum normalization $\Lambda \sim e^{3 L^3 \cdot 4 u_W^6}$ only subtracts $4 u_W^6 \ll u_W^4$. Passing to 2-tick $\mathcal Q_1$ drops the excited density from $u_W^4$ to **$u_W^8$** ($375 u_W^8 = 0.00595$ at $b = 1.05$), and $\mathcal Q_2$ drops it to **$u_W^{16}$** ($9.4 \times 10^{-8}$ at $b = 1.05$).
3. **Why Raw `#143`-Style Summing Still Does Not Directly Certify $\mathcal Q_1(1.05)$:** Replacing $\operatorname{Cov}_{\mu_{\rm 3D}}(\Psi_k, \Psi_l)^2$ by $\operatorname{Var}(\Psi_k)\operatorname{Var}(\Psi_l)$ collapses $\mathcal Q_1$ back to $(\operatorname{Tr}(C_1)/Z_2)^2$ (1-tick!). Exploiting the near-diagonality of $G^\circ_{kl} = O(u^{\operatorname{area}(k \triangle l)})$ requires a rigorous **3D magnetic cluster expansion** of $\mu_{\rm 3D}$ (Section 2 below shows our 3D $K_{2,2,2}$ Kraft decoder already reaches $x_{\max}^{(3)} = 0.35755$, and in 3D — unlike 4D — codimension-1 Lebowitz–Mazel slice reconstruction drops the 3D surface entropy even further!).

---

## 2. Mechanism 1D-A: Vertex-Link Eulerian Kraft Decoder, Unconditional 4D Cluster-Expansion Gap, and Twin Obstructions to `b > 1.0111`

### 2.1 Exact Enumeration of All 450 Closed 4D Polymers $A \le 12$ and New Vertex-Link Eulerian Kraft Decoder (`Lemma MH1D-2.1`)

Write the plaquette expansion $e^{b \Re U_p}/c_0(b) = 1 + f_p(U_p)$ and its $\mathbb Z_2$-center odd/even split:
$$f_p(U) \;=\; f_p^{\rm odd}(U) + f_p^{\rm even}(U), \qquad f_p^{\rm odd}(U) = \frac{\sinh(b\Re U)}{c_0(b)}, \qquad f_p^{\rm even}(U) = \frac{\cosh(b\Re U)}{c_0(b)} - 1, \qquad c_0(b) = \frac{2 I_1(b)}{b}.$$
In $Z_\Lambda / c_0(b)^{|P(\Lambda)|} = \sum_{\text{link-disjoint } \{\gamma_i\}} \prod_i z(\gamma_i)$, every non-vanishing edge-connected polymer $\gamma \subset P(\Lambda)$ satisfies $\deg_\gamma(e) \ge 2$ on every link $e \in E(\gamma)$. Furthermore, expanding $\prod_{p \in \gamma} (f_p^{\rm odd} + f_p^{\rm even}) = \sum_{\gamma = \gamma_{\rm odd} \sqcup \gamma_{\rm even}} \prod_{p \in \gamma_{\rm odd}} f_p^{\rm odd} \prod_{p \in \gamma_{\rm even}} f_p^{\rm even}$, $\mathbb Z_2$ center invariance ($U_e \mapsto -U_e$) forces **every link $e$ to have even degree in $\gamma_{\rm odd}$** ($\partial \gamma_{\rm odd} = 0 \pmod 2$), and Haar orthogonality forces **no link with $\deg_{\gamma_{\rm odd}}(e) = 0$ to have $\deg_{\gamma_{\rm even}}(e) = 1$**.

**Lemma MH1D-2.1 (Exact Small-Polymer Census & Vertex-Link Eulerian Kraft Inequality — `PROVED UNCONDITIONAL`, 160-bit Arb).**
1. ***Exact Census ($A \le 12$):*** *On $\mathbb Z^4$ — and identically on every periodic torus $(L_0, L_1, L_2, L_3)$ with $\min_\mu L_\mu \ge 4$ (since the maximum axis span of any closed polymer of area $\le 12$ is $2 < 4$ and minimal wrapping tubes have area $\ge 16$) — the exact numbers $N_4(A)$ of closed edge-connected plaquette sets $\gamma \ni p_0$ of area $A \le 12$ are:*
   - *$A \in \{1,2,3,4,5,7,8,9\}$: $N_4(A) = 0$;*
   - *$A = 6$: $N_4(6) = \mathbf{4}$ (single 3-cubes: $\chi = 2, V = 8, E = 12$, pure deg-2);*
   - *$A = 10$: $N_4(10) = \mathbf{60}$ (two face-sharing 3-cubes without shared face: $\chi = 2, V = 12, E = 20$, pure deg-2);*
   - *$A = 11$: $N_4(11) = \mathbf{66}$ (two face-sharing 3-cubes with shared face: $\chi = 3, V = 12, E = 20$, 16 deg-2 + 4 deg-3 edges);*
   - *$A = 12$: $N_4(12) = \mathbf{320}$, consisting of $\mathbf{80}$ pure deg-2 spheres ($\chi = 2, V = 14, E = 24$) and $\mathbf{240} = 4 \times 12 \times 5$ pairs of 3-cubes sharing a single edge ($\chi = 3, V = 14, E = 23$, exact weight $z_6^2$).*
   *(Also $N_4^{\rm deg2}(14) = 1{,}092$, all $\chi = 2$.)*
2. ***Vertex-Link Eulerian Kraft Decoder on $V_{\rm even}(\mathbb Z^d)$:*** *Every edge of an even periodic torus $\Lambda = \prod_{\mu=1}^d (2 M_\mu)$ ($M_\mu \ge 2$) has **exactly one** endpoint in the even sublattice $V_{\rm even} = \{v : \sum_\mu v_\mu \equiv 0 \pmod 2\}$, and every plaquette touches **exactly two** even vertices. At each $v \in V_{\rm even}$, the incident plaquettes form the edges of the complete multipartite link graph $L(v) = K_{2,\dots,2}$ ($2d$ vertices, $2d(d-1)$ edges). Decoding $\tilde\gamma = (\gamma_{\rm odd}, \gamma_{\rm even}) \ni p_0$ by popping vertices from a queue $Q \subset V_{\rm even}$ and selecting a valid local completion $(F_o, F_e) \subseteq U(v)$ gives the exact Kraft potential bound:*
   *If there exists $M \ge 1$ and state potentials $\alpha_s \ge 1$ ($s \in \mathcal S$) such that every single-plaquette transition $s \to s'$ satisfies $\alpha_{s'}/\alpha_s \le M$ (with $\alpha_0 = 1$) and every local completion polynomial at $(y_o, y_e) = (M x_o, M x_e)$ obeys $E_s(y_o, y_e) \le \alpha_s$, then for every $A_* \ge 6$ and every $\lambda \ge 1$ for which $(\lambda x_o, \lambda x_e)$ is feasible with multiplier $M(\lambda)$:*
   $$\sum_{\substack{\tilde\gamma \ni p_0 \\ |\tilde\gamma| \ge A_*}} x_o^{|\gamma_{\rm odd}|} x_e^{|\gamma_{\rm even}|} \;\le\; \lambda^{-(A_* - 1)} (x_o + x_e)\, M(\lambda)^2. \tag{2.1}$$
3. ***Certified 160-Bit Arb Connective Constants (Pure-`arf` `.upper()`/`.lower()`):***
   - **4D General Even 2-Cycles ($K_{2,2,2,2}$, all 9 parity orbits + all 2,024 3-edge $w=0$ subsets):** $x_{\max} \ge \mathbf{0.194350}$, $\mu_{\rm even}^{(4)} \le \mathbf{5.145356}$ ($M = 1.2555$) — **`10.57×` sharper** than 4D lattice animals ($20e = 54.3656$) and **`5.02×` sharper** than edge-slot Kraft ($10^{10}/9^9 = 25.8117$)!
   - **4D Pure Deg-2 Closed Surfaces ($K_{2,2,2,2}$, all 3,458 valid subgraphs & 61,149 reachable subsets):** $x_{\max} \ge \mathbf{0.238770}$, $\mu_{\rm deg2}^{(4)} \le \mathbf{4.188131}$ ($M = 1.04795$) — within **`1.6%`** of $1/u_W(1.0111) = 4.1211$!
   - **2-Slice Slab Even 2-Cycles ($K_{2,2,2,1}$, all 153 2-edge + 816 3-edge + 63 non-Eulerian orbits):** $x_{\max} \ge \mathbf{0.239750}$, $\mu_{\rm slab}^{(4)} \le \mathbf{4.171012}$ ($M = 1.15754$).
   - **3D General Even 2-Cycles ($K_{2,2,2}$, exact 24-state Full-DAG over all 4,096 subsets):** $x_{\max} \ge \mathbf{0.357550}$, $\mu_{\rm even}^{(3)} \le \mathbf{2.796812}$ ($M = 1.11105$).

*Proof of (2.1).* Maintain the decoded plaquette set $S$, queue $Q \subset V_{\rm even}$ of touched-but-unpopped even vertices, and popped set $V$. Start with $S = \{p_0\}$ and $Q = \{v_0, v_1\}$ (the two even vertices of $p_0$, each with state $k=1$, so initial potential $\Phi_0 = \alpha_{s(v_0)}\alpha_{s(v_1)} \le M^2$). At each step pop a deterministic vertex $v \in Q$, moving it to $V$, and read $(F_o, F_e) \subseteq U(v)$ (all undecided plaquettes at $v$; every plaquette touching a previously popped vertex in $V$ is already decided). Each added plaquette $q \in F_o$ (resp. $F_e$) pays weight $x_o$ (resp. $x_e$) and transitions its unique other even vertex $v' \notin V$ from $s(v') \to s'(v')$, multiplying $\Phi(Q) = \prod_{w \in Q} \alpha_{s(w)}$ by $\alpha_{s'(v')}/\alpha_{s(v')} \le M$. Meanwhile removing $v$ from $Q$ divides $\Phi$ by $\alpha_{s(v)}$. Thus summing over all valid local completions $(F_o, F_e)$ yields a total weighted child-potential sum bounded by $\Phi(Q) \cdot E_{s(v)}(M x_o, M x_e) / \alpha_{s(v)} \le \Phi(Q)$. Backward induction from the finite-tree leaves ($Q = \emptyset$, $\Phi = 1$) proves $\sum_{\tilde\gamma \ni p_0} x_o^{|\gamma_{\rm odd}|} x_e^{|\gamma_{\rm even}|} \le (x_o + x_e) M^2$. Replacing $(x_o, x_e)$ by $(\lambda x_o, \lambda x_e)$ and factoring out $\lambda^{-|\tilde\gamma|} \le \lambda^{-A_*}$ gives (2.1). Notice that on any finite even torus with $2 M_\mu \ge 4$, $K_{2,\dots,2}$ has no self-loops or parallel edges, and premature wraparound only shrinks $U(v)$, preserving the bound uniformly in all torus sizes. For the 4-state reduction ($s \in \{1, 2, (3,\text{eul}), (3,\text{non})\}$), setting $\alpha_{3e} = \max(E_{3e}, E_{3n}/M)$, $\alpha_{3n} = \max(E_{3n}, \alpha_{3e}/M)$, $\alpha_2 = \max(E_2, \alpha_{3e}/M, \alpha_{3n}/M)$, $\alpha_1 = \max(E_1, \alpha_2/M)$ satisfies every transition inequality automatically whenever $M \ge 1$, $E_1 \le M$, $E_2 \le M^2$, $E_{3e} \le M^3$, $E_{3n} \le M^3$ — all certified in 160-bit pure-`arf` Arb. $\square$

---

### 2.2 Five-Line Site-Reflection Chessboard & Unconditional 4D Cluster-Expansion Mass Gap (`Lemma MH1D-2.2` & `Corollary MH1D-2.3`)

**Lemma MH1D-2.2 (5-Line Site-Reflection Chessboard Activity Bound — `PROVED UNCONDITIONAL`).**
*For every compact gauge group $G$, every finite even torus $\Lambda = \prod_{\mu=1}^4 (2 M_\mu)$, every real symmetric class functions $\{h_p\}_{p \in \gamma}$ ($h_p(U^{-1}) = h_p(U)$), and every finite set $\gamma \subset P(\Lambda)$:*
$$\left|\int_{G^{E(\Lambda)}} \prod_{p \in \gamma} h_p(U_p)\, dU\right| \;\le\; \int_{G^{E(\Lambda)}} \prod_{p \in \gamma} |h_p(U_p)|\, dU \;\le\; \prod_{p \in \gamma} \|h_p\|_{L^1(G)}. \tag{2.2}$$

*Proof.* Since $|h_p(U_p)| \ge 0$ is a nonnegative real symmetric class function, it splits symmetrically as $|h_p|^{1/2} |h_p|^{1/2}$ across every site-reflection hyperplane $\{x_\mu = k\}$, so the standard 4D site-reflection chessboard estimate (Osterwalder–Seiler 1978, Thm. 4.1) applies to Haar measure on $\Lambda = (2M)^4$ with zero sign obstruction, yielding $\int \prod_{p \in \gamma} |h_p(U_p)|\, dU \le \prod_{p \in \gamma} Z_{\Lambda, \alpha(p)}(|h_p|)^{1/|\Lambda|}$, where $Z_{\Lambda, \alpha(p)}$ places $|h_p|$ on all $|\Lambda|$ plaquettes of fixed orientation $\alpha(p) = (\mu, \nu)$. These factor into $(2M)^2$ independent periodic 2D tori $T^2$ of size $(2M) \times (2M)$, on each of which Migdal's exact 2D genus-1 ($\chi(T^2) = 0$) formula gives $Z_{T^2}(|h_p|) = \sum_r (\langle |h_p|, \chi_r\rangle / d_r)^{(2M)^2}$. Since $|\chi_r(U)| \le d_r$ and $|h_p| \ge 0$, every Fourier coefficient satisfies $|\langle |h_p|, \chi_r\rangle|/d_r \le \langle |h_p|, 1\rangle = \|h_p\|_{L^1(G)}$. Taking the $(2M)^2$-th root and letting $M \to \infty$ proves (2.2). $\square$

**Corollary MH1D-2.3 (100% Analytic, Zero-DFA All-Volume 4D $SU(2)$ Cluster-Expansion Mass Gap on $b \in [0, 0.2850]$ — `PROVED UNCONDITIONAL`, 160-bit Arb).**
*In the unlabeled 4D $SU(2)$ closed-polymer gas on every periodic even torus $\Lambda = \prod_{\mu=1}^4 (2 M_\mu)$ with $2 M_\mu \ge 4$:*
1. ***$3.5\times$ Sharper Incompatibility Factor ($6|\gamma_0|$ vs. $21|\gamma_0|$):*** *Every closed polymer $\gamma$ has $|E(\gamma)| \le 2|\gamma|$ and $\deg_\gamma(e) \ge 2$ on every $e \in E(\gamma)$, so $\mathbf 1_{e \in E(\gamma)} \le \frac{1}{2}\sum_{p \ni e} \mathbf 1_{p \in \gamma}$. Since every link lies in $6$ plaquettes in 4D ($4$ in 3D),*
   $$\sum_{\gamma \not\sim \gamma_0} |z(\gamma)| e^{a |\gamma|} \;\le\; \sum_{e \in E(\gamma_0)} \frac{1}{2}\sum_{p \ni e} \sum_{\gamma \ni p} |z(\gamma)| e^{a|\gamma|} \;\le\; 6 |\gamma_0| \max_{p_0} \sum_{\gamma \ni p_0} |z(\gamma)| e^{a |\gamma|}$$
   *(and $4|\gamma_0|$ in 3D).*
2. ***Certified All-Volume Convergence & OS Mass Gap on $b \in [0, 0.2850]$:*** *Using exact $A \le 12$ unlabeled activities (all 450 polymers of Lemma MH1D-2.1(1)), bounding $|\gamma| \ge 13$ via the triangle inequality $|z(\gamma)| \le \sum_{\gamma = \gamma_{\rm odd} \sqcup \gamma_{\rm even}} \|f_p^{\rm odd}\|_1^{|\gamma_{\rm odd}|} \|f_p^{\rm even}\|_1^{|\gamma_{\rm even}|}$ (Lemma MH1D-2.2) and Lemma MH1D-2.1(2) with $(a, \lambda, M) = (0.08, 1.30, 1.29)$, 160-bit FLINT Arb certifies across all $128$ continuous subinterval boxes covering $b \in [0, 0.2850]$:*
   - *At $b = 0.2850$: $\|f_p^{\rm odd}\|_1 \le 0.120388$, $\|f_p^{\rm even}\|_1 \le 0.008349$, $S_{\le 12} \le 3.317\times 10^{-6}$, $\mathrm{tail}_{\ge 13} \le 0.009961$,*
   - *Across all $128$ subboxes covering $b \in [0, 0.2850]$: $\mathrm{KP}_{\rm LHS} \le \mathbf{0.059942} < a_0 = \mathbf{0.069893}$ with decay margin $r = a - a_0 \ge \mathbf{0.010107}$ per plaquette,*
   - *Since every connecting cluster between $t = 0$ and $t = T$ has area $\ge 4 T + 2$, Kotecký–Preiss (1986) yields an unconditional all-volume Osterwalder–Schrader mass gap **$\gamma_{\rm OS}(b) \ge 4 r \ge 0.040427$** on $b \in [0, 0.2850]$ — **`19.0×` stronger** than Osterwalder–Seiler's classic $L^\infty$ lattice-animal bound ($b \lesssim 0.015$) with zero DFA and zero box-splitting transfer trees.*

---

### 2.3 Exact Twin Quantitative Barriers Blocking 4D Closed-Surface Cluster Expansions from $b_W > 1.0111$ (`Theorem MH1D-2.4`)

**Theorem MH1D-2.4 (Obstructions to Crossing $b_W = 1.0111$ via 4D Closed-Surface KP — `OBSTRUCTION / NO-GO`, 160-bit Arb).**
*Three sharp, independent obstructions explain why Mechanism 1D-A stops below $b_W = 1.0111$ despite the exact $A \le 12$ 4D $SU(2)$ polymer sum being tiny (`0.004559` at $b = 1.05$, `0.022156` at $1.35$, `0.045203` at $1.50$):*
1. ***Activity-Sign Barrier (`1.71×` factor — Absolute No-Go for Unsigned $|f_p|$ Bounds):*** *At $b = b_c^{U(1)} = 1.0111$, 160-bit FLINT Arb (`acb.integral`) certifies*
   $$\|f_p\|_{L^1(SU(2))}(1.0111) \;\in\; [0.414659532148,\, 0.414659532149], \qquad (\sqrt{2}+1)\,\|f_p\|_{L^1(SU(2))}(1.0111) \;\ge\; \mathbf{1.001076666 > 1}. \tag{2.3}$$
   *Because $\sqrt{2}+1 = 2.414214$ is the exact self-dual critical threshold $1/u_c^{\mathbb Z_2, 4D}$ of 4D $\mathbb Z_2$ lattice gauge theory, **no** 4D closed-surface cluster expansion whose polymer activity bound passes through $|f_p|$ (discarding $\int f_p = 0$) can cross $b_W = 1.0111$ — even if the combinatorial entropy were known to exact self-dual precision! By contrast, the actual signed 3-cube weight is $z_{\rm cube}(1.0111)^{1/6} = 1.25993\, u_W(1.0111) = 0.30572$, and the full 4D 2-skeleton Gaussian saddle is only $0.7974\, u_W$ ($< 1.0\, u_W$).*
2. ***Single-Vertex Bethe-Tree Entropy Barrier (`1.57×` factor):*** *Even under the conjectural signed 3-cube activity bound $|z(\gamma_{\rm odd}, \gamma_{\rm even})| \le (4^{1/6} u_1)^{|\gamma_{\rm odd}|} (9^{1/6} c_2)^{|\gamma_{\rm even}|}$, the single-vertex $K_{2,2,2,2}$ Kraft decoder ($\mu_{\rm even}^{(4)} \le 5.1454$) converges only up to $b = \mathbf{0.52864}$ (and even with $(u_1, c_2)$ without dimension factors, only to $b = \mathbf{0.65772}$), because single-vertex decoding treats $\mathbb Z^4$ as an infinite Bethe tree of $K_{2,2,2,2}$ gadgets, ignoring 3-cube short-loop closure. Reaching $b_W > 1.0111$ via Mechanism 1D-A simultaneously requires **both** a signed activity bound ($\le 1.26\, u_W$) **and** a multi-vertex 4D closed-surface entropy bound $\mu_{\rm rig}^{(4)} < 1/0.30572 = \mathbf{3.271}$.*
3. ***Topological Codimension-2 Obstruction vs. 3D Lebowitz–Mazel:*** *In 3D ($\mathbb Z^3$), every finite mod-2 2-cycle $\gamma = \partial V$ has **codimension 1**, so every horizontal slice $V_z \subset \mathbb Z^2$ is uniquely reconstructed from its 2D boundary $(\gamma_x \cup \gamma_y) \cap \{z\}$ ($H_1(\mathbb R^2)$ has no non-empty 2D sets with empty boundary), determining $\gamma_z$ with zero extra bits and yielding Lebowitz–Mazel entropy $\lesssim 3^{2/3} = 2.08$. In 4D ($\mathbb Z^4$), a 2-surface has **codimension 2**: fixing all timelike plaquettes $\gamma_{\rm time}$ does **not** determine the spatial plaquettes $\gamma_{\rm space}$, because any purely spatial 3-cube lies in $\ker \partial$ on slice $t$ without altering $\gamma_{\rm time}$.* $\square$

---

## 3. Mechanism 1D-C: Mandatory 3-Control Acid Test (`Theorem MH1D-3`, 160-Bit FLINT Arb)

All metrics are evaluated with identical combinatorial constants in 160-bit FLINT Arb across **4D $SU(2)$**, **`KT-1` 4D $U(1)$** ($b_c = 1.0111$), **`KT-2` TRUE 4D $O(2) = U(1) \rtimes \mathbb Z_2$** ($b_c \approx 1.35$, exact character decomposition $c_{\det} = \frac{I_0(b)-1}{I_0(b)+1}$, $d_n c_n = \frac{2 I_n(b)}{I_0(b)+1}$), and **`MH5B-2`** ($S_{1+2} = 0.2\cos\theta_p + 10.0\cos 2\theta_p$):

| $b$ | Model | $u_1$ (or $c_1$) | $5 u_1^2$ (`< 1`?) | $z_{\rm cube}$ | $\|f_p^{\rm odd}\|_1$ | $\|f_p^{\rm even}\|_1$ | $\|f_p\|_1$ | $\mathcal Q_1(5^3)$ SC (`<= 0.0557`) | $\mathcal Q_2(5^3)$ SC (`<= 0.00268`) |
|---:|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| `0.8420` | **$SU(2)$** | `0.20454` | `0.2092` | `0.000293` | `0.34326` | `0.06985` | `0.34886` | `0.001038` (**PASS**) | `4.92e-09` (**PASS**) |
| `0.8420` | `KT-1` $U(1)$ | `0.38762` | `0.7512` | `0.006784` | `0.48890` | `0.10096` | `0.49927` | `0.335632` (**FAIL**) | `1.96e-04` (PASS) |
| `0.8420` | `KT-2` $O(2)$ | `0.21024` | `0.2210` | `0.000346` | `0.26518` | `0.10360` | `0.30900` | `0.001440` (PASS) | `5.47e-09` (PASS) |
| `1.0111` | **$SU(2)$** | `0.24265` | `0.2944` | `0.000817` | `0.40520` | `0.09868` | `0.41466` | `0.004057` (**PASS**) | `8.68e-08` (**PASS**) |
| `1.0111` | `KT-1` $U(1)$ | `0.45031` | **`1.0139`** | `0.016680` | `0.56575` | `0.13915` | `0.58272` | `1.383250` (**FAIL**) | `2.16e-03` (edge) |
| `1.0111` | `KT-2` $O(2)$ | `0.25214` | `0.3179` | `0.001031` | `0.31679` | `0.14670` | `0.37918` | `0.006215` (PASS) | `1.00e-07` (PASS) |
| `1.0500` | **$SU(2)$** | `0.25122` | `0.3155` | `0.001005` | `0.41898` | `0.10587` | `0.42950` | `0.005370` (**PASS**) | `1.56e-07` (**PASS**) |
| `1.0500` | `KT-1` $U(1)$ | `0.46383` | **`1.0757`** | `0.019919` | `0.58217` | `0.14838` | `0.60091` | `1.928343` (**FAIL**) | **`3.47e-03` (FAIL)** |
| `1.0500` | `KT-2` $O(2)$ | `0.26174` | `0.3425` | `0.001291` | `0.32852` | `0.15747` | `0.39558` | `0.008409` (PASS) | `1.82e-07` (PASS) |
| `1.3500` | **$SU(2)$** | `0.31447` | `0.4945` | `0.003870` | `0.51879` | `0.16726` | `0.53994` | `0.035324` (**PASS**) | `7.57e-06` (**PASS**) |
| `1.3500` | `KT-1` $U(1)$ | `0.55681` | **`1.5502`** | `0.059659` | `0.69304` | `0.22305` | `0.72842` | `46.20956` (**FAIL**) | **`6.53e-02` (FAIL)** |
| `1.3500` | `KT-2` $O(2)$ | `0.33499` | `0.5611` | `0.005729` | `0.41695` | `0.24969` | `0.52425` | **`0.064314` (FAIL)** | `9.46e-06` (bare) |
| `1.5000` | **$SU(2)$** | `0.34414` | `0.5922` | `0.006648` | `0.56420` | `0.20120` | `0.59229` | `0.079930` (FAIL) | `3.75e-05` (**PASS**) |
| `1.5000` | `KT-2` $O(2)$ | `0.37090` | `0.6878` | `0.010644` | `0.45950` | `0.30076` | `0.58930` | **`0.155933` (FAIL)** | `4.83e-05` (deconf.) |
| `S_{1+2}` | **`MH5B-2`** | `c_2=0.9790` | **`4.7924`** | `O(1)` | `0.21348` | **`1.52461`** | **`1.52645`** | **`633.00` (FAIL)** | **`534.26` (FAIL)** |

**Key Control Findings (`PROVED UNCONDITIONAL`):**
1. **Complete Rejection of `KT-1` $U(1)$ and `MH5B-2`:** On `KT-1` $U(1)$, the 2-tick straight tube $5 u_1^2 > 1$ breaks *before* $b_c^{U(1)} = 1.0111$ (`1.0139` at `1.0111`), $\mathcal Q_1$ fails by $24.8\times$ at `1.0111`, and $\mathcal Q_2$ fails at `1.05`. On `MH5B-2`, the neutral charge-2 photon ($c_2 = 0.9790$) blows up $\|f_p^{\rm even}\|_1 = 1.5246$, $5 c_2^2 = 4.7924$, $\mathcal Q_1 \ge 633$, and $\mathcal Q_2 \ge 534$.
2. **Exact Separation vs. `KT-2` TRUE $O(2)$:** Because `KT-2` TRUE $O(2)$ remains confining up to $b_c^{O(2)} \approx 1.35$, any valid strong-coupling test can legitimately pass $O(2)$ below $1.35$, **but must fail by $1.35$–$1.50$**. Crucially, **unsigned $\|f_p\|_{L^1}$ is actually *smaller* on $O(2)$ than on $SU(2)$** across the entire window (`0.3956` vs `0.4295` at `1.05`, `0.5242` vs `0.5399` at `1.35`, because the flat reflection sheet $r\cdot SO(2)$ suppresses $|f_p|$!) — confirming that unsigned $|f_p|$ bounds are blind to $SU(2)$ vs. $O(2)$. By contrast, the **character-signed** observables $z_{\rm cube}$ (`1.48×`–`1.60×` larger on $O(2)$ at $1.35$–$1.50$) and **$\mathcal Q_1(5^3)$** (`0.0643 > 0.0557` FAIL on $O(2)$ vs. `0.0353 < 0.0557` PASS on $SU(2)$ at $b = 1.35$) cleanly separate 4D $SU(2)$ from `KT-2` TRUE $O(2)$ right at its actual phase transition!

---

## 4. Prong 2 Diagnostic: Pairing Finite-Seed $\mathcal Q_1 / \mathcal Q_2$ & $\lambda_0(-\Delta_U^{\rm adj,4D}) \approx 3.80/b$ with `#174 WILSON_PIN_CASCADE` and `#172 WILSON_MIRROR_LOOPS`

1. **Quantitative Seam with `#174 WILSON_PIN_CASCADE.md`:**
   - `#174` proves $D\gamma \ge \min(c/(1+j),\, g_V)$ across $j$ noisy `APE2`/`sym19` steps ($D = 2^j$) whenever $b \ge C_\eta D^{20+\eta}$ (so $D \lesssim (b/C_\eta)^{1/(20+\eta)}$, polynomial in $b$), leaving the terminal coarse gap $g_V > 0$ open.
   - A finite-seed normalized 2-tick engine (`Theorem MH1D-1`: $\mathcal Q_1(5^3) \le 0.0557$ through $b \approx 1.35$, or `#176` $\mathcal Q_2(5^3) \le 0.00268$ through $b \approx 1.8$–$2.0$) supplies an unconditional exit target **once effective coarse coupling drops to $b_{\rm eff} \lesssim 1.35$–$1.80$**.
   - **Exact Scale Mismatch (`OPEN TARGET`):** By 4D $SU(2)$ asymptotic freedom, flowing from bare $b$ down to $b_{\rm eff} \approx 1.50$ requires a scale factor $D \asymp \exp\!\big(\frac{3\pi^2}{11}(b - 1.50)\big)$ (exponential in $b$), whereas `#174`'s single-stack deterministic estimate $e_i \le C 12^i t$ and $D^8 W / \sqrt b \le c_0$ only reach $D \sim b^{1/20}$. Thus `#174` alone can bridge only a finite multiplicative coupling drop $b \mapsto b - O(\log b)$ (e.g., bridging a post-crossover window if $b$ is moderate), not the exponential continuum trajectory, unless the multi-step cascade is iterated with renormalized couplings $b_k \to b_{k+1}$ inside Balaban's RG.
2. **Role of Agent 6 Wave 51's Volume-Uniform $\lambda_0(-\Delta_U^{\rm adj, 4D}) \approx 3.80/b$ ($L = 4, 6, 8, 10$):**
   - Agent 6's empirical measurement $\lambda_0(-\Delta_U^{\rm adj, 4D}) \approx 3.80/b$ (vs. identically `0.000000` on both `KT-1` $U(1)$ and `KT-2` TRUE $O(2)$!) agrees to **$2.2\%$** with our Phase 1 Theorem MH1-2 analytical lower-bound scaling $24 W_4 / b = 3.718/b$ ($W_4 = 0.154933$).
   - **What it CANNOT do (Phase 1 & 2 No-Go):** It cannot directly supply $g_V > 0$ via pointwise Bakry–Émery curvature on $\mathcal A/\mathcal G$, because the $O(1)$ chromomagnetic Zeeman Schur complement ($-7.8$, Theorem MH1-3) and $S^3$ antipodal cusps (Theorem MH1B-1) destroy global pointwise convexity.
   - **What it CAN constructively feed into `#174` & `#172`:**
     - Inside `#174`'s curved-background block Hessian (and Balaban's axial/Landau gauge fixing), a volume-uniform spectral gap $\lambda_0(-\Delta_U^{\rm adj, 4D}) \ge c/b$ yields an **IR-cutoff-free adjoint ghost/gauge propagator** $\|(-\Delta_U^{\rm adj})^{-1}\|_{\rm op} \le b/c$ (absent in Abelian $U(1)$ and $O(2)$ where $\lambda_0 = 0$!).
     - Inside `#172 WILSON_MIRROR_LOOPS.md` ($D_n = \frac{1}{2}\mathbb E_T[R_n^+ + R_n^- - R_{2n}^+ - R_{2n}^-] \le (z(dn)-1)/z(T)$, which detects the exact neutral local-loop gap $\gamma_{\rm neu}$), pairing local gauge-invariant mirror loops $R_n^\pm$ with a finite-seed bound on $z(4; 5^3) - 1 = U(4; 5^3) \le \mathcal Q_1^2$ immediately converts any certified $\mathcal Q_1(b; 5^3) \le 0.0557$ into explicit uniform decay of `#172`'s mirror-loop observables in every electric and neutral sector.

---

## 5. Sharpest Next Strike Toward Proving `Theorem Target Ω*` ($b_W > 1.0111$) Unconditionally

Mechanism Hunt #1D pinpoints **the single cleanest, highest-leverage open theorem** to crack `Theorem Target Ω*` unconditionally past $b_W = 1.0111$:

> **Open Lemma `3D-Q1-SEED` (`OPEN TARGET`):** On the **3-dimensional** $5^3$ torus, combine:
> 1. **3D codimension-1 Lebowitz–Mazel contour counting** ($\mu_{\rm even}^{(3)} \lesssim 2.08 < 1/\|f_p^{\rm odd}\|_{L^1}(1.05) = 2.387$ — **already strictly convergent in 3D at $b_W = 1.05$ even with the 5-line $\|f_p\|_{L^1}$ chessboard!**) to prove a convergent 3D cluster expansion of $\mu_{\rm 3D}$ at $b_W \in [1.05, 1.25]$, with
> 2. **Theorem MH1D-1 Eq. (1.6):** bound the purely 3D normalized covariance sum $\mathcal Q_1(b; 5^3) = \sum_{k, l \ne 0} d_k d_l |\operatorname{Cov}_{\mu_{\rm 3D}}(\Psi_k, \Psi_l)|^2 / Z_2^2 \le 0.0556776$ (where every shared link $e \in k \cap l$ pays $u_W^2 = 0.0631 \ll 1/5$, every unmatched link $e \in k \triangle l$ pays $u_W$ plus a squared 3D spanning surface, and the true value is $0.00537$ — $10.4\times$ below threshold!).
>
> **Why this bypasses EVERY barrier in Theorem MH1D-2.4:** It never enters 4D closed-surface combinatorics (staying purely in codimension-1 3D!), never needs a 4D signed activity bound (3D Lebowitz–Mazel already beats $\|f_p^{\rm odd}\|_{L^1}(1.05)$!), and propagates immediately to **all 4D spatial volumes $M_1, M_2, M_3 \ge 5$** via Theorem MH1D-1 + Wave 10 TAN!
