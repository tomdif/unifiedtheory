# Family 215 ($O(3)/O(4)$) Mass-Gap Mechanism Extraction for the Wilson Swarm

31 December 2026 · Technical extraction from `openai/math` snapshot `a2bbc6fd` · [Swarm status](WILSON_SWARM_STATUS.md) · [Phase-moment audit](WILSON_PHASE_MOMENT_AUDIT.md) · [External YM bridge](external/yang_mills/ThreeReadingsBridge.lean)

**Scope and verification status.** In `openai/math` (`lean/docs/215.md`), only exponential spin-correlation decay on finite free subgraphs for classical 2D $O(n)$ ($n \ge 3$) is formalized in Lean (`ClassicalON.lean`). The two continuum/asymptotic manuscripts examined here — *The canonical massive continuum limit of the two-dimensional $O(3)$ model* (Oct 4, 2026, 122 pp.) and *Exact mass asymptotics for the two-dimensional $O(4)$ lattice model* (Oct 5, 2026, 109 pp.) — are unformalized research manuscripts. Below we extract their core architectural mechanisms, identify what transfers to 4D $SU(2)$ Wilson lattice gauge theory, and isolate the exact structural obstructions that do **not** transfer.

---

## 1. How Family 215 Defeats the Asymptotically Free Volume Wall

In `massive-continuum-o3.pdf` (§1.4, §§2–8), the authors face the two-dimensional prototype of the exact weak-coupling / large-volume wall recorded in [WILSON_SWARM_STATUS.md](WILSON_SWARM_STATUS.md): controlling a finite physical-scale doubling inequality along $\beta \to \infty$ without losing exponentially in spatial volume. Their proof succeeds through **four coupled ingredients**:

1. **Strict saving in the preliminary mixing length (Proposition 2.1, §2).**
   Rather than proving the sharp asymptotic correlation length directly, they prove a rough, boundary-uniform upper bound on the mixing length:
   $$X(b) = C \exp((4\pi - \eta) b), \qquad \eta > 0,$$
   uniform over all weakened/deleted bonds $0 \le \beta_e \le b$. The strict saving $\eta > 0$ below the naive $4\pi$ exponent comes from bounding the **pinned-square stiffness matrix** $H_Q(F, G)$ (Eq. 2.6) via Ward rotation identities (Eq. 2.10) and harvesting a strict one-site transverse fluctuation saving on the first coarse tile (§2.3).
   This already gives the 2D doubling inequality (Eq. 2.3):
   $$0 \le 4 \log Z_b(n, w) - \log Z_b(2n, 2w) \le C(1+b+n+w)^p e^{-c \min(n,w)/X(b)}$$
   — the exact 2D analogue of our 4D sufficient target `16 log Z(N) - log Z(2N) ≤ 0.24729` ([WILSON_COUPLED_CORNERS.md](WILSON_COUPLED_CORNERS.md)) and `log Z(N) - log Z(2N)/16 ≤ 1/1500` ([WilsonThermalCubeGap.lean](UnifiedTheory/Clay/YangMills/WilsonThermalCubeGap.lean)).

2. **Almost-dimension-$d$ RG error contraction (§5).**
   After extracting the marginal kinetic coupling and its low-order corrections on each exact block-averaging step (factor $L$), spatial inversion and tangent reflection cancel the next spatial cross term, yielding per-step remainder contraction $L^{-(2-\upsilon)}$ with $\upsilon > 0$ arbitrarily small.

3. **Integrated comparison with energy-reserve filling (§7).**
   Instead of controlling rare large-gradient regions pointwise, they replace rough regions by small-gradient configurations while retaining the complete positive density, paying the filling entropy out of the original gradient energy via chessboard estimates. Crucially, this comparison loses **only a coarse volume factor** $M^2$ (not exponential in $M^2$).

4. **The exponent race that closes the continuum limit (§1.4, §8).**
   At reference depth $K$ along $\beta_K = H + \frac{\log L}{2\pi} K + O(\log K)$, the preliminary mixing length in physical units is
   $$a_K X(\beta_K) = L^{(1 - \eta/(2\pi)) K + o(K)}.$$
   Matching effective densities across a physical box of side $M$ costs $C_H M^2 L^{-(2-\upsilon)K}$. Choosing $M$ slightly larger than $a_K X(\beta_K)$ yields
   $$M^2 L^{-(2-\upsilon)K} \approx L^{(2 - \eta/\pi - (2-\upsilon)) K} = L^{-(\eta/\pi - \upsilon) K} \longrightarrow 0$$
   whenever $\upsilon < \eta/\pi$. Thus **one** fixed reference depth $K$ locks in a successful physical square whose finite-box doubling criterion transfers to **every** finer cutoff $N > K$.

---

## 2. What Transfers Directly to 4D $SU(2)$ Yang–Mills (`wilson_swarm`)

Translating the exponent race to four dimensions ($d = 4$, one-loop beta function $\beta_N \approx \frac{11}{6\pi^2} \log(L^N)$ for $SU(2)$ with $S = \frac{1}{2}\operatorname{Tr} U_p$):

* **Target 4D exponent race.** In 4D, an integrated volume comparison over a physical 4-box of side $M$ loses a factor $M^4$. If exact non-Abelian blocking attains almost-dimension-four remainder contraction $L^{-(4-\upsilon)}$ per step, then **any** preliminary gauge-invariant mixing length $X_{\mathrm{YM}}(\beta)$ strictly beating the naive scaling rate $a_K^{-1} = L^K$ at fixed physical units — i.e. $a_K X_{\mathrm{YM}}(\beta_K) \le L^{(1 - \delta)K}$ for **any** fixed $\delta > 0$ — allows choosing $M \gg a_K X_{\mathrm{YM}}(\beta_K)$ while keeping $M^4 L^{-(4-\upsilon)K} \to 0$ (for $\upsilon < 4\delta$).
* **Concrete swarm implication.** You do **not** need a sharp mass-gap constant at weak coupling to activate [WilsonThermalCubeGap.lean](UnifiedTheory/Clay/YangMills/WilsonThermalCubeGap.lean) (`16 log Z(N) - log Z(2N) ≤ 1/1500` or `0.24729`):
  - **Step A (Stiffness-saving probe):** Formulate the 4D gauge-covariant analogue of the pinned-box stiffness $H_Q(F, G)$ (Eq. 2.6) using local $SU(2)$ gauge-current Ward identities on a pinned 4-cube $Q(S)$, testing whether a single-plaquette / single-cell transverse fluctuation yields a strict saving $\delta > 0$ below the naive perturbative correlation-length exponent.
  - **Step B (Three-reading bridge ready):** Once *any* fixed physical box achieves a uniform contraction $q < 1$ on the unselected extraction, the newly compiled Lean 4.32 bridge [ThreeReadingsBridge.lean](external/yang_mills/ThreeReadingsBridge.lean) transfers the unselected three-reading loss bound directly into the selected phase's one-time heat contraction without requiring pointwise density control of the ground projection.

---

## 3. Exact Structural Obstructions That Do *Not* Transfer

From `exact-mass-o4.pdf` (§2) and `massive-continuum-o3.pdf` (§2.4–2.5), three key steps fail to carry over directly to 4D $SU(2)$ Yang–Mills:

1. **No FKG / Ginibre sector domination.** In `exact-mass-o4.pdf` Proposition 2.2, decomposing $S^3$ spins into two conditional plane rotators `(cos α cos θ, cos α sin θ, sin α cos φ, sin α sin φ)` proves FKG association of $\alpha$ and bounds every even monomial covariance by $C G^2$ and every odd monomial by $C G$, proving that a single spin two-point function sees the **full** transfer gap (Proposition 2.3). In 4D $SU(2)$ Wilson theory, plaquette actions are quartic in link variables and lack positive-association / GKS inequalities across color components; this is precisely why `wilson_swarm` relies on reflection positivity, log-convexity ([WilsonReflectedExtension.lean](UnifiedTheory/Clay/YangMills/WilsonReflectedExtension.lean)), and total-family three-reading bounds ([WilsonThreeReadings.lean](UnifiedTheory/Clay/YangMills/WilsonThreeReadings.lean)).
2. **No integrable Brownian / Bethe-ansatz comparison regulator.** `exact-mass-o4.pdf` §§4–6 matches $O(4)$ to an integrable 1+1D Brownian $U(2)$ contact Hamiltonian to extract the exact prefactor $32 e^{\pi/4 - 1/2}$. Pure 4D Yang–Mills has no known integrable auxiliary lattice regulator.
3. **Time-seam parity twist vs. center-flux twist.** `exact-mass-o4.pdf` §1.3 & §11 isolates the odd sector via a minus-center time twist (`Z_+ - Z_-`), closely paralleling our `Twisted/` flux-sector program and [WILSON_RAY_STAGGER.md](WILSON_RAY_STAGGER.md). However, in 4D $SU(2)$ Yang–Mills the lowest glueball is center-**neutral** (even under $\mathbb{Z}_2$ center flips), so center-twisted traces bound electric-flux sectors rather than automatically dominating the neutral scalar glueball sector — which is why [WILSON_PHASE_MOMENT_AUDIT.md](WILSON_PHASE_MOMENT_AUDIT.md) and [ThreeReadingsBridge.lean](external/yang_mills/ThreeReadingsBridge.lean) target the **uncentered full-family three-reading inequality** instead.

---

## 4. Parallel Contradiction Angle: Family 282 + Family 290

Independent of constructive blocking, two other `openai/math` mathematical-physics families suggest a **proof-by-contradiction** test on the already-constructed `YM` Wightman phases ([Constructed.lean](external/yang_mills/Constructed.lean)):

* **Family 282** (*From scale symmetry to local conformal symmetry in 4D QFT*) proves that under bounded-local-net, finite scaling multiplicity, and local dilatation-current Ward-identity hypotheses, 4D scale invariance implies a conserved traceless improved stress tensor.
* **Family 290** (*Relative bicentralizers and modular spectral recovery*) recovers shrinking modular spectral bands on uniformly bounded algebra elements for Type III$_1$ factors.
* **Concrete test for `wilson_swarm`:** Compare the stress-tensor spectra drafts in `wilson_swarm/results/` against Family 282's hypotheses. If a hypothetical gapless phase of the accepted `YM` construction (`YM.Spec.Final`, which already carries a conserved `Stress S` and `StressLaws` in `YM/Spec/Closed.lean`) forced an infrared scale-invariant scaling limit, checking whether the non-vanishing lattice trace anomaly obstructs a traceless improvement gives a distinct falsification/exclusion track.
