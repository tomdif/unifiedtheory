# Gauge-selection and alpha gates: decisive tests (2026-10-25)

Two tests that could change the program's standing, instead of more domain theory.

## 1. Does the framework derive SU(3)xSU(2)xU(1)?

**Verdict: no, and the stated premises cannot.**

1. **The causal order alone selects nothing.**
   [`Audit/CausalOrderGaugeUniversality.lean`](UnifiedTheory/Audit/CausalOrderGaugeUniversality.lean)
   proves that on any partial order containing a causal diamond, link variables realise
   *every element of every group* as a diamond holonomy
   (`every_element_is_diamond_holonomy`, `order_does_not_select_group`). The proof uses only
   the standard axioms. This closes the
   holonomy route left open in `LayerA/GaugeSelection.lean`: link combinatorics cannot
   constrain G.
2. **"Minimal chiral anomaly-free" does not select the SM.**
   [`gauge_minimal_chiral_search.py`](gauge_minimal_chiral_search.py) →
   `gauge_minimal_chiral_search.json`. It scans U(1), SU(2..6), all their pairs, ±U(1), with reps
   1/F/F̄/Λ², integer charges. It imposes all perturbative anomalies, the Witten anomaly,
   strict chirality (no gauge-invariant bilinear) and nontrivial action of every factor:

   | gauge group | min. Weyl fermions | witness |
   |---|---|---|
   | U(1) | **5** | q = −10, −4, −2, 7, 9 (Lean-checked) |
   | SU(2)×U(1), SU(3)×U(1), SU(2)×SU(4) | 12 | e.g. (2,6) of SU(2)×SU(4) |
   | SU(2)×SU(2)×U(1) | 13 | |
   | **SU(3)×SU(2)(×U(1))** | **14** | (3,1)+(3,1)+(1,2)+(3̄,2), no U(1) needed |
   | SU(5), SU(4)×U(1) | 15 | 10̄+5 (Georgi–Glashow) |

   The SM (15 per generation) is not minimal overall, nor minimal for its own group, and
   it ties SU(5). `SMUniqueness` / `ColorGroupForced` / `GaugeGroupDerived` are correct
   *inside their templates*. The SM follows from the inputs that build those templates:
   exactly two simple factors plus U(1), an SM-shaped multiplet set, and the bound
   "≤ 15", which is the SM's own count. Those inputs are not derived from the causal order.

**What a real derivation would need:** a principle beyond the causal order and minimality
that excludes the U(1) and 12- and 14-fermion theories above. Examples are a requirement of
electric-charge quantization with an unbroken U(1)_em, asymptotic freedom of colour plus a
Higgs mechanism, or a specific Clifford/octonion matter structure. That principle is the
actual open problem.

**Tested 2026-11-09** ([attack note](PHYSICS_GAPS_ATTACK_2026-11-09.md)). A pre-stated
"Higgs phase with a photon, vectorlike spectrum, asymptotically free colour" principle
fails: 13- and 14-fermion theories pass. A post-hoc sharpening to renormalizable Yukawa
masses still admits a unique 14-fermion two-colour theory. The SM is the unique minimum
only once three or more colours are also required. Three inputs, none derived.
`LayerA/SMMinimalHiggsPhase.lean` proves this with no multiplet template, no bound on
the count, and any colour group without 1- or 2-dimensional representations: at least 15
Weyl fermions, and 15 forces colour dimension 3 and the SM hypercharge ratios. The bound
is attained by SU(3) colour and also by SO(3) colour with vector quarks, so counting
does not separate those two. Requiring quarks in a complex colour representation removes
both the SO(3) twin and the two-colour theory and leaves the SU(3) triplet; alternatively
SO(3) colour loses asymptotic freedom with two or more generations.

## 2. Can the 2.1×10⁻⁵ correction to α(0) = ln(5/3)/70 be derived?

**Verdict: not inside the framework. Its own coupling story is falsified one step earlier.**

The framework's dynamical claims are:
- all couplings start equal at the discreteness scale (`CouplingUnification`),
- sin²θ_W = 3/8 there,
- g² = 1 (`FineStructure`) or α_U = 3/(32π) (`AlphaGUT`),
- SM matter content.

[`unification_running_test.py`](unification_running_test.py) →
`unification_running_test.json` runs the 2-loop SM gauge RGEs (top Yukawa included) and
fits nothing:

| boundary | result |
|---|---|
| g²=1 at M_P (or reduced M_P) | α₃ Landau pole at 4×10¹⁴ (8×10¹³) GeV |
| α_U=3/(32π) at M_P (or reduced) | α₃ Landau pole at 3.6×10⁶ (7×10⁵) GeV |
| free scale, α₁=α₂ meet | M = 1.1×10¹³ GeV; α₃ misses by Δ(1/α) = 4.9 (≈ 76σ in α_s) |
| free M and α_U, fitted to α_s and α_em | sin²θ_W(M_Z) = 0.2106 vs 0.23122 measured |

So no unification scale reproduces the M_Z couplings with SM content. This is the known
non-SUSY non-unification, which here applies to the framework's own stated boundary
conditions. Since α(0) in the framework would come from this running, the
ln(5/3)/70 hit has no dynamical origin to correct. Any proposed "correction" would be
another look-elsewhere fit (`ALPHA_GATE.md`, p_global ≈ 0.006–0.23). The gate is closed
as **FALSIFIED-BY-DEFAULT**, as `ALPHA_GATE.md` specified.

**Sign bug found.** `LayerA/FineStructure.lean:73` defines
`inv_alpha_2_MZ := 4π + 19·39/(12π) ≈ 32.2` and reports "matches experiment to ~9%". SU(2)
is asymptotically free, so running down from M_P *subtracts*: 4π − 19.66 ≈ −7.1, which is
nonperturbative. `inv_alpha_2_MZ_pos` ("no Landau pole") proves positivity of the
mis-signed expression. It compiles but does not establish the physical claim.

**Fixed 2026-11-09.** `inv_alpha_2_MZ` now has the correct sign, `inv_alpha_2_MZ_pos` is
replaced by `inv_alpha_2_MZ_neg`, and `inv_alpha_2_run_pole` / `inv_alpha_2_pole_before_MZ`
place the one-loop pole at 48π²/19 ≈ 24.9 of the 39 e-foldings. No downstream module
referenced the changed names.

### Scale-independent obstruction and remaining sign repair (2026-11-10)

[GaugeUnificationObstruction.lean](UnifiedTheory/LayerA/GaugeUnificationObstruction.lean)
proves an exact obstruction for **every** common boundary value and scale under the
one-loop SM model. Write `a_i = 1/alpha_i` in GUT normalization and
`a_i = U + b_i T`, where `b = (41/10, -19/6, -7)` and
`T = log(M/mu)/(2*pi)`. These are the conventions of
[PDG 2025, Eq. (92.4)](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-guts.pdf).
The theorem proves

```
one-loop compatibility  <=>  115 a1 - 333 a2 + 218 a3 = 0.
```

For the broad box `a1 in [58,60]`, `a2 in [29,30]`, `a3 in [8,9]`, that
combination instead lies in `[-1576,-795]`. Exact rational arithmetic verifies
that the inputs recorded in `unification_running_test.py` lie in this box.
These intervals are explicit hypotheses, not derived data or confidence intervals.
Moving the scale or common boundary cannot fix the mismatch in this model.

If `a_i = U + b_i T + d_i`, the corrections must supply the same invariant.
A uniform budget `|d_i| <= epsilon` requires `epsilon >= 265/222` (about 1.194
inverse-alpha units); the bound is sharp for this box. A common correction of
any size fails, and any interval containing all three corrections must have
width at least `265/111` (about 2.387). These are necessary correction budgets,
not a derivation or upper bound on threshold, higher-loop, or new-particle effects.
The theorem does not rule out such effects or all possible unification models.

The review also found an unfixed sign **and normalization** error in
[CouplingUnification.lean](UnifiedTheory/LayerA/CouplingUnification.lean).
For `beta(g) = -b0*g^3/(16*pi^2)`, infrared running gives
`1/g^2 = 1/g0^2 - b0*N/(8*pi^2)`, not the old plus sign with denominator `2*pi`.
The corrected SU(3) and SU(2) formal endpoints for `g0^2=1`, `N=39` are negative;
their perturbative interpretation ends at an earlier pole. The new theorem
`inverseCoupling_matches_fineStructure` checks exact agreement with the previously
corrected `FineStructure.inv_alpha_2_MZ` after multiplication by `4*pi`.
The downstream
[SM/Einstein/Weyl synthesis](UnifiedTheory/Audit/KFCausalCurved4DSMEinsteinWeylYangMillsMasterSynthesis.lean)
now records that failure and the corrected ordering; its old positive-coupling
conclusions were removed. Historical checkpoint hashes are unchanged and cannot
certify these revised statements.

Reproduce the focused proof and axiom checks with:

```sh
lake build UnifiedTheory.LayerA.GaugeUnificationObstruction UnifiedTheory.Audit.KFCausalCurved4DSMEinsteinWeylYangMillsMasterSynthesis
lake env lean scripts/CheckGaugeUnificationObstruction.lean
```

### Conditional two-loop continuation (2026-11-10)

[TwoLoopGaugeUnificationObstruction.lean](UnifiedTheory/LayerA/TwoLoopGaugeUnificationObstruction.lean)
uses the same two-loop gauge equations as `unification_running_test.py`, with only
the top Yukawa retained in the gauge correction. It proves an obstruction for
supplied differentiable trajectories, without replacing them by an affine ansatz.
For `t = log(mu/M_Z)`, `a_i = 1/alpha_i`, and `q = y_t²`, the exact derivative of
`I = 115 a1 - 333 a2 + 218 a3` is

```
I' = (-(1989/5) alpha1 + 651 alpha2 + 8652 alpha3)/(8 pi²)
     + 132 q/(32 pi³).
```

If the whole trajectory has positive inverse couplings and stays in
`0 <= alpha1 <= 1/20`, `0 <= alpha2 <= 1/25`, `0 <= alpha3 <= 1/8`, and
`0 <= q <= 4`, Lean proves `|I'| <= 16`. The mean value theorem then gives
`|I(T)-I(0)| <= 16 T`. For initial data in the broad electroweak box and
`0 <= T <= 40`, this implies `I(T) <= -155`, excluding equal couplings throughout
that logarithmic range. This is conditional on the supplied flow and its bounds:
existence, invariance of the region, threshold effects, and omitted higher-loop
terms are not proved. It does not exclude scales beyond the stated interval.

Reproduce with `lake build UnifiedTheory.LayerA.TwoLoopGaugeUnificationObstruction`
and `lake env lean scripts/CheckTwoLoopGaugeUnificationObstruction.lean`.

The [verification record](data/gauge_unification_obstruction_verification.json)
contains source hashes, 25 focused theorem axiom checks (standard axioms only),
the fixed-boundary numerical reproduction, the two-loop diagnostic, and the
separately tracked full-library build result. The 1,001-point two-loop sample
matches the formal rate formula to floating-point tolerance and satisfies the
region bounds at sampled points; this does not establish them between samples.

## 3. Pre-registered predictions checkable now

| id | prediction | current data | pull | content |
|---|---|---|---|---|
| PR2 | \|V_ub\| = √21/1200 = 3.819×10⁻³ | PDG 2024 avg 3.82(20)×10⁻³ | 0.0σ | frozen 2026-05, *after* this average. Lies between inclusive (~4.1) and exclusive (~3.7), so Belle II's incl./excl. treatment decides it |
| PR3 | Ω_b/Ω_DM = 4/21 = 0.19048 | Planck18: 0.1864(22); Planck+BAO: 0.1879(19); P-ACT-LB (rounded): 0.1915(18) | +1.8σ / +1.4σ / −0.6σ | the only genuinely discriminating entry; CMB-S4/SO at ±0.001 decide it |
| PR5 | a_μ = 116592000×10⁻¹¹ | Fermilab final 116592070.5(11.4); WP25 SM 116592033(62) | 1.1σ (theory σ) | equals the lattice-SM value, so passing tests lattice QCD, not this framework |

PR1 (κ_λ) and PR4 (proton decay) have no data before HL-LHC / Hyper-K.
Ω_b–Ω_c correlations were neglected, and the P-ACT-LB numbers are abstract-rounded.
PR3 redone 2026-11-09 with the correlation implied by Planck's own Table 2: in base ΛCDM
ω_m = ω_b + ω_c + const, so the published σ(ω_m) fixes ρ(ω_b, ω_c). It is negative
(≈ −0.70 for TT,TE,EE+lowE+lensing; −0.36 ± 0.08 with BAO), which widens the ratio's error.
The pulls become **+1.4σ** (Planck18, rounding interval 1.3–1.8) and **+1.2σ** (Planck+BAO,
1.17–1.24), down from the zero-correlation 1.8σ and 1.4σ quoted above. PR3 is currently
compatible and not yet discriminating. See `scripts/pr3_baryon_dm_ratio_covariance.py` and
`data/pr3_baryon_dm_ratio_covariance.json`. This uses rounded marginals, not the chains.
