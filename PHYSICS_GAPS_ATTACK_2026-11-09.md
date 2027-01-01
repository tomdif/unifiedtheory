# Attack on the open physics gaps (2026-11-09)

Three computations aimed at the gaps listed in [STATUS.md](STATUS.md) and the
[gauge and alpha gates](GAUGE_AND_ALPHA_GATES_2026-10-25.md). None closes a gap.
Each replaces an open-ended statement with a specific result. A physical TOE
remains unproved.

## 1. Gauge-group selection: one pre-stated principle tested, and it fails

The gates note names the open problem: a principle, beyond anomaly freedom and
minimality, that excludes the chiral theories smaller than the Standard Model.

**Principle fixed before the run** (docstring of
[scripts/gauge_higgs_phase_selection.py](scripts/gauge_higgs_phase_selection.py)):
the theory is chiral and anomaly-free (P0); it has an electroweak Higgs phase
SU(2)×U(1)_Y → U(1)_Q in which the spectrum is vectorlike under the unbroken
group, so every fermion can be massive and a photon survives (P1, P2); and an
unbroken nonabelian factor is asymptotically free (P3).

**Scanned class:** SU(2)×U(1) and SU(N)×SU(2)×U(1), N = 2..6; fundamental,
antifundamental and antisymmetric representations; at most 16 Weyl fermions and
6 multiplets; integer charges up to 12 (6 for five or six multiplets). Only the
electroweak breaking pattern is tested, so grand-unified patterns are outside it.

**Result** ([data](data/gauge_higgs_phase_selection.json)): the principle does
not select the Standard Model.

| Weyl fermions | theory | passes P0–P3 |
|---|---|---|
| 13 | SU(2)×SU(2)×U(1): (1,1)₋₄, (1,2)₋₁, (1,2)₃, (2,1)₀, (2,1)₂, (2,2)₋₁ | yes |
| 14 | SU(3)×SU(2)×U(1): (1,2)₀, (3,1)₋₁, (3,1)₁, (3̄,2)₀ | yes |
| 15 | Standard Model, one generation | yes |

The smaller theories pass because "vectorlike in the Higgs phase" permits masses
that need a dimension-5 operator or a second scalar.

**Post-hoc refinement, exploratory**
([script](scripts/gauge_higgs_phase_yukawa_refinement.py),
[data](data/gauge_higgs_phase_yukawa_refinement.json)). Require instead that every
charged or coloured component gets a Dirac mass from a renormalizable Yukawa
coupling to the single Higgs doublet (P1R). Under P1R a theory is fixed by its
SU(2) doublets, so the classification has no cap on the number of multiplets;
every candidate is re-checked against the full anomaly and chirality conditions.

| colour group | theories found (≤16 Weyl, charges ≤12) | minimum | unique at minimum |
|---|---|---|---|
| none | 1789 | 15 | no (499) |
| SU(2) | 679 | **14** | yes |
| SU(3) | 32 | 15 | yes: the Standard Model |
| SU(4) | 1 | 16 | yes |
| SU(5), SU(6) | 0 | – | – |

So the refined principle also fails to select the Standard Model: the unique
14-fermion theory has two colours,
(2,2)₋₁ + (2,1)₀ + (2,1)₂ + 2×(1,2)₁ + 2×(1,1)₋₂ with Higgs hypercharge 1.
The first scan missed it because it has seven multiplets.

**What the table does establish.** Within the scanned class, the one-generation
Standard Model is the unique minimal theory satisfying P0, P1R and "colour group
SU(N) with N ≥ 3". It is also the unique minimum for N = 3 specifically. With
two colours baryons are bosons, so a further requirement such as "baryons are
fermions" (odd N) would exclude the 14-fermion theory; that requirement was not
part of either tested principle and is recorded here as an observation only.

**Now a theorem, for any colour group.**
[SMMinimalHiggsPhase.lean](UnifiedTheory/LayerA/SMMinimalHiggsPhase.lean) takes an
arbitrary finite family of multiplets of (colour) × SU(2) × U(1): any number of
multiplets, any colour representations, weak singlet or doublet, any rational
hypercharges. Colour enters only through the condition that every nontrivial colour
representation has dimension at least 3, which holds for SU(N ≥ 3), SO(3), G₂ and so on,
and fails exactly for groups with a 1- or 2-dimensional nontrivial representation.

- `weyl_ge_fifteen`: with colour acting, the Witten anomaly cancelled and renormalizable
  masses from one Higgs doublet, there are at least 15 Weyl fermions;
- `colour_dim_eq_three_of_weyl_eq_fifteen`: at 15 the quark colour representation has
  dimension exactly 3 (for SU(N): `colours_eq_three_of_weyl_eq_fifteen`, N = 3);
- `charges_of_weyl_eq_fifteen`: at 15, with the SU(2)²U(1) anomaly cancelled, the content
  is one coloured doublet and one colourless doublet with Y_L = ±h and 3Y_q + Y_L = 0,
  which with the partner rule fixes the Standard Model hypercharge ratios;
- `bound_is_sharp`, `oneGeneration_*`: for any colour system with a 3-dimensional
  representation the SM-shaped content satisfies every hypothesis with exactly 15.

**New finding: an SO(3)-colour twin.** The bound is attained twice: by SU(3) colour
(`smOneGeneration`) and by SO(3) colour with quarks in the real vector representation
(`so3Twin_attains_bound`), equivalently SU(2) colour with adjoint quarks. The twin has
the Standard Model hypercharges, is chiral, has no colour or Witten anomaly, and its
colour group is asymptotically free at one loop (b = 2). So these inputs fix the colour
dimension and every hypercharge but cannot distinguish SU(3) from SO(3). The earlier
scan could not see this because it only allowed fundamental and antisymmetric
representations of SU(N).

Unlike `SMUniqueness`, `ColorGroupForced` and `GaugeGroupDerived`, the theorem assumes no
multiplet template and no upper bound on the count; the perturbative anomalies are not
needed for the bound. The hypotheses are still inputs. Weak representations beyond the
doublet are treated separately below. Check with
`lake env lean scripts/CheckSMMinimalHiggsPhase.lean`.

**Separating SU(3) from its competitors (2026-11-10).** Two further results in the
same file:

- *One input instead of two.* Both competitors have self-conjugate quark colour
  representations: SO(3) vector (real) and SU(2) doublet (pseudoreal). For a semisimple
  compact group a representation that is not self-conjugate has dimension at least 3,
  and the only ones of dimension exactly 3 are the triplet and antitriplet of SU(3).
  With that classical fact as hypothesis, `weyl_ge_fifteen_of_complex` and
  `complex_triplet_of_weyl_eq_fifteen` give: if every coloured fermion sits in a complex
  colour representation, there are at least 15 Weyl fermions, and at 15 the quarks are in
  a complex representation of dimension exactly 3. `so3Twin_not_complex` shows the twin
  fails this input, and `smOneGeneration_complex` that the Standard Model satisfies it.
  The representation-theory fact itself is cited, not formalized.
- *Asymptotic freedom with several generations.* With g copies of the minimal content,
  the one-loop coefficient is 11 − 4g/3 for SU(3) colour and 22/3 − 16g/3 for SO(3)
  colour. `bSO3_neg_of_two_le`: SO(3) colour is not asymptotically free for g ≥ 2.
  `bSU3_pos_iff`: SU(3) colour is, exactly for g ≤ 8. So more than one generation plus
  asymptotic freedom also removes the twin. This does not remove the two-colour
  14-fermion theory, which stays asymptotically free up to five generations, and it does
  not select g = 3.

**Reading.** Inside the stated class, the inputs
(i) an electroweak Higgs phase with renormalizable masses from one doublet,
(ii) Witten-anomaly cancellation, and
(iii) quarks in a complex colour representation of a semisimple group
give at least 15 Weyl fermions, and at 15 they give SU(3) colour with a triplet, one
quark and one lepton doublet, and the Standard Model hypercharge ratios. Input (iii) can
be traded for "no colour representation of dimension 1 or 2, more than one generation,
and asymptotic freedom". That is one generation of the Standard Model from three
inputs, with no multiplet template and no assumed count.

None of the inputs follows from the causal order, and
`CausalOrderGaugeUniversality.lean` shows the order alone cannot supply them. The
number of generations is not addressed.

**Weak representations of any dimension (2026-11-10).**
[SMMinimalHiggsPhaseWeak.lean](UnifiedTheory/LayerA/SMMinimalHiggsPhaseWeak.lean) removes
the singlet/doublet restriction. A multiplet has any weak dimension n; in the Higgs phase
its components have charges Y + (n − 1 − 2k)h; one Higgs doublet pairs a component of an
n-plet with one of an (n ± 1)-plet of conjugate colour and opposite charge; and the
Witten anomaly counts multiplets with n ≡ 2 (mod 4). `general_weyl_ge_fifteen` proves
the same bound of 15 in this class, and `general_bound_is_sharp` that the Standard-Model
content attains it. So triplets, quartets and higher weak multiplets do not lower the
bound. The rigidity statement (that 15 forces weak dimensions 1 and 2) is argued by
counting but not formalized in this generality. Check with
`lake env lean scripts/CheckSMMinimalHiggsPhaseWeak.lean`. The Yukawa input was written after seeing the first scan result, so
this is a description of what suffices, not a confirmed prediction. Check with
`lake env lean scripts/CheckSMMinimalHiggsPhase.lean` (29 declarations, standard axioms
only).

## 2. Couplings: the boundary values the data require

`unification_running_test.py` showed the framework's boundary conditions put a
Landau pole below the Planck scale. Running the other way
([script](scripts/required_planck_boundary.py),
[data](data/required_planck_boundary.json)), the measured couplings at M_Z, with
two-loop SM running, SM matter only and no intermediate thresholds, require

| scale | 1/α₁ (GUT norm.) | 1/α₂ | 1/α₃ | g₂² | g₃² | sin²θ_W |
|---|---|---|---|---|---|---|
| M_P = 1.22×10¹⁹ GeV | 33.05 | 49.15 | 52.90 | 0.256 | 0.238 | 0.471 |
| reduced M_P = 2.4×10¹⁸ GeV | 34.11 | 48.34 | 51.10 | 0.260 | 0.246 | 0.460 |

α₂ and α₃ meet at 2.9×10¹⁶ GeV with 1/α = 46.1, where 1/α₁ = 37.0.

Against the framework's claims: g² = 1 corresponds to 1/α = 4π = 12.6, a factor
of four from the required 49–53; sin²θ_W = 3/8 is not the required 0.47; and
the three couplings are not equal at M_P (1/α₂ − 1/α₁ ≈ 16). The number
32π/3 = 33.5 from `AlphaGUT` happens to lie within 1.4% of the required 1/α₁
alone. That is one coincidence among three couplings and is not evidence.

A replacement boundary principle has to produce these numbers, or change the
matter content between M_Z and M_P. The corrected Lean statement of the failure
is `inv_alpha_2_MZ_neg` in `LayerA/FineStructure.lean`.

## 3. PR3 (Ω_b/Ω_DM = 4/21) with the correlation included

The gates note asked for PR3 to be redone with the covariance. In base ΛCDM
ω_m = ω_b + ω_c + const, so Planck's published σ(ω_m) fixes the correlation
([script](scripts/pr3_baryon_dm_ratio_covariance.py),
[data](data/pr3_baryon_dm_ratio_covariance.json); inputs from Table 2 of
[Planck 2018 VI](https://arxiv.org/abs/1807.06209)).

| data | ρ(ω_b, ω_c) | ratio | pull, ρ = 0 | pull with ρ | rounding interval |
|---|---|---|---|---|---|
| TT,TE,EE+lowE+lensing | −0.70 | 0.18642 ± 0.00288 | +1.81σ | **+1.41σ** | 1.30–1.76 |
| + BAO | −0.36 | 0.18788 ± 0.00215 | +1.40σ | **+1.21σ** | 1.17–1.24 |

The correlation is negative, which widens the error on the ratio. PR3 is
compatible with current data at 1.2–1.4σ and does not yet discriminate. The
estimate uses rounded published marginals and first-order propagation; a chain
analysis would tighten the Planck-only interval.

## What did not move

- All twelve Yang–Mills requirements remain open.
- No physical identification of the microscopic dynamics with Standard Model
  fields or gravitational observables was produced.
- The Gate 4–7 ledger still has five pending attacks and no frozen readouts.
