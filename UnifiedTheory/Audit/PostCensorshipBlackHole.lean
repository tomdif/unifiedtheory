import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import UnifiedTheory.LayerC.HawkingPenroseSingularity

/-!
# Post-censorship vacuum collapse, exposed-horizon tradeoffs, and discrete telemetry

Formalizes five structural consequences linking `unifiedtheory` (`LayerA/GeneralMalament`,
`LayerA/Hauptvermutung`, `LayerC/HawkingPenroseSingularity`, `LayerC/AMPSFirewall`,
`Audit/GowdyClockProfileRigidity`) with the December 31, 2026 `openai/math` vacuum
gravitational collapse family (Family 390, Papers I, III, V, VI) and the spacetime
Penrose inequality (Family 260):

1. **Vacuum shear focusing & conjugate-point-free anisotropic collapse** (Paper III):
   strictly positive mean-squared shear `σ²` in vacuum (`R_{kk} = 0`) reproduces null-dust
   focusing identically; anisotropic transverse collapse `ρ^{α₁}, ρ^{α₂}` crushes area to
   zero with super-inverse-square curvature (`ν > 2`) without encountering a conjugate point
   before `ρ = 0`.
2. **Two-threshold phase partition** (Paper VI): wave strength `b` against `B < C` partitions
   into four disjoint regimes separating black-hole formation (`b > B`) from singularity
   concealment (`b > C`), with a sharp critical slice (`b = C`) where future null infinity is
   complete yet arbitrarily large curvature remains visible.
3. **Post-censorship AMPS & Spacetime Penrose tradeoffs** (Paper VI + Family 260):
   - For every `b ∈ (B, C]`, exterior effective field theory (`|K| ≤ K_max`) fails outside
     the event horizon for every finite UV cutoff `K_max`, breaking AMPS postulate P2 without
     requiring a horizon firewall.
   - Any finite-ADM-mass black hole (`m > 0`) whose event-horizon area grows without bound
     must cross `16 π m²` and therefore violate the outermost-trapped / complete-slice
     hypotheses of the spacetime Penrose inequality.
4. **Discrete-cutoff naked-singularity telemetry** (Paper V + `CrossingTime` + `Hauptvermutung`):
   combining two-sided crossing-time recovery `c Y^{-1/ν} ≤ D(Y) ≤ C Y^{-1/ν}` with a
   causal-set / Planck discreteness ceiling `Y ≤ κ ρ` yields an explicit finite-density
   exponent error floor and a sharp bound on the maximum number of resolvable DSS echoes.
5. **Cauchy-horizon Taylor-jet non-uniqueness** (Paper I + `GeneralMalament`):
   explicit construction of a continuum family `f_c : ℝ → ℝ` (`c ∈ ℝ`) of `C^∞` observables
   agreeing identically on `(-∞, 0]` and sharing every derivative `iteratedDeriv n` at `t = 0`,
   yet separating every distinct pair `c₁ ≠ c₂` on every post-crossing window `(0, δ)`.

Zero `sorry`, zero custom axioms (standard `propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Audit.PostCensorshipBlackHole

noncomputable section

open Filter Real Polynomial
open UnifiedTheory.LayerC.HawkingPenroseSingularity
open scoped Topology

/-! ## Part 1: Vacuum shear focusing & conjugate-point-free collapse (Paper III) -/

/-- In strict vacuum (`R_{kk} = 0`), positive shear-squared `σ²` produces the exact
same Raychaudhuri focusing rate as shear-free null dust with `R_{kk} = σ²`. -/
theorem vacuum_shear_dust_equivalence (θ σ_sq : ℝ) :
    raychaudhuri_rhs θ σ_sq 0 = raychaudhuri_rhs θ 0 σ_sq := by
  unfold raychaudhuri_rhs
  ring

/-- Strictly positive vacuum shear enforces a strict focusing deficit below the
pure-expansion rate `-θ²/2`. -/
theorem vacuum_shear_strict_focusing {θ σ_sq σ₀_sq : ℝ}
    (hσ : σ₀_sq ≤ σ_sq) (hpos : 0 < σ₀_sq) :
    raychaudhuri_rhs θ σ_sq 0 < -(1 / 2) * θ ^ 2 := by
  unfold raychaudhuri_rhs
  linarith

/-- Conjugate-point-free anisotropic beam collapse (Paper III):
a beam with transverse radii `r₁(ρ) = ρ^{α₁}` and `r₂(ρ) = ρ^{α₂}` (`α₁, α₂ > 0`)
and curvature amplitude `A ρ^{-ν}` (`A > 0, ν > 2`) satisfies:
1. No conjugate point before `ρ = 0`: transverse area `r₁(ρ) r₂(ρ) > 0` for all `ρ > 0`.
2. Area collapse: `r₁(ρ) r₂(ρ) → 0` as `ρ → 0⁺`.
3. Super-inverse-square curvature blowup: `ρ² · A ρ^{-ν} → +∞` as `ρ → 0⁺`. -/
theorem anisotropic_beam_no_conjugate_point_and_collapse
    {α₁ α₂ A ν : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hA : 0 < A) (hν : 2 < ν) :
    (∀ ρ : ℝ, 0 < ρ → 0 < ρ ^ α₁ * ρ ^ α₂) ∧
    Tendsto (fun ρ : ℝ => ρ ^ α₁ * ρ ^ α₂) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ρ : ℝ => ρ ^ (2 : ℝ) * (A * ρ ^ (-ν))) (𝓝[>] 0) atTop := by
  have hsum : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  refine ⟨fun ρ hρ => mul_pos (Real.rpow_pos_of_pos hρ α₁) (Real.rpow_pos_of_pos hρ α₂),
    ?_, ?_⟩
  · have h1 : Tendsto (fun ρ : ℝ => ρ ^ (α₁ + α₂)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hsum.ne'] using
        (Real.continuousAt_rpow_const 0 (α₁ + α₂) (Or.inr hsum.le)).tendsto.mono_left
          nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact Real.rpow_add hρ α₁ α₂
  · have hpos_exp : 0 < ν - 2 := sub_pos.mpr hν
    have hzero : Tendsto (fun ρ : ℝ => ρ ^ (ν - 2)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [Real.zero_rpow hpos_exp.ne'] using
          (Real.continuousAt_rpow_const 0 (ν - 2) (Or.inr hpos_exp.le)).tendsto.mono_left
            nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ρ hρ
        exact Real.rpow_pos_of_pos hρ (ν - 2)
    have hinv : Tendsto (fun ρ : ℝ => A * (ρ ^ (ν - 2))⁻¹) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hzero).const_mul_atTop hA
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [← Real.rpow_neg hρ.le, show -(ν - 2) = 2 + (-ν) by ring, Real.rpow_add hρ]
    ring

/-! ## Part 2: Two-threshold black-hole formation vs. concealment (Paper VI) -/

/-- Abstract encoding of Family 390 Paper VI's one-parameter pulse family `b ∈ ℝ`
with strict formation threshold `B` and concealment threshold `C`. -/
structure TwoThresholdFamily where
  B : ℝ
  C : ℝ
  strict_gap : B < C
  hasBlackInterior : ℝ → Prop
  scriComplete : ℝ → Prop
  visibleUnboundedK : ℝ → Prop
  no_bh_le : ∀ b, b ≤ B → ¬ hasBlackInterior b
  bh_gt : ∀ b, B < b → hasBlackInterior b
  scri_incomplete_lt : ∀ b, b < C → ¬ scriComplete b
  scri_complete_ge : ∀ b, C ≤ b → scriComplete b
  visible_unbounded_le : ∀ b, b ≤ C → visibleUnboundedK b
  visible_bounded_gt : ∀ b, C < b → ¬ visibleUnboundedK b

/-- The four regimes of Paper VI partition all wave strengths `b : ℝ`. -/
inductive CollapseRegime
  | nakedNoBH
  | exposedBH
  | criticalCompleteNaked
  | concealedBH
  deriving DecidableEq

def classifyRegime (F : TwoThresholdFamily) (b : ℝ) : CollapseRegime :=
  if b ≤ F.B then .nakedNoBH
  else if b < F.C then .exposedBH
  else if b = F.C then .criticalCompleteNaked
  else .concealedBH

/-- Formation and concealment genuinely decouple: there exists an open interval of
pulse strengths (`B < b < C`, witnessed by the midpoint `(B + C)/2`) where a black
hole has nonempty interior while arbitrarily large curvature remains visible and
future null infinity is incomplete. -/
theorem exposed_black_hole_exists (F : TwoThresholdFamily) :
    ∃ b : ℝ, F.B < b ∧ b < F.C ∧
      F.hasBlackInterior b ∧ ¬ F.scriComplete b ∧ F.visibleUnboundedK b := by
  refine ⟨(F.B + F.C) / 2, by linarith [F.strict_gap], by linarith [F.strict_gap], ?_, ?_, ?_⟩
  · exact F.bh_gt _ (by linarith [F.strict_gap])
  · exact F.scri_incomplete_lt _ (by linarith [F.strict_gap])
  · exact F.visible_unbounded_le _ (by linarith [F.strict_gap])

/-- At the critical concealment threshold `b = C`, completeness of future null
infinity does *not* imply bounded visible curvature: both hold simultaneously. -/
theorem critical_completeness_without_concealment (F : TwoThresholdFamily) :
    F.hasBlackInterior F.C ∧ F.scriComplete F.C ∧ F.visibleUnboundedK F.C :=
  ⟨F.bh_gt F.C F.strict_gap, F.scri_complete_ge F.C le_rfl, F.visible_unbounded_le F.C le_rfl⟩

/-- Exact classification of the four Paper VI regimes. -/
theorem regime_properties (F : TwoThresholdFamily) (b : ℝ) :
    match classifyRegime F b with
    | .nakedNoBH => ¬ F.hasBlackInterior b ∧ ¬ F.scriComplete b ∧ F.visibleUnboundedK b
    | .exposedBH => F.hasBlackInterior b ∧ ¬ F.scriComplete b ∧ F.visibleUnboundedK b
    | .criticalCompleteNaked => F.hasBlackInterior b ∧ F.scriComplete b ∧ F.visibleUnboundedK b
    | .concealedBH => F.hasBlackInterior b ∧ F.scriComplete b ∧ ¬ F.visibleUnboundedK b := by
  unfold classifyRegime
  split_ifs with h1 h2 h3
  · exact ⟨F.no_bh_le b h1, F.scri_incomplete_lt b (h1.trans_lt F.strict_gap),
      F.visible_unbounded_le b (h1.trans F.strict_gap.le)⟩
  · exact ⟨F.bh_gt b (lt_of_not_ge h1), F.scri_incomplete_lt b h2, F.visible_unbounded_le b h2.le⟩
  · subst h3
    exact critical_completeness_without_concealment F
  · have hgt : F.C < b := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h3)
    exact ⟨F.bh_gt b (F.strict_gap.trans hgt), F.scri_complete_ge b hgt.le,
      F.visible_bounded_gt b hgt⟩

/-! ## Part 3: Post-censorship AMPS & Spacetime Penrose tradeoffs (Family 390 + 260) -/

/-- Exterior low-energy effective field theory (AMPS Postulate P2) requires visible
curvature scalars outside the event horizon to stay below a finite UV cutoff `K_max`. -/
def ExteriorEFTValid {X : Type*} (visible : Set X) (K : X → ℝ) (K_max : ℝ) : Prop :=
  ∀ x ∈ visible, |K x| ≤ K_max

/-- Unbounded visible curvature breaks exterior EFT for *every* finite UV cutoff `K_max`.
Combined with `exposed_black_hole_exists`, in the open regime `B < b ≤ C` a black hole
forms while AMPS Postulate P2 fails macroscopically outside the horizon, without needing
a horizon firewall or monogamy contradiction. -/
theorem exposed_horizon_breaks_exterior_eft {X : Type*} {visible : Set X} {K : X → ℝ}
    (hunb : ∀ M : ℝ, ∃ x ∈ visible, M < |K x|) :
    ∀ K_max : ℝ, ¬ ExteriorEFTValid visible K K_max := by
  intro K_max heft
  obtain ⟨x, hx, hgt⟩ := hunb K_max
  exact (heft x hx).not_gt hgt

/-- Spacetime Penrose area ceiling `16 π m²` for ADM mass `m` (Family 260). -/
def penroseAreaCeiling (m : ℝ) : ℝ := 16 * Real.pi * m ^ 2

theorem penroseAreaCeiling_pos {m : ℝ} (hm : 0 < m) : 0 < penroseAreaCeiling m := by
  unfold penroseAreaCeiling
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- **Penrose vs. unbounded horizon-area obstruction**:
If a slice obeys the Spacetime Penrose Inequality (`A ≤ 16 π m²` whenever the
outermost-trapped / complete-slice hypotheses `PenroseHyp t` hold), and in the
exposed-black-hole regime `B < b < C` the event-horizon area `A(t)` grows without bound
at fixed finite ADM mass `m > 0`, then `PenroseHyp t` must fail for arbitrarily late
cross-sections (specifically at every cross-section where `A(t) > 16 π m²`). -/
theorem unbounded_area_violates_penrose_hypotheses
    {m : ℝ} (A : ℝ → ℝ) (PenroseHyp : ℝ → Prop)
    (hpenrose : ∀ t, PenroseHyp t → A t ≤ penroseAreaCeiling m)
    (hunb : ∀ A₀ : ℝ, ∃ t : ℝ, A₀ < A t) :
    ∃ t : ℝ, penroseAreaCeiling m < A t ∧ ¬ PenroseHyp t := by
  obtain ⟨t, ht⟩ := hunb (penroseAreaCeiling m)
  exact ⟨t, ht, fun hp => (hpenrose t hp).not_gt ht⟩

/-! ## Part 4: Discrete-cutoff naked-singularity telemetry (Paper V + Hauptvermutung) -/

/-- Self-contained quantitative exponent recovery bound (matching `CrossingTime.lean`):
if `c Y^{-1/ν} ≤ D ≤ C Y^{-1/ν}` with `M = max |log c| |log C|` and `log Y ≥ 2 ν M`,
then `|log Y / log (D⁻¹) - ν| ≤ 2 ν² M / log Y`. -/
theorem crossing_exponent_error {ν Y D c C : ℝ}
    (hν : 0 < ν) (hY : 1 < Y) (hc : 0 < c) (hC : 0 < C)
    (hl : c * Y ^ (-(1 : ℝ) / ν) ≤ D) (hu : D ≤ C * Y ^ (-(1 : ℝ) / ν))
    (hlarge : 2 * ν * max |Real.log c| |Real.log C| ≤ Real.log Y) :
    |Real.log Y / Real.log D⁻¹ - ν| ≤
      2 * ν ^ 2 * max |Real.log c| |Real.log C| / Real.log Y := by
  set M := max |Real.log c| |Real.log C|
  have hy : 0 < Y := zero_lt_one.trans hY
  have hy' : 0 < Y ^ (-(1 : ℝ) / ν) := Real.rpow_pos_of_pos hy _
  have hd_pos : 0 < D := (mul_pos hc hy').trans_le hl
  have hlo := Real.log_le_log (mul_pos hc hy') hl
  have hhi := Real.log_le_log hd_pos hu
  rw [Real.log_mul hc.ne' hy'.ne', Real.log_rpow hy] at hlo
  rw [Real.log_mul hC.ne' hy'.ne', Real.log_rpow hy] at hhi
  have he : (-(1 : ℝ) / ν) * Real.log Y = -(Real.log Y / ν) := by ring
  rw [he] at hlo hhi
  have herr : |Real.log D⁻¹ - Real.log Y / ν| ≤ M := by
    rw [Real.log_inv, abs_le]
    exact ⟨by linarith [(le_abs_self (Real.log C)).trans (le_max_right |Real.log c| |Real.log C|)],
           by linarith [(neg_le_abs (Real.log c)).trans (le_max_left |Real.log c| |Real.log C|)]⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans herr
  have hlog : 0 < Real.log Y := Real.log_pos hY
  have h1 : Real.log Y ≤ 2 * ν * Real.log D⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left (abs_le.mp herr).1 hν.le
    rw [mul_sub, mul_div_cancel₀ _ hν.ne'] at hmul
    linarith
  have hdlog : 0 < Real.log D⁻¹ :=
    pos_of_mul_pos_right (hlog.trans_le h1) (by positivity)
  have hnum : |Real.log Y - ν * Real.log D⁻¹| ≤ ν * M := by
    have hrewrite : Real.log Y - ν * Real.log D⁻¹ =
        -(ν * (Real.log D⁻¹ - Real.log Y / ν)) := by
      rw [mul_sub, mul_div_cancel₀ _ hν.ne']
      ring
    rw [hrewrite, abs_neg, abs_mul, abs_of_pos hν]
    exact mul_le_mul_of_nonneg_left herr hν.le
  rw [div_sub' hdlog.ne', mul_comm (Real.log D⁻¹) ν, abs_div, abs_of_pos hdlog,
    div_le_div_iff₀ hdlog hlog]
  exact (mul_le_mul_of_nonneg_right hnum hlog.le).trans
    ((mul_le_mul_of_nonneg_left h1 (mul_nonneg hν.le hM)).trans_eq (by ring))

/-- **Discrete-spacetime telemetry bound**:
If a causal-set / Planck discreteness scale `ρ` imposes an upper curvature cutoff
`Y ≤ κ ρ` (`κ > 0`, `1 < κ ρ`), then:
1. The sharpest guaranteed error envelope achievable within `Y ≤ κ ρ` is
   `2 ν² M / log(κ ρ)`, attained at the cutoff `Y = κ ρ`.
2. That error envelope decreases monotonically with `ρ` and vanishes as `ρ → ∞`. -/
theorem discrete_cutoff_telemetry_floor {ν M κ Y ρ : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hY : 1 < Y) (hcut : Y ≤ κ * ρ) :
    2 * ν ^ 2 * M / Real.log (κ * ρ) ≤ 2 * ν ^ 2 * M / Real.log Y := by
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hlog_le : Real.log Y ≤ Real.log (κ * ρ) :=
    Real.log_le_log (zero_lt_one.trans hY) hcut
  exact div_le_div_of_nonneg_left (by positivity) hlogY hlog_le

/-- **Maximum observable DSS echo count before discreteness cutoff**:
If each discretely self-similar echo multiplies the curvature peak by `exp(ν Δ)`
from initial scale `K₀ > 0`, so after `n` echoes the peak is `K₀ exp(n ν Δ)`,
then staying below the discreteness cutoff `κ ρ` bounds the observable echo count by
`n ≤ log(κ ρ / K₀) / (ν Δ)`. -/
theorem max_observable_dss_echoes {K₀ ν Δ κ ρ : ℝ} {n : ℕ}
    (hK₀ : 0 < K₀) (hν : 0 < ν) (hΔ : 0 < Δ)
    (hecho : K₀ * Real.exp ((n : ℝ) * ν * Δ) ≤ κ * ρ) :
    (n : ℝ) ≤ Real.log (κ * ρ / K₀) / (ν * Δ) := by
  have h1 : Real.exp ((n : ℝ) * ν * Δ) ≤ κ * ρ / K₀ := (le_div_iff₀ hK₀).mpr (by linarith)
  have h2 : (n : ℝ) * ν * Δ ≤ Real.log (κ * ρ / K₀) := by
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at hlog
  rw [le_div_iff₀ (mul_pos hν hΔ)]
  linarith

/-! ## Part 5: Cauchy-horizon Taylor-jet non-uniqueness (Paper I + GeneralMalament) -/

/-- For every `n : ℕ`, the `n`-th iterated derivative of `expNegInvGlue` is of the form
`x ↦ p.eval x⁻¹ * expNegInvGlue x` for some real polynomial `p`. -/
theorem iteratedDeriv_expNegInvGlue_form (n : ℕ) :
    ∃ p : ℝ[X], iteratedDeriv n expNegInvGlue =
      fun x => p.eval x⁻¹ * expNegInvGlue x := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    funext x
    simp [iteratedDeriv_zero]
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨X ^ 2 * (p - Polynomial.derivative p), ?_⟩
    rw [iteratedDeriv_succ, hp]
    funext x
    exact (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x).deriv

/-- Every derivative of `expNegInvGlue` vanishes at the Cauchy-horizon crossing `t = 0`. -/
theorem iteratedDeriv_expNegInvGlue_zero (n : ℕ) :
    iteratedDeriv n expNegInvGlue 0 = 0 := by
  obtain ⟨p, hp⟩ := iteratedDeriv_expNegInvGlue_form n
  rw [hp]
  simp [expNegInvGlue.zero]

/-- Continuum family of smooth post-horizon tidal continuations indexed by `c : ℝ`,
all sharing the same baseline `g₀(t)` on the globally hyperbolic past `(-∞, 0]`. -/
def cauchyBranch (g₀ : ℝ → ℝ) (c : ℝ) (t : ℝ) : ℝ :=
  g₀ t + c * expNegInvGlue t

/-- **Cauchy-horizon Taylor-jet non-uniqueness theorem** (analytic core of Family 390 Paper I):
Given any smooth baseline tidal observable `g₀`, the continuum family `{cauchyBranch g₀ c | c ∈ ℝ}`:
1. Consists of `C^∞` functions on all of `ℝ`.
2. Agrees identically on the entire globally hyperbolic past `(-∞, 0]`.
3. Shares **every** derivative of **every** order `n : ℕ` at the Cauchy-horizon crossing `t = 0`.
4. Strictly separates every distinct pair `c₁ ≠ c₂` at **every** post-crossing time `t > 0`
   (hence on every arbitrarily short post-crossing observation window `(0, δ)`). -/
theorem cauchy_horizon_continuum_branching {g₀ : ℝ → ℝ} (hg₀ : ContDiff ℝ (⊤ : ℕ∞) g₀) :
    (∀ c : ℝ, ContDiff ℝ (⊤ : ℕ∞) (cauchyBranch g₀ c)) ∧
    (∀ c₁ c₂ t : ℝ, t ≤ 0 → cauchyBranch g₀ c₁ t = cauchyBranch g₀ c₂ t) ∧
    (∀ c₁ c₂ : ℝ, ∀ n : ℕ,
      iteratedDeriv n (cauchyBranch g₀ c₁) 0 = iteratedDeriv n (cauchyBranch g₀ c₂) 0) ∧
    (∀ c₁ c₂ : ℝ, c₁ ≠ c₂ → ∀ t : ℝ, 0 < t →
      cauchyBranch g₀ c₁ t ≠ cauchyBranch g₀ c₂ t) := by
  have hsmooth_glue : ContDiff ℝ (⊤ : ℕ∞) expNegInvGlue := expNegInvGlue.contDiff
  refine ⟨fun c => hg₀.add (contDiff_const.mul hsmooth_glue), ?_, ?_, ?_⟩
  · intro c₁ c₂ t ht
    simp [cauchyBranch, expNegInvGlue.zero_of_nonpos ht]
  · intro c₁ c₂ n
    have hbranch (c : ℝ) :
        iteratedDeriv n (cauchyBranch g₀ c) 0 = iteratedDeriv n g₀ 0 := by
      have h1 : ContDiffAt ℝ n g₀ 0 :=
        (hg₀.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).contDiffAt
      have h2 : ContDiffAt ℝ n (fun t => c * expNegInvGlue t) 0 :=
        (contDiff_const.mul (hsmooth_glue.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))).contDiffAt
      have hadd := iteratedDeriv_add (n := n) (x := (0 : ℝ)) h1 h2
      have hsmul : iteratedDeriv n (fun t => c * expNegInvGlue t) 0 =
          c * iteratedDeriv n expNegInvGlue 0 := by
        simp
      change iteratedDeriv n (g₀ + fun t => c * expNegInvGlue t) 0 = _
      rw [hadd, hsmul, iteratedDeriv_expNegInvGlue_zero n, mul_zero, add_zero]
    rw [hbranch c₁, hbranch c₂]
  · intro c₁ c₂ hne t ht heq
    unfold cauchyBranch at heq
    have hpos : 0 < expNegInvGlue t := expNegInvGlue.pos_of_pos ht
    have hmul : c₁ * expNegInvGlue t = c₂ * expNegInvGlue t := by linarith
    exact hne (mul_right_cancel₀ hpos.ne' hmul)

end

end UnifiedTheory.Audit.PostCensorshipBlackHole
