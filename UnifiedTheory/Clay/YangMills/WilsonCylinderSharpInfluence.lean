/-
Sharp one-link conditional influences for the original SU(2) open Wilson cylinder.

Every plaquette containing the updated link is a linear function `2⟪q,B⟫` of the
link quaternion with `‖B‖ = 1` (each link occurs once on an even-period square).
Hence the local action is antisymmetric under the Haar-preserving antipode `q ↦ -q`,
and the Haar second moment of every plaquette character is exactly one. Feeding this
into `SymmetricGibbsInfluence` replaces the oscillation coefficient `2β` per shared
square by `β·sqrt(cosh(12β))`.
-/
import UnifiedTheory.Clay.YangMills.WilsonCylinderConditionalInfluence
import UnifiedTheory.Clay.YangMills.WilsonCylinderColors
import UnifiedTheory.Clay.YangMills.SU2InducedAction
import UnifiedTheory.Clay.YangMills.SymmetricGibbsInfluence
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonCylinderSharpInfluence
noncomputable section
open MeasureTheory RegulatedGauge WilsonCylinderGeometry WilsonSingleLinkStaples
open WilsonCylinderConditionalInfluence FiniteIncidenceInfluence
open scoped Quaternion RealInnerProductSpace

variable (n L : ℕ)

local instance linkDecidableEq' : DecidableEq (Link n L) := Classical.decEq _
local instance plaquetteDecidableEq' : DecidableEq (Plaquette n L) := Classical.decEq _

theorem coe_inv_unit (v : Q) : ((v⁻¹ : Q) : ℍ) = star (v : ℍ) := by
  rw [← Unitary.star_eq_inv, Unitary.coe_star]

theorem re_word (X q Y : ℍ) : (X * q * Y).re = ⟪q, star (Y * X)⟫ := by
  rw [Quaternion.inner_def, star_star, mul_assoc X, SU2HaarTilt.real_mul_comm X, mul_assoc]

theorem re_word_star (X q Y : ℍ) : (X * star q * Y).re = ⟪q, Y * X⟫ := by
  rw [real_inner_comm, Quaternion.inner_def, mul_assoc X, SU2HaarTilt.real_mul_comm X, mul_assoc,
    SU2HaarTilt.real_mul_comm]

theorem norm_unit (v : Q) : ‖(v : ℍ)‖ = 1 := CStarRing.norm_coe_unitary v

/-- Each square through the updated link is linear in that link with a unit coefficient. -/
theorem plaquette_linear (heven : 2 ∣ n) (U : State n L) (a : Link n L) (p : Plaquette n L)
    (ha : a ∈ incidentLinks n L p) :
    ∃ B : ℍ, ‖B‖ = 1 ∧ ∀ q : Q,
      (character (plaquetteProduct n L (Function.update U a q) p)).re = 2 * ⟪(q : ℍ), B⟫ := by
  obtain ⟨k, hk⟩ := (incident_iff n L p a).mp ha
  have hne : ∀ j, j ≠ k → boundary n L p j ≠ a := fun j hj h =>
    hj (WilsonCylinderColors.boundary_injective n L heven p (h.trans hk.symm))
  have hval (q : Q) (j : Fin 4) : Function.update U a q (boundary n L p j) =
      if j = k then q else U (boundary n L p j) := by
    split_ifs with h
    · subst h; rw [hk]; simp
    · rw [Function.update_of_ne (hne j h)]
  set u : Fin 4 → ℍ := fun j => (U (boundary n L p j) : ℍ)
  have hcoe (q : Q) : ((plaquetteProduct n L (Function.update U a q) p : Q) : ℍ) =
      ((Function.update U a q (boundary n L p 0) : Q) : ℍ) *
        (Function.update U a q (boundary n L p 1) : ℍ) *
        star ((Function.update U a q (boundary n L p 2) : Q) : ℍ) *
        star ((Function.update U a q (boundary n L p 3) : Q) : ℍ) := by
    simp only [plaquetteProduct, Submonoid.coe_mul, coe_inv_unit]
  have hnu : ∀ j, ‖u j‖ = 1 := fun j => norm_unit _
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hk4 with rfl | rfl | rfl | rfl
  · refine ⟨star (u 1 * star (u 2) * star (u 3) * 1), ?_, fun q => ?_⟩
    · simp [norm_star, norm_mul, hnu]
    · rw [character_re, hcoe]
      simp (config := {decide := true}) only [hval, ite_true, ite_false]
      congr 1
      rw [show (q : ℍ) * u 1 * star (u 2) * star (u 3) =
        1 * (q : ℍ) * (u 1 * star (u 2) * star (u 3)) by noncomm_ring, re_word]
  · refine ⟨star (star (u 2) * star (u 3) * u 0), ?_, fun q => ?_⟩
    · simp [norm_star, norm_mul, hnu]
    · rw [character_re, hcoe]
      simp (config := {decide := true}) only [hval, ite_true, ite_false]
      congr 1
      rw [show u 0 * (q : ℍ) * star (u 2) * star (u 3) =
        u 0 * (q : ℍ) * (star (u 2) * star (u 3)) by noncomm_ring, re_word]
  · refine ⟨star (u 3) * (u 0 * u 1), ?_, fun q => ?_⟩
    · simp [norm_star, norm_mul, hnu]
    · rw [character_re, hcoe]
      simp (config := {decide := true}) only [hval, ite_true, ite_false]
      congr 1
      rw [show u 0 * u 1 * star (q : ℍ) * star (u 3) =
        (u 0 * u 1) * star (q : ℍ) * star (u 3) by noncomm_ring, re_word_star]
  · refine ⟨1 * (u 0 * u 1 * star (u 2)), ?_, fun q => ?_⟩
    · simp [norm_mul, norm_star, hnu]
    · rw [character_re, hcoe]
      simp (config := {decide := true}) only [hval, ite_true, ite_false]
      congr 1
      rw [show u 0 * u 1 * star (u 2) * star (q : ℍ) =
        (u 0 * u 1 * star (u 2)) * star (q : ℍ) * 1 by noncomm_ring, re_word_star]

/-- The Haar second moment of a single square character through the link is one. -/
theorem plaquette_haar_square (heven : 2 ∣ n) (U : State n L) (a : Link n L)
    (p : Plaquette n L) (ha : a ∈ incidentLinks n L p) :
    (∫ q : Q, (character (plaquetteProduct n L (Function.update U a q) p)).re ^ 2
      ∂compactHaar Q) = 1 := by
  obtain ⟨B, hB, hlin⟩ := plaquette_linear n L heven U a p ha
  simp_rw [hlin, mul_pow]
  rw [integral_const_mul]
  have h : (∫ q : Q, ⟪(q : ℍ), B⟫ ^ 2 ∂compactHaar Q) = ‖B‖ ^ 2 / 4 :=
    SU2InducedAction.haar_inner_square B
  rw [h, hB]
  norm_num

/-- The antipode reverses the sign of each square character through the link. -/
theorem plaquette_antipode (heven : 2 ∣ n) (U : State n L) (a : Link n L)
    (p : Plaquette n L) (ha : a ∈ incidentLinks n L p) (q : Q) :
    (character (plaquetteProduct n L (Function.update U a (-q)) p)).re =
      -(character (plaquetteProduct n L (Function.update U a q) p)).re := by
  obtain ⟨B, -, hlin⟩ := plaquette_linear n L heven U a p ha
  rw [hlin, hlin, Unitary.coe_neg, inner_neg_left]
  ring

/-- Haar measure is invariant under the antipode. -/
theorem haar_antipode (f : Q → ℝ) :
    (∫ q : Q, f (-q) ∂compactHaar Q) = ∫ q : Q, f q ∂compactHaar Q := by
  have h := integral_mul_left_eq_self (μ := SU2HaarTilt.haar) f (-1 : Q)
  simpa only [neg_one_mul] using h

variable [NeZero n]

theorem localAction_bounds (β : ℝ) (hβ : 0 ≤ β) (U : State n L) (a : Link n L) (q : Q) :
    localAction n L β U a q ∈ Set.Icc 0 (24 * β) := by
  have hdeg := WilsonCylinderInfluenceGeometry.incident_degree_le n L a
  simp only [localAction, ContinuousMap.coe_mk]
  have hsum0 : 0 ≤ ∑ p ∈ incidentFaces (incidentLinks n L) a,
      plaquetteTerm n L (Function.update U a q) p :=
    Finset.sum_nonneg fun p _ => (plaquetteTerm_bounds n L _ p).1
  have hsum1 : ∑ p ∈ incidentFaces (incidentLinks n L) a,
      plaquetteTerm n L (Function.update U a q) p ≤ 24 := by
    calc _ ≤ ∑ _p ∈ incidentFaces (incidentLinks n L) a, (4 : ℝ) :=
          Finset.sum_le_sum fun p _ => (plaquetteTerm_bounds n L _ p).2
      _ = 4 * (incidentFaces (incidentLinks n L) a).card := by simp; ring
      _ ≤ 4 * 6 := by gcongr; exact_mod_cast hdeg
      _ = 24 := by norm_num
  exact ⟨mul_nonneg hβ hsum0, by nlinarith⟩

theorem localAction_antipode (β : ℝ) (heven : 2 ∣ n) (U : State n L) (a : Link n L) (q : Q) :
    localAction n L β U a (-q) =
      4 * β * (incidentFaces (incidentLinks n L) a).card - localAction n L β U a q := by
  simp only [localAction, ContinuousMap.coe_mk]
  have h : ∀ p ∈ incidentFaces (incidentLinks n L) a,
      plaquetteTerm n L (Function.update U a (-q)) p =
        4 - plaquetteTerm n L (Function.update U a q) p := by
    intro p hp
    have hp' : a ∈ incidentLinks n L p := (mem_incidentFaces _ _ _).mp hp
    simp only [plaquetteTerm, plaquette_antipode n L heven U a p hp' q]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]
  simp
  ring

/-- Base Haar `L²` norm of the conditional action change caused by one exterior link. -/
theorem localAction_difference_sq (β : ℝ) (heven : 2 ∣ n)
    (a b : Link n L) (hab : a ≠ b) (U V : State n L)
    (hUV : ∀ e, e ≠ b → U e = V e) :
    (∫ q : Q, (localAction n L β U a q - localAction n L β V a q) ^ 2 ∂compactHaar Q) ≤
      4 * β ^ 2 * (FiniteIncidenceInfluence.multiplicity (incidentLinks n L) a b : ℝ) ^ 2 := by
  set S := sharedFaces (incidentLinks n L) a b
  have hS : ∀ p ∈ S, a ∈ incidentLinks n L p := by
    intro p hp
    simp only [S, FiniteIncidenceInfluence.sharedFaces, if_neg hab, Finset.mem_inter] at hp
    exact (mem_incidentFaces _ _ _).mp hp.1
  let D : Plaquette n L → Q → ℝ := fun p q =>
    plaquetteTerm n L (Function.update U a q) p - plaquetteTerm n L (Function.update V a q) p
  have hpt (q : Q) : (localAction n L β U a q - localAction n L β V a q) ^ 2 ≤
      β ^ 2 * (S.card * ∑ p ∈ S, D p q ^ 2) := by
    rw [localAction_difference n L β a b hab U V hUV q, mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq) (sq_nonneg β)
  have hcont (p : Plaquette n L) (W : State n L) :
      Continuous (fun q : Q => plaquetteTerm n L (Function.update W a q) p) :=
    (plaquetteTerm_continuous n L p).comp (continuous_const.update a continuous_id)
  have hDc (p : Plaquette n L) : Continuous (D p) := (hcont p U).sub (hcont p V)
  have hD (p : Plaquette n L) (hp : p ∈ S) : (∫ q : Q, D p q ^ 2 ∂compactHaar Q) ≤ 4 := by
    have hpa := hS p hp
    have h2 (W : State n L) : (∫ q : Q,
        (character (plaquetteProduct n L (Function.update W a q) p)).re ^ 2
          ∂compactHaar Q) = 1 := plaquette_haar_square n L heven W a p hpa
    have hc (W : State n L) : Continuous (fun q : Q =>
        (character (plaquetteProduct n L (Function.update W a q) p)).re) := by
      have := hcont p W
      simp only [plaquetteTerm] at this
      have h' := (continuous_const (y := (2 : ℝ))).sub this
      simpa using h'
    have hi (W : State n L) : Integrable (fun q : Q =>
        2 * (character (plaquetteProduct n L (Function.update W a q) p)).re ^ 2)
        (compactHaar Q) :=
      SymmetricGibbsInfluence.integrable_of_continuous _ (continuous_const.mul ((hc W).pow 2))
    calc (∫ q : Q, D p q ^ 2 ∂compactHaar Q) ≤ ∫ q : Q,
          (2 * (character (plaquetteProduct n L (Function.update U a q) p)).re ^ 2 +
           2 * (character (plaquetteProduct n L (Function.update V a q) p)).re ^ 2)
            ∂compactHaar Q := by
          apply integral_mono
            (SymmetricGibbsInfluence.integrable_of_continuous _ ((hDc p).pow 2))
            ((hi U).add (hi V))
          intro q
          simp only [Pi.add_apply, D, plaquetteTerm]
          set x := (character (plaquetteProduct n L (Function.update U a q) p)).re
          set y := (character (plaquetteProduct n L (Function.update V a q) p)).re
          nlinarith [sq_nonneg (x + y)]
      _ = 4 := by
          rw [integral_add (hi U) (hi V), integral_const_mul, integral_const_mul, h2, h2]
          norm_num
  have hint : Integrable (fun q : Q => β ^ 2 * (S.card * ∑ p ∈ S, D p q ^ 2))
      (compactHaar Q) :=
    SymmetricGibbsInfluence.integrable_of_continuous _
      (continuous_const.mul (continuous_const.mul
        (continuous_finset_sum _ fun p _ => (hDc p).pow 2)))
  calc _ ≤ ∫ q : Q, β ^ 2 * (S.card * ∑ p ∈ S, D p q ^ 2) ∂compactHaar Q :=
        integral_mono (SymmetricGibbsInfluence.integrable_of_continuous _
          (((localAction n L β U a).continuous.sub (localAction n L β V a).continuous).pow 2))
          hint hpt
    _ = β ^ 2 * (S.card * ∑ p ∈ S, ∫ q : Q, D p q ^ 2 ∂compactHaar Q) := by
        rw [integral_const_mul, integral_const_mul, integral_finset_sum _ fun p _ =>
          SymmetricGibbsInfluence.integrable_of_continuous _ ((hDc p).pow 2)]
    _ ≤ β ^ 2 * (S.card * ∑ _p ∈ S, (4 : ℝ)) := by
        gcongr with p hp
        exact hD p hp
    _ = _ := by simp [FiniteIncidenceInfluence.multiplicity, S]; ring

/-- The sharp influence coefficient per shared square. -/
def sharpCoefficient (β : ℝ) (a b : Link n L) : ℝ :=
  β * Real.sqrt (Real.cosh (12 * β)) * (FiniteIncidenceInfluence.multiplicity (incidentLinks n L) a b : ℝ)

theorem sharpCoefficient_nonneg (β : ℝ) (hβ : 0 ≤ β) (a b : Link n L) :
    0 ≤ sharpCoefficient n L β a b := by
  unfold sharpCoefficient; positivity

/-- **Sharp actual conditional influence** of one exterior link on one Wilson link law. -/
theorem coordinateLaw_sharp_influence (β : ℝ) (hβ : 0 ≤ β) (heven : 2 ∣ n)
    (a b : Link n L) (U V : State n L) (hUV : ∀ e, e ≠ b → U e = V e)
    (G : Q → ℝ) (hG : Continuous G) (g d : ℝ) (hd : 0 ≤ d)
    (hGb : ∀ q, G q ∈ Set.Icc g (g + d)) :
    |(∫ q, G q ∂coordinateLaw n L β U a) - (∫ q, G q ∂coordinateLaw n L β V a)| ≤
      sharpCoefficient n L β a b * d := by
  by_cases hab : a = b
  · subst b
    rw [coordinateLaw_self n L β a U V hUV]
    simp [sharpCoefficient]
  rw [coordinateLaw_eq_local, coordinateLaw_eq_local]
  have h := SymmetricGibbsInfluence.symmetric_action_difference (compactHaar Q)
    (localAction n L β V a) (localAction n L β U a) G
    (localAction n L β V a).continuous (localAction n L β U a).continuous hG
    (fun q => -q) (fun f => haar_antipode f)
    (4 * β * (incidentFaces (incidentLinks n L) a).card) (24 * β) (by positivity)
    (fun q => localAction_antipode n L β heven V a q)
    (fun q => localAction_antipode n L β heven U a q)
    (fun q => localAction_bounds n L β hβ V a q) (fun q => localAction_bounds n L β hβ U a q)
    g d hd hGb
  have hsq := localAction_difference_sq n L β heven a b hab V U (fun e he => (hUV e he).symm)
  have hm : 0 ≤ (FiniteIncidenceInfluence.multiplicity (incidentLinks n L) a b : ℝ) :=
    Nat.cast_nonneg _
  have hcosh : 0 ≤ Real.cosh (12 * β) := (Real.cosh_pos _).le
  have hroot : Real.sqrt (Real.cosh (24 * β / 2) *
      ∫ q : Q, (localAction n L β V a q - localAction n L β U a q) ^ 2 ∂compactHaar Q) ≤
      2 * β * (FiniteIncidenceInfluence.multiplicity (incidentLinks n L) a b : ℝ) * Real.sqrt (Real.cosh (12 * β)) := by
    rw [show 24 * β / 2 = 12 * β by ring]
    calc _ ≤ Real.sqrt (Real.cosh (12 * β) * (4 * β ^ 2 * (FiniteIncidenceInfluence.multiplicity (incidentLinks n L) a b : ℝ) ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq hcosh)
      _ = Real.sqrt ((2 * β * (FiniteIncidenceInfluence.multiplicity (incidentLinks n L) a b : ℝ)) ^ 2) * Real.sqrt (Real.cosh (12 * β)) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; ring
      _ = _ := by rw [Real.sqrt_sq (by positivity)]
  calc _ ≤ d / 2 * Real.sqrt (Real.cosh (24 * β / 2) *
        ∫ q : Q, (localAction n L β V a q - localAction n L β U a q) ^ 2 ∂compactHaar Q) := h
    _ ≤ d / 2 * (2 * β * (FiniteIncidenceInfluence.multiplicity (incidentLinks n L) a b : ℝ) * Real.sqrt (Real.cosh (12 * β))) :=
        mul_le_mul_of_nonneg_left hroot (by linarith)
    _ = sharpCoefficient n L β a b * d := by rw [sharpCoefficient]; ring

/-- The parallel-update influence premise with the sharp coefficient. -/
theorem sharpLocalInfluence (β : ℝ) (hβ : 0 ≤ β) (heven : 2 ∣ n) :
    ParallelOscillation.LocalInfluence (fun a U => coordinateLaw n L β U a)
      (sharpCoefficient n L β) := by
  intro a b U V hUV G d hG
  obtain ⟨c, hcd, hb⟩ := ParallelOscillation.interval_of_oscillation G d hG
  exact coordinateLaw_sharp_influence n L β hβ heven a b U V hUV G G.continuous c d
    (by linarith) hb

/-- Row sums of the sharp coefficient: at most `18 β sqrt(cosh(12β))`. -/
theorem sharpCoefficient_row_le (β : ℝ) (hβ : 0 ≤ β) (a : Link n L) :
    ∑ b, sharpCoefficient n L β a b ≤ 18 * (β * Real.sqrt (Real.cosh (12 * β))) := by
  have h := WilsonCylinderInfluenceGeometry.multiplicity_row_le n L a
  simp only [sharpCoefficient, ← Finset.mul_sum]
  have hk : 0 ≤ β * Real.sqrt (Real.cosh (12 * β)) := by positivity
  have h' : (∑ b, (FiniteIncidenceInfluence.multiplicity (incidentLinks n L) a b : ℝ)) ≤ 18 := by exact_mod_cast h
  nlinarith

end
end UnifiedTheory.Clay.YangMills.WilsonCylinderSharpInfluence
