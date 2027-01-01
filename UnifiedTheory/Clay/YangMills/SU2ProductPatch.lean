/- Quantitative neighborhoods in a finite product of actual SU(2) links. -/
import UnifiedTheory.Clay.YangMills.SU2HaarChordBall
import Mathlib.Topology.MetricSpace.Lipschitz

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.SU2ProductPatch
noncomputable section
open MeasureTheory RegulatedGauge SU2QuaternionEquivalence
open scoped Quaternion

variable {I : Type*} [Fintype I]

def CoordinateBound (f : (I → UnitQuaternion) → ℝ) (L : ℝ) : Prop :=
  ∀ i u v, (∀ j, j ≠ i → u j = v j) → |f u-f v| ≤ L*‖(u i : ℍ)-(v i : ℍ)‖

theorem global_bound (f : (I → UnitQuaternion) → ℝ) (L : ℝ)
    (hf : CoordinateBound f L) (u v : I → UnitQuaternion) :
    |f u-f v| ≤ L*∑ i, ‖(u i : ℍ)-(v i : ℍ)‖ := by
  classical
  let w (S : Finset I) (i : I) := if i ∈ S then u i else v i
  have h (S : Finset I) : |f (w S)-f v| ≤ L*∑ i ∈ S, ‖(u i : ℍ)-(v i : ℍ)‖ := by
    induction S using Finset.induction_on with
    | empty =>
      have he : w ∅ = v := by funext i; simp [w]
      simp only [he, sub_self, abs_zero, Finset.sum_empty, mul_zero, le_refl]
    | @insert i S hi ih =>
      have hc := hf i (w (insert i S)) (w S) (by intro j hj; simp [w,hj])
      simp only [w, Finset.mem_insert_self, ↓reduceIte, if_neg hi] at hc
      have ht := abs_sub_le (f (w (insert i S))) (f (w S)) (f v)
      rw [Finset.sum_insert hi, mul_add]
      linarith
  have he : w Finset.univ = u := by funext i; simp [w]
  simpa only [he] using h Finset.univ

omit [Fintype I] in
theorem continuous_of_coordinate [Finite I] (f : (I → UnitQuaternion) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : CoordinateBound f L) : Continuous f := by
  letI := Fintype.ofFinite I
  have h : LipschitzWith ⟨L*(Fintype.card I : ℝ),by positivity⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have hs : (∑ i, ‖(u i : ℍ)-(v i : ℍ)‖) ≤ (Fintype.card I : ℝ)*dist u v := by
      calc
        _ ≤ ∑ _i : I, dist u v := Finset.sum_le_sum (fun i _ => by
          simpa only [Subtype.dist_eq, dist_eq_norm] using dist_le_pi_dist u v i)
        _ = _ := by simp
    have hg := (global_bound f L hf u v).trans (mul_le_mul_of_nonneg_left hs hL)
    simpa only [Real.dist_eq, NNReal.coe_mk, mul_assoc] using hg
  exact h.continuous

def box (a : I → UnitQuaternion) (K : ℕ) : Set (I → UnitQuaternion) :=
  Set.univ.pi (fun i => SU2HaarChordBall.ball (a i) (8/(K : ℝ)))

omit [Fintype I] in
theorem box_measurable [Finite I] (a : I → UnitQuaternion) (K : ℕ) : MeasurableSet (box a K) := by
  letI := Fintype.ofFinite I
  exact MeasurableSet.univ_pi (fun i => SU2HaarChordBall.ball_measurable (a i) (8/(K : ℝ)))

theorem box_mass (a : I → UnitQuaternion) (K : ℕ) (hK : 0 < K) :
    1/(2*(K : ℝ)+1)^(8*Fintype.card I) ≤
      (Measure.pi (fun _ : I => compactHaar UnitQuaternion)).real (box a K) := by
  have h := Finset.prod_le_prod (s := Finset.univ)
    (fun (_ : I) _ => show 0 ≤ 1/(2*(K : ℝ)+1)^8 by positivity)
    (fun i _ => SU2HaarChordBall.ball_mass (a i) K hK)
  change _ ≤ (Measure.pi (fun _ : I => compactHaar UnitQuaternion)
    (Set.univ.pi (fun i => SU2HaarChordBall.ball (a i) (8/(K : ℝ))))).toReal
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  convert h using 1
  simp only [Finset.prod_const, Finset.card_univ, div_pow, one_pow, ← pow_mul]

theorem box_variation (f : (I → UnitQuaternion) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : CoordinateBound f L) (a u : I → UnitQuaternion) (K : ℕ) (hu : u ∈ box a K) :
    |f u-f a| ≤ L*(Fintype.card I : ℝ)*(8/(K : ℝ)) := by
  have hs : (∑ i, ‖(u i : ℍ)-(a i : ℍ)‖) ≤ (Fintype.card I : ℝ)*(8/(K : ℝ)) := by
    calc
      _ ≤ ∑ _i : I, (8/(K : ℝ)) := Finset.sum_le_sum (fun i _ => hu i (Set.mem_univ i))
      _ = _ := by simp
  simpa only [mul_assoc] using (global_bound f L hf u a).trans
    (mul_le_mul_of_nonneg_left hs hL)

end
end UnifiedTheory.Clay.YangMills.SU2ProductPatch
