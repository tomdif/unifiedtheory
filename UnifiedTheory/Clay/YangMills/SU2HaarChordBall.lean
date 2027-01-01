/- Polynomial Haar mass of actual quaternion chord balls, at every center.
This is reference-measure geometry; no Wilson probability or variance bound
is inferred merely from a Haar volume estimate. -/
import UnifiedTheory.Clay.YangMills.UnitaryHaarNeighborhood
import UnifiedTheory.Clay.YangMills.WilsonStapleSpokes

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.SU2HaarChordBall
noncomputable section
open MeasureTheory RegulatedGauge SU2QuaternionEquivalence SU2QuaternionCoordinates
open UnitaryHaarNeighborhood WilsonStapleSpokes
open scoped Quaternion

def representation : UnitQuaternion →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun q := ⟨toMatrix q,(unitaryToSpecialUnitary q).property.1⟩
  map_one' := Subtype.ext toMatrix_one
  map_mul' p q := Subtype.ext (toMatrix_mul p q)

theorem representation_continuous : Continuous representation :=
  (toMatrix_continuous.comp continuous_subtype_val).subtype_mk
    (fun q => (representation q).property)

/-- The first two complex entries recover the full Euclidean chord. -/
theorem chord_square (q : UnitQuaternion) :
    ‖(q : ℍ)-1‖^2 = ‖(representation q) 0 0-1‖^2 + ‖(representation q) 0 1‖^2 := by
  change ‖(q : ℍ)-1‖^2 = ‖Complex.mk (q : ℍ).re (q : ℍ).imI - 1‖^2 +
    ‖Complex.mk (q : ℍ).imJ (q : ℍ).imK‖^2
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    pow_two, ← Quaternion.normSq_eq_norm_mul_self]
  simp [Quaternion.normSq_def', Complex.normSq_apply]
  ring

theorem nearIdentity_chord (K : ℕ) (q : UnitQuaternion)
    (hq : q ∈ nearIdentity representation K) : ‖(q : ℍ)-1‖ ≤ 8/(K : ℝ) := by
  have h00 : ‖(representation q) 0 0-1‖ ≤ 4/(K : ℝ) := by
    simpa only [nearIdentity, entryRadius, Fintype.card_fin, Nat.cast_ofNat,
      Matrix.one_apply_eq, show (2 : ℝ)*2=4 by norm_num] using hq 0 0
  have h01 : ‖(representation q) 0 1‖ ≤ 4/(K : ℝ) := by
    simpa only [nearIdentity, entryRadius, Fintype.card_fin, Nat.cast_ofNat,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), sub_zero,
      show (2 : ℝ)*2=4 by norm_num] using hq 0 1
  have h0 : 0 ≤ 4/(K : ℝ) := by positivity
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h00 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h01 2
  have he := chord_square q
  have h8 : 8/(K : ℝ) = 2*(4/(K : ℝ)) := by ring
  rw [h8]
  nlinarith [norm_nonneg ((q : ℍ)-1)]

def ball (a : UnitQuaternion) (r : ℝ) : Set UnitQuaternion :=
  {q | ‖(q : ℍ)-(a : ℍ)‖ ≤ r}

theorem ball_measurable (a : UnitQuaternion) (r : ℝ) : MeasurableSet (ball a r) :=
  (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet

theorem identity_ball_mass (K : ℕ) (hK : 0 < K) :
    1/(2*(K : ℝ)+1)^8 ≤ (compactHaar UnitQuaternion).real (ball 1 (8/(K : ℝ))) := by
  have h := nearIdentity_mass_lower representation representation_continuous K hK
  have hs : nearIdentity representation K ⊆ ball 1 (8/(K : ℝ)) := by
    intro q hq
    exact nearIdentity_chord K q hq
  calc
    _ = massLower (Fin 2) K := by norm_num [massLower, Nat.cast_add, Nat.cast_mul]
    _ ≤ _ := h.trans (measureReal_mono hs)

/-- The Haar lower bound is uniform in the center, with no chosen motion map. -/
theorem ball_mass (a : UnitQuaternion) (K : ℕ) (hK : 0 < K) :
    1/(2*(K : ℝ)+1)^8 ≤ (compactHaar UnitQuaternion).real (ball a (8/(K : ℝ))) := by
  have he : (fun q : UnitQuaternion => a*q) ⁻¹' ball a (8/(K : ℝ)) = ball 1 (8/(K : ℝ)) := by
    ext q
    change ‖((a*q : UnitQuaternion) : ℍ)-(a : ℍ)‖ ≤ _ ↔ ‖(q : ℍ)-1‖ ≤ _
    have h := chord_mul_left q 1 a
    simpa only [mul_one, OneMemClass.coe_one] using Iff.of_eq (congrArg (fun z => z ≤ 8/(K : ℝ)) h)
  have hm := (measurePreserving_mul_left (compactHaar UnitQuaternion) a).measure_preimage
    (ball_measurable a (8/(K : ℝ))).nullMeasurableSet
  rw [he] at hm
  simpa only [Measure.real, hm] using identity_ball_mass K hK

/-- A product neighborhood in the three genuine SU(2) link coordinates. -/
def box (a : Fin 3 → UnitQuaternion) (K : ℕ) : Set (Fin 3 → UnitQuaternion) :=
  Set.univ.pi (fun i => ball (a i) (8/(K : ℝ)))

theorem box_measurable (a : Fin 3 → UnitQuaternion) (K : ℕ) : MeasurableSet (box a K) :=
  MeasurableSet.univ_pi (fun i => ball_measurable (a i) (8/(K : ℝ)))

theorem box_mass (a : Fin 3 → UnitQuaternion) (K : ℕ) (hK : 0 < K) :
    1/(2*(K : ℝ)+1)^24 ≤
      (Measure.pi (fun _ : Fin 3 => compactHaar UnitQuaternion)).real (box a K) := by
  have h := Finset.prod_le_prod (s := Finset.univ)
    (fun (_ : Fin 3) _ => show 0 ≤ 1/(2*(K : ℝ)+1)^8 by positivity)
    (fun i _ => ball_mass (a i) K hK)
  change _ ≤ (Measure.pi (fun _ : Fin 3 => compactHaar UnitQuaternion)
    (Set.univ.pi (fun i => ball (a i) (8/(K : ℝ))))).toReal
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  convert h using 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow, ← pow_mul]

end
end UnifiedTheory.Clay.YangMills.SU2HaarChordBall
