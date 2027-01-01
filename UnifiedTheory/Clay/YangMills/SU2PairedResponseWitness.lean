/- Uniform local oscillation for the actual six-staple SU(2) response.
At beta >= 1, one or two of three non-target unit staples can be moved
by a polynomially small distance to change the response by an explicit
inverse-seventh-power lower bound. This is a pointwise witness, not yet
an integrated variance loss: the chosen motions depend on the exterior. -/
import UnifiedTheory.Clay.YangMills.SU2MeanTaylor
import UnifiedTheory.Clay.YangMills.QuaternionResponseWitness

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.SU2PairedResponseWitness
noncomputable section
open SU2QuaternionEquivalence SU2HaarTilt SU2CovarianceEllipticity SU2MeanTaylor
open QuaternionResponseWitness
open scoped Quaternion RealInnerProductSpace

def response (β : ℝ) (B A : ℍ) : ℝ := 2 - 2*tiltMean β A B
def gradientFloor (β : ℝ) : ℝ := 4*β*floorConstant/(1+12*β)^2
def scale (β : ℝ) : ℝ := floorConstant/(384*β*(1+12*β)^2)
def amplitude (β : ℝ) : ℝ := floorConstant^3/(384^2*β*(1+12*β)^6)

theorem constants_positive (β : ℝ) (hβ : 0 < β) :
    0 < gradientFloor β ∧ 0 < scale β ∧ 0 < amplitude β := by
  have hf := floorConstant_pos
  unfold gradientFloor scale amplitude
  constructor
  · positivity
  constructor <;> positivity

theorem scale_coupling_bound (β : ℝ) (hβ : 0 < β) : β*scale β ≤ 1 := by
  have he : β*scale β = floorConstant/(384*(1+12*β)^2) := by
    unfold scale
    field_simp
  rw [he]
  apply (div_le_one (by positivity : 0 < 384*(1+12*β)^2)).mpr
  have hf := floorConstant_le
  nlinarith [sq_nonneg (12*β)]

theorem scale_conditions (β : ℝ) (hβ : 1 ≤ β) :
    0 < scale β ∧ scale β ≤ 1 ∧ 64*(24*β^2)*scale β = gradientFloor β := by
  have hb : 0 < β := by linarith
  have hp := (constants_positive β hb).2.1
  have hc := scale_coupling_bound β hb
  refine ⟨hp,by nlinarith,?_⟩
  unfold scale gradientFloor
  field_simp
  ring

theorem amplitude_identity (β : ℝ) (hβ : 0 < β) :
    gradientFloor β*(scale β)^2/4 = amplitude β := by
  unfold gradientFloor scale amplitude
  field_simp

/-- The explicit signal floor has only polynomial coupling dependence. -/
theorem amplitude_polynomial (β : ℝ) (hβ : 1 ≤ β) :
    floorConstant^3/(384^2*13^6*β^7) ≤ amplitude β := by
  have hb : 0 < β := by linarith
  have hp : (1+12*β)^6 ≤ (13*β)^6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
  have hd : 384^2*β*(1+12*β)^6 ≤ 384^2*13^6*β^7 := by
    have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ 384^2*β by positivity)
    nlinarith
  unfold amplitude
  exact div_le_div_of_nonneg_left (pow_nonneg floorConstant_pos.le 3)
    (by positivity) hd

theorem response_taylor (β : ℝ) (hβ : 0 ≤ β) (A B : ℍ) (hB : ‖B‖ = 1) :
    TaylorAt (response β B) A ((-2 : ℝ) • gradient β A B) (24*β^2) := by
  intro D
  have h := gradient_taylor β hβ A B D
  rw [hB,mul_one] at h
  have he : response β B (A+D)-response β B A-⟪(-2 : ℝ) • gradient β A B,D⟫ =
      -2*(tiltMean β (A+D) B-tiltMean β A B-⟪gradient β A B,D⟫) := by
    rw [real_inner_smul_left]
    unfold response
    ring
  rw [he,abs_mul]
  norm_num only [abs_neg,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

theorem response_gradient_lower (β : ℝ) (hβ : 0 ≤ β) (A B : ℍ)
    (hA : ‖A‖ ≤ 6) (hB : ‖B‖ = 1) :
    gradientFloor β ≤ ‖(-2 : ℝ) • gradient β A B‖ := by
  have h := gradient_norm_lower β hβ A B hA hB
  rw [norm_smul,Real.norm_eq_abs]
  norm_num only [abs_neg,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  unfold gradientFloor
  calc
    _ = 2*(2*β*floorConstant/(1+12*β)^2) := by ring
    _ ≤ _ := by linarith

/-- Every exterior field with the six-staple norm bound has a witness.
The three selectable unit staples may be any three non-target staples. -/
theorem mean_response_witness (β : ℝ) (hβ : 1 ≤ β) (A B : ℍ)
    (hA : ‖A‖ ≤ 6) (hB : ‖B‖ = 1) (V : Fin 3 → ℍ) (hV : ∀ i, ‖V i‖ = 1) :
    Witness (response β B) A V (gradientFloor β) (scale β) := by
  have hb : 0 < β := by linarith
  have hc := scale_conditions β hβ
  exact exists_witness (response β B) A ((-2 : ℝ) • gradient β A B) V hV
    (24*β^2) (gradientFloor β) (scale β) (response_taylor β hb.le A B hB)
    (by positivity) (constants_positive β hb).1 (response_gradient_lower β hb.le A B hA hB)
    hc.1 hc.2.1 hc.2.2.le

theorem unit_realization (Z : ℍ) (hZ : ‖Z‖ = 1) : ∃ q : UnitQuaternion, (q : ℍ) = Z := by
  have hn : Z ≠ 0 := by intro h; rw [h,norm_zero] at hZ; norm_num at hZ
  refine ⟨orientation Z hn,?_⟩
  have h := orientation_decomposition Z hn
  simpa only [hZ,one_smul] using h.symm

/-- Literal SU(2) replacements, with a common explicit displacement and signal. -/
def LocalChange (β : ℝ) (A B : ℍ) (V : Fin 3 → UnitQuaternion) : Prop :=
  (∃ i : Fin 3, ∃ q : UnitQuaternion, ‖(q : ℍ)-(V i : ℍ)‖ ≤ 2*scale β ∧
    amplitude β ≤ |response β B (A+((q : ℍ)-(V i : ℍ)))-response β B A|) ∨
  (∃ i j : Fin 3, i ≠ j ∧ ∃ q r : UnitQuaternion,
    ‖(q : ℍ)-(V i : ℍ)‖ ≤ 2*scale β ∧ ‖(r : ℍ)-(V j : ℍ)‖ ≤ 2*scale β ∧
    amplitude β ≤ |response β B (A+(((q : ℍ)-(V i : ℍ))+((r : ℍ)-(V j : ℍ))))-response β B A|)

theorem unit_response_witness (β : ℝ) (hβ : 1 ≤ β) (A : ℍ) (B : UnitQuaternion)
    (hA : ‖A‖ ≤ 6) (V : Fin 3 → UnitQuaternion) : LocalChange β A B V := by
  have hw := mean_response_witness β hβ A B hA
    (CStarRing.norm_of_mem_unitary B.property) (fun i => (V i : ℍ))
    (fun i => CStarRing.norm_of_mem_unitary (V i).property)
  have he := amplitude_identity β (by linarith : 0 < β)
  rcases hw with ⟨i,Z,hZ,hd,hf⟩ | ⟨i,j,hij,Z,Y,hZ,hY,hdZ,hdY,hf⟩
  · obtain ⟨q,hq⟩ := unit_realization Z hZ
    rw [he] at hf
    exact Or.inl ⟨i,q,by simpa only [hq] using hd,by simpa only [hq] using hf⟩
  · obtain ⟨q,hq⟩ := unit_realization Z hZ
    obtain ⟨r,hr⟩ := unit_realization Y hY
    rw [he] at hf
    exact Or.inr ⟨i,j,hij,q,r,by simpa only [hq] using hdZ,by simpa only [hr] using hdY,
      by simpa only [hq,hr] using hf⟩

def selectable (i : Fin 3) : Fin 6 := ⟨i.val+1,by omega⟩

theorem selectable_ne_target (i : Fin 3) : selectable i ≠ 0 := by
  intro h
  have hi := congrArg Fin.val h
  simp only [selectable,Fin.val_zero] at hi
  omega

theorem selectable_injective : Function.Injective selectable := by
  intro i j h
  apply Fin.ext
  have hi := congrArg Fin.val h
  simp only [selectable] at hi
  omega

/-- Applied to six genuine unit staples: the target is V 0 and only three
of the other five need be available. This does not yet realize the moves
as individual lattice links or integrate neighborhoods under the Wilson law. -/
theorem six_staple_witness (β : ℝ) (hβ : 1 ≤ β) (V : Fin 6 → UnitQuaternion) :
    LocalChange β (∑ i : Fin 6, (V i : ℍ)) (V 0) (fun i => V (selectable i)) := by
  apply unit_response_witness β hβ
  calc
    ‖∑ i : Fin 6, (V i : ℍ)‖ ≤ ∑ i : Fin 6, ‖(V i : ℍ)‖ := norm_sum_le _ _
    _ = 6 := by simp only [CStarRing.norm_of_mem_unitary (V _).property,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one]

theorem response_lipschitz (β : ℝ) (hβ : 0 ≤ β) (B A C : ℍ) (hB : ‖B‖ = 1) :
    |response β B C-response β B A| ≤ 4*β*‖C-A‖ := by
  have h := mean_difference β hβ A C B
  rw [hB,mul_one] at h
  have he : response β B C-response β B A = -2*(tiltMean β C B-tiltMean β A B) := by
    unfold response
    ring
  rw [he,abs_mul]
  norm_num only [abs_neg,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

def patchRadius (β : ℝ) : ℝ := amplitude β/(16*β)

theorem patch_radius_positive (β : ℝ) (hβ : 0 < β) : 0 < patchRadius β :=
  div_pos (constants_positive β hβ).2.2 (by positivity)

theorem patch_radius_polynomial (β : ℝ) (hβ : 1 ≤ β) :
    floorConstant^3/(16*384^2*13^6*β^8) ≤ patchRadius β := by
  have hb : 0 < β := by linarith
  have h := div_le_div_of_nonneg_right (amplitude_polynomial β hβ)
    (show 0 ≤ 16*β by positivity)
  unfold patchRadius
  convert h using 1
  field_simp

/-- A witness persists on a whole explicit neighborhood. For any proposed
mean, one endpoint has a neighborhood uniformly separated from that mean.
No probability mass or adaptive change of variables is assumed here. -/
theorem centered_patch (β : ℝ) (hβ : 1 ≤ β) (B A C : ℍ) (hB : ‖B‖ = 1)
    (hsep : amplitude β ≤ |response β B C - response β B A|) (m : ℝ) :
    (∀ D : ℍ, ‖D‖ ≤ patchRadius β → amplitude β/4 ≤ |response β B (A+D)-m|) ∨
    (∀ D : ℍ, ‖D‖ ≤ patchRadius β → amplitude β/4 ≤ |response β B (C+D)-m|) := by
  have hb : 0 < β := by linarith
  have ha := (constants_positive β hb).2.2
  have htriangle := abs_sub (response β B C-m) (response β B A-m)
  have he : (response β B C-m)-(response β B A-m) =
      response β B C-response β B A := by ring
  rw [he] at htriangle
  have hfar : amplitude β/2 ≤ |response β B A-m| ∨ amplitude β/2 ≤ |response β B C-m| := by
    by_contra h
    push_neg at h
    linarith
  have hp (P : ℍ) (hP : amplitude β/2 ≤ |response β B P-m|) :
      ∀ D : ℍ, ‖D‖ ≤ patchRadius β → amplitude β/4 ≤ |response β B (P+D)-m| := by
    intro D hD
    have hl := response_lipschitz β hb.le B P (P+D) hB
    rw [add_sub_cancel_left] at hl
    have hs : 4*β*‖D‖ ≤ amplitude β/4 := by
      have h := mul_le_mul_of_nonneg_left hD (show 0 ≤ 4*β by positivity)
      have hh : 4*β*patchRadius β = amplitude β/4 := by
        unfold patchRadius
        field_simp
        norm_num
      rwa [hh] at h
    have ht := abs_sub (response β B (P+D)-m) (response β B (P+D)-response β B P)
    have he' : (response β B (P+D)-m)-(response β B (P+D)-response β B P) =
        response β B P-m := by ring
    rw [he'] at ht
    linarith
  exact hfar.elim (fun h => Or.inl (hp A h)) (fun h => Or.inr (hp C h))

end
end UnifiedTheory.Clay.YangMills.SU2PairedResponseWitness
