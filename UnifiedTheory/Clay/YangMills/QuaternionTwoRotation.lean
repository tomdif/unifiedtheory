/- Two unit vectors suffice for local response detection. When their radial
projections oppose, a rotation preserving their sum exposes a tangent
component of the gradient. These are pointwise geometric statements. -/
import UnifiedTheory.Clay.YangMills.QuaternionPairedRotation
import UnifiedTheory.Clay.YangMills.SU2NonlinearResponseRotation

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.QuaternionTwoRotation
noncomputable section
open QuaternionRotationFrame QuaternionPairedRotation
open scoped Quaternion RealInnerProductSpace

theorem common_tangent_three (V U g : ℍ) :
    ∃ W : ℍ, ‖W‖ = 1 ∧ ⟪V, W⟫ = 0 ∧ ⟪U, W⟫ = 0 ∧ ⟪g, W⟫ = 0 := by
  classical
  let K := Submodule.span ℝ (({V, U, g} : Finset ℍ) : Set ℍ)
  have hc : ({V, U, g} : Finset ℍ).card ≤ 3 := by
    have h := Finset.card_insert_le V ({U, g} : Finset ℍ)
    have h' := Finset.card_insert_le U ({g} : Finset ℍ)
    simp only [Finset.card_singleton] at h'
    omega
  have hd : Module.finrank ℝ K ≤ 3 :=
    (finrank_span_finset_le_card ({V, U, g} : Finset ℍ)).trans hc
  have hne : Kᗮ ≠ ⊥ := by
    intro h
    have hdim := K.finrank_add_finrank_orthogonal
    rw [h, finrank_bot, add_zero, Quaternion.finrank_eq_four] at hdim
    omega
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff Kᗮ).mp hne
  refine ⟨‖z‖⁻¹ • z, norm_smul_inv_norm hz0, ?_, ?_, ?_⟩
  all_goals
    rw [real_inner_smul_right,
      Submodule.inner_right_of_mem_orthogonal
        (show _ ∈ K from Submodule.subset_span (by simp)) hz, mul_zero]

theorem sum_or_difference (a b ell : ℝ) (ha : ell / 2 ≤ |a|) (hb : ell / 2 ≤ |b|) :
    ell ≤ |a + b| ∨ ell ≤ |a - b| := by
  rcases le_total 0 a with hpa | hna <;> rcases le_total 0 b with hpb | hnb
  · left
    rw [abs_of_nonneg hpa] at ha
    rw [abs_of_nonneg hpb] at hb
    rw [abs_of_nonneg (add_nonneg hpa hpb)]
    linarith
  · right
    rw [abs_of_nonneg hpa] at ha
    rw [abs_of_nonpos hnb] at hb
    rw [abs_of_nonneg (sub_nonneg.mpr (hnb.trans hpa))]
    linarith
  · right
    rw [abs_of_nonpos hna] at ha
    rw [abs_of_nonneg hpb] at hb
    rw [abs_of_nonpos (sub_nonpos.mpr (hna.trans hpb))]
    linarith
  · left
    rw [abs_of_nonpos hna] at ha
    rw [abs_of_nonpos hnb] at hb
    rw [abs_of_nonpos (add_nonpos hna hnb)]
    linarith

theorem gradient_trichotomy (g V U : ℍ) (hV : ‖V‖ = 1) (hU : ‖U‖ = 1)
    (ell : ℝ) (hEll : 0 < ell) (hg : ell ≤ ‖g‖) :
    ell / 2 ≤ ‖projection g V‖ ∨ ell / 2 ≤ ‖projection g U‖ ∨
      ell ≤ |⟪g, V + U⟫| ∨ ell ≤ |⟪g, V - U⟫| := by
  by_cases hpV : ell / 2 ≤ ‖projection g V‖
  · exact Or.inl hpV
  by_cases hpU : ell / 2 ≤ ‖projection g U‖
  · exact Or.inr (Or.inl hpU)
  have ha (Z : ℍ) (hZ : ‖Z‖ = 1) (hp : ¬ell / 2 ≤ ‖projection g Z‖) :
      ell / 2 ≤ |⟪g, Z⟫| := by
    have hs := projection_square g Z hZ
    have hpi := lt_of_not_ge hp
    have hab := abs_nonneg ⟪g, Z⟫
    have habs := sq_abs ⟪g, Z⟫
    by_contra h
    have hh := lt_of_not_ge h
    nlinarith [norm_nonneg g, norm_nonneg (projection g Z)]
  have h := sum_or_difference (⟪g, V⟫) (⟪g, U⟫) ell (ha V hV hpV) (ha U hU hpU)
  exact Or.inr (Or.inr (by simpa only [inner_add_right, inner_sub_right] using h))

theorem rotate_orthogonal (E W : ℍ) (hE : ‖E‖ = 1) (hW : ‖W‖ = 1)
    (hEW : ⟪E, W⟫ = 0) (t : ℝ) :
    ⟪move E W t, move W (-E) t⟫ = 0 := by
  have hWE : ⟪W, E⟫ = 0 := (real_inner_comm W E).symm.trans hEW
  simp only [move, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_neg_right,
    real_inner_self_eq_norm_sq, hE, hW, hEW, hWE]
  ring

/-- The preparatory motion preserves the total field exactly. Its new
tangent sees a controlled part of a gradient opposing the two staples. -/
theorem null_pair_rotation (g V U : ℍ) (hV : ‖V‖ = 1) (hU : ‖U‖ = 1)
    (ell t : ℝ) (hEll : 0 < ell) (ht : 0 < t) (ht1 : t ≤ 1)
    (hgrad : ell ≤ |⟪g, V - U⟫|) :
    ∃ V' U' W' : ℍ, ‖V'‖ = 1 ∧ ‖U'‖ = 1 ∧ ‖W'‖ = 1 ∧
      V'+U' = V + U ∧ ‖V'-V‖ ≤ 2 * t ∧ ‖U'-U‖ ≤ 2 * t ∧
      ⟪V', W'⟫ = 0 ∧ ell * t / 2 ≤ |⟪g, W'⟫| := by
  obtain ⟨W, hW, hVW, hUW, hgW⟩ := common_tangent_three V U g
  let H : ℍ := (1 / 2 : ℝ) • (V + U)
  let D : ℍ := (1 / 2 : ℝ) • (V - U)
  let r : ℝ := ‖D‖
  have hD : D ≠ 0 := by
    intro h
    have he : V - U = (2 : ℝ) • D := by dsimp [D]; module
    rw [he, h, smul_zero, inner_zero_right, abs_zero] at hgrad
    linarith
  have hr : 0 < r := norm_pos_iff.mpr hD
  have hr1 : r ≤ 1 := by
    have h := norm_sub_le V U
    dsimp [r, D]
    rw [norm_smul, Real.norm_eq_abs]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<1 / 2)]
    rw [hV, hU] at h
    linarith
  let E : ℍ := r⁻¹ • D
  have hE : ‖E‖ = 1 := norm_smul_inv_norm hD
  have hDE : r • E = D := by
    dsimp [E]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hHD : ⟪H, D⟫ = 0 := by
    dsimp [H, D]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_sub_right, real_inner_self_eq_norm_sq, hV, hU]
    rw [real_inner_comm U V]
    ring
  have hHE : ⟪H, E⟫ = 0 := by dsimp [E]; rw [real_inner_smul_right, hHD, mul_zero]
  have hHW : ⟪H, W⟫ = 0 := by
    dsimp [H]
    rw [real_inner_smul_left, inner_add_left, hVW, hUW, add_zero, mul_zero]
  have hEW : ⟪E, W⟫ = 0 := by
    dsimp [E, D]
    rw [real_inner_smul_left, real_inner_smul_left, inner_sub_left,
      hVW, hUW, sub_self, mul_zero, mul_zero]
  have hHV : H + D = V := by dsimp [H, D]; module
  have hHU : H - D = U := by dsimp [H, D]; module
  have hnorm : ‖H‖^2 + r^2 = 1 := by
    have h := norm_add_sq_real H D
    rw [hHV, hV, hHD] at h
    dsimp [r]
    nlinarith
  let P := move E W t
  let T := move W (-E) t
  have hP : ‖P‖ = 1 := move_norm E W hE hW hEW t
  have hWE : ⟪W, -E⟫ = 0 := by
    have hWE0 : ⟪W, E⟫ = 0 := (real_inner_comm W E).symm.trans hEW
    rw [inner_neg_right, hWE0, neg_zero]
  have hT : ‖T‖ = 1 := move_norm W (-E) hW (by simpa only [norm_neg] using hE) hWE t
  have hHP : ⟪H, P⟫ = 0 := by
    dsimp [P, move]
    rw [inner_add_right, real_inner_smul_right H E (cosine t), real_inner_smul_right H W (sine t),
      hHE, hHW, mul_zero, mul_zero, add_zero]
  have hHT : ⟪H, T⟫ = 0 := by
    dsimp [T, move]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right,
      hHW, hHE, neg_zero, mul_zero, mul_zero, add_zero]
  have hPT : ⟪P, T⟫ = 0 := rotate_orthogonal E W hE hW hEW t
  have hnplus : ‖H + r • P‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [norm_add_sq_real, norm_smul r P, Real.norm_eq_abs, hP, mul_one, sq_abs,
      real_inner_smul_right H P r, hHP, mul_zero, mul_zero, add_zero]
    simpa only [one_pow] using hnorm
  have hnminus : ‖H - r • P‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [norm_sub_sq_real, norm_smul r P, Real.norm_eq_abs, hP, mul_one, sq_abs,
      real_inner_smul_right H P r, hHP, mul_zero, mul_zero, sub_zero]
    simpa only [one_pow] using hnorm
  have hdist : ‖r • P - D‖ ≤ 2 * t := by
    rw [←hDE, ←smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have h := move_distance E W hE hW hEW t
    rw [abs_of_pos ht] at h
    calc
      r * ‖P - E‖ ≤ r * (2 * t) := mul_le_mul_of_nonneg_left h hr.le
      _ ≤ 2 * t := by nlinarith
  have hgg : ell / 2 ≤ |⟪g, E⟫| := by
    have he : V - U = (2 * r) • E := by rw [mul_smul, hDE]; dsimp [D]; module
    rw [he, real_inner_smul_right, abs_mul, abs_of_pos (by positivity : 0<2 * r)] at hgrad
    nlinarith [abs_nonneg ⟪g, E⟫]
  have hsignal : ell * t / 2 ≤ |⟪g, T⟫| := by
    dsimp [T, move]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hgW, mul_zero,
      zero_add, inner_neg_right, abs_mul, abs_neg]
    have hs := SU2NonlinearResponseRotation.sine_lower t ht.le ht1
    rw [abs_of_nonneg (ht.le.trans hs)]
    have h := mul_le_mul hs hgg (by positivity) (ht.le.trans hs)
    nlinarith
  refine ⟨H + r • P, H - r • P, T, hnplus, hnminus, hT, ?_, ?_, ?_, ?_, hsignal⟩
  · dsimp [H]
    module
  · have he : H + r • P - V = r • P - D := by rw [←hHV]; module
    rwa [he]
  · have he : H - r • P - U = -(r • P - D) := by rw [←hHU]; module
    rwa [he, norm_neg]
  · rw [inner_add_left, real_inner_smul_left P T r, hHT, hPT, mul_zero, add_zero]

end
end UnifiedTheory.Clay.YangMills.QuaternionTwoRotation
