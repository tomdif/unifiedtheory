/- Single and paired unit-quaternion motions. A common tangent exists in
four real dimensions. Opposite tangent motions cancel exactly in the sum,
leaving a quadratic radial displacement. These are deterministic geometric
facts; configuration-dependent choices are not asserted to preserve Haar. -/
import UnifiedTheory.Clay.YangMills.QuaternionRotationFrame
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.QuaternionPairedRotation
noncomputable section
open QuaternionRotationFrame
open scoped Quaternion RealInnerProductSpace

theorem common_tangent (V W : ℍ) :
    ∃ Z : ℍ, ‖Z‖ = 1 ∧ ⟪V,Z⟫ = 0 ∧ ⟪W,Z⟫ = 0 := by
  classical
  let K := Submodule.span ℝ (({V,W} : Finset ℍ) : Set ℍ)
  have hc : ({V,W} : Finset ℍ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hd : Module.finrank ℝ K ≤ 2 := (finrank_span_finset_le_card ({V,W} : Finset ℍ)).trans hc
  have hne : Kᗮ ≠ ⊥ := by
    intro h
    have hdim := K.finrank_add_finrank_orthogonal
    rw [h, finrank_bot, add_zero, Quaternion.finrank_eq_four] at hdim
    omega
  obtain ⟨z,hz,hz0⟩ := (Submodule.ne_bot_iff Kᗮ).mp hne
  refine ⟨‖z‖⁻¹ • z, norm_smul_inv_norm hz0, ?_, ?_⟩
  · rw [real_inner_smul_right,
      Submodule.inner_right_of_mem_orthogonal (show V ∈ K from Submodule.subset_span (by simp)) hz,
      mul_zero]
  · rw [real_inner_smul_right,
      Submodule.inner_right_of_mem_orthogonal (show W ∈ K from Submodule.subset_span (by simp)) hz,
      mul_zero]

def projection (g V : ℍ) : ℍ := g - ⟪g,V⟫ • V

theorem projection_square (g V : ℍ) (hV : ‖V‖ = 1) :
    ‖projection g V‖^2 = ‖g‖^2 - ⟪g,V⟫^2 := by
  unfold projection
  rw [norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, hV, mul_one, real_inner_smul_right, sq_abs]
  ring

theorem projection_orthogonal (g V : ℍ) (hV : ‖V‖ = 1) : ⟪V,projection g V⟫ = 0 := by
  unfold projection
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hV]
  rw [real_inner_comm V g]
  ring

theorem unit_gradient_tangent (g V : ℍ) (hV : ‖V‖ = 1) (hp : projection g V ≠ 0) :
    ∃ W : ℍ, ‖W‖ = 1 ∧ ⟪V,W⟫ = 0 ∧ ⟪g,W⟫ = ‖projection g V‖ := by
  refine ⟨‖projection g V‖⁻¹ • projection g V, norm_smul_inv_norm hp, ?_, ?_⟩
  · rw [real_inner_smul_right, projection_orthogonal g V hV, mul_zero]
  · have hi : ⟪g,projection g V⟫ = ‖projection g V‖^2 := by
      rw [projection_square g V hV]
      simp only [projection, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rw [real_inner_smul_right, hi]
    field_simp

theorem three_projections_pair (a : Fin 3 → ℝ) (ell : ℝ)
    (ha : ∀ i, ell / 2 ≤ |a i|) :
    ∃ i j : Fin 3, i ≠ j ∧ ell ≤ |a i+a j| := by
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  rcases le_total 0 (a 0) with hp0 | hn0
  · rw [abs_of_nonneg hp0] at h0
    rcases le_total 0 (a 1) with hp1 | hn1
    · refine ⟨0,1,by decide,?_⟩
      rw [abs_of_nonneg hp1] at h1
      rw [abs_of_nonneg (add_nonneg hp0 hp1)]
      linarith
    · rw [abs_of_nonpos hn1] at h1
      rcases le_total 0 (a 2) with hp2 | hn2
      · refine ⟨0,2,by decide,?_⟩
        rw [abs_of_nonneg hp2] at h2
        rw [abs_of_nonneg (add_nonneg hp0 hp2)]
        linarith
      · refine ⟨1,2,by decide,?_⟩
        rw [abs_of_nonpos hn2] at h2
        rw [abs_of_nonpos (add_nonpos hn1 hn2)]
        linarith
  · rw [abs_of_nonpos hn0] at h0
    rcases le_total 0 (a 1) with hp1 | hn1
    · rw [abs_of_nonneg hp1] at h1
      rcases le_total 0 (a 2) with hp2 | hn2
      · refine ⟨1,2,by decide,?_⟩
        rw [abs_of_nonneg hp2] at h2
        rw [abs_of_nonneg (add_nonneg hp1 hp2)]
        linarith
      · refine ⟨0,2,by decide,?_⟩
        rw [abs_of_nonpos hn2] at h2
        rw [abs_of_nonpos (add_nonpos hn0 hn2)]
        linarith
    · refine ⟨0,1,by decide,?_⟩
      rw [abs_of_nonpos hn1] at h1
      rw [abs_of_nonpos (add_nonpos hn0 hn1)]
      linarith

/-- Either one tangent projection is substantial or two radial projections
have the same sign and a substantial sum. Three unit vectors suffice. -/
theorem gradient_dichotomy (g : ℍ) (V : Fin 3 → ℍ) (hV : ∀ i, ‖V i‖ = 1)
    (ell : ℝ) (hEll : 0 < ell) (hg : ell ≤ ‖g‖) :
    (∃ i, ell/2 ≤ ‖projection g (V i)‖) ∨
      (∃ i j : Fin 3, i ≠ j ∧ ell ≤ |⟪g,V i+V j⟫|) := by
  by_cases hp : ∃ i, ell/2 ≤ ‖projection g (V i)‖
  · exact Or.inl hp
  · right
    push_neg at hp
    have ha (i : Fin 3) : ell/2 ≤ |⟪g,V i⟫| := by
      have hs := projection_square g (V i) (hV i)
      have hpi := hp i
      have hab := abs_nonneg ⟪g,V i⟫
      have habs := sq_abs ⟪g,V i⟫
      by_contra h
      have hh : |⟪g,V i⟫| < ell/2 := lt_of_not_ge h
      nlinarith [norm_nonneg g, norm_nonneg (projection g (V i))]
    obtain ⟨i,j,hij,h⟩ := three_projections_pair (fun i => ⟪g,V i⟫) ell ha
    exact ⟨i,j,hij,by simpa only [inner_add_right] using h⟩

def move (V W : ℍ) (t : ℝ) : ℍ := cosine t • V + sine t • W

theorem move_norm (V W : ℍ) (hV : ‖V‖ = 1) (hW : ‖W‖ = 1)
    (hVW : ⟪V, W⟫ = 0) (t : ℝ) : ‖move V W t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  unfold move
  rw [norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, hV, hW, mul_one, sq_abs,
    real_inner_smul_left, real_inner_smul_right, hVW, mul_zero, add_zero]
  simpa only [one_pow] using circle t

theorem move_distance (V W : ℍ) (hV : ‖V‖ = 1) (hW : ‖W‖ = 1)
    (hVW : ⟪V, W⟫ = 0) (t : ℝ) : ‖move V W t-V‖ ≤ 2*|t| := by
  have hn := move_norm V W hV hW hVW t
  have hWV : ⟪W,V⟫ = 0 := (real_inner_comm W V).symm.trans hVW
  have he : ‖move V W t-V‖^2*(1+t^2) = 4*t^2 := by
    rw [norm_sub_sq_real, hn, hV]
    simp only [move, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hV, hWV, mul_zero, add_zero, one_pow, mul_one]
    unfold cosine
    field_simp
    ring
  nlinarith [mul_nonneg (sq_nonneg ‖move V W t-V‖) (sq_nonneg t),
    norm_nonneg (move V W t-V), abs_nonneg t, sq_abs t]

theorem deficit_upper (t : ℝ) : 1-cosine t ≤ 2*t^2 := by
  have he : 1-cosine t = 2*t^2/(1+t^2) := by
    unfold cosine
    field_simp
    ring
  rw [he]
  apply (div_le_iff₀ (by positivity : 0 < 1+t^2)).mpr
  nlinarith [sq_nonneg (t^2)]

/-- The simultaneous tangent changes cancel before evaluating a response. -/
theorem paired_displacement (V U W : ℍ) (t : ℝ) :
    (move V W t-V)+(move U (-W) t-U) = (cosine t-1) • (V+U) := by
  unfold move
  module

theorem paired_distance (V U W : ℍ) (hV : ‖V‖ = 1) (hU : ‖U‖ = 1)
    (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    ‖(move V W t-V)+(move U (-W) t-U)‖ ≤ 4*t^2 := by
  rw [paired_displacement, norm_smul, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (cosine_bounds t ht h1).2)]
  have hs : ‖V+U‖ ≤ 2 := by simpa only [hV,hU,show (1:ℝ)+1=2 by norm_num] using norm_add_le V U
  have hd := deficit_upper t
  have h := mul_le_mul hs hd (by linarith [(cosine_bounds t ht h1).2]) (by norm_num)
  nlinarith

end
end UnifiedTheory.Clay.YangMills.QuaternionPairedRotation
