/- A deterministic local-oscillation witness using at most two of three
unit vectors. A nonzero ambient gradient and quadratic remainder suffice.
The chosen motions may depend on the configuration; no change-of-measure
claim is made for the resulting adaptive selection. -/
import UnifiedTheory.Clay.YangMills.QuaternionPairedRotation
import UnifiedTheory.Clay.YangMills.SU2NonlinearResponseRotation

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.QuaternionResponseWitness
noncomputable section
open QuaternionRotationFrame QuaternionPairedRotation
open scoped Quaternion RealInnerProductSpace

def TaylorAt (f : ℍ → ℝ) (A g : ℍ) (K : ℝ) : Prop :=
  ∀ D, |f (A+D)-f A-⟪g,D⟫| ≤ K*‖D‖^2

theorem linear_detection (f : ℍ → ℝ) (A g : ℍ) (K : ℝ)
    (hT : TaylorAt f A g K) (D : ℍ) :
    |⟪g,D⟫| ≤ |f (A+D)-f A| + K*‖D‖^2 := by
  have h := hT D
  have ha := abs_sub (f (A+D)-f A) (f (A+D)-f A-⟪g,D⟫)
  have he : (f (A+D)-f A)-(f (A+D)-f A-⟪g,D⟫) = ⟪g,D⟫ := by ring
  rw [he] at ha
  linarith

theorem single_direction (f : ℍ → ℝ) (A g V W : ℍ) (K ell t : ℝ)
    (hT : TaylorAt f A g K) (hK : 0 ≤ K) (hEll : 0 < ell)
    (ht : 0 < t) (ht1 : t ≤ 1) (hscale : 64 * K * t ≤ ell)
    (hV : ‖V‖ = 1) (hW : ‖W‖ = 1) (hVW : ⟪V, W⟫ = 0)
    (hgrad : ell / 2 ≤ ⟪g, W⟫) :
    ∃ Z : ℍ, ‖Z‖ = 1 ∧ ‖Z-V‖ ≤ 2*t ∧
      ell*t^2/4 ≤ |f (A+(Z-V))-f A| := by
  let Dp := move V W t-V
  let Dm := move V (-W) t-V
  have hWm : ‖-W‖ = 1 := by simpa only [norm_neg] using hW
  have hVm : ⟪V,-W⟫ = 0 := by rw [inner_neg_right,hVW,neg_zero]
  have hp : ‖Dp‖ ≤ 2*t := by
    simpa only [abs_of_pos ht] using move_distance V W hV hW hVW t
  have hm : ‖Dm‖ ≤ 2*t := by
    simpa only [abs_of_pos ht] using move_distance V (-W) hV hWm hVm t
  have hTp := linear_detection f A g K hT Dp
  have hTm := linear_detection f A g K hT Dm
  have hKp : K*‖Dp‖^2 ≤ 4*K*t^2 := by
    have h := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg Dp) (by positivity)).mpr hp) hK
    nlinarith
  have hKm : K*‖Dm‖^2 ≤ 4*K*t^2 := by
    have h := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg Dm) (by positivity)).mpr hm) hK
    nlinarith
  have he : ⟪g,Dp⟫-⟪g,Dm⟫ = 2*sine t*⟪g,W⟫ := by
    simp only [Dp,Dm,move,inner_sub_right,inner_add_right,
      real_inner_smul_right,inner_neg_right]
    ring
  have hsum := (le_abs_self (⟪g,Dp⟫-⟪g,Dm⟫)).trans (abs_sub ⟪g,Dp⟫ ⟪g,Dm⟫)
  rw [he] at hsum
  have hs := SU2NonlinearResponseRotation.sine_lower t ht.le ht1
  have hprod := mul_le_mul hs hgrad (by positivity) (by linarith : 0 ≤ sine t)
  have hcost := mul_le_mul_of_nonneg_right hscale ht.le
  have ht2 : t^2 ≤ t := by nlinarith
  have hellt := mul_le_mul_of_nonneg_left ht2 hEll.le
  have hor : ell*t^2/4 ≤ |f (A+Dp)-f A| ∨ ell*t^2/4 ≤ |f (A+Dm)-f A| := by
    by_contra h
    push_neg at h
    nlinarith
  rcases hor with h | h
  · exact ⟨move V W t,move_norm V W hV hW hVW t,hp,h⟩
  · exact ⟨move V (-W) t,move_norm V (-W) hV hWm hVm t,hm,h⟩

theorem paired_direction (f : ℍ → ℝ) (A g V U W : ℍ) (K ell t : ℝ)
    (hT : TaylorAt f A g K) (hK : 0 ≤ K) (hEll : 0 < ell)
    (ht : 0 < t) (ht1 : t ≤ 1) (hscale : 64 * K * t ≤ ell)
    (hV : ‖V‖ = 1) (hU : ‖U‖ = 1) (hW : ‖W‖ = 1)
    (hVW : ⟪V, W⟫ = 0) (hUW : ⟪U, W⟫ = 0) (hgrad : ell ≤ |⟪g, V + U⟫|) :
    ∃ Z Y : ℍ, ‖Z‖ = 1 ∧ ‖Y‖ = 1 ∧ ‖Z-V‖ ≤ 2*t ∧ ‖Y-U‖ ≤ 2*t ∧
      ell*t^2/4 ≤ |f (A+((Z-V)+(Y-U)))-f A| := by
  let D := (move V W t-V)+(move U (-W) t-U)
  have hd := paired_distance V U W hV hU t ht.le ht1
  have hlin : ell*t^2 ≤ |⟪g,D⟫| := by
    rw [show D = (cosine t-1) • (V+U) from paired_displacement V U W t,
      real_inner_smul_right,abs_mul,abs_of_nonpos (sub_nonpos.mpr (cosine_bounds t ht.le ht1).2)]
    have h := mul_le_mul (deficit_lower t ht.le ht1) hgrad hEll.le
      (by linarith [(cosine_bounds t ht.le ht1).2])
    nlinarith
  have hKD : K*‖D‖^2 ≤ 16*K*t^4 := by
    have h := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg D) (by positivity)).mpr hd) hK
    nlinarith
  have hT' := linear_detection f A g K hT D
  have hcost := mul_le_mul_of_nonneg_right hscale (pow_nonneg ht.le 3)
  have ht3 : t^3 ≤ t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
  have hcost2 := mul_le_mul_of_nonneg_left ht3 hEll.le
  have hsignal : ell*t^2/4 ≤ |f (A+D)-f A| := by nlinarith [mul_pos hEll (sq_pos_of_pos ht)]
  have hWm : ‖-W‖ = 1 := by simpa only [norm_neg] using hW
  have hUm : ⟪U,-W⟫ = 0 := by rw [inner_neg_right,hUW,neg_zero]
  refine ⟨move V W t,move U (-W) t,move_norm V W hV hW hVW t,
    move_norm U (-W) hU hWm hUm t,?_,?_,hsignal⟩
  · simpa only [abs_of_pos ht] using move_distance V W hV hW hVW t
  · simpa only [abs_of_pos ht] using move_distance U (-W) hU hWm hUm t

/-- A local response change achieved by moving one or two actual unit vectors. -/
def Witness (f : ℍ → ℝ) (A : ℍ) (V : Fin 3 → ℍ) (ell t : ℝ) : Prop :=
  (∃ i Z, ‖Z‖ = 1 ∧ ‖Z-V i‖ ≤ 2*t ∧ ell*t^2/4 ≤ |f (A+(Z-V i))-f A|) ∨
  (∃ i j : Fin 3, i ≠ j ∧ ∃ Z Y : ℍ,
    ‖Z‖ = 1 ∧ ‖Y‖ = 1 ∧ ‖Z-V i‖ ≤ 2*t ∧ ‖Y-V j‖ ≤ 2*t ∧
      ell*t^2/4 ≤ |f (A+((Z-V i)+(Y-V j)))-f A|)

/-- No stationary-configuration classification is required. -/
theorem exists_witness (f : ℍ → ℝ) (A g : ℍ) (V : Fin 3 → ℍ)
    (hV : ∀ i, ‖V i‖ = 1) (K ell t : ℝ)
    (hT : TaylorAt f A g K) (hK : 0 ≤ K) (hEll : 0 < ell)
    (hg : ell ≤ ‖g‖) (ht : 0 < t) (ht1 : t ≤ 1) (hscale : 64 * K * t ≤ ell) :
    Witness f A V ell t := by
  rcases gradient_dichotomy g V hV ell hEll hg with ⟨i,hi⟩ | ⟨i,j,hij,hijg⟩
  · have hp : projection g (V i) ≠ 0 := by
      intro h
      rw [h,norm_zero] at hi
      linarith
    obtain ⟨W,hW,hVW,hgW⟩ := unit_gradient_tangent g (V i) (hV i) hp
    obtain ⟨Z,hZ,hd,hf⟩ := single_direction f A g (V i) W K ell t
      hT hK hEll ht ht1 hscale (hV i) hW hVW (by rwa [hgW])
    exact Or.inl ⟨i,Z,hZ,hd,hf⟩
  · obtain ⟨W,hW,hVW,hUW⟩ := common_tangent (V i) (V j)
    obtain ⟨Z,Y,hZ,hY,hdZ,hdY,hf⟩ := paired_direction f A g (V i) (V j) W K ell t
      hT hK hEll ht ht1 hscale (hV i) (hV j) hW hVW hUW hijg
    exact Or.inr ⟨i,j,hij,Z,Y,hZ,hY,hdZ,hdY,hf⟩

end
end UnifiedTheory.Clay.YangMills.QuaternionResponseWitness
