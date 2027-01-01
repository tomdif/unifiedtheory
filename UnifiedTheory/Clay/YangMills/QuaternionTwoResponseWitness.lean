/- Quantitative response detection with only two adjustable unit vectors.
A sum-preserving preparatory rotation resolves opposing radial gradients.
The conclusion is a pointwise witness, not a measure - preserving map. -/
import UnifiedTheory.Clay.YangMills.QuaternionTwoRotation
import UnifiedTheory.Clay.YangMills.QuaternionResponseWitness

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.QuaternionTwoResponseWitness
noncomputable section
open QuaternionPairedRotation QuaternionResponseWitness QuaternionTwoRotation
open scoped Quaternion RealInnerProductSpace

theorem single_linear_direction (f : ℍ → ℝ) (A g V W : ℍ) (K ell t : ℝ)
    (hT : TaylorAt f A g K) (hK : 0 ≤ K) (hEll : 0 < ell)
    (ht : 0 < t) (ht1 : t ≤ 1) (hscale : 64 * K * t ≤ ell)
    (hV : ‖V‖ = 1) (hW : ‖W‖ = 1) (hVW : ⟪V, W⟫ = 0)
    (hgrad : ell / 2 ≤ ⟪g, W⟫) :
    ∃ Z : ℍ, ‖Z‖ = 1 ∧ ‖Z - V‖ ≤ 2 * t ∧
      ell * t / 4 ≤ |f (A + (Z - V)) - f A| := by
  let Dp := move V W t - V
  let Dm := move V (-W) t - V
  have hWm : ‖ - W‖ = 1 := by simpa only [norm_neg] using hW
  have hVm : ⟪V, -W⟫ = 0 := by rw [inner_neg_right, hVW, neg_zero]
  have hp : ‖Dp‖ ≤ 2 * t := by
    simpa only [abs_of_pos ht] using move_distance V W hV hW hVW t
  have hm : ‖Dm‖ ≤ 2 * t := by
    simpa only [abs_of_pos ht] using move_distance V (-W) hV hWm hVm t
  have hTp := linear_detection f A g K hT Dp
  have hTm := linear_detection f A g K hT Dm
  have hKp : K * ‖Dp‖^2 ≤ 4 * K * t^2 := by
    have h := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg Dp) (by positivity)).mpr hp) hK
    nlinarith
  have hKm : K * ‖Dm‖^2 ≤ 4 * K * t^2 := by
    have h := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg Dm) (by positivity)).mpr hm) hK
    nlinarith
  have he : ⟪g, Dp⟫ - ⟪g, Dm⟫ = 2 * QuaternionRotationFrame.sine t * ⟪g, W⟫ := by
    simp only [Dp, Dm, move, inner_sub_right, inner_add_right,
      real_inner_smul_right, inner_neg_right]
    ring
  have hsum := (le_abs_self (⟪g, Dp⟫ - ⟪g, Dm⟫)).trans (abs_sub ⟪g, Dp⟫ ⟪g, Dm⟫)
  rw [he] at hsum
  have hs := SU2NonlinearResponseRotation.sine_lower t ht.le ht1
  have hprod := mul_le_mul hs hgrad (by positivity) (ht.le.trans hs)
  have hcost := mul_le_mul_of_nonneg_right hscale ht.le
  have hor : ell * t / 4 ≤ |f (A + Dp) - f A| ∨ ell * t / 4 ≤ |f (A + Dm) - f A| := by
    by_contra h
    push_neg at h
    nlinarith
  rcases hor with h | h
  · exact ⟨move V W t, move_norm V W hV hW hVW t, hp, h⟩
  · exact ⟨move V (-W) t, move_norm V (-W) hV hWm hVm t, hm, h⟩

theorem single_absolute (f : ℍ → ℝ) (A g V W : ℍ) (K ell t : ℝ)
    (hT : TaylorAt f A g K) (hK : 0 ≤ K) (hEll : 0 < ell)
    (ht : 0 < t) (ht1 : t ≤ 1) (hscale : 64 * K * t ≤ ell)
    (hV : ‖V‖ = 1) (hW : ‖W‖ = 1) (hVW : ⟪V, W⟫ = 0)
    (hgrad : ell / 2 ≤ |⟪g, W⟫|) :
    ∃ Z : ℍ, ‖Z‖ = 1 ∧ ‖Z - V‖ ≤ 2 * t ∧
      ell * t / 4 ≤ |f (A + (Z - V)) - f A| := by
  rcases le_total 0 ⟪g, W⟫ with hp | hn
  · rw [abs_of_nonneg hp] at hgrad
    exact single_linear_direction f A g V W K ell t hT hK hEll ht ht1 hscale hV hW hVW hgrad
  · rw [abs_of_nonpos hn] at hgrad
    exact single_linear_direction f A g V (-W) K ell t hT hK hEll ht ht1 hscale hV
      (by simpa only [norm_neg] using hW)
      (by rw [inner_neg_right, hVW, neg_zero]) (by simpa only [inner_neg_right] using hgrad)

/-- Two literal replacements suffice. The third-power signal pays for the
small tangent created by the preparatory rotation and a still smaller move. -/
theorem exists_witness (f : ℍ → ℝ) (A g V U : ℍ) (hV : ‖V‖ = 1) (hU : ‖U‖ = 1)
    (K ell t : ℝ) (hT : TaylorAt f A g K) (hK : 0 ≤ K) (hEll : 0 < ell)
    (hg : ell ≤ ‖g‖) (ht : 0 < t) (ht1 : t ≤ 1) (hscale : 64 * K * t ≤ ell) :
    ∃ Z Y : ℍ, ‖Z‖ = 1 ∧ ‖Y‖ = 1 ∧ ‖Z - V‖ ≤ 4 * t ∧ ‖Y - U‖ ≤ 4 * t ∧
      ell * t^3 / 4 ≤ |f (A + ((Z - V) + (Y - U))) - f A| := by
  have ht2 : t^2 ≤ t := by nlinarith
  have hpow : t^3 ≤ t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
  have hweak : ell * t^3 / 4 ≤ ell * t^2 / 4 := by nlinarith
  rcases gradient_trichotomy g V U hV hU ell hEll hg with h | h | h | h
  · have hp : projection g V ≠ 0 := by
      intro he
      rw [he, norm_zero] at h
      linarith
    obtain ⟨W, hW, hVW, hgW⟩ := unit_gradient_tangent g V hV hp
    obtain ⟨Z, hZ, hd, hf⟩ := single_direction f A g V W K ell t
      hT hK hEll ht ht1 hscale hV hW hVW (by rwa [hgW])
    refine ⟨Z, U, hZ, hU, by linarith, by rw [sub_self, norm_zero]; positivity, ?_⟩
    simpa only [sub_self, add_zero] using hweak.trans hf
  · have hp : projection g U ≠ 0 := by
      intro he
      rw [he, norm_zero] at h
      linarith
    obtain ⟨W, hW, hUW, hgW⟩ := unit_gradient_tangent g U hU hp
    obtain ⟨Y, hY, hd, hf⟩ := single_direction f A g U W K ell t
      hT hK hEll ht ht1 hscale hU hW hUW (by rwa [hgW])
    refine ⟨V, Y, hV, hY, by rw [sub_self, norm_zero]; positivity, by linarith, ?_⟩
    simpa only [sub_self, zero_add] using hweak.trans hf
  · obtain ⟨W, hW, hVW, hUW⟩ := common_tangent V U
    obtain ⟨Z, Y, hZ, hY, hdZ, hdY, hf⟩ := paired_direction f A g V U W K ell t
      hT hK hEll ht ht1 hscale hV hU hW hVW hUW h
    exact ⟨Z, Y, hZ, hY, by linarith, by linarith, hweak.trans hf⟩
  · obtain ⟨V', U', W', hV', hU', hW', hsum, hdV, hdU, hVW, hgW⟩ :=
      null_pair_rotation g V U hV hU ell t hEll ht ht1 h
    have hs : 64 * K * t^2 ≤ ell * t := by nlinarith [mul_le_mul_of_nonneg_right hscale ht.le]
    obtain ⟨Z, hZ, hdZ, hf⟩ := single_absolute f A g V' W' K (ell * t) (t^2)
      hT hK (mul_pos hEll ht) (sq_pos_of_pos ht) (ht2.trans ht1) hs
      hV' hW' hVW hgW
    refine ⟨Z, U', hZ, hU', ?_, by linarith, ?_⟩
    · have htriangle := norm_add_le (Z - V') (V'-V)
      rw [sub_add_sub_cancel] at htriangle
      linarith
    · have he : (Z - V) + (U' - U) = Z - V' := by
        calc
          _ = Z + U' - (V + U) := by abel
          _ = Z + U' - (V' + U') := by rw [hsum]
          _ = Z - V' := by abel
      rw [he]
      convert hf using 1; ring

end
end UnifiedTheory.Clay.YangMills.QuaternionTwoResponseWitness
