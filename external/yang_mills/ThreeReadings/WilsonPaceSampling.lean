import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Deterministic approximation of a convex combination by an equal-weight
average. Use the Hilbert-Schmidt inner product for normalized positive
rank-one terms. The discrepancy retains the target's squared norm. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators


open scoped RealInnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype ι] [Nonempty ι] (P : ι → V) (w : ι → ℝ) (H : V)

theorem pace_select (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (he : ∑ i, w i • P i = H) (x : V) :
    ∃ i, ⟪x, P i⟫ ≤ ⟪x, H⟫ := by
  have ha : (∑ i, w i * ⟪x, P i⟫) ≤ ∑ i, w i * ⟪x, H⟫ := by
    rw [← Finset.sum_mul, hs, one_mul, ← he, inner_sum]
    simp only [real_inner_smul_right, le_refl]
  obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty ha
  exact ⟨i,le_of_mul_le_mul_left hi (hw i)⟩

theorem pace_discrepancy (d p h : V) (hp : ‖p‖^2 ≤ 1)
    (hs : ⟪d-h, p⟫ ≤ ⟪d-h, h⟫) :
    ‖d+(p-h)‖^2 ≤ ‖d‖^2 + (1-‖h‖^2) := by
  rw [show d+(p-h) = (d-h)+p by abel, norm_add_sq_real, norm_sub_sq_real]
  rw [inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq] at hs
  rw [inner_sub_left]
  linarith only [hs,hp]

theorem pace_sample (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (he : ∑ i, w i • P i = H) (hp : ∀ i, ‖P i‖^2 ≤ 1) (n : ℕ) :
    ∃ a : ℕ → ι, ‖∑ j ∈ Finset.range n, (P (a j) - H)‖^2 ≤ (n:ℝ)*(1-‖H‖^2) := by
  induction n with
  | zero =>
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact ⟨fun _ => i, by simp⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    let d := ∑ j ∈ Finset.range n, (P (a j) - H)
    obtain ⟨i,hi⟩ := pace_select P w H hw hs he (d-H)
    let b := fun j => if j < n then a j else i
    refine ⟨b,?_⟩
    have h₀ : (∑ j ∈ Finset.range n, (P (b j) - H)) = d := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [b, if_pos (Finset.mem_range.mp hj)]
    rw [Finset.sum_range_succ, h₀, show b n = i by simp [b], Nat.cast_succ, add_mul, one_mul]
    exact (pace_discrepancy d (P i) H (hp i) hi).trans (add_le_add_left ha _)

theorem pace_power {e : ℝ} {n : ℕ} (he : 0 ≤ e) (he' : e ≤ 1)
    (h : (n:ℝ)*e ≤ 0.000005) : (1+e)^n - 1 ≤ 0.00001 := by
  have ha := one_add_mul_le_pow (show -2 ≤ -e by linarith) n
  have hb : (1+e)^n * (1+ -e)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith [sq_nonneg e])
  have hc : 0.999995 ≤ (1+ -e)^n := by linarith only [ha,h]
  have hd := mul_le_mul_of_nonneg_left hc (show 0 ≤ (1+e)^n by positivity)
  linarith only [hb,hd]

theorem pace_interval {z u : ℝ} (hz : 0 ≤ z) (hu : (1-0.00001)^3*z ≤ u) :
    0.9999*z ≤ u/(1+0.00001) := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1+0.00001)]
  linarith only [hz,hu]

theorem pace_cancellation {u v : ℝ} (h : 0.9496*u^2 ≤ v) :
    0.9496*(u/(1+0.00001))^2 ≤ v/(1+0.00001) := by
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith only [h,sq_nonneg u]


end UnifiedTheory.Clay.YangMills.WilsonBox
end
