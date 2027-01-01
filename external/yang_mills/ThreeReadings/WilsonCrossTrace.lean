import WilsonCrossPrice
import WilsonMarkedTrace

/-! Pass from real entrywise estimates to real parts of complex traces. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {K : Matrix I I ℝ} {Q : Matrix I I ℂ}

theorem cross_power_re (h : ∀ i j, Q i j = (K i j : ℂ)) (n : ℕ) (i j : I) :
    (Q^n) i j = ((K^n) i j : ℂ) := by
  induction n generalizing i j with
  | zero =>
    by_cases he : i = j <;> simp [he]
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply, ih, h, Complex.ofReal_sum, Complex.ofReal_mul]

theorem cross_partition (h : ∀ i j, Q i j = (K i j : ℂ)) (D t : ℕ) :
    partitionTrace (Q^D) t = trace (K^(D*t)) := by
  rw [partitionTrace, ← pow_mul, Matrix.trace, Matrix.trace, Complex.re_sum]
  simp only [diag_apply, cross_power_re h, Complex.ofReal_re]

theorem cross_log {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : x < 1)
    (hr : (1-x)*a^2 ≤ (1+x)*b) :
    2*Real.log a - Real.log b ≤ 2*x/(1-x) := by
  have hv : a^2/b ≤ (1+x)/(1-x) := by
    rw [div_le_div_iff₀ hb (sub_pos.mpr hu)]
    rwa [mul_comm (a^2)]
  have hl := Real.log_le_sub_one_of_pos (div_pos (pow_pos ha 2) hb)
  rw [Real.log_div (ne_of_gt (pow_pos ha 2)) hb.ne', Real.log_pow, Nat.cast_ofNat] at hl
  refine hl.trans ((sub_le_sub_right hv 1).trans_eq ?_)
  have hp := sub_pos.mpr hu
  field_simp
  ring

theorem partition_cross_log {r : ℝ} (hq : ∀ i j, Q i j = (K i j : ℂ))
    (hk : CrossBound K r) {D p : ℕ} (hD : 0 < D) (hp : 0 < p)
    (hr : 0 ≤ r) (hu : r < 1)
    (ha : 0 < partitionTrace (Q^D) (2*p)) (hb : 0 < partitionTrace (Q^D) (2*(2*p))) :
    2*Real.log (partitionTrace (Q^D) (2*p)) - Real.log (partitionTrace (Q^D) (2*(2*p))) ≤
      2*r^(D*(2*p))/(1-r^(D*(2*p))) := by
  have hn : 0 < D*(2*p) := by positivity
  apply cross_log ha hb (pow_lt_one₀ hr hu hn.ne')
  rw [cross_partition hq, cross_partition hq, show D * (2*(2*p)) = 2*(D*(2*p)) by ring]
  exact cross_clock hk hn

end UnifiedTheory.Clay.YangMills.WilsonBox
end
