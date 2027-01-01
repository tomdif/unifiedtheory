import WilsonPacePoint
import WilsonBoxStep

/-! Sum the two pointwise estimates on the actual spectrum. The loss
at the later clock includes the negative long-trace term. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

variable (A : Cell) {n k : ℕ} {U c r H : ℝ}

theorem pace_log_diff {x y : ℝ} (hy : 1 ≤ y) (h : y ≤ x) :
    Real.log x - Real.log y ≤ x - y := by
  have hp := zero_lt_one.trans_le hy
  rw [← Real.log_div (hp.trans_le h).ne' hp.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos (hp.trans_le h) hp)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h)]

theorem pace_later (hk : 8*k ≤ n) (hU : 0 < U) (hu : tail A n ≤ U)
    (he : c ≤ 1/2) (hp : c^4 ≤ U) :
    Real.log (z A (2*n)) - Real.log (z A (2*(n+k))) ≤ (1-c)*U^2 := by
  refine (pace_log_diff (z_ge A _) (z_mono A (by omega : 2*n ≤ 2*(n+k)))).trans ?_
  have hd : (1-c)*U*tail A n ≤ (1-c)*U^2 :=
    (mul_le_mul_of_nonneg_left hu (mul_nonneg (by linarith) hU.le)).trans_eq (by ring)
  apply le_trans _ hd
  rw [z, z, add_sub_add_left_eq_sub, tail, tail, tail, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  let x := A.x i ^ 2
  have hx : 0 ≤ x := sq_nonneg _
  have hv : x ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (A.bound i) 2
  have ha : x^n ≤ U := (term A (Finset.mem_erase.mp hi).1 n).trans hu
  have hb : x^n ≤ (x^k)^8 := by
    rw [← pow_mul x k 8, Nat.mul_comm k]
    exact pow_le_pow_of_le_one hx hv hk
  have hh := mul_le_mul_of_nonneg_right (pace_square (pow_nonneg hx n) hU ha he hp hb)
    (pow_nonneg hx n)
  change x^(2*n) - x^(2*(n+k)) ≤ _
  rw [Nat.mul_comm 2 n, Nat.mul_comm 2 (n+k), pow_mul, pow_mul, pow_add]
  change _ ≤ (1-c)*U*x^n
  linarith only [hh]

theorem pace_moment (hk : n ≤ 9*k) (hU : 0 < U) (hu : tail A n ≤ U)
    (hr : 0 < r) (hp : U ≤ r^9) (hs : 10*U*r ≤ 2) :
    2*tail A (n+k) + tail A (n+k)^2 - tail A (2*(n+k)) ≤ 2*r*U := by
  have hb (i : Fin (A.N+1)) : ((A.x i^2)^k)^9 ≤ (A.x i^2)^n := by
    rw [← pow_mul, Nat.mul_comm k]
    apply pow_le_pow_of_le_one (sq_nonneg _) _ hk
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (A.bound i) 2
  have hw : tail A (n+k) ≤ r*U := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hr.le)
    rw [tail, tail, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (pace_linear (by positivity) hU
      ((term A (Finset.mem_erase.mp hi).1 n).trans hu) hr hp (by positivity) (hb i)).1
      (by positivity)
  let W := tail A (n+k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*r))
  rw [sq (tail A (n+k))]
  change 2*tail A (n+k) + tail A (n+k)*W - tail A (2*(n+k)) ≤ 2*r*tail A n
  rw [tail, tail, tail, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Nat.mul_comm 2 (n+k), pow_mul, pow_add]
  exact pace_pair (by positivity) hU ((term A (Finset.mem_erase.mp hi).1 n).trans hu)
    hr hp (by positivity) (hb i) hs hw

theorem pace_clock (hk : n ≤ 9*k) (hU : 0 < U) (hu : tail A n ≤ U)
    (hr : 0 < r) (hp : U ≤ r^9) (hs : 10*U*r ≤ 2)
    (hH : 0 ≤ H) (he : 2*r*U ≤ H + H^2/2) : cost A (n+k) ≤ H := by
  rw [cost_eq]
  change Real.log (z A (n+k)^2 / z A (2*(n+k))) ≤ H
  have hy := zero_lt_one.trans_le (z_ge A (2*(n+k)))
  apply (Real.log_le_iff_le_exp (div_pos
    (pow_pos (zero_lt_one.trans_le (z_ge A (n+k))) 2) hy)).mpr
  rw [div_le_iff₀ hy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg hH) hy.le)
  have hv := pace_moment A hk hU hu hr hp hs
  unfold z
  have hj := mul_nonneg (by positivity : 0 ≤ H + H^2/2) (tail_pos A (2*(n+k)))
  linarith only [hj,hv,he]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
