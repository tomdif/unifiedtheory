import WilsonPaceSum

/-! One transverse move at the old clock. The longer reading can be
turned into a reading of the old box, retaining its normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

variable (X : Boxes) {n k y z : ℕ}

theorem pace_turn (hn : 0 < n) (hy : 0 < y) (hz : 0 < z) (k : ℕ) :
    n * cost (X.atSide y z (2*(n+k))) n ≤
      (n+k : ℕ) * cost (X.atSide (2*n) y z) n +
      k * Real.log (WilsonBox.z (X.atSide (2*n) y z) (2*n)) +
      n * (Real.log (WilsonBox.z (X.atSide (2*n) y z) (2*n)) -
        Real.log (WilsonBox.z (X.atSide (2*n) y z) (2*(n+k)))) := by
  have h₁ := cross X (by omega : 0 < 2*n) hy hz hn (by omega : 2*n ≤ 2*(n+k))
  have hp : 0 < 2*(n+k) := by omega
  have ht : 0 < 2*n := by omega
  unfold cost
  rw [← X.spin (2*(n+k)) y z n hp hy hz hn,
      ← X.spin (2*(n+k)) y z (2*n) hp hy hz ht,
      X.turn (2*(n+k)) y z (2*n) hp hy hz ht,
      ← X.spin (2*n) y z (2*(n+k)) ht hy hz hp]
  unfold value at h₁ ⊢
  push_cast at h₁ ⊢
  linarith only [h₁]

def paceBound (H U c : ℝ) := (889/800)*H + (889/800-c)*U^2

def PaceMove (n k : ℕ) := 0 < n ∧ 8*k ≤ n ∧ n ≤ 9*k ∧ 800*k ≤ 89*n
def PaceCap (H U c : ℝ) := Safe H U ∧ 0 < U ∧ c ≤ 1/2 ∧ c^4 ≤ U

theorem pace_tail (A : Cell) (n : ℕ) {H U : ℝ}
    (ok : Safe H U) (h : cost A n ≤ H) : tail A n ≤ U := by
  rw [cost_eq] at h
  have he := (cap _ ok (by norm_num : (0:ℝ) ≤ 1) le_rfl (by simpa only [mul_one] using h)).2
  simpa only [clocks, WilsonBox.z, add_sub_cancel_left, mul_one] using he

theorem pace_face (hm : PaceMove n k) (hy : 0 < y) (hz : 0 < z)
    {H U c : ℝ} (ok : PaceCap H U c)
    (h : cost (X.atSide (2*n) y z) n ≤ H) :
    cost (X.atSide y z (2*(n+k))) n ≤ paceBound H U c := by
  let A := X.atSide (2*n) y z
  obtain ⟨hn,hk,_,hd⟩ := hm
  have hU := pace_tail A n ok.1 h
  have hh : 0 ≤ H := by
    rw [cost_eq] at h
    exact (short_nonneg _).trans h
  have hl := pace_later A hk ok.2.1 hU ok.2.2.1 ok.2.2.2
  have he : Real.log (WilsonBox.z A (2*n)) ≤ U^2 := by
    have hz₁ := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (z_ge A (2*n)))
    rw [WilsonBox.z, add_sub_cancel_left] at hz₁
    exact hz₁.trans ((double_tail A n).trans (pow_le_pow_left₀ (tail_pos A n) hU 2))
  have hq : (800 : ℝ)*k ≤ 89*n := by exact_mod_cast hd
  have hx := pace_turn X hn hy hz k
  push_cast at hx
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  unfold paceBound
  unfold A at hl he
  linarith only [hx, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)+k),
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (k:ℝ)),
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n:ℝ)),
    mul_le_mul_of_nonneg_right hq hh, mul_le_mul_of_nonneg_right hq (sq_nonneg U)]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
