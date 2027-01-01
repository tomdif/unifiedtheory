/-
A conditional all-orders gap from the integral recurrence and seed input.
The recurrence and the input bound on order zero are analytic hypotheses.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.BridgeGap

theorem budget {m : ℝ} (hm : 3 ≤ m) :
    (m-1)*(2/(m+1))^2+((m-3)/(m+1))^2/2=1/2 := by
  have h : 0<m+1 := by linarith
  field_simp
  ring

theorem upper_step {m p : ℝ} (hm : 3≤m) (k : ℕ)
    (bound : p ≤ 1/2*(2/(m-1))^k) :
    (m-1)*(2/(m+1))^(k+2)+((m-3)/(m+1))^(k+2)*p ≤
    1/2*(2/(m+1))^k := by
  have h1 : 0<m-1 := by linarith
  have h2 : 0<m+1 := by linarith
  have h3 : 0≤m-3 := by linarith
  have hx : (m-3)/(m+1)*(2/(m-1)) ≤ 2/(m+1) := by
    field_simp
    linarith
  have ht := pow_le_pow_left₀ (by positivity) hx k
  rw [mul_pow] at ht
  have hs := mul_le_mul_of_nonneg_left ht (sq_nonneg ((m-3)/(m+1)))
  have hf := mul_le_mul_of_nonneg_left bound (show 0 ≤ ((m-3)/(m+1))^(k+2) by positivity)
  have he := congrArg (fun a : ℝ => a*(2/(m+1))^k) (budget hm)
  rw [pow_add] at hf
  rw [pow_add,pow_add]
  linarith only [he,hf,hs]

theorem two_bound (k : ℕ) {p : ℝ} (h : p ≤ 1/2*2^k) :
    (2/3:ℝ)^(k+2)+(1/3)^(k+2)*p ≤ 1/2*(2/3)^k := by
  have he : (2/3:ℝ)^k = (1/3)^k*2^k := by rw [← mul_pow]; norm_num
  have hf := mul_le_mul_of_nonneg_left h (show 0 ≤ (1/3:ℝ)^(k+2) by positivity)
  rw [pow_add] at hf
  rw [pow_add,pow_add]
  linarith only [hf,he]

theorem all_bounds {P : ℕ → ℝ} (k : ℕ)
    (h2 : P 2 ≤ 1/2*(2/3)^k)
    (h3 : P 3 ≤ 1/2*(2/4)^k)
    (step : ∀ m : ℕ, 4≤m → P m =
      ((m:ℝ)-1)*(2/((m:ℝ)+1))^(k+2)+(((m:ℝ)-3)/((m:ℝ)+1))^(k+2)*P (m-2))
    (m : ℕ) (hm : 2≤m) : P m ≤ 1/2*(2/((m:ℝ)+1))^k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases lo : m<4
    · rcases (show m=2 ∨ m=3 by omega) with rfl|rfl
      · norm_num at h2 ⊢
        exact h2
      · norm_num at h3 ⊢
        exact h3
    have ht := ih (m-2) (by omega) (by omega)
    rw [Nat.cast_sub hm] at ht
    norm_num at ht
    rw [show (m:ℝ)-2+1=m-1 by ring] at ht
    rw [step m (by omega)]
    exact upper_step (by exact_mod_cast (show 3≤m by omega)) k ht

theorem strict_gap {m r : ℝ} (k : ℕ) (hm : 2 ≤ m) (hr : 2/3<r) :
    (1/2:ℝ)*(2/(m+1))^(k+1)<1/2*r^(k+1) := by
  have h : 0<m+1 := by linarith
  have hh : 2/(m+1)<r := lt_of_le_of_lt ((div_le_iff₀ h).2 (by linarith)) hr
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hh (by positivity) (by omega)) (by norm_num)

theorem finite_error {a b c d ε : ℝ} (gap : c+2*ε<d)
    (hl : d-ε≤a) (hu : b≤c+ε) : b<a := by linarith

theorem mirror_error {s a b x : ℝ} (ha : a-2*s≤x) (hb : x≤b+2*s)
    (sep : b+4*s<a) : False := by linarith

end UnifiedTheory.Audit.BridgeGap
