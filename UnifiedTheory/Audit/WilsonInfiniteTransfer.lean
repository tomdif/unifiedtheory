/-
Finite estimates in WILSON_INFINITE_TRANSFER. The transfer identities,
operator comparison, reconstruction and integration are mathematical inputs.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonInfiniteTransfer

theorem cosine_loss {a x y : ℝ} (ha : |a| ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    a - a*(x*y) ≤ (1-x)+(1-y) := by
  have xx := (abs_le.mp hx).2
  have yy := (abs_le.mp hy).2
  have m : x*y ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    simpa using mul_le_mul hx hy (abs_nonneg _) zero_le_one
  linarith [(mul_nonneg (sub_nonneg.mpr (abs_le.mp ha).2) (sub_nonneg.mpr m)),
    mul_nonneg (sub_nonneg.mpr xx) (sub_nonneg.mpr yy)]

theorem all_losses {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i, |x i| ≤ 1) :
    |1 - ∏ i ∈ s, x i| ≤ ∑ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      show 1-x a*(∏ i ∈ s, x i) = (1-x a)+x a*(1-∏ i ∈ s, x i) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (hx a)).2), abs_mul]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) (hx a)).trans ih)

theorem fiber_price (x y b : ℝ) :
    b*(1-x-y)-b/2*(4*x+4*y)=b-3*b*x-3*b*y := by ring

theorem radial_monotone (b t : ℝ) (hb : 0 < b) :
    1 - t^2 / (4*b) ≤ 1 - t^2/(4*(6*b)) := by
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

theorem fiber_ratio (x y z : ℝ) (hy : 0 < y) (hz : 0 < z)
    (h : x^2*y^3 ≤ z^2) :
    x ≤ z/(y*Real.sqrt y) := by
  rw [le_div_iff₀ (by positivity)]
  have hs := Real.sq_sqrt hy.le
  have hsq : (x*(y*Real.sqrt y))^2 ≤ z^2 := by
    rw [mul_pow,mul_pow,hs,← mul_assoc]
    simpa only [pow_succ,mul_assoc] using h
  nlinarith

theorem large_degree_ratio (k b d : ℝ) (hb : 0 < b) (hd : 0 ≤ d)
    (hk : b+d ≤ k) :
    b/(2*(k+2))*(1+d/(k+2)) ≤ 1 := by
  have pk : 0 < k := by linarith
  have h₁ : b/(2*(k+2)) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h₂ : d/(k+2) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  nlinarith [mul_le_mul h₁ (add_le_add le_rfl h₂) (show 0 ≤ 1+d/(k+2) by positivity)
    (by norm_num)]

theorem small_degree_factor (k b d : ℝ) (hb : 1 ≤ b) (hd : 0 ≤ d) (hk : k ≤ b+d+1) :
    1+2*(k+d+1)/b ≤ 7+4*d := by
  have u : 0 < b := by linarith
  have v : 2*(k+d+1)/b ≤ 6+4*d := by
    rw [div_le_iff₀ u]
    nlinarith
  linarith

theorem one_shift (c k b : ℝ) (hk : 1 ≤ k) (hb : 1 ≤ b) (h : c ≤ 1)
    (v : c ≤ b/(2*(k+1))) :
    c*(1+2*(k+2)/b) ≤ 5/2 := by
  have pk : 0 < k := by linarith
  have pb : 0 < b := by linarith
  have a : (k+2)/(k+1) ≤ 3/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have w := mul_le_mul_of_nonneg_right v (show 0 ≤ 2*(k+2)/b by positivity)
  rw [show b/(2*(k+1))*(2*(k+2)/b)=(k+2)/(k+1) by field_simp] at w
  linarith

theorem zero_shift (b : ℝ) (h : 1 ≤ b) : 1+4/b ≤ 5 := by
  have u : 0 < b := by linarith
  linarith [(div_le_iff₀ u).mpr (show 4 ≤ 4*b by linarith)]

theorem variance_step (x y h : ℝ) (c : x ≤ 1) (d : y ≤ 1)
    (hh : 0 ≤ h) :
    (x-y)*((3*x-h*(1-x^2))-(3*y-h*(1-y^2))) ≤ (3+2*h)*(x-y)^2 := by
  have u := mul_nonneg (mul_nonneg hh (show 0 ≤ 2-x-y by linarith)) (sq_nonneg (x-y))
  linarith only [u]

theorem variance_bound {h b v : ℝ} (hh : 0 ≤ h) (hb : h ≤ 6*b)
    (hw : 3/(4+h) ≤ (3+2*h)*v) :
    3/((4+6*b)*(3+12*b)) ≤ v := by
  have bp : 0 ≤ b := by linarith
  have hv : 0 ≤ v := by
    have a : 0 < (3+2*h)*v := lt_of_lt_of_le (by positivity) hw
    exact (pos_of_mul_pos_right a (by positivity)).le
  have left := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3)
      (show 0 < 4+h by positivity) (show 4+h ≤ 4+6*b by linarith)
  have r : 3/(4+6*b) ≤ v*(3+12*b) := by
    linarith [mul_le_mul_of_nonneg_right hb hv]
  rw [div_le_iff₀ (by positivity)] at r ⊢
  linarith only [r]

theorem price_four : (6:ℝ)^6*6^4=6^10 := by norm_num

theorem spectral_price :
    (6:ℝ)^10*(4+6*(51/50))*(3+12*(51/50))/3 < Real.exp 22 := by
  have a : (2.718:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have q := pow_le_pow_left₀ (by norm_num) a 22
  rw [← Real.exp_nat_mul] at q
  norm_num at q
  linarith

end UnifiedTheory.Audit.WilsonInfiniteTransfer
