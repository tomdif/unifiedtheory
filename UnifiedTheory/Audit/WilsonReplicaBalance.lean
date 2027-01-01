/-
  Finite steps for WILSON_REPLICA_BALANCE.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonReplicaBalance
open Real Finset


theorem second_moment {x d : ℝ} (hd : x^2 ≤ 1+d) :
    2*(x-1) ≤ d := by nlinarith [sq_nonneg (x-1)]

theorem off_diagonal_blocks {x y a b : ℝ}
    (ha : |x| ≤ a) (hb : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add ha hb)

theorem low_row {m x : ℝ} (hm : 3/4 ≤ m) (hx : x < 1/2) :
    1/16 ≤ (x-m)^2 := by nlinarith [sq_nonneg (x-m+1/4)]

theorem row_probability {s d e : ℝ} (h : d/16 ≤ s)
    (hs : s ≤ e) : d ≤ 16*e := by linarith

theorem two_endpoint_loss {m t r : ℝ} (ht : 1-t ≤ 1/8)
    (hr : r ≤ 1/16) (hm : t-m ≤ 2*r) : 3/4 ≤ m := by linarith

theorem product_trim {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) :
    1-x ≤ 1-x*y := by nlinarith

theorem low_row_log {x : ℝ} (hx : 1/3 ≤ x) :
    -3*|x-1| ≤ log x := by
  have hp : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have he : x⁻¹ - 1 ≤ 3*|x-1| := by
    apply le_of_mul_le_mul_right _ hp
    rw [sub_mul, inv_mul_cancel₀ hp.ne']
    nlinarith [neg_le_abs (x-1), abs_nonneg (x-1)]
  linarith

theorem two_test_functions {K r b a : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hb : 0 < b) (h : r^2 ≤ K*b) (ha : a ≤ log r) :
    2*a-log b ≤ log K := by
  have hs := Real.log_le_log (sq_pos_of_pos hr) h
  rw [Real.log_pow, Real.log_mul hK.ne' hb.ne'] at hs
  norm_num at hs
  linarith

theorem tilt_entropy {I L S : ℝ}
    (h : 2*L ≤ I+S) : L-I ≤ (S-I)/2 := by linarith

theorem absorb_remainder {I L h u S A : ℝ}
    (hu : u^2 = 1+I) (hS : 2*L ≤ I+S)
    (hA : -A ≤ L-I+h*u) :
    I ≤ 4*A+2*S+4*h^2+1 := by
  have he : h*u ≤ h^2+(1+I)/4 := by nlinarith [sq_nonneg (2*h-u)]
  linarith

theorem entropy_transfer {I J L M R S d q : ℝ}
    (h : M-J+S ≤ L-I+R) (hR : R ≤ d) (hS : -d ≤ S)
    (hM : -q ≤ M-J) : I-L ≤ q+2*d := by linarith

theorem divergence_upper {D I L z d q : ℝ}
    (hD : D = I-L+log z) (hz : 0 < z) (hs : z ≤ 1+d)
    (h : I-L ≤ q) : D ≤ q+d := by
  linarith [Real.log_le_sub_one_of_pos hz]

theorem flag_mixture {x y z a b e : ℝ}
    (h : x = (1-e)*y+e*z) (he : 0 ≤ e) (ht : e ≤ 1)
    (hy : |y-a| ≤ b) (hz : |z-a| ≤ 2) :
    |x-a| ≤ b+2*e := by
  have hb := (abs_nonneg _).trans hy
  rw [abs_le] at hy hz ⊢
  constructor <;> nlinarith

end UnifiedTheory.Audit.WilsonReplicaBalance
