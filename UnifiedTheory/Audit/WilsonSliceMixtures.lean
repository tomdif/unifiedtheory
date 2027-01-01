/-
  Finite steps for WILSON_SLICE_MIXTURES.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSliceMixtures
open Real Finset


theorem loss_on_one_edge {F J A I D H : ℝ}
    (hF : F = 2*J+2*A-I) (hI : D ≤ I) (hD : 2*A-D ≤ H) :
    F ≤ 2*J+H := by linarith

theorem same_marginal_competitor {F G f g : ℝ} (hF : F = f)
    (hG : g ≤ G) : F-G ≤ f-g := by linarith

theorem short_ring_competitor {F G f g : ℝ} (hF : f ≤ F)
    (hG : G = g) (hp : g ≤ f) : 0 ≤ F-G := by linarith

theorem pair_perron {x z a c v u : ℝ} (ha : 0 < a)
    (hx : 0 < x) (hz : a*x^2 ≤ z)
    (hc : c = log z - 2*v) (hu : u ≤ log x) :
    log a + 2*u - 2*v ≤ c := by
  have h := Real.log_le_log (by positivity : 0 < a*x^2) hz
  rw [Real.log_mul ha.ne' (by positivity : x^2 ≠ 0), Real.log_pow] at h
  norm_num at h
  linarith

theorem mix_allowance {u v F s : ℝ} (hu : F ≤ u) (hv : F ≤ v)
    (hs : 0 ≤ s) (ht : s ≤ 1) : F ≤ s*u+(1-s)*v := by
  linarith [mul_le_mul_of_nonneg_left hu hs,
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht)]

theorem cooler_cost {x y a b : ℝ}
    (h : y ≤ x) (ha : 0 ≤ a) (hb : b ≤ 0) :
    a*b*x ≤ a*b*y :=
  mul_le_mul_of_nonpos_left h (mul_nonpos_of_nonneg_of_nonpos ha hb)

theorem two_arc_estimate {F G J Y A e a : ℝ}
    (hf : F ≤ 2*J+Y) (hg : 2*J+2*A ≤ G) (ha : -a*e ≤ A) :
    F-G ≤ Y+2*a*e := by linarith

theorem entropy_with_defect {Y H W e D n : ℝ}
    (h : H = Y+n*e) (hd : D = W-Y-2*e) :
    W+(n-2)*e = H+D := by linarith

theorem energy_defect {c x D e : ℝ} (hc : 0 < c)
    (hd : D = log c - 2*e) (hx : c ≤ 1+2*e+x) : D ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hc]

theorem gibbs_log_ratio {x p q y w e : ℝ} (hx : 0 < x)
    (hr : p/q = x^2*w)
    (hw : 0 < w) (hy : log w = y) (he : log x = -e) :
    log (p/q) = y-2*e := by
  rw [hr, Real.log_mul (by positivity : x^2 ≠ 0) hw.ne', Real.log_pow, he, hy]
  ring

theorem full_contrast {Y W F G lo hi : ℝ}
    (hf : F = Y) (hg : G = W) (hi' : hi = F-G-lo) :
    hi+lo = Y-W := by linarith

theorem strict_budget {E I r d : ℝ} (hE : E = 32*I+r)
    (h : 32*(I-0.003071)+r < d-32*0.003071) :
    E < d := by linarith

theorem bridge_cost {j a b v w y : ℝ}
    (hj : j = a-b) (hv : v = b) (hw : w = b-2*a+y) :
    v+w = y-2*j := by linarith

theorem vanishing_loss {e m k a : ℝ}
    (hk : 0 < k) (h : 0 ≤ m) (hm : m ≤ e) (ha : a = e-m/k) :
    0 ≤ e-a ∧ e-a ≤ e/k := by
  rw [ha]
  have ht := div_le_div_of_nonneg_right hm hk.le
  constructor <;> linarith [div_nonneg h hk.le]

end UnifiedTheory.Audit.WilsonSliceMixtures
