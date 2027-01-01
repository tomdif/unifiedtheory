/-
  Finite steps for WILSON_SLICE_COVARIANCE.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSliceCovariance
open Real Finset


theorem independent_pairs {F G M C I : ℝ}
    (h : F = M + 2*C - I) (hg : M ≤ G) :
    F-G ≤ 2*C-I := by linarith

theorem split_value {F G f₁ f₂ g₁ g₂ h p a d : ℝ}
    (hp : 0 ≤ p) (ht : p ≤ 1)
    (hf : F ≤ (1-p)*f₁+p*f₂+h) (hg : (1-p)*g₁+p*g₂ ≤ G)
    (ha : f₁-g₁ ≤ a) (hd : f₂-g₂ ≤ d) :
    F-G ≤ (1-p)*a+p*d+h := by
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left hd hp]

theorem rare_marginal_cost {Y p a v g f c : ℝ}
    (hp : 0 ≤ p) (hf : f-g ≤ Y-2*v)
    (hv : -a-c ≤ p*v) :
    p*(f-g) ≤ p*Y+2*a+2*c := by
  linarith [mul_le_mul_of_nonneg_left hf hp]

theorem tilted_rank_one {a b z t r s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : a*b ≤ z) (ht : 2*t ≤ log b + s) (hr : log a = -r) :
    -r - s ≤ log z - 2*t := by
  have he := Real.log_le_log (mul_pos ha hb) hz
  rw [Real.log_mul ha.ne' hb.ne'] at he
  linarith

theorem two_lift_terms {X Y U V c : ℝ} :
    (X-c)*(Y-c) = (X-U)*(Y-c)+(U-c)*(Y-V)+(U-c)*(V-c) := by ring

theorem conditional_cost {w c h i t : ℝ}
    (hh : w ≤ c+h) (hi : h ≤ i+t) : w ≤ i+t+c := by linarith

theorem posterior_product {a b h u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : h^2 ≤ a*b)
    (hu : a ≤ u) (hv : b ≤ v) :
    h^2 ≤ u*v := hh.trans (mul_le_mul hu hv hb (ha.trans hu))

theorem absorb_pair_information {x I f c a b : ℝ}
    (hf : f ≤ 2*c-I) (hc : c ≤ a*x+b)
    (ha : 0 ≤ a) (hi : 0 ≤ I) (h : x ≤ 1+I) (hs : 2*a ≤ 1) :
    f ≤ 2*a+2*b := by
  have he : 2*a*I ≤ I := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h ha]

theorem two_prices {x y u v : ℝ} (hx : x^2 ≤ u) (hy : y^2 ≤ v) :
    2*x*y ≤ u+v := by nlinarith [sq_nonneg (x-y)]

theorem six_edge_gain {g x r : ℝ} (hr : 0 < r) :
    x*(g^6*x^4/r^3)^2 = (g^4*x^3/r^2)^3 := by
  field_simp

theorem eighth_order {g x r : ℝ} (hr : 0 < r) :
    g^8*x^6/r^4 = (g^4*x^3/r^2)^2 := by
  field_simp

theorem endpoint_transfer {d a r δ e : ℝ}
    (he : e = d + r) (ha : r ≤ a) (hδ : d + a < δ) : e < δ := by linarith

theorem three_directions :
    (48 : ℝ)*(3071/1500000) = 32*0.003071 ∧
    (48 : ℝ)*(2903/1500000) = 32*0.002903 := by norm_num

end UnifiedTheory.Audit.WilsonSliceCovariance
