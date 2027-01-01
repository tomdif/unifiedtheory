/-
Algebra for the conditional pressure comparison in WILSON_DIRECTIONAL_GROWTH.md.
The analytic transport, return inequality, Wilson geometry and limiting arguments
are supplied in the note. These lemmas make no claim about pressure at weak coupling.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonDirectionalGrowth

theorem paired_tangent (x y s f d F : ℝ) (hy : y ≤ x)
    (hf : s*(y^2-1) ≤ f) (hd : s*y ≤ d)
    (ht : f+(x-y)*d ≤ F) : s*(x*y-1) ≤ F := by
  linarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hy)]

theorem paired_derivative (y s f d : ℝ) (hy : 0 < y)
    (hf : s*(y^2-1) ≤ f) (hg : f-y*d ≤ -s) : s*y ≤ d := by
  apply le_of_mul_le_mul_left _ hy
  linarith

theorem loss_in_short_clock (v A s Z W : ℝ) (hz : s*(A-1) ≤ Z)
    (hw : Z-W ≤ (1-v)*A) : s*(A-1)-(1-v)*A ≤ W := by linarith

theorem diagonal_clock (t z e : ℝ) (he : e*(t-z) = 4*z) :
    (t+z)/2 = (1+e)*((t-z)/2)-e*((t-z)/4) := by linarith

theorem diagonal_period (t z h X : ℝ) (hh : h*(t+z) = X) :
    h*z-X = -(h*t) ∧ 2*((t+z)/2)*(h*t) = t*X := by
  constructor
  · linarith
  · rw [← hh]; ring

theorem early_period (t z q X : ℝ) (hq : q*z = X) :
    z*(q*t) = t*X := by rw [← hq]; ring

theorem shortening (t z : ℝ) (h : 0 < t) (k : 0 ≤ z) :
    (t-z)/t ≤ t/(t+z) := by
  rw [div_le_div_iff₀ h (by positivity)]
  nlinarith [sq_nonneg z]

theorem product_shortening (t u v a b : ℝ)
    (ha : 0 ≤ a) (hu : u ≤ a*t) (hb : 0 ≤ b) (hv : v ≤ b*u) :
    v ≤ a*b*t ∧ 0 ≤ a*b := by
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hu hb], mul_nonneg ha hb⟩

theorem compose_returns (a b u v w Z T : ℝ) (ha : 0 ≤ a)
    (hu : (1+a)*v-a*Z ≤ u) (hv : (1+b)*w-b*T ≤ v) :
    (1+a)*(1+b)*w-a*Z-(1+a)*b*T ≤ u := by
  linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+a by linarith)]

theorem returned_mass (a b : ℝ) : (1+a)*(1+b)-a-(1+a)*b = 1 := by ring

theorem common_subtraction (u v w Z a b : ℝ) :
    (1+a)*(1+b)*(u-Z)-a*(v-Z)-(1+a)*b*(w-Z) =
    (1+a)*(1+b)*u-a*v-(1+a)*b*w-Z := by ring

theorem loss_envelope (K e : ℝ) (hK : 16 ≤ K) (he : (K-2)*e ≤ 4) :
    K*e ≤ 5 := by
  by_cases h : e ≤ 1/2
  · linarith
  · nlinarith

theorem bound_multiplier (x a b : ℝ) (hx : 0 ≤ x) (ha : a ≤ 5*x)
    (hb : b ≤ 5*x) (hb' : 0 ≤ b) :
    (1+a)*(1+b) ≤ (1+5*x)^2 := by
  rw [pow_two]
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

theorem earlier_cost (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1/16) :
    2*x*(1+5*x)^2 + 10*((1+5*x)^2-1) ≤ 120*x ∧
    250*((1+5*x)^2-1) ≤ 3000*x := by
  have h1 : (1+5*x)^2 ≤ (1+5*(1/16:ℝ))^2 := by nlinarith
  have h2 : (1+5*x)^2-1 ≤ (10+25*(1/16:ℝ))*x := by nlinarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left h1 hx]
  · linarith

theorem volume_bound (a b t u x s : ℝ) (hs : 0 ≤ s)
    (hu : 0 ≤ u) (ha : 1 ≤ a) (hb : a ≤ b)
    (ht : t ≤ 1) (hl : 1-t ≤ 2*x) (hv : 1-2*x ≤ u)
    (hw : u ≤ 1) :
    s*(1-2*x)-b*(2*x) ≤ a*(s*u-(1-t)*u) := by
  have h1 : 1-2*x ≤ a*u := by nlinarith
  have h2 : a*u ≤ b := by nlinarith
  have h3 : (1-t)*(a*u) ≤ 2*x*b :=
    mul_le_mul hl h2 (by nlinarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left h1 hs]

theorem late_weight (s v : ℝ) (hs : 0 ≤ s) (h : s < 1) (hv : 2 ≤ v) :
    (1-s)/(v-s) ≤ 1/v := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem grid_shell (j : ℝ) :
    (2*j+1)^2 - (2*j-1)^2 = 8*j := by ring

theorem grid_cubic :
    (1:ℝ)+8*(1+1/8+1/27+1/18) ≤ 269/25 := by norm_num

theorem spare_cost (K J : ℝ) (hk : 16 ≤ K) (hj : 2 ≤ J) :
    3000/K ≤ (6/25)*K^3*J := by
  apply (div_le_iff₀ (by linarith : 0 < K)).mpr
  have h1 : 16^2 ≤ K^2 := by nlinarith
  have h2 : 16^4 ≤ K^4 := by nlinarith [sq_nonneg (K^2-16^2)]
  linarith [mul_le_mul_of_nonneg_left hj (pow_nonneg (by linarith : 0 ≤ K) 4)]

theorem absorb (K J a p r : ℝ) (hk : 16 ≤ K) (hj : 2 ≤ J)
    (ha : 0 ≤ a)
    (h : p-120/K-a*(3000/K) ≤ r+a*(269/25*K^3*J)+a) :
    p ≤ 120/K+r+a*(1+11*K^3*J) := by
  linarith [mul_le_mul_of_nonneg_left (spare_cost K J hk hj) ha]

theorem integer_barrier (W m d E : ℝ) (h : W = m+1/2)
    (ha : W-m ≤ (2+E)*d) (hb : (2+E)*d < 1/2) : False := by linarith

end UnifiedTheory.Audit.WilsonDirectionalGrowth
