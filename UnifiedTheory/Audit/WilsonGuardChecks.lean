/-
Selected algebraic consequences in the guard and agreement arguments.
The sampling, conditional probability, contour and continuum inputs are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonGuardChecks

theorem shared_record_tv (x y z e : ℝ) (h : x ≤ y+z)
    (h₁ : y ≤ e) (h₂ : z ≤ e) : x ≤ 2*e := by linarith

theorem info_cost (forward backward neg M v : ℝ)
    (hb : 0 ≤ backward) (h : forward+backward ≤ 2*M*v) (hn : neg ≤ v) :
    forward ≤ 2*M*v ∧ forward+2*neg ≤ (2*M+2)*v := by
  constructor <;> linarith

theorem parity_budget (e n : ℝ) (he : 0 ≤ e) :
    2*(n+1)*4*((n-1)*e) ≤ 2*(2*n)^2*e := by linarith

theorem residual_cross (s d c v M : ℝ) (hc : 0 ≤ c)
    (hs : |s-d| ≤ 8*M^2*v) (hd : |d-c| ≤ 8*M^2*v) :
    -16*M^2*v ≤ s := by
  obtain ⟨h₁,_⟩ := abs_le.mp hs
  obtain ⟨h₂,_⟩ := abs_le.mp hd
  linarith

theorem sign_parts (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : a*b=0) (hcd : c*d=0) :
    (a-c)^2+(b-d)^2 ≤ ((a-b)-(c-d))^2 := by
  nlinarith [mul_nonneg ha hd, mul_nonneg hb hc]

theorem layer_energy (v D p t : ℝ)
    (hv : 0 < v) (h : (2*p*(v-4*t))^2 ≤ 8*v*D) :
    p^2/2*(v-8*t) ≤ D := by
  apply le_of_mul_le_mul_left _ hv
  linarith [sq_nonneg (p*t)]

theorem median_sum (D D₁ D₂ v₁ v₂ v p t : ℝ)
    (h : D₁+D₂ ≤ D) (hz : v ≤ v₁+v₂)
    (ha : p^2/2*(v₁-8*t) ≤ D₁) (hb : p^2/2*(v₂-8*t) ≤ D₂) :
    p^2/2*(v-16*t) ≤ D := by
  linarith [mul_le_mul_of_nonneg_left hz (sq_nonneg p)]

theorem mean_insert (a b h : ℝ) :
    (a-b)^2/2 ≤ (a-h)^2+(b-h)^2 := by nlinarith [sq_nonneg (a+b-2*h)]

theorem agreement_form (D V R p t : ℝ) (h : D ≤ R)
    (hD : p^2/2*(V-R/2-16*t) ≤ D) :
    2*p^2/(4+p^2)*(V-16*t) ≤ R := by
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 4+p^2)).mpr
  linarith

theorem agreement_constant (p : ℝ) (h : p^2 ≤ 1) :
    2/5*p^2 ≤ 2*p^2/(4+p^2) := by
  apply (le_div_iff₀ (by positivity : 0 < 4+p^2)).mpr
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg p)]

theorem two_events (a b q m p : ℝ) (h : 2*m=a+b)
    (ht : |a-b| ≤ q) (hx : q < 2*p*m) (hm : m ≤ 1/2) :
    (1-p)*m < a ∧ (1-p)*m < 1-a := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  constructor <;> linarith

theorem repeat_loss (a : ℝ) :
    a*(1-a) ≤ a ∧ a*(1-a) ≤ 1-a := by
  constructor <;> nlinarith [sq_nonneg a,sq_nonneg (1-a)]

theorem repeat_contradiction (m p d q : ℝ)
    (hp : 0 < p) (hu : p < 1)
    (h : (1-p)*m < d) (hr : 2*p/(1-p)*d ≤ q) :
    2*p*m < q := by
  apply lt_of_lt_of_le _ hr
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ (by linarith : 0 < 1-p)).mpr
  linarith [mul_lt_mul_of_pos_left h hp]

theorem agreement_covariance (a b q m p : ℝ) (hm : 0 ≤ m) (hu : m ≤ 1/2)
    (h : 2*m = a+b) (hx : q ≤ 2*p*m) :
    (1/2-p)*m ≤ m-q/2-a*b := by
  have h' : a*b ≤ m^2 := by
    have he : (a+b)^2=(2*m)^2 := congrArg (fun z : ℝ => z^2) h.symm
    nlinarith [sq_nonneg (a-b)]
  nlinarith

theorem propagation_units (u k : ℝ) (hu : 0 < u) (hk : 0 < k) :
    let θ := 8*u/k
    let t := k^2/(256*u)
    θ*k/4 - 4*θ^2*t = u ∧ 256*u^2/k^2*t = u := by
  dsimp
  constructor <;> field_simp
  ring

theorem agreement_units (u k : ℝ) (hk : 0 < k) :
    256*u^2/k^2 ≤ 2/5*(26*u/k)^2 := by
  field_simp
  nlinarith [sq_nonneg u]

theorem source_budget (T u b : ℝ)
    (h : b*T^2 ≤ 64/256^2) (hu : 1 ≤ u) :
    b*(T/(2*u))^2 ≤ 1 := by
  have hp : 0 < u := by linarith
  field_simp
  nlinarith

theorem final_budget (e d : ℝ) (he : e=d^2/100) (hd : 0 < d) :
    10*e+16*e+6*e < d^2 := by nlinarith [sq_pos_of_pos hd]

theorem flip_constants :
    (1:ℝ)-(1-2^(-14:ℤ))^3 < 1/4096 ∧
    (1:ℝ)/4096*(1+2^(-52:ℤ)*(4096:ℝ)^4)^2 < 1/2048 ∧
    (2:ℝ)^60*2^(-179:ℤ) ≤ 2^(-52:ℤ) := by norm_num

theorem Haar_norm_budget :
    (32:ℝ)^2*(((2:ℝ)^(-180:ℤ))^2+2^(-179:ℤ)) ≤ ((2:ℝ)^(-83:ℤ))^2 ∧
    (1+2:ℝ)*2^56*2^(-83:ℤ) < 1/100 := by norm_num

theorem character_bound (d w : ℝ) (hd : 2 ≤ d) (hw : w ≤ 1.01) :
    w/d ≤ 0.51 := by
  apply (div_le_iff₀ (by linarith : 0 < d)).mpr
  linarith

theorem row_union (n b c a e : ℝ) (hb : b ≤ n*c) (he : a ≤ b+e) :
    a ≤ n*c+e := by linarith

end UnifiedTheory.Audit.WilsonGuardChecks
