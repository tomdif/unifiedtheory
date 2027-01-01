/-
Finite checks for WILSON_TERMINAL_LOCAL_LAW, WILSON_TERMINAL_SIGNAL
and WILSON_TERMINAL_ARCS. Measure comparison, Wilson flow estimates,
spectral representation and thermodynamic limits are analytical inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonTerminalSignal

theorem rank_open (n e cut : ℝ) (he : e = 4*n-cut) :
    e - (n-1) = 3*n+1-cut := by linarith

theorem interface (a b c d ε f : ℝ)
    (h : |a-b| ≤ ε) (h' : |b-c| ≤ f) (h'' : |c-d| ≤ ε) :
    |a-d| ≤ 2*ε+f := by
  rw [abs_le] at *
  constructor <;> linarith

theorem trace_deficit (floor weight rank sub err tr : ℝ)
    (hc : 0 < floor) (h₁ : floor * tr ≤ rank - weight)
    (h₂ : rank ≤ sub + err) (h₃ : sub - err ≤ weight) :
    tr ≤ 2 * err / floor := by
  rw [le_div_iff₀ hc]
  linarith

theorem joined_cost (x y z : ℝ) :
    (x-y)^2 ≤ 2*((x-z)^2+(z-y)^2) := by
  nlinarith [sq_nonneg (x+y-2*z)]

theorem coupling_cube (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) : (x-y)^2 ≤ |x-y| := by
  have h : |x-y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  nlinarith [sq_abs (x-y), mul_le_mul_of_nonneg_left h (abs_nonneg (x-y))]

theorem bad_price :
    (0:ℝ) < 1/5 - 1/16 := by norm_num

theorem reserve (cost bad marks charges paid : ℝ)
    (h₁ : bad + marks ≤ cost) (h₂ : charges ≤ marks/2)
    (h₃ : paid ≤ cost/4) : cost/4 + bad/2 ≤ cost - charges - paid := by
  linarith

theorem tilted (t x err A : ℝ) (ht : 0 < t)
    (hp : t*x ≤ A*t^2 + err) (hm : -(t*x) ≤ A*t^2 + err)
    (he : err ≤ A*t^2) : |x| ≤ 2*A*t := by
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ ht
    linarith
  · apply le_of_mul_le_mul_left _ ht
    linarith

theorem determinant (v r : ℝ) :
    (1 + 2*(v+r)) * (1 + 2*(v-r)) = (1 + 2*v)^2 - 4*r^2 := by ring

theorem margin (x y c e : ℝ) (hx : c-e ≤ x) (hy : y ≤ c/4+e)
    (he : 8*e ≤ c) : c/2 ≤ x-y := by linarith

theorem band (a b c d δ : ℝ) (hd : δ ≤ a + b + c + d)
    (h : a + c + d ≤ δ/2) : δ/2 ≤ b := by linarith

theorem spectral_weight (x y off δ : ℝ)
    (hδ : 0 ≤ δ) (hb : δ/2 ≤ |off|) (h : off^2 ≤ x*y)
    (hx : x ≤ 1) (hy : y ≤ 1) (hx' : 0 ≤ x) (hy' : 0 ≤ y) :
    δ^2/4 ≤ x ∧ δ^2/4 ≤ y := by
  have hu : δ^2/4 ≤ off^2 := by
    have hsq := mul_le_mul hb hb (by linarith : 0 ≤ δ/2) (abs_nonneg off)
    nlinarith [sq_abs off]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hy hx']
  · linarith [mul_le_mul_of_nonneg_right hx hy']

theorem keep_projection (n δ b z err : ℝ) (hb : n*δ ≤ b)
    (h : b ≤ 2*z + 2*err) (he : err ≤ n*δ/4) :
    n*δ/4 ≤ z := by linarith

theorem state_count {ι : Type*} (s : Finset ι) (eigen : ι → ℝ)
    (n δ C : ℝ) (hc : 0 < C) (he : ∀ i ∈ s, eigen i ≤ 2*C)
    (ht : n*δ/4 ≤ ∑ i ∈ s, eigen i) :
    n*δ/(8*C) ≤ (s.card : ℝ) := by
  have a := sum_le_sum he
  rw [sum_const, nsmul_eq_mul] at a
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem entropy (I n C δ w m : ℝ) (hc : 0 < C)
    (hd : 0 ≤ δ) (hw : 0 ≤ w) (hm : n*δ/4*w ≤ m)
    (hi : ∀ t : ℝ, t*m-C*t^2*n ≤ I) :
    n*δ^2*w^2/(64*C) ≤ I := by
  have hp : 0 ≤ δ*w/(8*C) := by positivity
  calc
    _ = (δ*w/(8*C))*(n*δ/4*w)-C*(δ*w/(8*C))^2*n := by field_simp; ring
    _ ≤ I := by linarith [hi (δ*w/(8*C)), mul_le_mul_of_nonneg_left hm hp]

theorem arc_factor (a b c d : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) :
    (a^2/c) * ((c/d)*(b/a))^2 = (c/d^2) * b^2 := by
  field_simp

theorem arc_moment {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (c d : ℝ) (ha : ∀ i ∈ s, 0 < a i) (hc : 0 < c) (hd : 0 < d) :
    (∑ i ∈ s, (a i^2/c) * ((c/d)*(b i/a i))^2) =
       (c/d^2)*(∑ i ∈ s, b i^2) := by
  rw [mul_sum]
  exact sum_congr rfl (fun i hi => arc_factor _ _ _ _ (ha i hi) hc hd)

theorem repeated_pressure (v scalar f h err : ℝ)
    (hv : |v-scalar| ≤ err) (hf : |f-scalar| ≤ err)
    (hh : h = v-f) : h ≤ 2*err := by
  rw [abs_le] at hv hf
  linarith

theorem arc_secant (z₀ z₁ z₂ z₃ d l : ℝ)
    (h : (z₁-z₂)*l ≤ 2*d*(z₀-z₁)) (hd : 0 ≤ d)
    (hl : 0 < l) (hn : 0 ≤ z₁) (hm : z₃ ≤ z₂) :
    z₁+z₃-2*z₂ ≤ 2*d*z₀/l := by
  rw [le_div_iff₀ hl]
  linarith [mul_le_mul_of_nonneg_right hm hl.le, mul_nonneg hd hn]

theorem four_arcs (s₀ s₁ s₂ s₃ s₄ a : ℝ)
    (h₀ : s₀ ≤ a/2 + s₁/2) (h₁ : s₁ ≤ a/2 + s₂/2)
    (h₂ : s₂ ≤ a/2 + s₃/2) (h₃ : s₃ ≤ a/2 + s₄/2) :
    s₀ ≤ 15*a/16 + s₄/16 := by linarith

end UnifiedTheory.Audit.WilsonTerminalSignal
