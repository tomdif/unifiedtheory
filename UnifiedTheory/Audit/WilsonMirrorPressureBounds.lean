/-
  Entropy and reflected variational comparisons for the finite chart argument.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonMirrorPressureBounds
open Finset
open scoped RealInnerProductSpace


theorem variational_tilt (t f g a b c : ℝ) (ht : 0 < t)
    (hc : 0 ≤ c) (h : c = b-a+t*(f-g)) :
    g-b/t ≤ f-a/t := by
  apply (mul_le_mul_iff_of_pos_right ht).mp
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ ht.ne',div_mul_cancel₀ _ ht.ne']
  linarith

theorem product_tiling (x y D d θ t c r h : ℝ)
    (ht : 0 < t) (hm : 0 < θ) (h0 : θ*x-r ≤ y)
    (h1 : y-D/t ≤ h) (h2 : D ≤ d+c) :
    x ≤ (h + (d+c)/t + r)/θ := by
  rw [le_div_iff₀ hm]
  have u := div_le_div_of_nonneg_right h2 ht.le
  linarith

theorem relative_cost (a a₀ u v k l d : ℝ)
    (h1 : a ≤ 2*u+d) (h2 : v ≤ 2*a₀+2*d)
    (h3 : u ≤ l+k*v) (hk : 0 ≤ k) :
    a ≤ 2*l + 4*k*a₀ + (1+4*k)*d := by
  linarith [mul_le_mul_of_nonneg_left h2 hk]

theorem sum_kl_bounds {ι : Type*} (s : Finset ι)
    (a b d : ι → ℝ) (D : ℝ) (h : ∀ i ∈ s, a i ≤ 2*b i+d i)
    (hd : ∑ i ∈ s, d i ≤ D) :
    ∑ i ∈ s, a i ≤ 2*(∑ i ∈ s, b i)+D := by
  have H := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum] at H
  linarith

theorem odd_reflection (p q t v : ℝ) (he : p = q)
    (h : t ≤ 0) (hd : v = p + q - 2*t) :
    p ≤ v/2 := by linarith

theorem cell_cost (b M f d g : ℝ) (hb : 1 ≤ b) (hm : 0 < M)
    (hf : f ≤ g + d + b/M + 1/M) :
    f ≤ g + d + 2*b/M := by
  have H := div_le_div_of_nonneg_right hb hm.le
  rw [mul_div_assoc]
  linarith

theorem pay_entropy (x d c w : ℝ) (hd : 0 ≤ d)
    (hc : 0 ≤ c) (hx : x ≤ w+2*c*d) :
    x-4*c*d ≤ w := by nlinarith

theorem pressure_upper (p q t a d h : ℝ)
    (ht : 0 < t) (hd : 0 ≤ d) (ha : t*a ≤ 1)
    (hp : p ≤ q+a*d) (hh : h ≤ t*p-d) :
    h ≤ t*q := by
  linarith [mul_le_mul_of_nonneg_left hp ht.le, mul_le_mul_of_nonneg_right ha hd]

theorem double_boxes (x v w f t : ℝ) (hf : 0 < f)
    (h : f*x ≤ v*w) (hk : v ≤ t*f) (hw : 0 ≤ w) :
    x ≤ t*w := by
  apply (mul_le_mul_iff_of_pos_left hf).mp
  linarith [mul_le_mul_of_nonneg_right hk hw]

theorem local_selected (m a b t h : ℝ) (ht : 0 < t)
    (hm : t*m ≤ h + t*a) (hb : h ≤ b) :
    m ≤ b/t+a := by
  apply (mul_le_mul_iff_of_pos_left ht).mp
  rw [mul_add,mul_div_cancel₀ _ ht.ne']
  linarith

end UnifiedTheory.Audit.WilsonMirrorPressureBounds

