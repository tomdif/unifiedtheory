/-
  Finite identities and scalar implications for a local Wilson force estimate.
  This file does not formalize the estimates on growing cubes.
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
namespace UnifiedTheory.Audit.WilsonTiledForceBounds
open Finset

abbrev Color := ℝ × ℝ × ℝ

def cross (u v : Color) : Color :=
  (u.2.1*v.2.2-u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2, u.1*v.2.1-u.2.1*v.1)

def dot (u v : Color) : ℝ :=
  u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2

theorem color_skew (u v w : Color) :
    dot (cross u v) w = -dot v (cross u w) := by
  unfold dot cross
  ring

theorem parallel_trace (v e : Color) (a : ℝ) :
    cross (a • v + e) v = cross e v := by
  ext <;> simp [cross] <;> ring

theorem bracket_transport_error (p v u e : Color) :
    cross (p+e) (v+u) - cross p v =
      cross e v + cross (p+e) u := by
  ext <;> simp [cross] <;> ring

theorem prefix_force_sign (z h f : Color) :
    dot (cross z h) f = dot h (cross f z) := by
  unfold dot cross
  ring

theorem skew_cutoff (x y gx gy k b b' : ℝ) (h : b' = -b) :
    k * ((x+y)/2) * gx * b * gy =
      -(k * ((y+x)/2) * gy * b' * gx) := by
  rw [h]
  ring

theorem green_product (gx gy qx qy : ℝ) :
    gx*qx-gy*qy =
      qx*(gx-gy)+gx*(qx-qy)-(gx-gy)*(qx-qy) := by ring

theorem source_coefficient (k h x : ℝ) :
    k*((h+x)/2) = h*k + k*(x-h)/2 := by ring

theorem shift_difference (g g' u u' : ℝ) :
    g*(u'-u) = (g'*u'-g*u) - (g'-g)*u' := by ring

theorem adjoint_product (g h v dv dh score : ℝ) :
    h*g*(score*v) = g*(score*(h*v) - (h*dv+dh*v)) + g*dh*v + g*h*dv := by ring

theorem kernel_split (v l j r : ℝ) (h : l = j-r) :
    v*l = v*j - v*r := by rw [h]; ring

theorem local_cubic (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^3 ≤ 4*(x^3+y^3) := by
  linarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x-y))]

theorem local_square (x y : ℝ) :
    (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]

theorem projection_row_cost (a b t s : ℝ)
    (ha : a ≤ b+t*s) (ht : t*s ≤ 1) : a ≤ b+1 := by linarith

theorem norm_absorption (x a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : x^2 ≤ a*x+c^2) : x ≤ a+c := by
  by_contra! hx
  nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < x+c by linarith),
    mul_nonneg ha hc]

theorem cutoff_count {ι : Type*} (I : Finset ι) (p : ι → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (h : ∀ j ∈ I, δ/2 ≤ p j) :
    (I.card : ℝ)*δ^2 ≤ 4*∑ j ∈ I, (p j)^2 := by
  have hs : (∑ _j ∈ I, δ^2) ≤ ∑ j ∈ I, 4*(p j)^2 := by
    apply sum_le_sum
    intro i hi
    have he := h i hi
    nlinarith [mul_nonneg (show 0 ≤ 2*p i-δ by linarith)
      (show 0 ≤ 2*p i+δ by linarith)]
  simpa [sum_const, nsmul_eq_mul, mul_sum] using hs

theorem weighted_contraction {ι : Type*} (I : Finset ι) (v w : ι → ℝ)
    (h : ∀ j ∈ I, 0 ≤ w j) (h₁ : ∑ j ∈ I, w j = 1) :
    (∑ j ∈ I, w j * v j)^2 ≤ ∑ j ∈ I, w j * (v j)^2 := by
  let a := ∑ j ∈ I, w j * v j
  have hs : 0 ≤ ∑ j ∈ I, w j * (v j - a)^2 :=
    sum_nonneg (fun j hj => mul_nonneg (h j hj) (sq_nonneg _))
  have he : (∑ j ∈ I, w j * (v j - a)^2) =
      (∑ j ∈ I, w j * (v j)^2) - 2*a*(∑ j ∈ I, w j * v j)
      + a^2 * (∑ j ∈ I, w j) := by
    conv_rhs => rhs; rw [mul_sum]
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [he, h₁] at hs
  unfold a at hs
  linarith

theorem force_exponents (n : ℝ) (hn : n ≤ 1642/1000) :
    n-990/1000-655/1000 ≤ -(3/1000) ∧
    n-660/1000-2*(655/1000) ≤ -(3/1000) ∧
    n-990/1000-660/1000 ≤ -(3/1000) ∧
    n-3*(660/1000) ≤ -(3/1000) ∧
    n+2*(655/1000)-3*(990/1000) ≤ -(3/1000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem cutoff_exponents :
    (2:ℝ)*(655/1000)-990/1000-995/1000+660/1000 < 0 ∧
    (2:ℝ)*(655/1000)-2-995/1000+2*(660/1000) < 0 ∧
    (655:ℝ)/1000-660/1000 < 0 ∧
    (2:ℝ)*(655/1000)-1-750/1000 < 0 ∧
    (2:ℝ)*(655/1000)-2-2*(750/1000) < 0 ∧
    (750:ℝ)/1000-990/1000 < 0 ∧
    (-1:ℝ)+1/128 < -(990/1000) := by norm_num

theorem past_obstruction :
    2/3 < (821:ℝ)/1000 ∧ 3/4 < (821:ℝ)/1000 ∧
    (1642:ℝ)/1000+2*(655/1000)-2*(990/1000) > 0 := by norm_num

theorem annulus_lower (a d p x : ℝ) (hp : 0 < p)
    (h : 64*(d-a) ≤ 6*16*(513/640)*p^2*x) :
    (1280/513)*(d-a)/(3*p^2) ≤ x := by
  rw [div_le_iff₀ (by positivity : 0 < 3*p^2)]
  linarith

theorem combined_constant :
    (2+(1280/513)*((821:ℝ)/1000-1/2))/3 = 11974/12825 ∧
    (14:ℝ)/15 < 11974/12825 := by norm_num

theorem coefficient_gain (p γ : ℝ) (hp : 0 < p) (hγ : γ ≤ 3/10) :
    14*(1-γ)/(15*p^2) = (1+40/100)*(2*(1-γ)/(3*p^2)) ∧
    14*(1-γ)/(15*p^2) = (1+1/6)*(4*(1-γ)/(5*p^2)) ∧
    14*(1-γ)/(15*p^2) < (11974/12825)*(1-γ)/p^2 := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_pos (show 0 < 1-γ by linarith) (pow_pos hp 2)]

end UnifiedTheory.Audit.WilsonTiledForceBounds
