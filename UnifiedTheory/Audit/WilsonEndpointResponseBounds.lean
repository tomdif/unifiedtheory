/-
  Two-endpoint estimates, fan scales and normalized response losses.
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
namespace UnifiedTheory.Audit.WilsonEndpointResponseBounds
open Finset
open scoped RealInnerProductSpace


theorem paired_trace (a b : ℝ) :
    6 * (-a*(b-a) + b*(b-a)) = 6*(b-a)^2 := by ring

theorem paired_trace_sum {ι : Type} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, 6 * (-a i*(b i-a i) + b i*(b i-a i))) =
    ∑ i ∈ s, 6*(b i-a i)^2 :=
  Finset.sum_congr rfl (fun i _ => paired_trace (a i) (b i))

theorem cell_load (s r D b : ℝ) (hs : 0 < s) (hr : 0 < r) (h : s^2 ≤ b)
    (hd : 0 ≤ D) :
    (b+s^2)*r^2*D / (r^3*s) ≤ 2*b*D/(r*s) := by
  have he : (b+s^2)*r^2*D / (r^3*s) = (b+s^2)*D/(r*s) := by
    field_simp
  rw [he]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hd)
    (by positivity)

theorem primary_weight (x : ℝ) :
    1-4*x ≤ (1-x)^4 := by
  have hh : 0 ≤ x^2*((x-2)^2+2) := by positivity
  linarith only [show (1-x)^4-(1-4*x) = x^2*((x-2)^2+2) by ring, hh]

theorem anchor_separation (x y z : ℝ) (hx : 1 ≤ x) (h : x ≤ y+z)
    (hz : z ≤ 32*(1/256)) : 7/8 ≤ y := by linarith

theorem cells_power (u : ℝ) (hu : 0 < u) :
    (u^2)^4 / (u^4)^3 = 1/u^4 := by field_simp

theorem block_ratio (u : ℝ) (hu : 0 < u) (L : ℝ) :
    (u^6 + u^9*L)/u^10 = 1/u^4 + L/u := by field_simp

theorem endpoint_ratio (u : ℝ) (hu : 0 < u) :
    u^10 / (u^2*u^9)^2 = 1/u^12 := by field_simp

theorem rotation_deficit (a b c d z : ℝ)
    (hn : a^2+b^2+c^2+d^2 = 1+z^2) (hd : a*d-b*c=z) :
    (a+d)^2+(c-b)^2 = (1+z)^2 := by nlinarith

theorem cofactor_bound (a b c d : ℝ) :
    a*d-b*c ≤ ((a+d)^2+(c-b)^2)/4 := by
  nlinarith [sq_nonneg (a-d), sq_nonneg (c+b)]

theorem cofactor_jensen (s t w : ℝ) (h : 0 ≤ w) (k : w ≤ 1) :
    (w*s+(1-w)*t)^2 ≤ w*s^2+(1-w)*t^2 := by
  have hn := mul_nonneg (mul_nonneg h (sub_nonneg.mpr k)) (sq_nonneg (s-t))
  linarith only [hn, show w*s^2+(1-w)*t^2 - (w*s+(1-w)*t)^2 =
    w*(1-w)*(s-t)^2 by ring]

theorem plane_pair (a b z : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(a+z*b)/2| ≤ (1+|z|)/2 := by
  rw [abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h : |z*b| ≤ |z| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hb
  exact (abs_add_le _ _).trans (add_le_add ha h)

theorem average_pair (x u ε : ℝ) (h : x ≤ (1+u)/2)
    (hu : u ≤ 1/2 + ε) : x ≤ 3/4 + ε/2 := by linarith

theorem average_cofactor (x u v ε : ℝ) (h : x ≤ (1+2*u+v)/4)
    (hu : u ≤ ε) (hv : v ≤ 1/3 + ε) : x ≤ 1/3 + 3*ε/4 := by linarith

theorem incompatible_pair (x ε : ℝ) (h : 1-ε ≤ x)
    (k : x ≤ 3/4 + ε/2) : 1/6 ≤ ε := by linarith

theorem incompatible_cofactor (x ε : ℝ) (h : 1-ε ≤ x)
    (k : x ≤ 1/3 + 3*ε/4) : 8/21 ≤ ε := by linarith

theorem response_floor (loss E D L : ℝ) (h₁ : 1/8 ≤ loss)
    (h₂ : loss^2 ≤ E * (L * D)) : 1/64 ≤ E * (L * D) := by
  nlinarith

end UnifiedTheory.Audit.WilsonEndpointResponseBounds

