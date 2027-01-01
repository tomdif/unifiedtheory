/-
Finite identities and the conditional scalar implication in WILSON_SCALE_CURRENT.md.
The measure limits, regularity and the enclosure of the kernel are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonScaleCurrent

theorem record_box {p x d : ℝ}
    (hp : 0 < p) (h : 1 ≤ p*x+(1-p)*(1+d)) :
    1 - (1-p)*d/p ≤ x := by
  rw [sub_le_comm, le_div_iff₀ hp]
  linarith

theorem abs_moment {p n d c : ℝ}
    (hs : p-n ≤ d) (hn : n ≤ c) : p+n ≤ d+2*c := by linarith

theorem record_shift (w z a b : ℝ) :
    (z-w)-(a-w)+b = z-a+b := by ring

theorem cube_derivative {s x : ℝ} (h : x+x+x+x=s) :
    x=s/4 := by linarith

theorem spatial_derivative {v x s : ℝ} (h : v+x+x+x=s) :
    x=(s-v)/3 := by linarith

theorem current_speed {d : ℝ} (hd : d < 1) :
    3/(1-d)-1 = 2+3*d/(1-d) := by
  have h : 1-d ≠ 0 := by linarith
  field_simp
  ring

theorem current_weight {s i u : ℝ} (h : s*i ≤ 2*u) :
    0 ≤ u-s*i/2 := by linarith

theorem top_cost {s d : ℝ} (h : s/4+(s/2+d) ≤ 1) :
    3*s/4+d ≤ 1 := by linarith

theorem shape_slope (t s d : ℝ) :
    t*(s/4+s*(1-t⁻¹)/2+d)=s*(3*t/4-1/2)+t*d + (1-t*t⁻¹)*s/2 := by ring

theorem spatial_entropy (s t l k v : ℝ) :
    s*(3*(t-1)/4-l/2)+k+(s*(3*t/4-1/2)+v-s)/3 =
    s*(t-5/4-l/2)+k+v/3 := by ring

theorem reciprocal_entropy (s t l k v : ℝ) :
    s*(3*(t-1)/4+l/2)+k-(s*(3*t/4-1/2)+v) =
    s*(-1/4+l/2)+k-v := by ring

theorem upper_comparison {s t l x y : ℝ}
    (h : s*(t-5/4-l/2)+x ≤ s*(-1/4+l/2)+y) :
    s*(t-1-l) ≤ y-x := by linarith

theorem lower_comparison {s t l x y : ℝ}
    (h : s*(-1/4+l/2)+y ≤ s*(t-5/4-l/2)+x) :
    y-x ≤ s*(t-1-l) := by linarith

theorem residual_kernel (t r a b : ℝ) :
    (1/r+1/t)*a-(1/r+1)-((t-1)+(b-1)/r+t*(1-b)/3) =
      (1/r+1/t)*a+(t/3-1/r)*b-4*t/3 := by ring

theorem small_energy {x y : ℝ} (h : x ≤ 1) (g : 0 ≤ y) :
    x*y ≤ y := mul_le_of_le_one_left g h

theorem tail_powers :
    (0:ℝ) < 1-1/(59/50) ∧ (1:ℝ)-1/(59/50) < 1-73/200 ∧
    (0:ℝ)<73/200/3-1/20 ∧
    (69:ℝ)/250*(59/50)/3+13/5000*4*(73/200)/3 < 69/250*4*(59/50)/3 := by
  norm_num

theorem integrated_bound {ι : Type*} (f g w : ι → ℝ)
    (A : Finset ι) (hw : ∀ i ∈ A, 0 ≤ w i)
    (h : ∀ i ∈ A, 69/250*f i-13/5000*g i ≤ 499/500) :
    69/250*(∑ i ∈ A, w i*f i)-13/5000*(∑ i ∈ A, w i*g i) ≤
      499/500*(∑ i ∈ A, w i) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [mul_le_mul_of_nonneg_left (h i hi) (hw i hi)]

theorem dual_bound {s u v i j d : ℝ} (hs : 0 ≤ s)
    (hl : s*u ≤ i) (hr : j ≤ s*v)
    (ht : 302858/100000000 ≤ 69/250*u - 13/5000*v)
    (h : 69/250*i-13/5000*j ≤ 499/500*d) :
    302858/100000000*s ≤ 499/500*d := by
  linarith only [hl, hr, h, mul_le_mul_of_nonneg_right ht hs]

theorem pressure_cost {s d : ℝ}
    (h : 302858/100000000*s ≤ 499/500*d)
    (hb : 3*s/4+d ≤ 1) :
    s ≤ 1/(3/4+302858/100000000/(499/500)) := by
  norm_num
  linarith

theorem strict_margin :
    1/((3:ℝ)/4+302858/100000000/(499/500)) < 1/(75303/100000) := by
  norm_num

theorem pressure_test {s d u v i j : ℝ} (hs : 0 ≤ s)
    (hl : s*u ≤ i) (hr : j ≤ s*v)
    (ht : 302858/100000000 ≤ 69/250*u - 13/5000*v)
    (h : 69/250*i-13/5000*j ≤ 499/500*d)
    (hb : s/4+(s/2+d) ≤ 1) : s < 1/(75303/100000) :=
  lt_of_le_of_lt (pressure_cost (dual_bound hs hl hr ht h) (top_cost hb)) strict_margin

end UnifiedTheory.Audit.WilsonScaleCurrent
