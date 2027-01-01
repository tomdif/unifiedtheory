/-
  Deductions for WILSON_GAUGE_PROBE_DECAY.md.
  The geometric, probability and limit arguments are analytic inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonGaugeProbeDecay
open Finset Real

theorem gauge_coercivity {n a s p q : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ n)
    (hp : -s*n ≤ p) (hq : -a*s*n ≤ q) (h : a*s+a^2*s ≤ 1/2) :
    n/2 ≤ n+a*(p+q) := by
  linarith only [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq ha,
    mul_le_mul_of_nonneg_right h hn]

theorem contraction {m c : ℝ} (hm : 1/2 ≤ m) (hc : m ≤ c) :
    0 ≤ c^2-m^2 ∧ c^2-m^2 ≤ c^2-1/4 := by
  constructor <;> nlinarith

theorem inverse_locality {n : ℕ} {u q : ℝ} (hu : |u| ≤ 2) (hq : 0 ≤ q) :
    |q^n*u| ≤ 2*q^n := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hq n), mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hu (pow_nonneg hq n)

theorem jacobian_count (a : ℝ) : (a^3)^2 * (a^2)^10 = a^26 := by ring

theorem curl_divergence (a b c d : ℝ) :
    (a*d-b*c)^2+(a*c+b*d)^2=(a^2+b^2)*(c^2+d^2) := by ring

theorem derivative_gain (a v p q : ℝ) :
    v^2+2*a*p^2 ≤ v^2+2*a*p^2+a^2*q^2 := by
  exact le_add_of_nonneg_right (by positivity)

theorem noisy_square (x e : ℝ) : x^2/2-e^2 ≤ (x+e)^2 := by
  nlinarith only [sq_nonneg (x+2*e)]

def wedge (x y z w : ℝ) : ℝ := x*w-y*z

theorem face_cross (x y z w : ℝ) :
    2*(wedge x y z w + wedge x y (-x) (-y) + wedge x y (-z) (-w) +
       wedge z w (-x) (-y) + wedge z w (-z) (-w) + wedge (-x) (-y) (-z) (-w)) =
      4*wedge x y z w := by
  unfold wedge
  ring

theorem transported_product (x y z w dx dy dz dw : ℝ) :
    wedge (x+dx) (y+dy) (z+dz) (w+dw) - wedge x y z w =
    wedge dx dy (z+dz) (w+dw) + wedge x y dz dw := by
  unfold wedge
  ring

theorem shift_telescope (u : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (u (i+1)-u i) = u n - u 0 := by
  exact Finset.sum_range_sub u n

theorem commutator_recovery {d c g e : ℝ} (h : |c+g-d| ≤ e) :
    d ≤ c+g+e := by linarith only [(abs_le.mp h).1]

theorem absorb_transport {p q a d x y : ℝ}
    (ha : |a| ≤ p*q) (hd : d ≤ q^2/4) :
    q^2*y^2/4 ≤ p^2*x^2+q^2*y^2-a*x*y-d*y^2 := by
  have e : a*x*y ≤ p*q*|x*y| := by
    rw [mul_assoc]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _))
  have f : 2*(p*q*|x*y|) ≤ p^2*x^2+q^2*y^2 := by
    rw [abs_mul]
    have u := sq_nonneg (p*|x|-q*|y|)
    have v : (p*|x|-q*|y|)^2 = p^2*|x|^2+q^2*|y|^2-2*(p*q*(|x| * |y|)) := by ring
    rw [sq_abs,sq_abs] at v
    linarith only [u,v]
  linarith only [e,f,mul_le_mul_of_nonneg_right hd (sq_nonneg y),
    mul_nonneg (sq_nonneg p) (sq_nonneg x)]

theorem even_rectangle (H : ℝ → ℝ → ℝ)
    (he : ∀ p q, H (-p) (-q) = H p q) (x y : ℝ) :
    H x y-H (-x) y-H x (-y)+H (-x) (-y) = 2*(H x y-H (-x) y) := by
  have h := he (-x) y
  rw [neg_neg] at h
  rw [h,he]
  ring

theorem gain_exponents :
    (999:ℚ)/2+12/2 > 502 ∧
    (999:ℚ)/2-145 > 3*12 ∧
    2*((999:ℚ)/2-145)-2*12 > 502 ∧
    26*12 < (999:ℚ) ∧
    2000-2*502 < (999:ℚ) ∧
    1000+(4:ℚ)/2 > 2003/2 ∧
    2000-(2003:ℚ)/2 < 999 ∧
    2000+4-1000 < (999:ℚ)+12/2 := by norm_num

theorem tail_exponents :
    (2:ℚ)-24/2000 > 1 ∧
    (8:ℚ)-5 > 1 ∧
    (11:ℚ)-8 > 1 ∧
    (4:ℚ)+1+100-600 < -490 := by norm_num

theorem retained_path {n m r s d : ℝ}
    (hd : d ≤ n*r) (hs : s ≤ d) (hr : r ≤ m) (hn : 0 ≤ n) :
    s ≤ n*m := by
  exact hs.trans (hd.trans (mul_le_mul_of_nonneg_left hr hn))

theorem path_slack {z x a e : ℝ}
    (ha : a ≤ z/6*x) (he : e ≤ (2-z/3)*x) :
    a+e ≤ (2-z/6)*x := by linarith

end UnifiedTheory.Audit.WilsonGaugeProbeDecay
