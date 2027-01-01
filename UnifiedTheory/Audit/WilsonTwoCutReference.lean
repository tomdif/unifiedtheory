/-
Finite identities for WILSON_TWO_CUT_REFERENCE. The positivity, trace,
conditional integration, entropy and period comparisons are separate inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
open Finset

namespace UnifiedTheory.Audit.WilsonTwoCutReference

theorem thermal_seed {s z u : ℝ} (hs : 0 < s) (h : s^2*z = 1) (hz : z = 1+u) :
    (1/s)^2-1 = u := by
  field_simp
  nlinarith [congrArg (fun t => s^2*t) hz]

theorem witness_row {ι : Type*} (t : Finset ι) (k g : ι → ℝ) (x s : ℝ)
    (hs : 0 < s) (h : ∑ i ∈ t, k i * g i = s*x) :
    ∑ i ∈ t, k i * g i * (x/s) = x^2 := by
  rw [← sum_mul, h]
  field_simp

theorem tilt_square {a v s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    a^2 * (v / (a*s) - 1)^2 = v^2/s^2 - 2*(a*v/s) + a^2 := by
  field_simp
  ring

theorem exact_variance {ι : Type*} (t : Finset ι) (a v : ι → ℝ) (s : ℝ)
    (ha : ∀ i ∈ t, 0 < a i) (hs : 0 < s)
    (h1 : ∑ i ∈ t, a i ^ 2 = 1) (h2 : ∑ i ∈ t, v i ^ 2 = 1)
    (h3 : ∑ i ∈ t, a i * v i = s) :
    ∑ i ∈ t, a i ^ 2 * (v i / (a i * s) - 1)^2 = (1/s)^2-1 := by
  calc
    _ = ∑ i ∈ t, ((v i)^2/s^2 - 2*(a i * v i / s) + (a i)^2) :=
      sum_congr rfl (fun i hi => tilt_square (ha i hi) hs)
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul, ← sum_mul, h1, h2, h3]
      simp only [← div_eq_mul_inv]
      field_simp
      ring

theorem shifted_mean {ι : Type*} (t : Finset ι) (p w f : ι → ℝ) (m : ℝ)
    (hp : ∑ i ∈ t, p i = 1) (hw : ∑ i ∈ t, p i * w i = 1)
    (hf : ∑ i ∈ t, p i * f i = m) :
    ∑ i ∈ t, p i * w i * f i = m + ∑ i ∈ t, p i * (w i - 1) * (f i - m) := by
  have key : ∑ i ∈ t, p i * (w i - 1) * (f i - m) =
      ∑ i ∈ t, ((p i * w i * f i - p i * f i) - (p i * w i * m - p i * m)) := by
    apply sum_congr rfl
    intros
    ring
  rw [key, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hf, hw, hp]
  ring

theorem conditional_affinity {a s k v w : ℝ} (ha : 0 < a) (hs : 0 < s) (hk : 0 < k) :
    s * (a * v / s) * k^2 * (w / (a*k)) = v*k*w := by
  field_simp

theorem covariance_price {u a z : ℝ} (hu : u ≤ 102/10000) (ha : 0 ≤ a)
    (hc : z^2 ≤ u*a^2) : |z| ≤ 101/1000*a := by
  have h : z^2 ≤ (101/1000*a)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg a), sq_nonneg a]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (z-101/1000*a), sq_nonneg (z+101/1000*a)]

theorem lifted_criterion {d z a : ℝ}
    (h : d + 101/1000*a ≤ 989/10000000) (hz : |z| ≤ 101/1000*a) :
    d + z ≤ 989/10000000 := by linarith [le_abs_self z]

theorem affinity_price {u d : ℝ} (hu : u ≤ 102/10000) (hd : d ≤ 494/10000000)
    : 1+u < (1+103/10000)*(1-d)^2 := by
  nlinarith [sq_nonneg d]

theorem energy_room : (989:ℝ)/10000000 < 1/10103 := by norm_num

theorem perturbation_price {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 5184*(187/1000000000)) :
    x^2/2 + 101/1000*x ≤ 989/10000000 := by
  nlinarith [mul_self_le_mul_self hx hh]

theorem first_pressure {f g h k v : ℝ} (hv : 0 < v)
    (hmon : v*g ≤ 2*h) (h2 : 2*f - g ≤ 2*k) : v*f - h ≤ v*k := by
  nlinarith [mul_le_mul_of_nonneg_left h2 hv.le]

theorem appended_pair :
    let ref := ((11:ℝ)+10)^2 / (2*(11^2+10^2))
    let own := ((3:ℝ)+1)^2 / (2*(3^2+1^2))
    1/ref-1 = 1/441 ∧ 1/(ref*own)-1 = 223/882 := by norm_num

theorem scaled_rate {n D C m g : ℝ} (hn : 0 < n) (hc : 0 < C)
    (h : n ≤ C*D) (hg : 0 ≤ g) (hm : g/n ≤ m) :
    g/C ≤ D*m := by
  have hd : 0 < D := pos_of_mul_pos_right (hn.trans_le h) hc.le
  rw [div_le_iff₀ hn] at hm
  have hmp : 0 ≤ m := nonneg_of_mul_nonneg_left (hg.trans hm) hn
  rw [div_le_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left h hmp]

end UnifiedTheory.Audit.WilsonTwoCutReference
