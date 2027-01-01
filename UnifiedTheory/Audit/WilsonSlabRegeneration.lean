/-
  Finite deductions for WILSON_SLAB_REGENERATION.md.
  The kernel representation and the Wilson inputs are external to these checks.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSlabRegeneration
open Real Finset

theorem endpoint_sum {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∑ i ∈ s, p i = 1) (a : ℝ) :
    ∑ i ∈ s, p i * (x i - a) = (∑ i ∈ s, p i*x i) - a := by
  simp_rw [mul_sub, sum_sub_distrib, ←sum_mul, hp, one_mul]

theorem endpoint_variance {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∑ i ∈ s, p i = 1) (a : ℝ) (ha : ∑ i ∈ s, p i*x i = a) :
    ∑ i ∈ s, p i * (x i - a)^2 = (∑ i ∈ s, p i*(x i)^2) - a^2 := by
  have h (i : ι) : p i * (x i-a)^2 = p i*(x i)^2 - p i*x i*(2*a) + p i*a^2 := by ring
  simp_rw [h, sum_add_distrib, sum_sub_distrib, ←sum_mul, hp, ha]
  ring

theorem label_moment {ι : Type*} (s : Finset ι) (w a : ι → ℝ) :
    ∑ i ∈ s, (w i)^2*(1-(a i)^2) =
      (∑ i ∈ s, (w i)^2) - ∑ i ∈ s, (w i*a i)^2 := by
  simp_rw [mul_sub, mul_one, mul_pow, sum_sub_distrib]

theorem trace_error {z u t : ℝ} (hu : u ≤ z) : u - t ≤ z - t := by linarith

theorem partner_bound {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
    (z δ : ℝ) (hw : ∑ i ∈ s, (w i)^2 ≤ z)
    (he : ∑ i ∈ s, (e i)^2 ≤ δ) :
    (∑ i ∈ s, w i * e i)^2 ≤ z*δ := by
  apply (sum_mul_sq_le_sq_mul_sq s w e).trans
  have h : 0 ≤ ∑ i ∈ s, (w i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  exact mul_le_mul hw he (sum_nonneg (fun _ _ => sq_nonneg _)) (h.trans hw)

theorem two_factors {x y u v : ℝ} (hy : |y| ≤ 1) (hu : |u| ≤ 1) :
    |x*y-u*v| ≤ |x-u| + |y-v| := by
  rw [show x*y-u*v = (x-u)*y+u*(y-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hy)
    (mul_le_of_le_one_left (abs_nonneg _) hu)

theorem trace_interpolation {n h u v t : ℝ} (hn : 0 < n) (hh : 0 ≤ h)
    (hv : 0 ≤ v) (hc : (n+8*h)*v ≤ n*t+8*h*u) :
    v-t ≤ 8*h*u/n := by
  rw [le_div_iff₀ hn]
  linarith only [hc, mul_nonneg hh hv]

theorem one_slab_scale (l r : ℕ) :
    2*l+1 + (2*r+1) = 2*(l+1+r) := by ring

theorem collision_charge {a b c : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (hc : 0 ≤ b) (hd : b ≤ 1) (he : 1 ≤ c) : |a-b| ≤ c := by
  rw [abs_le]
  constructor <;> linarith

theorem conditional_triangle {ι : Type*} (s : Finset ι)
    (p x : ι → ℝ) (hp : ∑ i ∈ s, p i = 1) (hn : ∀ i ∈ s, 0 ≤ p i)
    (a : ℝ) :
    ∑ i ∈ s, p i * |x i - ∑ j ∈ s, p j*x j| ≤
                       2 * ∑ i ∈ s, p i * |x i-a| := by
  let m := ∑ j ∈ s, p j*x j
  have hm : |m-a| ≤ ∑ i ∈ s, p i * |x i-a| := by
    dsimp [m]
    rw [← endpoint_sum s p x hp a]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact sum_congr rfl (fun i hi => by rw [abs_mul, abs_of_nonneg (hn i hi)])
  calc
    _ ≤ ∑ i ∈ s, (p i * |x i - a| + p i * |m-a|) := by
      apply sum_le_sum
      intro i hi
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hn i hi)
      rw [abs_sub_comm m a]
      exact abs_sub_le _ _ _
    _ = (∑ i ∈ s, p i*|x i-a|) + |m-a| := by
      rw [sum_add_distrib, ← sum_mul, hp, one_mul]
    _ ≤ _ := by linarith only [hm]

theorem two_marginals {x y u v : ℝ} (hx : x ≤ u) (hy : y ≤ v) :
    x+y ≤ u+v := add_le_add hx hy

theorem tv_normalize {err cost z : ℝ} (hz : 0 < z)
    (h : err ≤ 2*cost) : err/(2*z) ≤ cost/z := by
  rw [div_le_div_iff₀ (by positivity) hz]
  linarith only [mul_le_mul_of_nonneg_right h hz.le]

end UnifiedTheory.Audit.WilsonSlabRegeneration
