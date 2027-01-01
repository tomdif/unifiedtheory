/-
  Algebra for WILSON_PROBE_SCALE.md. Spectral representations,
  the Wilson model, analytic limits and reconstruction are inputs.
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
namespace UnifiedTheory.Audit.WilsonProbeScale
open Finset Real

theorem pair_overlap (x y : ℝ) :
    x^2+y^2 ≤ |x^2-y^2|+2*|x*y| := by
  rcases le_total (x^2) (y^2) with h|h
  · have u : y^2-x^2 ≤ |x^2-y^2| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have g : x^2 ≤ |x*y| := by
      nlinarith only [sq_abs (x*y), mul_le_mul_of_nonneg_left h (sq_nonneg x),
        abs_nonneg (x*y), sq_nonneg x]
    linarith
  · have u := le_abs_self (x^2-y^2)
    have g : y^2 ≤ |x*y| := by
      nlinarith only [sq_abs (x*y), mul_le_mul_of_nonneg_left h (sq_nonneg y),
        abs_nonneg (x*y), sq_nonneg y]
    linarith

theorem diagonal_terms {p q : ℝ} (x y m : ℝ) :
    p*q*(x-y)^2 ≤ (p+q)*(p*(x-m)^2+q*(y-m)^2) := by
  nlinarith only [sq_nonneg (p*(x-m)+q*(y-m))]

theorem sign_dichotomy {A B p D : ℝ} (hp : 0 ≤ p) (h : 2 ≤ A+2*B)
    (ha : p*A^2/2 ≤ D) (hb : 2*p*B^2 ≤ D) : p ≤ 2*D := by
  by_cases hw : 1 ≤ A
  · have g : 1 ≤ A^2 := by nlinarith
    linarith only [ha,mul_le_mul_of_nonneg_left g hp]
  · have g : 1/4 ≤ B^2 := by nlinarith
    linarith only [hb,mul_le_mul_of_nonneg_left g hp]

theorem perron_weight {z p c D : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p)
    (h : z ≤ c) (hD : p ≤ 2*D) : z*p ≤ 2*c*D := by
  have hc := hz.trans h
  linarith only [mul_le_mul_of_nonneg_right h hp,mul_le_mul_of_nonneg_left hD hc]

theorem excited_trace {ι : Type*} (s : Finset ι) (v : ι → ℝ) (m : ℝ)
    (hu : ∀ i ∈ s, v i ≤ m) (hl : ∀ i ∈ s, 0 ≤ v i) :
    ∑ i ∈ s, (v i)^2 ≤ m * ∑ i ∈ s, v i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hu i hi) (hl i hi)

theorem three_changes {h a b c q : ℝ} (hq : 0 ≤ q) (ha : a ≤ q*h)
    (hb : b ≤ q*a) (hc : c ≤ q*b) : c ≤ q^3*h := by
  have u := mul_le_mul_of_nonneg_left ha hq
  have v := mul_le_mul_of_nonneg_left (hb.trans u) hq
  linarith only [hc,v]

theorem rough_transfer {a x y z w : ℝ} (ha : 1 < a) (hz : z ≤ y) (hw : w ≤ y)
    (h : 2*a*y-z ≤ (2*a-1)^3 * (2*a*x)) :
    w ≤ 2*a*(2*a-1)^2*x := by
  apply hw.trans
  have hp : 0 < 2*a-1 := by linarith
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,hz]

theorem critical_rate {p k u : ℝ} (hp : 1/2 ≤ p) (hk : 0 < k) :
    256*u^2/k^2 ≤ p^2*(8192*u^2/k^2)/8 := by
  have h : 1/4 ≤ p^2 := by nlinarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg u)]

theorem necessary_tail {d g e b u k : ℝ} (hd : 0 ≤ d) (hg : 0 < g)
    (hr : 256*u^2/k^2 ≤ g) (h : d ≤ d/2 + (b+12*e)/g) :
    128*u^2*d/k^2-12*e ≤ b := by
  have hz : d/2 ≤ (b+12*e)/g := by linarith
  have ha := (le_div_iff₀ hg).mp hz
  have hb := mul_le_mul_of_nonneg_left hr hd
  rw [div_eq_mul_inv] at hb ⊢
  linarith only [ha,hb]

theorem split_cost {A B T : ℝ} (ha : A ≤ 1) (hb : B ≤ T-1) : A+B ≤ T := by
  linarith

theorem constant_budget {m : ℝ} (h : 1 ≤ m) :
    (5*m-(8*m+64))/4 ≤ -16 := by linarith

theorem purity_bound {A B C E : ℝ} (hA : A < 3/2^16)
    (hB : B ≤ C) (hC : 0 ≤ C) (h : 4*C-E ≤ 108*A) :
    2*B-E < 0.06 := by linarith

theorem purity_threshold {x : ℝ} (h : x < 0.06) :
    0.9369 < Real.exp (-x) := by linarith only [h,Real.add_one_le_exp (-x)]

theorem signed_remainder {a z v : ℝ} (hz : 1 ≤ z) (ha : 1 ≤ a)
    (hv : a ≤ v) : (a-1)/z ≤ v-1 := by
  rw [div_le_iff₀ (by linarith : 0 < z)]
  nlinarith only [hv,mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ v-1)]

theorem parity_slope (q : ℝ) : 1-2*q/(1+q^2)=(1-q)^2/(1+q^2) := by
  have hp : 0 < 1+q^2 := by positivity
  field_simp
  ring

theorem parity_ratio (r v : ℝ) :
    2*(v-r^2*v)=(1-r)*(2*v+2*r*v) := by ring

theorem two_projection_bound {v x y r : ℝ} (hv : 0 ≤ v)
    (hr : 0 ≤ r) (h : (x+y)^2 ≤ v*(x+y+r*(x+y))) :
    (1-r)*v ≤ 2*v-x-y := by
  by_cases hz : 0 < x+y
  · have hg : x+y ≤ v*(1+r) := by
      apply le_of_mul_le_mul_left _ hz
      linarith only [h]
    linarith
  · linarith only [hv,not_lt.mp hz,mul_nonneg hv hr]

end UnifiedTheory.Audit.WilsonProbeScale
