/-
  Finite deductions in WILSON_PAIRED_SLAB_INFORMATION.md. The
  Wilson estimates, transfer construction and physical limits are inputs.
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
namespace UnifiedTheory.Audit.WilsonPairedSlabInformation
open Real Finset

theorem count_links (a h : ℕ) :
    3*a*(2*h+1)+a*(2*h)=a*(8*h+3) := by ring

theorem sign_channel (a x y z : ℝ) :
    a^2*z-(a*x)*(a*y)=a^2*(z-x*y) := by ring

theorem affine_binary (t p q : ℝ) :
    let m := (1+t)/2*p+(1-t)/2*q
    let c := (1+t)/2*p-(1-t)/2*q-t*m
    ((1+t)/2*(p-m)^2+(1-t)/2*(q-m)^2)*(1-t^2) = c^2 := by
  dsimp only
  ring

theorem thinning_curvature {a x : ℝ} (ha : a^2 ≤ 1) (hx : x^2 < 1) :
    a^2/(1-(a*x)^2) ≤ a^2/(1-x^2) := by
  apply div_le_div_of_nonneg_left (sq_nonneg a) (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg x)]

theorem pair_variance {c v m r : ℝ} (hv : 0 ≤ v)
    (hm : m^2 ≤ r^2) (hr : r^2 < 1) (he : v*(1-m^2) = c^2) :
    c^2 ≤ v ∧ v ≤ c^2/(1-r^2) := by
  constructor
  · linarith only [he,mul_nonneg hv (sq_nonneg m)]
  · rw [le_div_iff₀ (by linarith : 0 < 1-r^2)]
    linarith only [he,mul_le_mul_of_nonneg_left hm hv]

theorem mixed_telescope (F : ℕ → ℕ → ℝ) (m n : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n,
      ((F (i+1) (j+1) - F i (j+1)) - (F (i+1) j - F i j))) =
      F m n - F 0 n - (F m 0 - F 0 0) := by
  have h (i : ℕ) := Finset.sum_range_sub (fun j => F (i+1) j - F i j) n
  simp only [h]
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_range_sub (fun i => F i n),Finset.sum_range_sub (fun i => F i 0)]

theorem window {I L A B E T : ℝ} (h1 : I ≤ L+E) (h2 : L ≤ A+B+T) :
    I-A-B-E ≤ T := by linarith

theorem sparse_scale {v q x : ℝ} (hv : 0 < v) (hq : 0 < q)
    (hx : x^4 ≤ q/v) : v*x^4/q^2 ≤ 1/q := by
  have h := (le_div_iff₀ hv).mp hx
  field_simp
  linarith

theorem failure_exponent {x : ℝ} (hx : 0 < x) :
    (2:ℝ)^20*x*(1/(512*x))/128 = 16 := by
  field_simp
  ring

theorem local_exchange_bound {b a : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : 512*(1+b)*a ≤ 1) :
    4*b*(6*a/4+a^2/16) ≤ 7/512 := by
  have h1 : b*a ≤ 1/512 := by linarith
  have h2 : a ≤ 1 := by nlinarith only [h,mul_nonneg hb ha]
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (mul_nonneg hb ha)]

theorem path_budget :
    (19:ℚ)*18/10^6 + 6*3*(7/512) < 1/4 := by norm_num

theorem log_ratio (x y k : ℝ) (h : |x| ≤ k) (g : |y| ≤ k) :
    |x-y| ≤ 2*k := by
  rw [abs_le] at *
  constructor <;> linarith

theorem slab_width {s h : ℝ} (hh : h ≤ s/16) :
    s/8 ≤ s/2-2*h-s/4 := by linarith

theorem displacement {a b c d e h t : ℝ} (h1 : a-b ≤ 2*h*t)
    (h2 : d ≤ c) : (e+2*a-2*c) - (e+2*b-2*d) ≤ 4*h*t := by
  linarith

theorem trace_order {a b c d : ℝ} (h1 : a-b ≤ c-d) (hd : 0 ≤ d) :
    d+2*a-2*b ≤ 2*c := by linarith

theorem purity {x : ℝ} (h : x ≤ 1/16) :
    0.9369 < Real.exp (-x) := by linarith only [h,Real.add_one_le_exp (-x)]

end UnifiedTheory.Audit.WilsonPairedSlabInformation
