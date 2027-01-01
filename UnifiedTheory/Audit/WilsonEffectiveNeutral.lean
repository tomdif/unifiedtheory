/-
Finite scalar implications of WILSON_EFFECTIVE_NEUTRAL.md.
The two transfer representations, polynomial and complex analytic
arguments and the spatial iteration are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonEffectiveNeutral

theorem purity (x y f : ℝ) (hx : 0 ≤ x)
    (hy : y ≤ 1+x) (hf : f=1-y/(1+x)^2) (hk : f ≤ 1/2) :
    x ≤ 2*f := by
  have h : (1-f)*(1+x)^2 ≤ 1+x := by
    rw [hf,sub_sub_cancel,div_mul_cancel₀ _ (by positivity)]
    exact hy
  have k : (1-f)*(1+x) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+x by positivity)
    linarith
  nlinarith

theorem grid_recovery (P S d : ℝ) (hp : 0 ≤ P) (hd : d ≤ 1/2)
    (h : P ≤ S+d*P) : P ≤ 2*S := by nlinarith

theorem coefficient_cost (m n k logD : ℝ) (hm : 0 ≤ m)
    (hk : k=512*n*m) (hl : 3+2*logD ≤ 8*n) :
    1+(3+2*logD)*m ≤ 1+k/64 := by
  linarith [mul_le_mul_of_nonneg_right hl hm]

theorem short_grid_cost (D T k n m : ℝ)
    (ht : T=4*m) (hd : D=k*T) (hk : k=512*n*m)
    (hm : 4096 ≤ m) (hn : 12 ≤ n) :
    2+8*n*m+7*D/32+8*T-7*D/8 ≤ -9*D/16 := by
  have a : T ≥ 4*4096 := by linarith
  have b : k ≥ 512*12*4096 := by nlinarith
  nlinarith

theorem factor_comparison (a b q t J : ℝ)
    (hJ : 0 < J) (hq : 0 ≤ q)
    (hd : 0 < b) (hu : b ≤ 4*t)
    (ha : q*t/(2*J) ≤ a) : q/(8*J) ≤ a/b := by
  have e : q*t ≤ a*(2*J) := (div_le_iff₀ (by positivity)).1 ha
  rw [div_le_div_iff₀ (by positivity) hd]
  linarith [mul_le_mul_of_nonneg_left hu hq]

theorem interpolation_cost (D J : ℝ) (h : J=D/16) :
    -D/2+6*J = -D/8 := by linarith

theorem division_cost (J K T : ℝ)
    (ht : 0 < T) (h : J=K*T/16) :
    J/(2*T)=K/32 := by rw [h]; field_simp; ring

theorem small_pairs (a b c p q h : ℝ)
    (ha : 1/4 ≤ a) (hb : b ≤ c*a)
    (hdef : 2*h=a^2-b) (hc : c ≤ a) (hc' : c ≤ p^2)
    (hp : p^2 ≤ q^2) : a-q^2 ≤ 8*h := by
  linarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ha)]

theorem fourth_tail (e b : ℝ) (he : e ≤ 1/250) (hb : 1+4*b ≤ 4+e) :
    b ≤ 751/1000 := by linarith

theorem tail_element (x : ℝ) (h : 0 ≤ x) (hk : x ≤ 751/1000) :
    x^16 ≤ x^2/50 := by
  have k : x^14 ≤ 1/50 := (pow_le_pow_left₀ h hk 14).trans (by norm_num)
  linarith [mul_le_mul_of_nonneg_right k (sq_nonneg x)]

theorem tail_sum {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (d e : ℝ) (hv : ∀ i, 0 ≤ v i)
    (hu : ∀ i, v i ≤ 751/1000) (ht : (∑ i, v i) ≤ d+e) :
    (∑ i, (v i)^16) ≤ (d+e)^2/50 := by
  classical
  have k : (∑ i, (v i)^16) ≤ ∑ i, v i * ((d+e)/50) := by
    apply sum_le_sum
    intro i _
    have h : v i ≤ d+e :=
      (single_le_sum (f := v) (fun j _ => hv j) (mem_univ i)).trans ht
    linarith [tail_element (v i) (hv i) (hu i),
      mul_le_mul_of_nonneg_left h (hv i)]
  rw [← sum_mul] at k
  have s : 0 ≤ d+e := (sum_nonneg (fun i _ => hv i)).trans ht
  linarith [mul_le_mul_of_nonneg_right ht s]

theorem four_weights (x y z d : ℝ) (hd : d=3-x-y-z) :
    d^2/12 ≤ 1+x^2+y^2+z^2-(1+x+y+z)^2/4 := by
  rw [hd]
  linarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (z-y)]

theorem append_tail (A B R d M : ℝ)
    (h : d^2/12 ≤ B-A^2/4)
    (ha : A ≤ 4) (hr : 0 ≤ R) (hu : R ≤ 4)
    (hm : B-(A+R)^2/4 ≤ M) :
    d^2/12-3*R ≤ M := by nlinarith

theorem absorb_tail (d e R : ℝ) (h : R ≤ (d+e)^2/50) :
    d^2/64-e^2 ≤ d^2/12-3*R := by
  linarith [sq_nonneg (d-8*e),sq_nonneg e,sq_nonneg d]

theorem root_error (d e h t : ℝ)
    (he : 0 ≤ e) (ht : 0 ≤ t) (hk : e ≤ t)
    (h1 : d^2/64-e^2 ≤ 32*h) (h2 : h ≤ t^2) :
    d+e ≤ 64*t := by
  by_contra! u
  have : 63*t < d := by linarith
  nlinarith

theorem large_character (p a d e T z : ℝ) (hp : p ≤ 1+e/4)
    (ha : 1-d ≤ a) (ht : T ≤ 4*(p-a))
    (hz : z ≤ p+7*T) (hd : 0 ≤ d) (he : 0 ≤ e) :
    z-1 ≤ 29*(d+e) := by linarith

theorem small_characters (p u v w d e : ℝ) (hp : p ≤ 1+e/4)
    (hu : u ≤ d+e) (hv : v ≤ d+e)
    (hw : p-u-v+w ≤ p+u-v-w) (hd : 0 ≤ d) (he : 0 ≤ e) :
    p+3*u+3*v+w-1 ≤ 8*(d+e) := by linarith

theorem alternative (x d e t : ℝ)
    (h : x ≤ 29*(d+e)) (hk : d+e ≤ 64*t) (ht : 0 ≤ t) :
    x ≤ 2^11*t := by linarith

theorem exponent_margin (m t s : ℝ)
    (hm : 4096 ≤ m) (hs : 0 < s) (ht : 0 < t) (hu : t ≤ 1501*s/1000) :
    m/(640*s) ≤ (m/300-301/100)/t := by
  rw [div_le_div_iff₀ (by positivity) ht]
  linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ m by linarith),
    mul_le_mul_of_nonneg_right hm hs.le]

end UnifiedTheory.Audit.WilsonEffectiveNeutral
