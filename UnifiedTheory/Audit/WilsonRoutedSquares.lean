/-
Checks for WILSON_ROUTED_SQUARES.
The Wick frame, incidence proof, numerical rows and counts are separate inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonRoutedSquares

theorem crossed (x y s : ℝ) (hs : s^2 = 3) :
    (2/3)*(((x+s*y)/2)^2+((x-s*y)/2)^2)=x^2/3+y^2 := by
  linear_combination y^2/3*hs

theorem unit_frame (x y : ℝ) :
    (2/3)*x^2+(x^2/3+y^2)=x^2+y^2 := by ring

theorem marked_ratio : (1/3:ℝ)/(2/3)=1/2 := by norm_num

def liftRatio (m : ℕ) : ℕ → ℝ
 | 0 => 1
 | k+1 => liftRatio m k * (2/(m+(k:ℝ)+2))

def choices (m q : ℕ) : ℝ :=
  if m = 0 then (q:ℝ)*(q-1:ℝ)/2 else if m = 1 then q else 0

theorem lift_bounds (m q : ℕ) : 0 ≤ liftRatio m q ∧ liftRatio m q ≤ 1 := by
  induction q with
  | zero => norm_num [liftRatio]
  | succ q ih =>
    have h : (2:ℝ)/(m+(q:ℝ)+2) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) q]
    rw [liftRatio]
    exact ⟨mul_nonneg ih.1 (by positivity),
      (mul_le_mul_of_nonneg_left h ih.1).trans (by simpa using ih.2)⟩

theorem with_marks (m q : ℕ) (hq : q ≤ 3) :
    0 ≤ liftRatio m q*(1+choices m q/2) ∧ liftRatio m q*(1+choices m q/2) ≤ 1 := by
  have k : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  by_cases h : m = 0
  · subst m
    rcases k with rfl|rfl|rfl|rfl <;> norm_num [liftRatio,choices]
  by_cases g : m = 1
  · subst m
    rcases k with rfl|rfl|rfl|rfl <;> norm_num [liftRatio,choices]
  simpa [choices,h,g] using lift_bounds m q

theorem total_marks {ι : Type*} (S : Finset ι) (m q : ι → ℕ) (hq : ∀ i ∈ S, q i ≤ 3) :
    (∏ i ∈ S, liftRatio (m i) (q i)*(1+choices (m i) (q i)/2)) ≤ 1 :=
  Finset.prod_le_one (fun i hi => (with_marks _ _ (hq i hi)).1)
    (fun i hi => (with_marks _ _ (hq i hi)).2)

theorem epair (t a : ℝ) (h : a ≤ 1) :
    (1+3*t)*a ≤ 1+3*(t*a) := by linarith

theorem contacts (n₁ n₂ n₃ n₄ e : ℕ)
    (h : n₁+2*n₂+3*n₃+4*n₄=4*e) :
    2*n₂+3*n₃+4*n₄≤4*e := by omega

theorem share_repair :
    (1.090420:ℝ)^4 ≤ 1.064844^24 ∧ (1.090420:ℝ)^4 ≤ 1.064844^36 := by
  norm_num

theorem weights :
    (0.149742245:ℝ) * 1.058137965^2 * 1.0006 < 0.167761 ∧
    (0.149742245:ℝ) * 1.058137965^2 * 1.064844 < 0.178532 := by norm_num

theorem next_ratio (m : ℝ) (hm : 99 ≤ m) :
    (2*1.246)/((m+2)*1.058137965^2*1.0006)<0.83 := by
  have h : 0 < m := by linarith
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

theorem neighbors : (1:ℕ)+4*3=13 ∧ 13-4=9 := by decide

theorem turn_mix {t l : ℝ} (hl : 0 < l) :
    (1-t/l)*(4*l)+(t/l)*(3*l)=4*l-t := by field_simp; ring

theorem mean_power {u v a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (n : ℕ)
    (hu : 0 ≤ u) (hv : u ≤ v) :
    ((1-a)*v+a*u)^n ≤ (1-a)*v^n+a*u^n := by
  let w := (1-a)*v+a*u
  have hw : 0 ≤ w :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hb) (hu.trans hv)) (mul_nonneg ha hu)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ]
    refine (mul_le_mul_of_nonneg_right ih hw).trans ?_
    have p := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) ha)
      (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (pow_le_pow_left₀ hu hv n)))
    dsimp [w] at *
    linarith only [p]

theorem attenuation :
    (1+3*(0.967413:ℝ)^4)*(0.178532*1.075)^4*0.83^2 < 0.004*(1-9*0.004) ∧
    (5:ℝ)*0.178532*1.075/(1-4*0.004) < 0.975213 := by norm_num

theorem large_degree :
    (3:ℝ)^4 / 1.075^300 < 0.000000031 := by
  rw [show 300 = 50*6 by decide, pow_mul]
  norm_num

theorem flux_square (x b y : ℝ) :
    (x+b+y)^2=x^2+2*x*y+y^2+2*x*b+2*y*b+b^2 := by ring

theorem recovered :
    (0.01847:ℝ) < 0.01795+0.000876/1.67219 := by norm_num

theorem slope :
    2*((0.001015:ℝ)+0.005565+0.000322)+0.000454+0.01802 < 0.13197 := by
  norm_num

theorem cutoff :
    (0.13197:ℝ)*(0.01802+0.000399)+6*0.001015*0.000322+
      2*0.005565*0.000322+3*0.000322^2+3*0.000263^2+0.000217^2 <
    (0.13197:ℝ)*0.01847 := by norm_num

end UnifiedTheory.Audit.WilsonRoutedSquares
