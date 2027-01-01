/-
Finite inequalities for prediction on Wilson cuts.
No field construction, mixing estimate or spectral limit is assumed verified here.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonPredictionChecks

theorem harmonic_bound (x y R : ℝ) (h : x^2 ≤ (x-R)*(x+y)) :
    (x+y)*R ≤ x*y := by nlinarith

theorem tangent_identity (c x y : ℝ) :
    (x+y)*(c^2*x+(1-c)^2*y)-x*y = (c*x-(1-c)*y)^2 := by ring

theorem tangent_bound (x y R c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hR : R ≤ x) (h : (x+y)*R ≤ x*y) :
    R ≤ c^2*x+(1-c)^2*y := by
  by_cases hs : 0 < x+y
  · apply le_of_mul_le_mul_left _ hs
    linarith [tangent_identity c x y, sq_nonneg (c*x-(1-c)*y)]
  · have ex : x = 0 := by linarith
    have ey : y = 0 := by linarith
    simpa [ex, ey] using (show R ≤ (0:ℝ) from by linarith)

theorem growth_from_innovation (x y R c e : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hR : R ≤ x) (h : x^2 ≤ (x-R)*(x+y)) (hp : c*x ≤ R+e) :
    c*(1-c)*x ≤ (1-c)^2*y+e := by
  have t := tangent_bound x y R c hx hy hR (harmonic_bound x y R h)
  nlinarith

theorem growth_from_future (c x y e : ℝ)
    (h : c*(x+y) ≤ y+e) : c*x ≤ (1-c)*y+e := by nlinarith

theorem one_step (x y c e : ℝ) (hc : 0 < c) (hu : c < 1)
    (h : c*(1-c)*x ≤ (1-c)^2*y+e) :
    x ≤ (1-c)/c*y+e/(c*(1-c)) := by
  have h1 : 0 < 1-c := by linarith
  field_simp
  nlinarith

theorem iterate (b e : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ i : ℕ, b i ≤ q*b (i+1) + e i) (n : ℕ) :
    b 0 ≤ q^n*b n + ∑ j ∈ range n, q^j*e j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have h' := mul_le_mul_of_nonneg_left (h n) (pow_nonneg hq n)
    linarith

theorem one_step_difference (b e : ℕ → ℝ) (q v w : ℝ) (n : ℕ) (hq : 0 ≤ q)
    (hi : v-w ≤ b 0) (hb : b n ≤ 1)
    (h : ∀ i : ℕ, b i ≤ q*b (i+1) + e i) :
    v - w ≤ q^n + ∑ j ∈ range n, q^j*e j := by
  have hs := mul_le_mul_of_nonneg_left hb (pow_nonneg hq n)
  linarith [iterate b e q hq h n]

theorem window_average {α : Type} (s : Finset α) (f w : α → ℝ) (c : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hf : ∀ i ∈ s, c ≤ f i ∧ f i ≤ 1) :
    c ≤ ∑ i ∈ s, w i * f i ∧ ∑ i ∈ s, w i * f i ≤ 1 := by
  constructor
  · calc
      c = ∑ i ∈ s, w i*c := by rw [← sum_mul, hs, one_mul]
      _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi).1 (hw i hi)
  · calc
      _ ≤ ∑ i ∈ s, w i*1 :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi).2 (hw i hi)
      _ = 1 := by simpa using hs

theorem binary_corr (t p h : ℝ) :
    (t*(1-p^2)*(1-h^2))^2 =
        t^2*(1-p^2)*(1-h^2)*((1-p^2)*(1-h^2)) := by ring

theorem binary_remainder (t p : ℝ) :
    1-(p*t)^2 - t^2*(1-p^2) = 1-t^2 := by ring

theorem coarea_pair (v w h r phi e : ℝ)
    (hv : 0 ≤ v) (hphi : 0 ≤ phi) (hr : r^2+phi^2 = 1)
    (hc : phi*v-8*e ≤ h) (hs : w^2+h^2 ≤ v^2) :
    r*w ≤ r^2*v+8*phi*e := by
  have h1 : (r*w+phi*h)^2 ≤ v^2 := by
    nlinarith [sq_nonneg (r*h-phi*w), congrArg (fun t : ℝ => t*(w^2+h^2)) hr]
  have h2 : r*w+phi*h ≤ v := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left hc hphi
  nlinarith [congrArg (fun t : ℝ => t*v) hr]

theorem median_penalty (x y m r e : ℝ) (hm : 0 ≤ m) (hr : r ≤ 1)
    (h : x+m ≤ r*(y+m)+e) : x ≤ r*y+e := by nlinarith

theorem common_bit (v w r phi e : ℝ) (hr : 0 < r) (hs : r^2+phi^2=1)
    (h : r*(r*w) ≤ r^2*((r^2*v+w)/2)+16*phi*e) :
    phi^2*v ≤ (v-w)+32*phi*e/r^2 := by
  have he : phi^2 = 1-r^2 := by linarith
  rw [he]
  field_simp
  nlinarith

theorem common_predictor (x q e c : ℝ) (hx : c*x ≤ q+e) :
    c*(2*x+(2*x+q)) ≤ (4+c)*q+4*e := by
  nlinarith

theorem additive_error (u v delta : ℝ) (h : u^2 ≤ v^2+delta^2)
    (hv : 0 ≤ v) (hd : 0 ≤ delta) : u ≤ v+delta := by
  nlinarith

theorem binary_majority (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    min p (1-p) ≤ 2*p*(1-p) := by
  rcases le_total p (1-p) with h|h
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

end UnifiedTheory.Audit.WilsonPredictionChecks

