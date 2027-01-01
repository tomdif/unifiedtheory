/-
  Algebra of the advancing one-link response in WILSON_SHIFT_FORCE.md.
  The integral identities and the cofinal lower bound are separate.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonShiftForce
open Finset

def signed (r : ℝ) : ℝ := (1-r)/(1+r)

theorem mixture_ratio {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (1+r)/(1+s) - 1 = (1+r)*(signed s - signed r)/2 := by
  unfold signed
  have h1 : 0 < 1+s := by positivity
  have h2 : 0 < 1+r := by positivity
  field_simp
  ring

theorem signed_energy {r : ℝ} (hr : 0 ≤ r) :
    (1+r)*signed r^2 = r-1+2*signed r := by
  unfold signed
  have h1 : 0 < 1+r := by positivity
  field_simp
  ring

theorem coefficient {a b : ℝ} (hp : 0 < a+b) :
    (1-((a-b)/(a+b))^2)/2 = 2*(a/(a+b))*(b/(a+b)) := by
  field_simp
  ring

theorem covariance (p q x y : ℝ) (h : p+q=1) :
    p*x-q*y-(p-q)*(p*x+q*y) = 2*p*q*(x-y) := by
  rw [show q = 1-p by linarith]
  ring

theorem differentiated_ratio {a b x y t g : ℝ} (hp : 0 < a+b)
    (h : g*(a+b)^2 = (a*t*x-b*t*y)*(a+b)-(a-b)*(a*t*x+b*t*y)) :
    g = t*((1-((a-b)/(a+b))^2)/2)*(x-y) := by
  rw [coefficient hp]
  apply mul_right_cancel₀ (show (a+b)^2 ≠ 0 by positivity)
  rw [h]
  field_simp
  ring

theorem centered_pair {ι : Type*} (s : Finset ι) (p w : ι → ℝ)
    {v : ℝ} (hm : ∑ i ∈ s, p i = 1) (hw : ∑ i ∈ s, p i*w i = v) :
    ∑ i ∈ s, p i*(w i-v)^2 = (∑ i ∈ s, p i*w i^2) - v^2 := by
  simp_rw [show ∀ i, p i*(w i-v)^2 = p i*w i^2-2*v*(p i*w i)+v^2*p i
    from fun i => by ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hm, hw]
  ring

theorem response_cost {g d k b : ℝ} (hb : 0 < b) (hk : 0 < k) (h : g^2 ≤ b*d*k) :
    g^2/(b*k) ≤ d := by
  apply (div_le_iff₀ (by positivity : 0 < b*k)).mpr
  linarith

theorem skew_lower {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (x y : ℝ) :
    (x*y-y^2)/2-x^2/8 ≤ p*x*y := by
  linarith [mul_nonneg hp (sq_nonneg (x+2*y)), mul_nonneg
    (show 0 ≤ 1-p by linarith) (sq_nonneg (x-2*y))]

theorem scaled_cross {a b d c : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (h : c^2 ≤ a^2*b*d) :
    2*c ≤ a*d+b := by
  have h1 : 0 ≤ a*d+b := by positivity
  have h2 : a^2*b*d ≤ a*b*d := by
    have h3 := mul_le_mul_of_nonneg_right (show a^2 ≤ a by nlinarith) (mul_nonneg hb hd)
    linarith
  nlinarith [sq_nonneg (a*d-b)]

theorem relative_budget {a r d : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (h : d*r^2 = r^2-a^2) : a*d ≤ 2*(r-a) := by
  apply le_of_mul_le_mul_right _ (show 0 < r^2 by positivity)
  have h1 := congrArg (fun z : ℝ => a*z) h
  have h2 := mul_nonneg (sq_nonneg (r-a)) (show 0 ≤ 2*r+a by positivity)
  dsimp at h1
  linarith

theorem ordinary_budget {q m d c a r b : ℝ} (hm : 7 ≤ 8*m) (hl : 1-a ≤ m)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (ho : a ≤ r) (he : q*m ≤ d+c)
    (hc : 2*c ≤ a*d+b) (ha : a*d ≤ 2*(r-a)) :
    7*(q-d) ≤ 24*(r-a)+4*b := by
  by_cases ht : q ≤ d
  · linarith
  · have hx := mul_le_mul_of_nonneg_right hl hd
    have hy := mul_le_mul_of_nonneg_right hm (show 0 ≤ q-d by linarith)
    linarith

theorem telescope (n : ℕ) (a b q d : ℕ → ℝ)
    (ha : 0 ≤ a 0) (he : a n ≤ 1) (hb : ∑ i ∈ range n, b i ≤ 1)
    (h : ∀ i < n, 7*(q i-d i) ≤ 24*(a (i+1)-a i)+4*b i) :
    ∑ i ∈ range n, q i ≤ (∑ i ∈ range n, d i)+4 := by
  have hs := sum_le_sum (s := range n) fun i hi => h i (mem_range.mp hi)
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_range_sub] at hs
  linarith

theorem log_cost {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)/x ≤ Real.log x-Real.log y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  rw [sub_div, div_self hx.ne']
  linarith

theorem total_cost (n : ℕ) (x q : ℕ → ℝ)
    (hx : ∀ i, 0 < x i) (hu : x 0 ≤ 1)
    (he : ∑ i ∈ range n, q i ≤ (∑ i ∈ range n, (x i-x (i+1))/x i)+4) :
    ∑ i ∈ range n, q i ≤ -Real.log (x n)+4 := by
  have hs := sum_le_sum (s := range n) (fun i _ => log_cost (hx i) (hx (i+1)))
  rw [sum_range_sub' (fun i => Real.log (x i))] at hs
  linarith [Real.log_le_sub_one_of_pos (hx 0)]

theorem clock_identity {D P M q : ℝ} (hp : 0 < P) (hd : 0 < D) (hm : 0 < M)
    (hl : 2 < P*D) :
    (1/2-1/(P*D))*(D*M/((P*D/2-1)*M))*q = q/P := by
  have h : 0 < P*D/2-1 := by linarith
  have hx : (1/2-1/(P*D)) = (P*D/2-1)/(P*D) := by
    rw [sub_div, div_right_comm, div_self (show P*D ≠ 0 by positivity)]
  rw [hx, div_mul_div_comm]
  have hu : 0 < P*D*((P*D/2-1)*M) := by positivity
  rw [div_mul_eq_mul_div, div_eq_div_iff hu.ne' hp.ne']
  ring

theorem moment_split {x y k t : ℝ} (hk : 0 < k) :
    2*t*x*y ≤ x^2/k + t^2*k*y^2 := by
  have h1 : 2*t*x*y - t^2*k*y^2 ≤ x^2/k := by
    apply (le_div_iff₀ hk).mpr
    nlinarith [sq_nonneg (x-k*t*y)]
  linarith

end UnifiedTheory.Audit.WilsonShiftForce
