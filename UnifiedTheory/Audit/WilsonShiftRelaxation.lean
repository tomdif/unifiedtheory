/-
  Time profile and local refresh inequalities in WILSON_SHIFT_RELAXATION.md.
  Analytic Wilson identities and positive uniform coercivity are separate.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonShiftRelaxation
open Finset

def coeff (r : ℝ) (j : ℕ) : ℝ := (r-1)*r^j

def rate (r : ℝ) : ℝ := (r-1)^2/(1+r^2)

def left (r : ℝ) : ℝ := 1/(1+r^2)

def right (r : ℝ) : ℝ := r^2/(1+r^2)

def cost (r : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  left r ^ 2 * (x j - x (j+1)) + right r ^ 2 * (x (j+1) - x (j+2))

def normProfile (r : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ range n, (r^j)^2 * (x j - x (j+1))) + (r^n)^2 * x n

theorem split (r : ℝ) : left r + right r = 1 := by
  unfold left right
  have h : 0 < 1+r^2 := by positivity
  field_simp

theorem scale (r : ℝ) :
    rate r = 1-2*r/(1+r^2) := by
  unfold rate
  have h : 0 < 1+r^2 := by positivity
  field_simp
  ring

theorem left_nonneg (r : ℝ) : 0 ≤ left r := by
  unfold left
  positivity

theorem right_nonneg (r : ℝ) : 0 ≤ right r := by
  unfold right
  positivity

theorem rate_nonneg (r : ℝ) : 0 ≤ rate r := by
  unfold rate
  positivity

theorem rate_pos {r : ℝ} (hr : 1 < r) : 0 < rate r := by
  unfold rate
  have h : 0 < r-1 := by linarith
  positivity

theorem midpoint_variance (u x v t : ℝ) :
    x + t^2*u + (1-t)^2*v - 2*t*x - 2*(1-t)*v + 2*t*(1-t)*v =
    t^2*(u-x) + (1-t)^2*(x-v) := by ring

theorem split_optimally (r t : ℝ) :
    (1-t)^2+r^2*t^2 = right r+(1+r^2)*(t-left r)^2 := by
  unfold left right
  have h : 0 < 1+r^2 := by positivity
  field_simp
  ring

theorem increment (r : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    normProfile r x (n+1) = normProfile r x n +
      ((r^(n+1))^2 - (r^n)^2)*x (n+1) := by
  unfold normProfile
  rw [sum_range_succ]
  ring

theorem mean_coeff (r : ℝ) (n : ℕ) :
    1+(∑ j ∈ range n, coeff r j) = r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ih, pow_succ]
    unfold coeff
    ring

theorem total_cost (r : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, (coeff r j)^2 * cost r x j) =
      rate r * (normProfile r x n - right r * (x 0 - x 1)
        - (r^n)^2 * (left r * x n + right r * x (n+1))) := by
  have h : 0 < 1+r^2 := by positivity
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, pow_zero, normProfile]
    unfold rate left right
    field_simp
    ring
  | succ n ih =>
    rw [sum_range_succ, ih, increment]
    unfold rate left right coeff cost
    unfold left right
    rw [pow_succ r n]
    field_simp
    ring

theorem terminal (r : ℝ) (x : ℕ → ℝ) (n : ℕ)
    (hx : 0 ≤ x (n+1)) (h0 : x 1 ≤ x 0)
    (v : ℕ → ℝ) (hv : ∀ j < n, v j ≤ cost r x j) :
    (∑ j ∈ range n, (coeff r j)^2 * v j) + rate r*(r^n)^2*left r*x n ≤
       rate r * normProfile r x n := by
  have h1 : (∑ j ∈ range n, (coeff r j)^2 * v j) ≤
      ∑ j ∈ range n, (coeff r j)^2 * cost r x j :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hv j (mem_range.mp hj)) (sq_nonneg _)
  rw [total_cost] at h1
  have h2 := mul_nonneg (mul_nonneg (rate_nonneg r) (right_nonneg r)) (sub_nonneg.mpr h0)
  have h3 := mul_nonneg (mul_nonneg (mul_nonneg (rate_nonneg r) (sq_nonneg (r^n)))
    (right_nonneg r)) hx
  linarith

theorem closing_point {w z p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    (w*z-z^2)/2 - w^2/8 ≤ p*w*z := by
  linarith [mul_nonneg hp (sq_nonneg (w+2*z)),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (w-2*z))]

theorem closing_average {ι : Type*} (s : Finset ι) (u w z p : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ i ∈ s, p i ≤ 1)
    (he : (∑ i ∈ s, u i * (w i * z i - z i^2)) = 0) :
    7 * (∑ i ∈ s, u i * (w i)^2) ≤
      8 * (∑ i ∈ s, u i * (w i^2 + p i*w i*z i)) := by
  have h : (∑ i ∈ s, (7 * (u i * (w i)^2) + 4 * (u i * (w i * z i - z i^2)))) ≤
      ∑ i ∈ s, 8 * (u i * (w i^2 + p i*w i*z i)) := by
    apply sum_le_sum
    intro i hi
    linarith [mul_le_mul_of_nonneg_left
      (closing_point (w := w i) (z := z i) (hp i hi) (hq i hi)) (hu i hi)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, he] at h
  linarith

theorem comparison {U V G E A t c k p : ℝ}
    (ht : 0 ≤ t) (hp : 0 < p)
    (he : E ≤ t*G) (hm : 7*V ≤ 8*p*U)
    (ha : p ≤ 2) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (ho : A ≤ E) (hu : (8/7:ℝ)*(1+c)*t*U ≤ A/p+k*t) :
    (1+c)*t*V ≤ t*G + 2*k*t := by
  have h1 := (le_div_iff₀ hp).mp (show (8/7:ℝ)*(1+c)*t*U - k*t ≤ A/p by linarith)
  have h2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ (1+c)*t by positivity)
  have h3 := mul_le_mul_of_nonneg_right ha (show 0 ≤ k*t by positivity)
  linarith

theorem absorb {c k x : ℝ} (hc : 0 < c)
    (h : (1+c)*x^2 ≤ (x+1)^2 + 2*k) :
    x^2 ≤ 2*(1+2*k+2/c)/c := by
  apply (le_div_iff₀ hc).mpr
  have hu : 2*x ≤ c*x^2/2+2/c := by
    have ht : 2*x-c*x^2/2 ≤ 2/c := (le_div_iff₀ hc).mpr (by nlinarith [sq_nonneg (c*x-2)])
    linarith
  linarith

theorem anchor_lower {w z n : ℝ} (hz : 0 < z)
    (h : w^2 * z^2 ≤ n * z) : w^2 * z ≤ n := by
  apply le_of_mul_le_mul_right _ hz
  linarith

theorem normalized_tail {x r m q : ℝ} (hq : 0 ≤ q) (hr : 2 ≤ r) (h : (r-1)^2*q ≤ x^2) (hx : x^2 ≤ m) :
    q ≤ 4*m/r^2 := by
  have h0 : 0 < r := by linarith
  apply (le_div_iff₀ (by positivity : 0 < r^2)).mpr
  have hu : r^2 ≤ 4*(r-1)^2 := by nlinarith
  have ht := mul_le_mul_of_nonneg_right hu hq
  linarith

theorem best_pair {a b : ℝ} (h : 0 < a+b) :
    (b/(a+b))^2*a+(a/(a+b))^2*b = a*b/(a+b) := by
  field_simp
  ring

theorem normalize_pair {a b c : ℝ} (hc : 0 < c) (hb : c < b) (ha : b < a) :
    ((a-b)*(b-c))/(b*(a-c)) =
    ((1-b/a)*(1-c/b))/(1-b/a*(c/b)) := by
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have ht : b/a*(c/b)=c/a := by field_simp
  rw [ht]
  have h1 : 0 < a-c := by linarith
  have h2 : 0 < 1-c/a := sub_pos.mpr ((div_lt_iff₀ ha0).mpr (by linarith))
  field_simp

theorem two_neighbors {u v s : ℝ} (hs : 0 ≤ s) (h1 : s < 1)
    (hu : 0 < u) (hv : 0 < v) (hp : s^2 = u*v) :
    (1-u)*(1-v)/(1-u*v) ≤ (1-s)/(1+s) := by
  have h2 : 0 < 1-u*v := by nlinarith
  have h3 : 0 < 1+s := by positivity
  have h4 : 2*s ≤ u+v := by nlinarith [sq_nonneg (u-v)]
  rw [div_le_div_iff₀ h2 h3]
  have he : (1-u)*(1-v) ≤ (1-s)^2 := by nlinarith
  rw [← hp]
  convert mul_le_mul_of_nonneg_right he h3.le using 1
  ring

theorem ordinary_pair {p e v x y q : ℝ} (hx : 0 < x) (hm : 7*x ≤ 8*p*v) (he : p*e ≤ 2*y)
    (hq : e = q*v) (hn : 0 ≤ q) :
    7*q/16 ≤ y/x := by
  apply (le_div_iff₀ hx).mpr
  subst e
  linarith [mul_le_mul_of_nonneg_left hm hn]

theorem survival {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q)
    (h : q ≤ (1-s)/(1+s)) :
    s ≤ (1-q)/(1+q) := by
  rw [le_div_iff₀ (by positivity : 0 < 1+q)]
  linarith [(le_div_iff₀ (by positivity : 0 < 1+s)).mp h]

theorem loss_product {ι : Type*} (s : Finset ι) (x q : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (h : ∀ i ∈ s, q i ≤ (1-x i)/(1+x i)) :
    (∏ i ∈ s, x i) ≤ ∏ i ∈ s, ((1-q i)/(1+q i)) := by
  exact prod_le_prod hx fun i hi => survival (hx i hi) (hq i hi) (h i hi)

theorem signed_penalty (a v w : ℝ) :
    4*a*(v*w-a*v^2) ≤ w^2 := by
  nlinarith [sq_nonneg (2*a*v-w)]

theorem corrected_loss {q a t v b u : ℝ} (hq : 0 ≤ q)
    (hv : 4*a*(1-a-v) ≤ u) (he : 4*a*(q*v-(1+a)*t) ≤ b) :
    4*a*((1-a)*q-(1+a)*t) ≤ b + q*u := by
  linarith [mul_le_mul_of_nonneg_left hv hq]

theorem relative_decrement {x y r q t : ℝ} (hy : 0 < y) (hx : y ≤ x)
    (hr : 0 ≤ r) (ht : t ≤ 1-y/x) (hq : 7*q ≤ 16*t) :
    7*(q*(r/x)) ≤ 16*(r/y-r/x) := by
  have hp := hy.trans_le hx
  have hu : (1-y/x)*(r/x) ≤ r/y-r/x := by
    field_simp
    nlinarith [mul_nonneg hr (sq_nonneg (x-y))]
  linarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ r/x by positivity),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ r/x by positivity)]

theorem averaged_loss {ι : Type*} (s : Finset ι) (q t b u : ι → ℝ)
    {a d : ℝ} (hb : (∑ i ∈ s, b i) ≤ 2*d)
    (hu : 7*(∑ i ∈ s, q i*u i) ≤ 16*d)
    (h : ∀ i ∈ s, 4*a*((1-a)*q i-(1+a)*t i) ≤ b i+q i*u i) :
    28*a*((1-a)*(∑ i ∈ s, q i)-(1+a)*(∑ i ∈ s, t i)) ≤ 30*d := by
  have hsum := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  linarith

theorem remove_penalty {q t d : ℝ} (hgt : t < q)
    (h : ∀ a : ℝ, 0 < a → 28*a*((1-a)*q-(1+a)*t) ≤ 30*d)
    (ht : 0 ≤ t) :
    7*(q-t)^2 ≤ 30*d*(q+t) := by
  have hp : 0 < q+t := by linarith
  have hm : 0 < q-t := by linarith
  have h1 := h ((q-t)/(2*(q+t))) (by positivity)
  field_simp at h1
  apply le_of_mul_le_mul_right _ hp
  linarith

end UnifiedTheory.Audit.WilsonShiftRelaxation
