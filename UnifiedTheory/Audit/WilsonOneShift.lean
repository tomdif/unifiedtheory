/-
  Finite inequalities for the moving translation test of WILSON_ONE_SHIFT.md.
  The extraction, Wilson dynamics and spectral estimates are separate.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonOneShift
open Finset

def loss (u v : ℂ) : ℝ := ‖u - v‖ ^ 2 / 2

theorem loss_nonneg (u v : ℂ) : 0 ≤ loss u v := by
  unfold loss
  positivity

theorem loss_le {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    loss u v ≤ 2 := by
  have h := norm_sub_le u v
  rw [hu,hv] at h
  unfold loss
  nlinarith [norm_nonneg (u-v)]

theorem loss_split (u v : ℂ) :
    loss u v ≤ 2 * loss u 1 + 2 * loss v 1 := by
  have h := norm_sub_le (u-1) (v-1)
  rw [sub_sub_sub_cancel_right] at h
  unfold loss
  nlinarith [norm_nonneg (u-v), sq_nonneg (‖u-1‖ - ‖v-1‖)]

theorem loss_power {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) :
    loss (u^k) 1 ≤ (k:ℝ)^2 * loss u 1 := by
  have f : ∀ n : ℕ, ‖u^n-1‖ ≤ (n:ℝ)*‖u-1‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show u^(n+1)-1 = u^n*(u-1)+(u^n-1) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, hu, one_pow, one_mul, Nat.cast_succ]
      linarith
  have h := pow_le_pow_left₀ (norm_nonneg _) (f k) 2
  rw [mul_pow] at h
  unfold loss
  linarith

theorem step_size {L m k : ℝ}
    (hm : 0 < m) (hb : m ≤ L/2) (hu : L/4 ≤ k*m)
    (hk : k = 1 ∨ 2 ≤ k ∧ (k-1)*m < L/4) :
    L/4 ≤ k*m ∧ k*m ≤ L/2 := by
  refine ⟨hu, ?_⟩
  rcases hk with e|e
  · rwa [e, one_mul]
  rcases e with ⟨he,he'⟩
  nlinarith

theorem normalized_cost {k m D P : ℝ}
    (hk : 0 ≤ k) (hd : 0 < D) (h : k*m ≤ P*D/2) :
    k * min 1 (m/D) ≤ P/2 := by
  refine (mul_le_mul_of_nonneg_left (min_le_right 1 (m/D)) hk).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hd]
  linarith

theorem high_tail {t d E r : ℝ} (ht : 0 ≤ t) (h : r ≤ E) :
    Real.exp (-E*t) ≤ Real.exp (-r*t) ∧
      Real.exp (-E*t) * Real.exp (-E*(d-t)) = Real.exp (-E*d) := by
  constructor
  · apply Real.exp_le_exp.mpr
    nlinarith
  · rw [← Real.exp_add]
    congr 1
    ring

theorem low_tail {t d E r : ℝ} (ht : t ≤ d) (h : E ≤ -r) :
    Real.exp (-E*t) ≤ Real.exp (-r*(d-t)) * Real.exp (-E*d) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]

theorem middle_band {t d E r : ℝ} (h0 : 0 ≤ t) (ht : t ≤ d)
    (h1 : -r ≤ E) (h2 : E ≤ r) :
    Real.exp (-E*t) ≤ Real.exp (r*t) ∧
    Real.exp (-E*t) ≤ Real.exp (r*(d-t)) * Real.exp (-E*d) := by
  rw [← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h2)]

theorem split_summand {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {a x y f g : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : 0 ≤ f) (hg : 0 ≤ g)
    (he : a ≤ x ∨ a ≤ y ∨ a ≤ f ∧ a ≤ g) :
    loss u v * a ≤ 2*x + 2*y + 2*loss u 1*f + 2*loss v 1*g := by
  have hi := loss_nonneg u 1
  have hj := loss_nonneg v 1
  have hu' := mul_le_mul_of_nonneg_right (loss_le hu hv) ha
  rcases he with h|h|⟨h,h'⟩
  · linarith [mul_nonneg hi hf, mul_nonneg hj hg]
  · linarith [mul_nonneg hi hf, mul_nonneg hj hg]
  · linarith [mul_le_mul_of_nonneg_right (loss_split u v) ha,
      mul_le_mul_of_nonneg_left h hi, mul_le_mul_of_nonneg_left h' hj]

theorem spectral_entry {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {t d E r : ℝ} (h0 : 0 ≤ t) (ht : t ≤ d) :
    loss u v * Real.exp (-E*t) ≤
      2*Real.exp (-r*t) + 2*(Real.exp (-r*(d-t)) * Real.exp (-E*d)) +
      2*loss u 1*(Real.exp (r*(d-t)) * Real.exp (-E*d)) +
      2*loss v 1*Real.exp (r*t) := by
  apply split_summand hu hv <;> try positivity
  rcases le_total r E with h|h
  · exact Or.inl (high_tail (d := d) h0 h).1
  rcases le_total E (-r) with e|e
  · exact Or.inr (Or.inl (low_tail ht e))
  · exact Or.inr (Or.inr (And.symm (middle_band h0 ht e h)))

theorem moment_cut {w x R : ℝ} (hw : 0 ≤ w) (hu : w ≤ 2) (hx : 0 ≤ x)
    (hR : 0 < R) (l : ℕ) :
    w*x ≤ R*w + 2*x^(l+1)/R^l := by
  rcases le_total x R with h|h
  · have hf : 0 ≤ 2*x^(l+1)/R^l := by positivity
    linarith [mul_le_mul_of_nonneg_left h hw]
  · have hm : w*x ≤ 2*x^(l+1)/R^l := by
      rw [le_div_iff₀ (by positivity : 0 < R^l), pow_succ]
      have h0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hx)
        (pow_nonneg hR.le l)
      have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le h l)
        (show 0 ≤ 2*x by positivity)
      linarith
    linarith [mul_nonneg hR.le hw]

theorem moment_sum {ι : Type*} (s : Finset ι) (w x p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hu : ∀ i ∈ s, w i ≤ 2) (hx : ∀ i ∈ s, 0 ≤ x i)
    {R : ℝ} (hR : 0 < R) (l : ℕ) :
    (∑ i ∈ s, p i * (w i * x i)) ≤
      R*(∑ i ∈ s, p i * w i) + 2*(∑ i ∈ s, p i * x i^(l+1))/R^l := by
  rw [Finset.mul_sum, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  convert mul_le_mul_of_nonneg_left (moment_cut (hw i hi) (hu i hi) (hx i hi) hR l)
    (hp i hi) using 1
  ring

theorem clock_weight {s t d E : ℝ} (h1 : s ≤ t) (h2 : t ≤ d-s) :
    Real.exp (-E*t) ≤ Real.exp (-E*s) + Real.exp (-E*(d-s)) := by
  rcases le_total 0 E with h|h
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    nlinarith
  · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    nlinarith

theorem cross_pair {u v : ℂ} {a b c : ℝ} (ha : 0 ≤ a) (h : a ≤ b+c) :
    2*a*‖u*v‖ ≤ b*(‖u‖^2+‖v‖^2) + c*(‖u‖^2+‖v‖^2) := by
  rw [norm_mul]
  linarith [mul_nonneg ha (sq_nonneg (‖u‖-‖v‖)),
      mul_le_mul_of_nonneg_right h (show 0 ≤ ‖u‖^2+‖v‖^2 by positivity)]

theorem local_lower {A B X δ : ℝ} (h : A/8-δ ≤ B) (h' : B ≤ X) :
    A ≤ 8*(X+δ) := by linarith

theorem side_log_convex {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, x i * y i)^2 ≤ (∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, y i ^ 2) := by
  exact Finset.sum_mul_sq_le_sq_mul_sq s x y

theorem odd_ratio_step {b a B A q r : ℝ}
    (hb : 0 < a) (ha : 0 < A) (hn : 0 ≤ b)
    (h : B ≤ r * b) (he : r * a ≤ q * A) :
    B / A ≤ q * (b/a) := by
  rw [← mul_div_assoc, div_le_div_iff₀ ha hb]
  linarith [mul_le_mul_of_nonneg_right h hb.le,
    mul_le_mul_of_nonneg_right he hn]

theorem propagate (v : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (k : ℕ) (h0 : v 0 ≤ 1)
    (h : ∀ i < k, v (i+1) ≤ q * v i) :
    v k ≤ q^k := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [pow_succ']
    exact (h k (Nat.lt_succ_self k)).trans
      (mul_le_mul_of_nonneg_left (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) hq)

theorem deficit_of_odds {x v : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    (h : (1-x)/(1+x) ≤ v) :
    1-x ≤ 2*v := by
  have ht := (div_le_iff₀ (by linarith : 0 < 1+x)).mp h
  have hv : 0 ≤ v := le_trans (div_nonneg (by linarith) (by linarith)) h
  nlinarith

theorem overlap_ratio {x z w : ℝ} (hx : 0 < x) (hw : 0 ≤ w) (hz : z = x*w) :
    (2*x-2*z)/(2*x+2*z) = (1-w)/(1+w) := by
  subst z
  have h : 0 < 2*x+2*(x*w) := by positivity
  field_simp

theorem changing_law :
    let u : ℚ := 999/1000
    let v : ℚ := 4/5
    (1036:ℚ)/1000 < u^2 * ((1+v^16)/(1+v^14)) * ((1+v^8)/(1+v^10)) := by
  norm_num

theorem log_convex_step {x y z w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : y^2 ≤ x*z) (hw : w ≤ y/x) : w ≤ z/y := by
  refine hw.trans ?_
  rw [div_le_div_iff₀ hx hy]
  nlinarith

theorem shape_to_future {c r t p f b : ℝ} (k : ℕ)
    (hc : 0 ≤ c) (hr : r = c*t) (hp : f = p*r) (hb : p*t^(k+1) ≤ b) :
    f*r^k ≤ c^(k+1)*b := by
  calc
    f*r^k = c^(k+1)*(p*t^(k+1)) := by rw [hp, hr, mul_pow (c) (t) k]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

theorem curvature_product {f p a b w : ℝ}
    (hf : 0 ≤ f) (ha : 0 ≤ a) (h : f ≤ a*p) (h' : f*p ≤ w*b) :
    f^2 ≤ a*b*w := by
  linarith [mul_le_mul_of_nonneg_right h hf, mul_le_mul_of_nonneg_left h' ha]

theorem shape_defect {a b h k c : ℝ} (hk : 0 < k) (ha : a ≤ k)
    (hb : c*k ≤ b) (he : h = a+k-2*b) : h / k ≤ 2*(1-c) := by
  rw [div_le_iff₀ hk]
  linarith

end UnifiedTheory.Audit.WilsonOneShift
