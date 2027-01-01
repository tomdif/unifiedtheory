/-
  Finite projection and infinite-sequence steps in the two-fraction test.
  Analytic passage to the sequences and the prediction hypotheses are
  separate. All variables here are real.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonInnovationChecks

theorem stopping_step (a b u m : ℝ) (h : a ≤ b+u/m) (hh : 0 < m) :
    m*(a-b) ≤ u := by
  have hs : a-b ≤ u/m := by linarith
  nlinarith [(le_div_iff₀ hh).mp hs]

theorem stopping_sequence (a b : ℕ → ℝ) (h0 : a 0 = 0)
    (h : ∀ n, a (n+1) ≤ a n + b n) (T : ℕ) :
    a T ≤ ∑ i ∈ Finset.range T, b i := by
  induction T with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [h n]

theorem erase_both (v r e : ℝ) (hr : r^2 < 1)
    (hv : 0 ≤ v) (he : (1-r^2)*v ≤ e) (hz : e = 0) : v = 0 := by
  by_contra hne
  have : 0 < (1-r^2)*v := mul_pos (sub_pos.mpr hr) (lt_of_le_of_ne hv (Ne.symm hne))
  linarith

theorem innovation (x y c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : c < 1)
    (h : x^2 ≤ (1-c)*x*(x+y)) : c/(1-c)*x ≤ y := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hc)]
  rcases eq_or_lt_of_le hx with he|hp
  · rw [← he, mul_zero]
    exact mul_nonneg hy (sub_nonneg.mpr hc.le)
  · apply le_of_mul_le_mul_left _ hp
    nlinarith

theorem transfer_bound (a b z c : ℝ) (ha : b ≤ a) (hb : z ≤ b)
    (hc : c < 1) (h : (a-b)^2 ≤ (1-c)*(a-b)*((a-b)+(b-z))) :
    c*a+(1-c)*z ≤ b := by
  have ht := innovation _ _ c (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) hc h
  rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hc)] at ht
  linarith

theorem moving_pin (a b z u c : ℝ) (h : c*a+(1-c)*z ≤ b)
    (hu : u ≤ a) (hz : 0 ≤ z) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    c*u ≤ b := by
  linarith [mul_nonneg (sub_nonneg.mpr hc') hz, mul_le_mul_of_nonneg_left hu hc]

theorem positive_root (l p v : ℝ) (hl : 0 < l)
    (hr : l^2 = p*(l+1)) (h : v^2 < p*(v+1)) : v < l := by
  by_contra! he
  have h1 : 0 < p := by
    by_contra! hp
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hp (show 0 ≤ l+1 by linarith)]
  have h2 : p < l := by nlinarith
  have h3 : 0 < v+l-p := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr he) h3.le]

theorem root_threshold (r c : ℝ) (hc : c < 1)
    (h : r^4/(1+r^2+r^4) < c) : (r^2)^2 < c/(1-c)*(r^2+1) := by
  rw [div_lt_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, lt_div_iff₀ (sub_pos.mpr hc)]
  linarith

theorem growth (x y z l p : ℝ) (hl : 0 < l) (hr : l^2 = p*(l+1))
    (h : p*(x+y) ≤ z) : l*(y+p/l*x) ≤ z+p/l*y := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hl.le,
    congrArg (fun w : ℝ => w*y) hr]

theorem iter_lower (u : ℕ → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (h : ∀ n, p*u n ≤ u (n+1)) (n : ℕ) : p^n*u 0 ≤ u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hp, h n]

theorem vanishing (u : ℕ → ℝ) (p q C : ℝ) (hp : 0 < p) (hq : q < p)
    (hc : 0 < C) (hu : 0 ≤ u 0)
    (h : ∀ n, p*u n ≤ u (n+1)) (h' : ∀ n, u n ≤ C*q^n) :
    u 0 = 0 := by
  by_contra hne
  have hx : 0 < u 0 := lt_of_le_of_ne hu (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hx hc)
    (show q/p < 1 from (div_lt_one hp).mpr hq)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hp n) hc] at hn
  linarith [(iter_lower u p hp.le h n).trans (h' n)]

theorem moving_vanish (u : ℕ → ℝ) (c r C : ℝ) (hc : r^4 < c)
    (hC : 0 < C) (hu : 0 ≤ u 0)
    (h : ∀ n, c*u n ≤ u (n+1)) (h' : ∀ n, u n ≤ C*(r^4)^n) :
    u 0 = 0 := by
  exact vanishing u c (r^4) C ((show 0 ≤ r^4 by positivity).trans_lt hc) hc hC hu h h'

theorem average_vanish (u : ℕ → ℝ) (l p r C : ℝ)
    (hl : 0 < l) (hp : 0 ≤ p) (hC : 0 < C)
    (hroot : l^2 = p*(l+1)) (hs : r^2 < l)
    (hu : ∀ n, 0 ≤ u n) (h : ∀ n, p*(u n+u (n+1)) ≤ u (n+2))
    (h' : ∀ n, u (n+1)+p/l*u n ≤ C*(r^2)^n) : u 1 = 0 := by
  let v (n : ℕ) := u (n+1)+p/l*u n
  have ha (n : ℕ) : 0 ≤ p/l*u n :=
    mul_nonneg (div_nonneg hp hl.le) (hu n)
  have hv (n : ℕ) : l*v n ≤ v (n+1) :=
    growth _ _ _ _ _ hl hroot (h n)
  have he := vanishing v l (r^2) C hl hs hC (add_nonneg (hu 1) (ha 0)) hv h'
  change u 1 + p/l*u 0 = 0 at he
  linarith [hu 1, ha 0]

theorem example_thresholds :
    (1/2:ℝ)/(1+(1/2)^2) = 2/5 ∧
    1-(2/5:ℝ)^2 = 21/25 ∧
    (1/2:ℝ)^4/(1+(1/2)^2+(1/2)^4) = 1/21 ∧
    (1/2:ℝ)^4 = 1/16 := by norm_num

end UnifiedTheory.Audit.WilsonInnovationChecks
