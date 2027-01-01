import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite inequalities used in WILSON_SELECTED_HOLE, WILSON_THERMAL_HOLE and
WILSON_LOCAL_TO_SELECTED. This file uses finite weighted lists. It does
not formalize the OS construction, analytic continuation or an infrared
estimate on a gauge theory.
-/

namespace UnifiedTheory.Audit.WilsonHoleChecks

theorem tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (n+1:ℝ) * y^n * x ≤ x^(n+1) + (n:ℝ) * y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih hx
    have k : 0 ≤ ((n:ℝ)+1) * y^n * (x-y)^2 :=
      mul_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le (n+1))
        (pow_nonneg hy n)) (sq_nonneg _)
    push_cast
    simp only [pow_succ] at h ⊢
    linarith only [h, k]

theorem tangent_sum {ι : Type} [Fintype ι] (p x : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i)
    (y : ℝ) (hy : 0 ≤ y) (n : ℕ) :
    (n+1:ℝ) * y^n * (∑ i, p i * x i) ≤
      (∑ i, p i * x i^(n+1)) + (∑ i, p i) * ((n:ℝ) * y^(n+1)) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (tangent (x i) y (hx i) hy n) (hp i)
  linarith only [h]

theorem weighted_power {ι : Type} [Fintype ι] (p x : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i)
    (n : ℕ) :
    (∑ i, p i * x i)^(n+1) ≤ (∑ i, p i)^n * (∑ i, p i * x i^(n+1)) := by
  let c := ∑ i, p i
  let a := ∑ i, p i * x i
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => hp i
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hx i)
  have h := tangent_sum p (fun i => c * x i) hp
    (fun i => mul_nonneg hc (hx i)) a ha n
  have e : ∀ m : ℕ, (∑ i, p i * (c * x i)^m) =
                       c^m * (∑ i, p i * x i^m) := by
    intro m
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow]
    ring
  have e1 := e 1
  simp only [pow_one] at e1
  rw [e1, e] at h
  change a^(n+1) ≤ c^n * (∑ i, p i * x i^(n+1))
  rcases hc.eq_or_lt with h0 | h0
  · have hz (i : ι) : p i = 0 := by
      have hi : p i ≤ c := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
      exact le_antisymm (hi.trans h0.ge) (hp i)
    simp [a, hz]
  · apply le_of_mul_le_mul_left _ h0
    change (n+1:ℝ) * a^n * (c * a) ≤
      c^(n+1) * (∑ i, p i * x i^(n+1)) + c * ((n:ℝ) * a^(n+1)) at h
    simp only [pow_succ a, pow_succ c] at h ⊢
    linarith only [h]

theorem column_jensen {ι : Type} [Fintype ι] (p x : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i)
    (h : ∑ i, p i = 1) (n : ℕ) :
    (∑ i, p i * x i)^(n+1) ≤ ∑ i, p i * x i^(n+1) := by
  simpa [h] using weighted_power p x hp hx n

theorem column_trace {I J : Type} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (d : I → ℝ) (x : J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ j, 0 ≤ x j) (hw : ∀ i, ∑ j, p i j = 1) (n : ℕ) :
    (∑ i, d i * (∑ j, p i j * x j)^(n+1)) ≤
      ∑ i, d i * (∑ j, p i j * x j^(n+1)) :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (column_jensen (p i) x (hp i) hx (hw i) n) (hd i)

theorem masked_weight {ι : Type} [Fintype ι] (p l : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hl : ∀ i, 0 ≤ l i) (C : ℝ)
    (n : ℕ) (h : (∑ i, p i * l i^(n+1)) ≤ C^(n+1)) :
    (∑ i, p i * l i)^(n+1) ≤ (∑ i, p i)^n * C^(n+1) :=
  (weighted_power p l hp hl n).trans
    (mul_le_mul_of_nonneg_left h
      (pow_nonneg (Finset.sum_nonneg fun i _ => hp i) n))

theorem trace_identity (d b u : ℝ) (n r : ℕ) (h : d*b = u) :
    d^r * u^n = d^(r+n) * b^n := by
  rw [← h, mul_pow, pow_add, mul_assoc]

theorem supported_mass {ι : Type} [Fintype ι] (w v : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 ≤ v i)
    (hz : (∑ i, w i * v i) = 0) (i : ι) : v i = 0 := by
  have h : w i * v i ≤ ∑ j, w j * v j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (hv j)) (Finset.mem_univ i)
  rw [hz] at h
  exact le_antisymm (le_of_mul_le_mul_left (by simpa using h : w i*v i ≤ w i*0) (hw i)) (hv i)

theorem filtered_bound (x a : ℝ) (n : ℕ) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hb : x ≤ a ∨ x = 1) :
    x^n * (1-x) ≤ a^n := by
  rcases hb with h | h
  · exact (mul_le_of_le_one_right (pow_nonneg hx _) (by linarith : 1-x ≤ 1)).trans
      (pow_le_pow_left₀ hx h n)
  · simpa [h] using pow_nonneg ha n

theorem filtered_moment {ι : Type} [Fintype ι] (w x : ι → ℝ) (a : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (ha : 0 ≤ a) (hb : ∀ i, x i ≤ a ∨ x i = 1) (n : ℕ) :
    (∑ i, w i * x i^n) - (∑ i, w i * x i^(n+1)) ≤ (∑ i, w i)*a^n := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (filtered_bound (x i) a n (hx i) ha (hb i)) (hw i)
  rw [pow_succ]
  linarith only [h]

theorem support_energy (a b m : ℝ) (ha : a < b) (hm : m < b) :
    a < (max a m+b)/2 ∧ m < (max a m+b)/2 ∧ (max a m+b)/2 < b := by
  have h := max_lt ha hm
  have h1 := le_max_left a m
  have h2 := le_max_right a m
  constructor
  · linarith
  constructor <;> linarith

theorem directed_momentum (e m : ℝ) (hm : 0 ≤ m) (h : m < e) :
    0 < e^2 - m^2 ∧ e^2 - m^2 ≤ e^2 := by
  constructor
  · have hp := mul_pos (sub_pos.mpr h) (show 0 < e+m by linarith)
    linarith
  · exact sub_le_self _ (sq_nonneg _)

theorem boost_norm (e p c s : ℝ) (h : c^2-s^2 = 1) :
    (c*e+s*p)^2-(s*e+c*p)^2 = e^2-p^2 := by
  calc
    _ = (c^2-s^2)*(e^2-p^2) := by ring
    _ = _ := by rw [h, one_mul]

theorem null_boost (e r : ℝ) (hr : r ≠ 0) :
    ((r+r⁻¹)/2)*e + ((r-r⁻¹)/2)*e = r*e ∧
    ((r+r⁻¹)/2)^2 - ((r-r⁻¹)/2)^2 = 1 := by
  constructor
  · ring
  · calc
      _ = r * r⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hr

end UnifiedTheory.Audit.WilsonHoleChecks
