/-
  Finite algebra in WILSON_ALIGNMENT_MATCH.md and WILSON_ALIGNMENT_GAIN.md.
  The Wilson estimates and extraction are not supplied by these implications.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonAlignment

theorem change_measure_point {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    p * Real.log r ≤ p * Real.log (p/q) + (q*r-p) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < r / (p/q) by positivity)
  rw [Real.log_div hr.ne' (by positivity)] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  have hid : p * (r / (p/q) - 1) = q*r - p := by field_simp
  rw [hid] at h'
  linarith

/-- Tilt by a density with integral at most one under the reference law. -/
theorem change_measure {ι : Type*} (s : Finset ι) (p q r : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i) (hr : ∀ i ∈ s, 0 < r i)
    (hn : ∑ i ∈ s, q i*r i ≤ ∑ i ∈ s, p i) :
    ∑ i ∈ s, p i * Real.log (r i) ≤ ∑ i ∈ s, p i * Real.log (p i / q i) := by
  have h := Finset.sum_le_sum (s := s)
    (fun i hi => change_measure_point (hp i hi) (hq i hi) (hr i hi))
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  linarith

theorem best_match {ι β : Type*} (s : Finset ι) (p : ι → ℝ)
    (score : ι → β → ℝ) (best : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ p i)
    (hub : ∀ i ∈ s, ∀ b : β, score i b ≤ best i) (pick : ι → β) :
    ∑ i ∈ s, p i * score i (pick i) ≤ ∑ i ∈ s, p i * best i := by
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hub i hi (pick i)) (h i hi)

theorem square_mean {ι : Type*} (s : Finset ι) (p x : ι → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hp : ∀ i ∈ s, 0 ≤ p i) (hn : ∑ i ∈ s, p i = 1)
    (hx : a ≤ ∑ i ∈ s, p i * x i) : a^2 ≤ ∑ i ∈ s, p i * (x i)^2 := by
  have h : ∑ i ∈ s, (2*a*(p i*x i) - a^2*p i) ≤ ∑ i ∈ s, p i*(x i)^2 := by
    apply Finset.sum_le_sum
    intro i hi
    linarith [mul_nonneg (hp i hi) (sq_nonneg (x i - a))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn] at h
  linarith [mul_le_mul_of_nonneg_left hx ha]

theorem earlier_drops (H : ℕ → ℝ) (j n : ℕ) (c : ℝ)
    (h : ∀ i : ℕ, i < n → c ≤ H (j+i) - H (j+i+1)) :
    (n : ℝ)*c ≤ H j - H (j+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h₂ := h n (Nat.lt_succ_self n)
    rw [Nat.cast_succ, Nat.add_succ]
    linarith

theorem center_slope {left center right loss : ℝ}
    (mono : center - right ≤ left - center) (hj : loss ≤ left - right) :
    loss / 2 ≤ left - center := by
  linarith

theorem gain {hquarter hhalf marginal alignment trace fullInfo pressure : ℝ}
    (h₁ : hquarter ≤ marginal + trace + alignment)
    (h₂ : 2 * (hhalf - marginal) = fullInfo + pressure) :
    hquarter - hhalf ≤ trace + alignment - (fullInfo+pressure)/2 := by
  linarith

/-- Exact subtraction of the two relative entropies after expanding logs. -/
theorem two_subtractions {a b c lf lb Y Y0 : ℝ} (h : lf = a+b-Y) :
    (lf-lb) + Y0 - Y =
      a-b + 2*(lf-lb-a+c) + (lb-2*c+Y0) := by
  linarith

/-- Any certified lower bounds on the two divergences can be retained. -/
theorem retain_gain {a b x y dx dy z : ℝ}
    (h : z = a-b + 2*x + y) (hx : dx ≤ x) (hy : dy ≤ y) :
    a-b ≤ z - 2*dx - dy := by
  linarith

theorem energy_tail {n loss hquarter hhalf cost tail penalty : ℝ}
    (hn : 0 ≤ n) (hp : 0 < penalty) (hm : tail * penalty ≤ loss)
    (hl : n * (loss / 2) ≤ hquarter - hhalf)
    (hu : hquarter - hhalf ≤ cost) :
    n*tail ≤ 2*cost/penalty := by
  rw [le_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left hm hn]

end UnifiedTheory.Audit.WilsonAlignment
