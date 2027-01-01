/-
Finite identities used by WILSON_SYM27_{DECORATED_GAS,RECTANGLES,
EXACT_FLOW,QUIET_SLICES}. The analytic hypotheses, the Wilson integral
and the limiting assertions are outside this file.
-/
import UnifiedTheory.Audit.WilsonMarkedFlow

set_option autoImplicit false
open Finset
noncomputable section
namespace UnifiedTheory.Audit.WilsonExactFlow

/-- Restrict both gas integrals at X+x to the absence event at x.
Here r is the restricted tilted mass, and the restricted untilted mass
is exactly n, its value on X. -/
theorem activation {z n z' n' r : ℝ} (hz : 0 < z) (hn : 0 < n)
    (hz' : 0 < z') (hn' : 0 < n') (hr : 0 < r) :
    Real.log (z'/n') - Real.log (z/n) =
       Real.log (r/z) - Real.log (r/z') + Real.log (n/n') := by
  rw [Real.log_div hz'.ne' hn'.ne', Real.log_div hz.ne' hn.ne',
      Real.log_div hr.ne' hz.ne', Real.log_div hr.ne' hz'.ne',
      Real.log_div hn.ne' hn'.ne']
  ring

/-- The two inward endpoint differences in one packing window.
The arguments of f count offsets from the left and right endpoints. -/
theorem averaged_endpoints (f : ℕ → ℕ → ℝ) (w h : ℕ) :
    (∑ i ∈ range w, ∑ j ∈ range h,
       (f i j - f (i+1) j - f i (j+1) + f (i+1) (j+1))) =
       f 0 0 - f w 0 - f 0 h + f w h := by
  have he (i : ℕ) :
      (∑ j ∈ range h, (f i j - f (i+1) j - f i (j+1) + f (i+1) (j+1))) =
         (f i 0 - f i h) - (f (i+1) 0 - f (i+1) h) := by
    calc
      _ = ∑ j ∈ range h,
           ((f i j - f (i+1) j) - (f i (j+1) - f (i+1) (j+1))) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [sum_range_sub' (fun j => f i j - f (i+1) j)]
        ring
  simp_rw [he]
  rw [sum_range_sub' (fun i => f i 0 - f i h)]
  ring

/-- In the closing term, the two mixed differences are between the
middle and the exterior, and between the two separated guards. -/
theorem ring_closure {full outside window guards left right b₁ b₂ : ℝ}
    (h₁ : |full - outside - window + guards| ≤ b₁)
    (h₂ : |guards - left - right| ≤ b₂) :
    |full - (outside + window - left - right)| ≤ b₁ + b₂ := by
  rw [show full - (outside + window - left - right) =
      (full - outside - window + guards) - (guards - left - right) by ring]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

/-- Allocate a support's envelope uniformly over the sites it contains. -/
theorem allocate {ι α : Type*} [DecidableEq ι] (V : Finset ι)
    (A : Finset α) (S : α → Finset ι) (m : α → ℝ)
    (hne : ∀ a ∈ A, (S a).Nonempty) (hsub : ∀ a ∈ A, S a ⊆ V) :
    (∑ x ∈ V, ∑ a ∈ A, if x ∈ S a then m a / (S a).card else 0) =
        ∑ a ∈ A, m a := by
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have hf : V.filter (fun x => x ∈ S a) = S a := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun h => hsub a ha h))
  rw [← sum_filter, hf, sum_const, nsmul_eq_mul]
  have hp : 0 < ((S a).card : ℝ) := by exact_mod_cast card_pos.mpr (hne a ha)
  field_simp

/-- Projection estimate with u = λ d and y = D b. -/
theorem projected_budget {u y : ℝ} (hy : 0 ≤ y) :
    -y + (17/10)*(u/2+y/512) - max (u-y) 0 ≤
          -(14/100)*y - (15/100)*max (u-y) 0 := by
  rcases le_total u y with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith

/-- The reserve for a far interval, at rate 1.5 times the output rate. -/
theorem far_budget {z y r : ℝ} (hr : 96/100*z ≤ r) :
    -(3/2)*r + (z-y) ≤ -(144/100)*y - (44/100)*(z-y) := by
  linarith

/-- The small interaction closes if each step is allowed a fresh
cost of half of the next budget. -/
theorem iterate {u x : ℕ → ℝ} {D C σ : ℝ} (hd : 0 ≤ D)
    (hc : 0 ≤ C) (hs : 32*C ≤ Real.exp (D*σ))
    (h0 : u 0 ≤ Real.exp (-(D*x 0)))
    (hdec : ∀ i, x (i+1) + σ ≤ x i)
    (hstep : ∀ i, u (i+1) ≤ 16*C*u i + Real.exp (-(D*x (i+1)))/2)
    (n : ℕ) : u n ≤ Real.exp (-(D*x n)) := by
  induction n with
  | zero => exact h0
  | succ i ih =>
    have h := calc
      32*C*u i ≤ 32*C * Real.exp (-(D*x i)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ Real.exp (D*σ) * Real.exp (-(D*x i)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ Real.exp (-(D*x (i+1))) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left (hdec i) hd]
    linarith [hstep i]

section Untouched
variable {ι : Type*}

/-- Probability that none of a finite set of independent flags fires. -/
def clearProb (p : ι → ℝ) (A : Finset ι) : ℝ := ∏ i ∈ A, (1-p i)

theorem clear_bounds {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (A : Finset ι) :
    0 ≤ clearProb p A ∧ clearProb p A ≤ 1 := by
  have h (i : ι) (_ : i ∈ A) := sub_nonneg.mpr (hp i).2
  exact ⟨prod_nonneg h, prod_le_one h (fun i _ => sub_le_self _ (hp i).1)⟩

variable [DecidableEq ι]

theorem union_bound {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (A : Finset ι) :
    1 - clearProb p A ≤ ∑ i ∈ A, p i := by
  induction A using Finset.induction_on with
  | empty => simp [clearProb]
  | @insert a A ha ih =>
    have he : clearProb p (insert a A) = (1-p a)*clearProb p A := by
      simp [clearProb,ha]
    rw [he, sum_insert ha]
    linarith [mul_le_mul_of_nonneg_left (clear_bounds hp A).2 (hp a).1]

/-- Exact covariance formula, valid also for probabilities 0 and 1. -/
theorem clear_cov (p : ι → ℝ) (A B : Finset ι) :
    clearProb p (A ∪ B) - clearProb p A * clearProb p B =
      clearProb p (A ∪ B) * (1-clearProb p (A ∩ B)) := by
  unfold clearProb
  rw [mul_sub, mul_one, prod_union_inter]

theorem clear_cov_bound {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (A B : Finset ι) :
    clearProb p (A ∪ B) - clearProb p A * clearProb p B ≤
        ∑ i ∈ A ∩ B, p i := by
  rw [clear_cov]
  apply le_trans _ (union_bound hp _)
  exact mul_le_of_le_one_left (sub_nonneg.mpr (clear_bounds hp _).2)
     (clear_bounds hp _).2

/-- Summing covariances. A flag can obstruct several candidate cuts. -/
theorem clear_variance {α : Type*} [Fintype ι] (windows : Finset α)
    (hits : α → Finset ι) {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    (∑ x ∈ windows, ∑ y ∈ windows,
        (clearProb p (hits x ∪ hits y) - clearProb p (hits x) * clearProb p (hits y))) ≤
       ∑ i, p i * ((windows.filter (fun x => i ∈ hits x)).card : ℝ)^2 := by
  let e (x : α) (i : ι) : ℝ := if i ∈ hits x then 1 else 0
  have hpairs (x y : α) :
      (∑ i ∈ hits x ∩ hits y, p i) = ∑ i, p i * (e x i * e y i) := by
    have h : Finset.univ.filter (fun i => i ∈ hits x ∩ hits y) = hits x ∩ hits y := by
      ext i
      simp
    rw [← h, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hx : i ∈ hits x <;> by_cases hy : i ∈ hits y <;> simp [hx,hy,e]
  refine le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ =>
            (clear_cov_bound hp (hits x) (hits y)).trans_eq (hpairs x y)) ?_
  rw [show (∑ x ∈ windows, ∑ y ∈ windows, ∑ i, p i * (e x i * e y i)) =
      ∑ i, ∑ x ∈ windows, ∑ y ∈ windows, p i * (e x i * e y i) by
        simp_rw [sum_comm (s := windows) (t := (Finset.univ : Finset ι))]]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  have he : (∑ x ∈ windows, e x i) =
      ((windows.filter fun x => i ∈ hits x).card : ℝ) := by simp [e]
  rw [← he, sq, sum_mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum]

end Untouched

end UnifiedTheory.Audit.WilsonExactFlow

