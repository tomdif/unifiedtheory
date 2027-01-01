/-
Abstract continuation, eigenvalue and integer witness implications for
WILSON_VERTEX_CLOSURE.md. The geometry, Haar vertex
integrals, finite enumeration and cluster expansion are inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonVertexClosure

/-- The children include terminal exits of a block. A node with positive queue
    and no children contributes zero. We count exits with multiplicity by
    taking distinct histories as states. -/
structure Blocks (α : Type*) (t : ℝ) where
  q : α → ℕ
  used : α → ℕ
  children : α → Finset α
  price : α → α → ℝ
  nonnegative : ∀ x, ∀ y ∈ children x, 0 ≤ price x y
  available : ∀ x, used x ≤ q x
  retained : ∀ x, ∀ y ∈ children x, q x - used x ≤ q y
  localCost : ∀ x, (∑ y ∈ children x, price x y) ≤ t ^ used x

variable {α : Type*} {t : ℝ}

def leaves (B : Blocks α t) : ℕ → α → ℝ
  | 0, x => if B.q x = 0 then 1 else 0
  | n+1, x => if B.q x = 0 then 1
      else ∑ y ∈ B.children x, B.price x y * leaves B n y

theorem block_inequality (B : Blocks α t) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x : α) (f : α → ℝ) (hf : ∀ y ∈ B.children x, f y ≤ t ^ B.q y) :
    (∑ y ∈ B.children x, B.price x y * f y) ≤ t ^ B.q x := by
  calc
    _ ≤ ∑ y ∈ B.children x, B.price x y * t ^ (B.q x - B.used x) := by
      apply sum_le_sum
      intro y hy
      exact mul_le_mul_of_nonneg_left
        ((hf y hy).trans (pow_le_pow_of_le_one ht ht' (B.retained x y hy)))
        (B.nonnegative x y hy)
    _ = (∑ y ∈ B.children x, B.price x y) * t ^ (B.q x - B.used x) :=
      (sum_mul _ _ _).symm
    _ ≤ t ^ B.used x * t ^ (B.q x - B.used x) :=
      mul_le_mul_of_nonneg_right (B.localCost x) (pow_nonneg ht _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (B.available x)]

theorem finite_leaves (B : Blocks α t) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (n : ℕ) (x : α) : leaves B n x ≤ t ^ B.q x := by
  induction n generalizing x with
  | zero =>
    by_cases h : B.q x = 0
    · simp [leaves,h]
    · simpa [leaves,h] using pow_nonneg ht (B.q x)
  | succ n ih =>
    by_cases h : B.q x = 0
    · simp [leaves,h]
    · rw [leaves, if_neg h]
      exact block_inequality B ht ht' x _ fun y _ => ih y

theorem leaves_monotone (B : Blocks α t) (x : α) :
    Monotone (fun n => leaves B n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero =>
    by_cases h : B.q x = 0
    · simp [leaves,h]
    · rw [leaves, if_neg h, leaves, if_neg h]
      apply sum_nonneg
      intro y hy
      exact mul_nonneg (B.nonnegative x y hy) (by simp only [leaves]; split <;> norm_num)
  | succ n ih =>
    by_cases h : B.q x = 0
    · simp [leaves,h]
    · conv_lhs => rw [leaves, if_neg h]
      conv_rhs => rw [leaves, if_neg h]
      exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (ih y) (B.nonnegative x y hy)

theorem all_leaves (B : Blocks α t) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x : α) : (⨆ n, leaves B n x) ≤ t ^ B.q x :=
  ciSup_le fun n => finite_leaves B ht ht' n x

/-- Switching tilts after processing the cheap links in an arbitrary
    prefix. E is a lower bound for the final support, D is the prefix length. -/
theorem remaining_factor (β : ℝ) (D E q m q' n : ℕ) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hm : m ≤ q) (hq : q-m ≤ q') (hn : q' ≤ n) (he : E ≤ D+m+n) :
    t ^ q' * β ^ n ≤ (t*β) ^ (q-m) * β ^ (E-D-q) := by
  rw [mul_pow, mul_assoc, ← pow_add]
  exact mul_le_mul (pow_le_pow_of_le_one ht ht' hq)
    (pow_le_pow_of_le_one hb hb' (by omega)) (pow_nonneg hb _) (pow_nonneg ht _)

/-- A lower bound for one eigenvalue contribution to the log trace. -/
theorem individual_mode {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x / 2 ≤ Real.log (1+x) := by
  have hp : 0 < 1+x := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [inv_eq_one_div]
  have hi : (1:ℝ)/(1+x) ≤ 1-x/2 := by
    rw [div_le_iff₀ hp]
    nlinarith
  linarith

theorem two_period_control {y z a b : ℝ} (hyz : z ≤ y)
    (ha : a ≤ y) (hb : 2*y-z ≤ b) : a ≤ b := by linarith

/-- A polynomial prefactor in the wrapping estimate disappears in the
    spectral rate. It is enough to have every sufficiently large even time. -/
theorem spectral_ratio {r a C : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 < a) (N : ℕ)
    (bound : ∀ n : ℕ, N ≤ n →
       Real.log (1 + r^(n*2)) ≤ C * n * a^(n*2)) :
    r ≤ a := by
  by_contra! h
  let d := r/a-1
  have hd : 0 < d := sub_pos.mpr ((one_lt_div ha).mpr h)
  obtain ⟨k,hk⟩ := exists_nat_gt (2*C / d^2)
  let n := k+N+1
  have hn : N ≤ n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnk : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have hnd := (div_lt_iff₀ (sq_pos_of_pos hd)).mp (hk.trans_le hnk)
  have h1 := individual_mode (pow_nonneg hr (n*2)) (pow_le_one₀ hr hr')
  have h2 : (r/a)^(n*2) ≤ 2*C*n := by
    rw [div_pow, div_le_iff₀ (pow_pos ha _)]
    nlinarith [bound n hn]
  have h3 : (n:ℝ)*d ≤ (r/a)^n := by
    have hb := one_add_mul_le_pow (show -2 ≤ d by linarith) n
    rw [show 1+d = r/a by unfold d; ring] at hb
    linarith
  rw [pow_mul] at h2
  have h4 := pow_le_pow_left₀ (mul_nonneg hn'.le hd.le) h3 2
  nlinarith [mul_lt_mul_of_pos_right hnd hn']

/-- An elementary two-term atanh bound avoids any exponential approximation. -/
theorem quantitative_rate {L M : ℝ} (hm : 0 < M) (hl : M < L) :
    let x := (L-M)/(L+M)
    16*(x+x^3/3) ≤ 8*Real.log (L/M) := by
  let x := (L-M)/(L+M)
  have hp : 0 < L+M := by linarith
  have h0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl.le) hp.le
  have h1 : x < 1 := (div_lt_one hp).mpr (by linarith)
  have hh := Real.sum_range_le_log_div h0 h1 2
  have he : (1+x)/(1-x) = L/M := by
    rw [div_eq_div_iff (by linarith : 1-x ≠ 0) hm.ne']
    dsimp [x]
    field_simp
    ring
  rw [he, sum_range_succ,sum_range_succ] at hh
  norm_num at hh
  change 16*(x+x^3/3) ≤ _
  linarith

theorem heat_kernel_integer_rate :
    (588934:ℝ)/10000000 ≤
      8*Real.log ((1029/1000)/(1+24153527876803/2^50)) := by
  refine le_trans ?_ (quantitative_rate (by norm_num) (by norm_num))
  norm_num

theorem wilson_integer_rate :
    (968935:ℝ)/10000000 ≤
      8*Real.log ((1029/1000)/(1+18703709136189/2^50)) := by
  refine le_trans ?_ (quantitative_rate (by norm_num) (by norm_num))
  norm_num

end UnifiedTheory.Audit.WilsonVertexClosure
