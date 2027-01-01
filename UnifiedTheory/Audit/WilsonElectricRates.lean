/-
Weighted logarithm and electric-sector algebra from WILSON_SYM27_ELECTRIC_RATES.
The nonperturbative Wilson estimates and the reduction to eight eigenstates
are separate analytic hypotheses.
-/
import UnifiedTheory.Audit.WilsonEightStates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Finset UnifiedTheory.Audit.WilsonEightStates
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonElectricRates

def invCoeff (f : G → ℝ) (g : G) := coeff f g / 8
def rate (E : G → ℝ) (g : G) := - invCoeff E g

theorem coeff_twice (f : G → ℝ) (x : G) :
    coeff (coeff f) x = 8*f x := by
  rw [coeff, ← inversion f x]
  exact sum_congr rfl fun p _ => by rw [walsh_symm x p]

theorem rate_transform (E : G → ℝ) (p : G) :
    coeff (rate E) p = -E p := by
  simp only [rate, invCoeff, coeff, neg_mul, sum_neg_distrib,
    div_eq_mul_inv, mul_right_comm _ (8:ℝ)⁻¹, ← sum_mul]
  have h := coeff_twice E p
  unfold coeff at h
  linarith

theorem recover_energy (E : G → ℝ) (p : G) (h : E 0 = 0) :
    ∑ g, rate E g * (1 - walsh p g) = E p := by
  have h0 := rate_transform E 0
  simp [coeff, walsh, phase, h] at h0
  simp_rw [mul_sub, mul_one, sum_sub_distrib, h0]
  have hp := rate_transform E p
  unfold coeff at hp
  rw [hp]
  ring

/-- A common multiplicative amplitude has disappeared from the log difference. -/
theorem clock_difference (f₁ f₂ E w : G → ℝ) (g : G) (t : ℝ)
    (h : ∀ p, f₂ p - f₁ p = -t * E p + w p) :
    invCoeff f₂ g - invCoeff f₁ g = t * rate E g + invCoeff w g := by
  unfold rate invCoeff coeff
  rw [← sub_div, ← sum_sub_distrib]
  simp_rw [← sub_mul, h, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

theorem clock_error (w : G → ℝ) (g : G) (d : ℝ) (h : ∀ p, |w p| ≤ d) :
    |invCoeff w g| ≤ d := by
  have hu := (abs_sum_le_sum_abs (fun p => w p * walsh g p) univ).trans
    (sum_le_sum (g := fun _ => d) fun p _ => by
      rw [abs_mul,walsh_abs,mul_one]
      exact h p)
  rw [sum_const,card_univ,group_size,nsmul_eq_mul] at hu
  rw [invCoeff,coeff,abs_div]
  norm_num at hu ⊢
  linarith

theorem positive_rate {f₁ f₂ w E : G → ℝ} {g : G} {t d : ℝ} (ht : 0 < t)
    (h : ∀ p, f₂ p - f₁ p = -t * E p + w p)
    (hw : ∀ p, |w p| ≤ d)
    (hs : invCoeff f₁ g + d < invCoeff f₂ g) :
    0 < rate E g := by
  have he := (abs_le.mp (clock_error w g d hw)).2
  have hc := clock_difference _ _ _ _ g t h
  exact pos_of_mul_pos_right (by linarith : 0 < t * rate E g) ht.le


/-- The signed argument w is -u in the logarithm calculation. -/
def power (w : G → ℝ) (n : ℕ) : G → ℝ := walk (fun _ => w) (n + 1)

theorem power_coeff (w : G → ℝ) (n : ℕ) (p : G) :
    coeff (power w n) p = (coeff w p)^(n+1) := by
  simp [power,walk_coeff]

theorem power_zero (w : G → ℝ) (g : G) : power w 0 g = w g := by
  have h := inversion (power w 0) g
  simp only [power_coeff,Nat.zero_add,pow_one,inversion] at h
  linarith

theorem power_bound {w W : G → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hw : ∀ g, |w g| ≤ W g)
    (hc : ∀ g, ∑ y, |w y| * W (g-y) ≤ q * W g)
    (n : ℕ) (g : G) :
    |power w n g| ≤ q^n * W g := by
  induction n generalizing g with
  | zero => simpa only [power_zero,pow_zero,one_mul] using hw g
  | succ n ih =>
    change |conv w (power w n) g| ≤ _
    unfold conv
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ y, q^n * (|w y| * W (g-y)) := by
        apply sum_le_sum
        intro y _
        rw [abs_mul, mul_left_comm (q^n)]
        exact mul_le_mul_of_nonneg_left (ih _) (abs_nonneg _)
      _ = q^n * ∑ y, |w y| * W (g-y) := by rw [mul_sum]
      _ ≤ q^(n+1) * W g := by
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hc g) (pow_nonneg hq _)

/-- Nonasymptotic logarithm formula for all entries, including the identity. -/
theorem log_series (w : G → ℝ) (g : G) (h : ∀ p, |coeff w p| < 1) :
    HasSum (fun n : ℕ => power w n g / ((n:ℝ)+1))
      (-invCoeff (fun p => Real.log (1 - coeff w p)) g) := by
  have ht (p : G) (_ : p ∈ (univ : Finset G)) :=
    (Real.hasSum_pow_div_log_of_abs_lt_one (h p)).mul_right (walsh g p)
  have hs := (hasSum_sum ht).div_const 8
  simp only [neg_mul,sum_neg_distrib,neg_div] at hs
  refine hs.congr_fun fun n => ?_
  have hi := coeff_twice (power w n) g
  rw [coeff] at hi
  simp_rw [power_coeff] at hi
  simp only [div_eq_mul_inv, mul_right_comm _ ((n:ℝ)+1)⁻¹, ← sum_mul, hi]
  ring


/-- A group-dependent remainder, capable of resolving charges rarer than
the square of the total off-diagonal mass. -/
theorem log_remainder {w W : G → ℝ} {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hw : ∀ g, |w g| ≤ W g)
    (hc : ∀ g, ∑ y, |w y| * W (g-y) ≤ q * W g)
    (h : ∀ p, |coeff w p| < 1) (g : G) :
    |invCoeff (fun p => Real.log (1 - coeff w p)) g + w g|
      ≤ (1 - q)⁻¹ * (q * W g) := by
  have hs := (hasSum_nat_add_iff' 1).mpr (log_series w g h)
  have ht := (hasSum_geometric_of_lt_one hq hq').mul_right (q * W g)
  have he : ∀ i : ℕ, ‖power w (i+1) g / (((i+1 : ℕ):ℝ)+1)‖ ≤ q^i * (q * W g) := by
    intro i
    have hi := power_bound hq hw hc (i+1) g
    rw [pow_succ, mul_assoc] at hi
    have h1 : (1:ℝ) ≤ (((i+1:ℕ):ℝ)+1) := le_add_of_nonneg_left (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < (((i+1:ℕ):ℝ)+1))]
    exact (div_le_self (abs_nonneg _) h1).trans hi
  have hb := hs.norm_le_of_bounded ht he
  simp only [Real.norm_eq_abs, sum_range_one, power_zero, Nat.cast_zero, zero_add,
    div_one] at hb
  rw [← abs_neg, neg_add, ← sub_eq_add_neg]
  exact hb

theorem constant_removed (f : G → ℝ) (c : ℝ) {g : G} (hg : g ≠ 0) :
    invCoeff (fun p => c + f p) g = invCoeff f g := by
  have h : ∑ p, walsh g p = 0 := by
    rw [show (∑ p, walsh g p) = ∑ p, walsh p g from
      sum_congr rfl fun p _ => walsh_symm _ _, orthogonal,if_neg hg]
  simp [invCoeff,coeff,add_mul,sum_add_distrib, ← mul_sum,h]

theorem cubic_differences (a b c e₁ e₂ e₃ : ℝ)
    (h₁ : e₁ = 2*(a+2*b+c)) (h₂ : e₂ = 4*(a+b)) (h₃ : e₃ = 2*(3*a+c)) :
    2*e₁-e₂ = 4*(b+c) ∧ 3*e₁-3*e₂+e₃ = 8*c := by
  constructor <;> linarith

theorem cubic_order {a b c e₁ e₂ e₃ : ℝ}
    (h₁ : e₁ = 2*(a+2*b+c)) (h₂ : e₂ = 4*(a+b)) (h₃ : e₃ = 2*(3*a+c))
    (hc : 0 < c) (hb : c ≤ b) (ha : 2*b < a) :
    0 < e₁ ∧ e₁ < e₂ ∧ e₂ < e₃ ∧ e₂ < 2*e₁ ∧ 3*e₂ < 3*e₁ + e₃ := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith


/-- Input for the weighted log estimate. Use the action at a nonzero
charge, and the uniform triangle margin at the identity. -/
theorem row_bound {w W : G → ℝ} {a : ℝ}
    (hw : ∀ g, |w g| ≤ W g)
    (ht : ∀ y z, W y * W z ≤ a * W (y+z))
    (g : G) : ∑ y, |w y| * W (g-y) ≤ 8 * a * W g := by
  have hs : ∑ y, |w y| * W (g-y) ≤ ∑ _ : G, a * W g := by
    apply sum_le_sum
    intro y _
    have h := ht y (g-y)
    rw [add_sub_cancel] at h
    exact (mul_le_mul_of_nonneg_right (hw _) ((abs_nonneg _).trans (hw _))).trans h
  rw [sum_const,card_univ,group_size,nsmul_eq_mul] at hs
  norm_num at hs
  rwa [mul_assoc]

theorem exp_triangle (D : G → ℝ) (a l₀ : ℝ)
    (ht : ∀ y z, D (y+z) + a ≤ D y + D z) (y z : G) :
    Real.exp (l₀ - D y) * Real.exp (l₀ - D z) ≤
      Real.exp (l₀ - a) * Real.exp (l₀ - D (y+z)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith [ht y z]

theorem lifted_triangle (D : G → ℝ) (a : ℝ)
    (hd : ∀ y, a ≤ D y)
    (hz : D 0 = a)
    (ht : ∀ y z, y ≠ 0 → z ≠ 0 → y+z ≠ 0 → D (y+z)+a ≤ D y+D z)
    (y z : G) : D (y+z)+a ≤ D y+D z := by
  by_cases hy : y = 0
  · simp [hy,hz,add_comm]
  by_cases hz' : z = 0
  · simp [hz',hz]
  by_cases hp : y+z = 0
  · rw [hp,hz]
    exact add_le_add (hd y) (hd z)
  exact ht y z hy hz' hp

end UnifiedTheory.Audit.WilsonElectricRates
