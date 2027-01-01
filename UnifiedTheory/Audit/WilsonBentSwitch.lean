/-
The parity estimate for any list of switches, with nonuniform positive
odds. Other lemmas concern the finite geometry and probability accounting.
The analytic Wilson and RG hypotheses are outside this file.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonBentSwitch

/-- Sum of weights on subsets of parity p. -/
def weight : List ℝ → Bool → ℝ
  | [], p => if p then 0 else 1
  | r :: rs, p => weight rs p + r * weight rs (!p)

def mass : List ℝ → ℝ
  | [] => 1
  | r :: rs => (1+r) * mass rs

def signedMass : List ℝ → ℝ
  | [] => 1
  | r :: rs => (1-r) * signedMass rs

theorem parity_sum (xs : List ℝ) :
    weight xs false + weight xs true = mass xs := by
  induction xs with
  | nil => simp [weight, mass]
  | cons r rs ih =>
    simp only [weight, Bool.not_false, Bool.not_true, mass]
    rw [← ih]
    ring

theorem parity_difference (xs : List ℝ) :
    weight xs false - weight xs true = signedMass xs := by
  induction xs with
  | nil => simp [weight, signedMass]
  | cons r rs ih =>
    simp only [weight, Bool.not_false, Bool.not_true, signedMass]
    rw [← ih]
    ring

theorem mass_nonneg (xs : List ℝ) (hp : ∀ r ∈ xs, 0 ≤ r) :
    0 ≤ mass xs := by
  induction xs with
  | nil => norm_num [mass]
  | cons r rs ih =>
    simp only [mass]
    have hr := hp r (by simp)
    exact mul_nonneg (by linarith) (ih (fun a ha => hp a (by simp [ha])))

theorem factor_bound {r a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (lo : a ≤ r) (hi : a*r ≤ 1) :
    |1-r| ≤ (1-a)*(1+r) := by
  apply abs_le.mpr
  constructor
  · linarith
  · have h := mul_le_mul_of_nonneg_right hb (le_trans ha lo)
    linarith

theorem parity_bound (xs : List ℝ) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (h : ∀ r ∈ xs, a ≤ r ∧ a*r ≤ 1) :
    |weight xs false - weight xs true| ≤
       (1-a)^xs.length*(weight xs false + weight xs true) := by
  rw [parity_difference, parity_sum]
  induction xs with
  | nil => simp [signedMass, mass]
  | cons r rs ih =>
    have h' : ∀ b ∈ rs, a ≤ b ∧ a*b ≤ 1 :=
      fun b hmem => h b (by simp [hmem])
    have hr := h r (by simp)
    have hk := factor_bound ha hb hr.1 hr.2
    have hr0 := le_trans ha hr.1
    simp only [signedMass, mass, List.length_cons, pow_succ, abs_mul]
    calc
      _ ≤ ((1-a)*(1+r))*((1-a)^rs.length*mass rs) :=
        mul_le_mul hk (ih h') (abs_nonneg _) (mul_nonneg (by linarith) (by linarith))
      _ = _ := by ring

theorem even_odd_ratio {x y q : ℝ} (hq : q < 1)
    (h : |x-y| ≤ q*(x+y)) :
    x ≤ (1+q)/(1-q)*y := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1-q)]
  linarith only [(abs_le.mp h).2]

theorem margin_for_gap {x y q : ℝ} (hq : q ≤ 1/10)
    (h : |x-y| ≤ q*(x+y)) (hp : 0 ≤ x+y) :
    x ≤ 11/9*y := by
  have hh := mul_le_mul_of_nonneg_right hq hp
  linarith only [hh,(abs_le.mp h).2]

theorem degree_drop {x y z : ℝ} (h : x ≤ y+z) (t : ℝ) (ht : 0 ≤ t) :
    t*x ≤ t*y+t*z := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h ht

theorem second_half {n m : ℕ} (h : n ≤ 2*m) : 2*n ≤ 4*m := by
  omega

theorem four_children (r : ℝ) (n : ℕ) :
    (r^2)^n = r^(2*n) := by rw [pow_mul]

theorem dyadic_step {d b : ℝ} (hd : 1 ≤ d) (hb : b ≤ d+1) :
    b/2 ≤ d := by linarith

theorem packing_recurrence {x y a c : ℝ} (hx : 0 ≤ x)
    (hy : y ≤ x^2) (ha : a ≤ x^2)
    (hc : 0 ≤ c) (hs : 2*c*x ≤ 1) :
    c*a+c*y ≤ x := by
  nlinarith only [mul_le_mul_of_nonneg_left hy hc,
    mul_le_mul_of_nonneg_left ha hc,mul_le_mul_of_nonneg_right hs hx]

theorem upward_count {up down m : ℤ} (h : up-down=m) (hd : 0 ≤ down) :
    m ≤ up+down := by omega

theorem upward_fraction {up down m : ℤ} (h : up-down=m) (hm : 0 ≤ m) :
    up+down ≤ 2*up := by omega

theorem height_neighbour {h g : ℤ} (h₁ : h-1 ≤ g) (h₂ : g-1 ≤ h) :
    -1 ≤ (h+1)-(g+1) ∧ (h+1)-(g+1) ≤ 1 := by omega

theorem graph_lift {r t f g : ℤ} (h : 0 ≤ r-2*t)
    (h' : r-2*t ≤ 1) (k : -3 ≤ f-2*g) (k' : f-2*g ≤ 3) :
    -3 ≤ (r-f)-2*(t-g) ∧ (r-f)-2*(t-g) ≤ 4 := by omega

theorem projected_band {w d r : ℤ} (h : 6 ≤ w)
    (hr : -w ≤ r) (hr' : r ≤ w) (he : -4 ≤ r-2*d) (he' : r-2*d ≤ 4) :
    -w ≤ d ∧ d ≤ w := by omega

theorem tail_perturbation {x y ex ey q t : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ q)
    (h : ex ≤ t*x) (k : y ≤ t*ey) (r : x ≤ q*y) :
    ex ≤ t^2*q*ey := by
  calc
    _ ≤ t*x := h
    _ ≤ t*(q*y) := mul_le_mul_of_nonneg_left r ht
    _ ≤ t*(q*(t*ey)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k hq) ht
    _ = _ := by ring

theorem purity_conversion {x y : ℝ} (hy : 0 < y) (hx : 0 ≤ x) (hle : y ≤ x) :
    x ≤ x^2/y := by
  rw [le_div_iff₀ hy]
  nlinarith only [mul_le_mul_of_nonneg_left hle hx]

end UnifiedTheory.Audit.WilsonBentSwitch
