/-
Finite calculations in WILSON_CUT_AMPLIFICATION.md. In particular the
double commutator identity holds for general noncommutative rings.
Analyticity, locality, normality of the sum, the spectral cone, estimation
of thermal traces and the Wilson limit are outside this file.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonCutAmplification

section Ring

variable {R : Type*} [Ring R]

def bracket (x y : R) := x*y-y*x

def insertSum (x d : R) (m : ℕ) := ∑ j ∈ Finset.range m, x^j * d * x^(m-1-j)

theorem product (x y z : R) :
    bracket x (y*z) = bracket x y * z + y * bracket x z := by
  unfold bracket
  noncomm_ring

theorem reverse (x y : R) : bracket y x = -bracket x y := by
  unfold bracket
  abel

theorem insert_step (x d : R) (m : ℕ) :
    insertSum x d (m+1) = insertSum x d m * x + x^m*d := by
  unfold insertSum
  rw [Finset.sum_range_succ, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have h : j < m := Finset.mem_range.mp hj
    rw [show m+1-1-j=m-1-j+1 by omega, pow_succ, ← mul_assoc]
  · simp

theorem power (x d : R) (m : ℕ) :
    bracket d (x^m) = insertSum x (bracket d x) m := by
  induction m with
  | zero => simp [bracket,insertSum]
  | succ m ih => rw [pow_succ, product, ih, insert_step]

theorem opposite_power (x d : R) (m : ℕ) :
    bracket (x^m) d = insertSum x (bracket x d) m := by
  rw [reverse, power, reverse x d]
  simp [insertSum]

theorem outer_sum (x y d : R) (h : Commute y x) (m : ℕ) :
    bracket y (insertSum x d m) = insertSum x (bracket y d) m := by
  induction m with
  | zero => simp [bracket,insertSum]
  | succ m ih =>
    have hy : bracket y x = 0 := sub_eq_zero.mpr h.eq
    have hp : bracket y (x^m) = 0 := sub_eq_zero.mpr (h.pow_right m).eq
    rw [insert_step,insert_step]
    have add (u v : R) : bracket y (u+v) = bracket y u + bracket y v := by
      unfold bracket
      noncomm_ring
    rw [add,product,product y (x^m),hy,hp,ih]
    simp

theorem power_double (x y H : R) (h : Commute y x) (m : ℕ) :
    bracket (y^m) (bracket H (x^m)) =
      insertSum y (insertSum x (bracket y (bracket H x)) m) m := by
  rw [opposite_power, power x H, outer_sum x y _ h]

theorem same_site {ι : Type*} [DecidableEq ι] (s : Finset ι) (x y : ι → R) (H : R)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (y i) (bracket H (x j))) :
    bracket (∑ i ∈ s, y i) (bracket H (∑ j ∈ s, x j)) =
      ∑ i ∈ s, bracket (y i) (bracket H (x i)) := by
  have r (d : R) (z : ι → R) :
      bracket d (∑ j ∈ s, z j) = ∑ j ∈ s, bracket d (z j) := by
    simp [bracket, Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  have l (d : R) : bracket (∑ i ∈ s, y i) d = ∑ i ∈ s, bracket (y i) d := by
    simp [bracket, Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  rw [r,l]
  apply Finset.sum_congr rfl
  intro i hi
  rw [r, Finset.sum_eq_single_of_mem i hi]
  intro j hj hn
  exact sub_eq_zero.mpr (h i hi j hj (Ne.symm hn)).eq

end Ring

theorem square_energy (t s x y : ℝ) (h : 0 ≤ (t-s)*(x-y)) :
    0 ≤ t*x-s*x-t*y+s*y := by linarith

theorem weighted_price (t s x y e : ℝ) (h₁ : e ≤ x-y) (h₂ : s ≤ t/2)
    (h₃ : 0 ≤ t) (h₄ : 0 ≤ e) : t*e/2 ≤ (t-s)*(x-y) := by
  linarith [mul_le_mul (show t/2 ≤ t-s by linarith) h₁ h₄ (show 0 ≤ t-s by linarith)]

theorem moment_divide (x a b : ℝ) (n : ℕ) (hx : 0 < x) (ha : 0 < a)
    (h : a*x^(n+2) ≤ b*x^n) : x^2 ≤ b/a := by
  rw [le_div_iff₀ ha]
  apply le_of_mul_le_mul_right _ (pow_pos hx n)
  rw [pow_add] at h
  linarith

theorem detune (x y z k d : ℝ)
    (h₁ : k*d ≤ x-z) (h₂ : x-y ≤ k*d/10) :
    9*k*d/10 ≤ y-z := by linarith

theorem patch_cost (m θ : ℝ) (hm : 1 ≤ m) (ht : 0 ≤ θ) (hk : m*θ ≤ 1) :
    m*θ^3 ≤ θ := by
  have hu : θ ≤ 1 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg θ), mul_le_mul_of_nonneg_left hu ht]

theorem power_tail (x T : ℝ) (k : ℕ) (h : 0 ≤ T) (hx : T ≤ x) :
    (x-T)^2*T^k ≤ x^(k+2) := by
  rw [pow_add,mul_comm _ (x^2)]
  exact mul_le_mul (by nlinarith : (x-T)^2 ≤ x^2)
    (pow_le_pow_left₀ h hx _) (pow_nonneg h k) (sq_nonneg _)

theorem clipped_weight (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ≤ b+c) (e : c^2 ≤ a^2/16) : a^2/4 ≤ b^2 := by
  have : 0 ≤ a/4-c := by nlinarith
  nlinarith

theorem geometric_average (N s a x : ℝ) (hs : 0 < s)
    (h : 2 ≤ N*s) (hx : 2*x = N-a) (ha : s*a ≤ 1) :
    N/4 ≤ x := by
  apply le_of_mul_le_mul_left _ hs
  linarith [congrArg (fun r : ℝ => s*r) hx]

theorem detect (x d : ℝ) (hx : 0 ≤ x) (hd : 0 < d) :
    x-d ≤ x^2/(x+d) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem reverse_price (d r h b x : ℝ) (hr : d ≤ 4*r) (hd : 0 < d)
    (hb : 0 ≤ b) (h₁ : h^2*(r-d/16) ≤ b^2) (h₂ : 3*b/4 ≤ x) :
    h^2*r/4 ≤ x^2 := by
  have k := mul_le_mul_of_nonneg_left hr (sq_nonneg h)
  have h₃ : 0 ≤ x := by linarith
  linarith [mul_nonneg (sq_nonneg h) hd.le, mul_nonneg (sub_nonneg.mpr h₂)
    (show 0 ≤ x+3*b/4 by linarith)]

theorem mixed_odds (x y p : ℝ) (hp : 0 ≤ p) (hx : 0 ≤ x) (h : x ≤ p*y) :
    (1-p)*x+p*y ≤ 2*p*y := by nlinarith

theorem net_gain (r s h c p e l : ℝ) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (hs : h^2*r/4 ≤ s) (he : e ≤ c*h^2*r) (hc : 0 ≤ c)
    (hl : 4*c+2 ≤ l) : p*h^2*r/4 ≤ p*s*(l-1)-p*e := by
  have h₀ := mul_nonneg (sq_nonneg h) hr
  have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ s by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hs hc
  have h₃ : h^2*r/4 ≤ s*(l-1)-e := by linarith
  linarith [mul_le_mul_of_nonneg_left h₃ hp]

theorem density_price (D P q L : ℝ) (hp : 0 < P) (hq : 0 < q) (hl : 0 < L) :
    ((P^3/(L*q)^3)*(D/L^2))/P^3*q^3 = D/L^5 := by
  field_simp

theorem greedy_packing (n m k : ℕ) (h : n ≤ m*(k+k+k)) :
    n ≤ 3*m*k := by linarith

end UnifiedTheory.Audit.WilsonCutAmplification
