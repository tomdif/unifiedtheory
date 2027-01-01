/-
  A reversible transition calculation on the unit ball of real tests.
  The ball is encoded as a type A. Closure of multiplication and the
  transition is built into the signatures. The two Schwarz estimates
  are stated as assumptions, as are reversibility and associativity
  of the integrated product. The finite prefix argument and Wilson
  limits are outside this abstraction.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonAbsoluteUpdateChecks

variable {A : Type}

structure Reversible (A : Type) where
  B : A → A → ℝ
  prod : A → A → A
  P : ℕ → A → A
  zero : ∀ f, P 0 f = f
  add : ∀ i j f, P (i+j) f = P i (P j f)
  flip : ∀ n f g, B (P n f) g = B f (P n g)
  swap : ∀ a b c, B a (prod b c) = B c (prod b a)
  nonneg : ∀ a, B a (P 1 a) ≤ B a a
  schwarz : ∀ a b, (B a b - B a (P 1 b))^2 ≤
    (B a a - B a (P 1 a)) * (B b b - B b (P 1 b))
  /-- The last difference is a mixed increment tested against a bounded
      multiplier. Its square is at most four times the product of energies. -/
  mixed : ∀ v a b,
    (B v (prod a b) - B v (P 1 (prod a b)) -
     (B (prod v a) b - B (prod v a) (P 1 b)) -
     (B (prod v b) a - B (prod v b) (P 1 a)))^2 ≤
    4 * ((B a a - B a (P 1 a)) * (B b b - B b (P 1 b)))

variable (R : Reversible A) (T : ℕ) (η : ℝ)

def Smooth : Prop := ∀ a, R.B (R.P T a) (R.P T a) -
    R.B (R.P T a) (R.P 1 (R.P T a)) ≤ η

theorem square_control {a b : ℝ} (hb : 0 ≤ b) (h : a^2 ≤ b^2) :
    -b ≤ a ∧ a ≤ b := by
  constructor <;> nlinarith

theorem energy_product (s : Smooth R T η) (a b : A) :
    (R.B (R.P T a) (R.P T a) - R.B (R.P T a) (R.P 1 (R.P T a))) *
    (R.B (R.P T b) (R.P T b) - R.B (R.P T b) (R.P 1 (R.P T b))) ≤ η^2 := by
  rw [sq]
  exact mul_le_mul (s a) (s b) (sub_nonneg.mpr (R.nonneg _))
    (le_trans (sub_nonneg.mpr (R.nonneg _)) (s a))

theorem smooth_pair (s : Smooth R T η) (a b : A) :
    -η ≤ R.B a (R.P (T+T) b) - R.B a (R.P 1 (R.P (T+T) b)) ∧
    R.B a (R.P (T+T) b) - R.B a (R.P 1 (R.P (T+T) b)) ≤ η := by
  have he : 0 ≤ η := le_trans (sub_nonneg.mpr (R.nonneg _)) (s a)
  have h := square_control he (le_trans (R.schwarz (R.P T a) (R.P T b))
    (energy_product R T η s a b))
  have heq : R.P 1 (R.P (T+T) b) = R.P T (R.P 1 (R.P T b)) := by
    rw [← R.add, ← R.add, ← R.add]
    rw [← Nat.add_assoc, Nat.add_comm 1 T, Nat.add_assoc]
  rw [heq, R.add T T, ← R.flip T a (R.P T b), ← R.flip T a (R.P 1 (R.P T b))]
  exact h

theorem smoothed_product (s : Smooth R T η) (v a b : A) :
    let h := R.P (T+T) a
    let u := R.P (T+T) b
    let d := R.B v (R.prod h u) - R.B v (R.P 1 (R.prod h u))
    (-4)*η ≤ d ∧ d ≤ 4*η := by
  have he : 0 ≤ η := le_trans (sub_nonneg.mpr (R.nonneg _)) (s a)
  have h := R.mixed v (R.P (T+T) a) (R.P (T+T) b)
  have hp := energy_product R T η s (R.P T a) (R.P T b)
  rw [← R.add T T a, ← R.add T T b] at hp
  have h2 := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 4)
  have h3 := le_trans h (le_trans h2 (le_of_eq (show 4*η^2 = (2*η)^2 by ring)))
  have hv := square_control (by positivity : (0:ℝ) ≤ 2*η) h3
  have h1 := smooth_pair R T η s (R.prod v (R.P (T+T) a)) b
  have h4 := smooth_pair R T η s (R.prod v (R.P (T+T) b)) a
  dsimp only
  constructor <;> linarith

theorem product_sum (s : Smooth R T η) (v a b : A) (n : ℕ) :
    let z := R.prod (R.P (T+T) a) (R.P (T+T) b)
    let d := R.B v z - R.B (R.P n v) z
    (-4)*(n:ℝ)*η ≤ d ∧ d ≤ 4*(n:ℝ)*η := by
  dsimp only
  induction n with
  | zero => simp [R.zero]
  | succ n ih =>
    have h := smoothed_product R T η s (R.P n v) a b
    dsimp only at h
    rw [← R.flip 1] at h
    rw [Nat.add_comm n 1, R.add 1 n, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith

theorem late_product (s : Smooth R T η) (g v a : A) (n : ℕ) (hn : T+T ≤ n) :
    let z := R.prod (R.P (T+T) a) (R.P n v)
    let d := R.B g z - R.B (R.P n g) z
    (-4)*(n:ℝ)*η ≤ d ∧ d ≤ 4*(n:ℝ)*η := by
  have h := product_sum R T η s g a (R.P (n-(T+T)) v) n
  dsimp only at h
  rw [← R.add, Nat.add_sub_of_le hn] at h
  exact h

theorem commutator (s : Smooth R T η) (g v a : A) (n : ℕ) (hn : T+T ≤ n) :
    let h := R.P (T+T) a
    let d := R.B g (R.prod h (R.P n v)) - R.B v (R.prod h (R.P n g))
    (-8)*(n:ℝ)*η ≤ d ∧ d ≤ 8*(n:ℝ)*η := by
  have left := late_product R T η s g v a n hn
  have right := late_product R T η s v g a n hn
  dsimp only at left right ⊢
  rw [R.swap (R.P n v)] at right
  constructor <;> linarith

theorem transition_bound (s : Smooth R T η) (g v a : A) (n : ℕ)
    (hn : T+T ≤ n) (ht : n ≤ 3*T) :
    let h := R.P (T+T) a
    let d := R.B g (R.prod h (R.P n v)) - R.B v (R.prod h (R.P n g))
    (-24)*(T:ℝ)*η ≤ d ∧ d ≤ 24*(T:ℝ)*η := by
  have he : 0 ≤ η := le_trans (sub_nonneg.mpr (R.nonneg _)) (s a)
  have h := commutator R T η s g v a n hn
  have hp : (n:ℝ) ≤ 3*T := by exact_mod_cast ht
  dsimp only at h ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hp he]

theorem three_corners (x y z c e : ℝ) (he : 0 ≤ e)
    (h : x ≤ y+z) (hy : y ≤ 2*c+24*e) (hz : z ≤ 2*c+24*e) :
    x ≤ 4*c+50*e := by linarith

theorem score_moment (s t : ℝ) :
    s^2+t^2 = (s-t)^2+2*(s*t) := by ring

theorem thermal_bound (x y z b d : ℝ)
    (hy : y ≤ b) (hz : z ≤ d) (h : x = y+2*z) :
    x ≤ b+2*d := by linarith

theorem tilted_ratio (i j k l s t : ℝ) :
    (i+j-s)-(k+l-t) = (i-l)-(k-j)+(t-s) := by ring

theorem tilted_cost (h l x y z : ℝ)
    (hh : h ≤ l+x-y) (hd : x-y ≤ z) : h ≤ l+z := by linarith

theorem weighted_swap (u v a b : ℝ) :
    (u^2-v^2)*(a^2-b^2) = (u-v)*(a+b)*((u+v)*(a-b)) := by ring

theorem integral_absorption (x y z r : ℝ)
    (h : r^2 ≤ x*(y+z)) : r^2 ≤ x*y+x*z := by
  rw [← mul_add]
  exact h

end UnifiedTheory.Audit.WilsonAbsoluteUpdateChecks
