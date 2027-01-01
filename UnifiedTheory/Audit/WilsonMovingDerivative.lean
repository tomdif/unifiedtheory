/-
A real comparison on the full triangular region, and finite inequalities in
WILSON_MOVING_DERIVATIVE.md.  The Cauchy--Pompeiu estimate and the
Wilson input estimates are outside this file.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Set
namespace UnifiedTheory.Audit.WilsonMovingDerivative

/-- If the slope of the majorant dominates both signs then the value estimate
propagates on a closed interval. -/
theorem derivative_comparison {a b : ℝ} (hab : a ≤ b)
    (f g u v : ℝ → ℝ)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (u x) x)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (v x) x)
    (h0 : |f a| ≤ g a) (hs : ∀ x ∈ Icc a b, |u x| ≤ v x) :
    |f b| ≤ g b := by
  have lo : MonotoneOn (g + f) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := v + u) (convex_Icc a b)
    · intro x hx
      exact ((hg x hx).add (hf x hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact ((hg x (interior_subset hx)).add (hf x (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      change 0 ≤ v x + u x
      linarith [(abs_le.mp (hs x (interior_subset hx))).1]
  have hi : MonotoneOn (g - f) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := v - u) (convex_Icc a b)
    · intro x hx
      exact ((hg x hx).sub (hf x hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact ((hg x (interior_subset hx)).sub (hf x (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      change 0 ≤ v x - u x
      linarith [(abs_le.mp (hs x (interior_subset hx))).2]
  have hl := lo (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hh := hi (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  change g a + f a ≤ g b + f b at hl
  change g a - f a ≤ g b - f b at hh
  rw [abs_le] at h0 ⊢
  constructor <;> linarith

/-- Propagation from one measured interval per order. -/
theorem triangle {n r : ℕ} (f g u v : ℕ → ℝ → ℝ)
    (h0 : ∀ k, r < k → k ≤ n → ∀ x ∈ Icc ((k:ℝ)-1) k, |f k x| ≤ g k x)
    (hf : ∀ k, r < k → k < n → ∀ x ∈ Icc (k:ℝ) n, HasDerivAt (f k) (u k x) x)
    (hg : ∀ k, r < k → k < n → ∀ x ∈ Icc (k:ℝ) n, HasDerivAt (g k) (v k x) x)
    (step : ∀ k, r < k → k < n → ∀ x ∈ Icc (k:ℝ) n,
         |f (k+1) x| ≤ g (k+1) x → |u k x| ≤ v k x)
    (k : ℕ) (hk : k ≤ n) :
    r < k → ∀ x ∈ Icc ((k:ℝ)-1) n, |f k x| ≤ g k x := by
  refine Nat.decreasingInduction (n:=n) (motive:=fun j _ =>
    r < j → ∀ x ∈ Icc ((j:ℝ)-1) n, |f j x| ≤ g j x) ?_ ?_ hk
  · intro k hkn ih hr x hx
    by_cases h : x ≤ k
    · exact h0 k hr (by omega) x ⟨hx.1,h⟩
    have hle := le_of_not_ge h
    have sub : Icc (k:ℝ) x ⊆ Icc (k:ℝ) n := Icc_subset_Icc le_rfl hx.2
    apply derivative_comparison hle (f k) (g k) (u k) (v k)
    · exact fun z hz => hf k hr (by omega) z (sub hz)
    · exact fun z hz => hg k hr (by omega) z (sub hz)
    · exact h0 k hr (by omega) k ⟨by linarith,le_rfl⟩
    · intro z hz
      apply step k hr (by omega) z (sub hz)
      apply ih (by omega) z
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      exact sub hz
  · exact fun hn => h0 n hn le_rfl

theorem rate_comparison {q k c b l : ℝ} (hk : 2 ≤ k) (hq : k ≤ q)
    (hc : 0 < c) (hb : 0 < b) (hl : 3/(2*c*b) ≤ l) :
    (k+1)/(c*q*b) ≤ l := by
  have hp : 0 < q := by linarith
  refine le_trans ?_ hl
  field_simp
  linarith

theorem triangular_step {b v u g G d : ℝ} (hb : 0 < b)
    (hv : 0 ≤ v) (hf : |d| ≤ G) (hs : G*b=g)
    (hu : |u| ≤ v*|d|) {l : ℝ} (hr : v/b ≤ l) :
    |u| ≤ l*g := by
  have hg : 0 ≤ G := (abs_nonneg _).trans hf
  rw [div_le_iff₀ hb] at hr
  linarith only [hu, mul_le_mul_of_nonneg_left hf hv,
    mul_le_mul_of_nonneg_right hr hg, congrArg (fun z : ℝ => l*z) hs]

theorem moving_cancellation (a b s t : ℝ) :
    (a+b)*t-a*t+s=b*t+s := by ring

theorem order_floor {q m u : ℝ} (hm : m ≤ q) (hm' : q ≤ m+1)
    {r : ℝ} (h : u+r ≤ 0) (hq : 0 ≤ q) (hu : -2 ≤ u) :
    m*u+q*r ≤ 2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ u+2 by linarith),
    mul_nonpos_of_nonneg_of_nonpos hq h,hm']

theorem horizontal_slack {q b c : ℝ} (hq : 0 ≤ q)
    (hb : b+c ≤ -28/1000) : q*b+q*c ≤ -(28/1000)*q := by
  linarith only [mul_le_mul_of_nonneg_left hb hq]

theorem power_loss {s a b d p : ℝ} (ha : 0 ≤ a)
    (hp : a+1 ≤ d*p) (hs : 0 ≤ s) (h : b ≤ s+1) :
    a*b-d*s*p ≤ a-s := by
  linarith only [mul_le_mul_of_nonneg_left h ha, mul_le_mul_of_nonneg_right hp hs]

theorem absorb {B M C ε : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ M) (he : ε ≤ 1/2)
    (h : B ≤ ε*(M+B)+C*M) : B ≤ (1+2*C)*M := by
  linarith only [h, mul_le_mul_of_nonneg_right he (add_nonneg hm hb)]

theorem sparse_coefficient {k a q : ℝ} (hk : k ≠ 0) (ha : a ≠ 0) :
    4*q/(k*a)=4/k*(q/a) := by field_simp

theorem onset {x q t : ℝ} (hx : 1 ≤ x) (ht : t ≤ q*x/4+2) :
    2*t ≤ (q/2+4)*x := by nlinarith

theorem seed_rate {x q t : ℝ} (hx : 1 ≤ x) (hq : 0 < q)
    (ht : t ≤ q*x/4+2) (hp : 0 < t) :
    ((799/100)/(q/4+2))/x ≤ (799/100)/t := by
  have he : 0 < x := by linarith
  field_simp
  linarith

end UnifiedTheory.Audit.WilsonMovingDerivative
