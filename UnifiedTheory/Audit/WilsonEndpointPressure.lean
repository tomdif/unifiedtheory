/-
Finite calculations for WILSON_ENDPOINT_PRESSURE.md and
WILSON_LEGENDRE_PRESSURE.md.  In particular the sum below allows an
arbitrary number of cells.  Orthogonal projection, the complex
comparison, and estimates for the physical integral remain analytic.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonEndpointPressure

theorem transport_moment {p q F G A B v d : ℝ}
    (hp : v = p*F-q*G-d) :
    v - (p*A-q*B-d) = p*(F-A)-q*(G-B) := by rw [hp]; ring

theorem square_balance (F G A B : ℝ) :
    F^2-G^2-(A^2-B^2+2*A*(F-A)-2*B*(G-B)) =
      (F-A)^2-(G-B)^2 := by ring

theorem endpoint_pair {h a b E L s : ℝ} (hs : s*s=1)
    (hp : 2*h*a = E-s*L) (hn : 2*h*b = E+s*L) :
    h*(a+b) = E ∧ s*h*(b-a) = L := by
  constructor
  · linarith
  · linarith only [congrArg (fun y : ℝ => s*y) hp, congrArg (fun y : ℝ => s*y) hn,
      congrArg (fun y : ℝ => y*L) hs]

theorem jump_exact {z a oldE newE : ℝ} (hz : z ≠ 0)
    (h : oldE-newE=z*a) :
    z*a^2 = (oldE-newE)^2/z := by rw [h]; field_simp

theorem jump_budget {z a E F b c : ℝ} (hz : 0 < z)
    (h : E-F=z*a) (he : E^2 ≤ b) (hf : F^2 ≤ c) :
    z*a^2 ≤ 2*(b+c)/z := by
  rw [jump_exact hz.ne' h]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (E+F)]) hz.le

/-- Each entry includes its entering jump. No multiplier accumulates on
the residual mass over the preceding cells. -/
theorem balance_sum (D inc out jump : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, D (i+1) - D i = inc i - out i + jump i) :
    D n + ∑ i ∈ range n, out i =
      D 0 + ∑ i ∈ range n, (inc i + jump i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith only [h n (Nat.lt_succ_self n), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem balance_budget (D inc out jump : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, D (i+1) - D i = inc i - out i + jump i)
    (ho : ∀ i < n, 0 ≤ out i) (hd : 0 ≤ D n)
    {B : ℝ} (hb : D 0 + ∑ i ∈ range n, (inc i + jump i) ≤ B) :
    D n ≤ B ∧ ∑ i ∈ range n, out i ≤ B := by
  rw [← balance_sum D inc out jump n h] at hb
  have hs : 0 ≤ ∑ i ∈ range n, out i := by
    exact sum_nonneg fun i hi => ho i (mem_range.mp hi)
  constructor <;> linarith

theorem recurrence_corners {x a b z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ha : a+x ≤ 291/1000) (hb : b+x ≤ 971/1000) :
    a*z+x+b*(1-z) ≤ 971/1000 := by
  linarith only [mul_le_mul_of_nonneg_right ha hz,
    mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hz'), hz]

theorem recurrence_ratio {k : ℝ} (hk : 0 ≤ k) :
    (2*k+3)/(k+1) ≤ 3 := by
  rw [div_le_iff₀ (by linarith : 0 < k+1)]
  linarith

theorem overlap_estimate {F B C w y : ℝ}
    (h : |F-B| ≤ w) (h' : |B-C| ≤ y) : |F-C| ≤ w+y := by
  rw [abs_le] at h h' ⊢
  constructor <;> linarith

theorem point_estimate {F B w y : ℝ}
    (h : |F-B| ≤ w) (h' : |B| ≤ y) : F ≤ y+w := by
  linarith only [(le_abs_self _).trans h, (le_abs_self _).trans h']

theorem scaling_bounds {x q t σ : ℝ} (hx : 1 ≤ x) (hs : 0 < σ)
    (hl : (q+1)*x/σ ≤ t) (hu : t ≤ (q+1)*x/σ+2) :
    q*x ≤ σ*t-1 ∧ 2*t ≤ 2*((q+1)/σ+2)*x := by
  rw [div_le_iff₀ hs] at hl
  constructor
  · linarith
  · rw [mul_div_right_comm] at hu
    linarith

theorem strong_margins {first last : ℝ} (hf : first ≤ 150593028/10^9)
    (hl : last ≤ 21683458/10^9) :
    17976/10^6 < 16856961/10^8 - first ∧
    642/10^6 < 2232607/10^8 - last := by
  constructor <;> linarith

end UnifiedTheory.Audit.WilsonEndpointPressure

