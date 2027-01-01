/-
  Finite steps for WILSON_MIDPOINT_WINDOWS.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonMidpointWindows
open Real Finset


theorem envelope_order {r u v : ℝ} (hr : r^2 ≤ u^2)
    (hu : 0 ≤ u) (hv : u ≤ v) : r ≤ v := by
  apply le_trans _ hv
  nlinarith

theorem trace_loss {a b c d : ℝ} (ha : a ≤ b) (hc : d ≤ c) :
    a-c ≤ b-d := by linarith

theorem lower_normalizer {x y z : ℝ} (hx : 0 < x) (hz : 1 ≤ z)
    (h : z ≤ y*x) : 1/x ≤ y := by
  exact (div_le_iff₀ hx).mpr (hz.trans h)

theorem recenter {a b d c e : ℝ} (h₁ : a ≤ b+d)
    (h₂ : b ≤ c+e) (h₃ : d ≤ c+e) : a ≤ 2*(c+e) := by linarith

theorem weighted_normalization {a b c u v : ℝ} (hb : 0 < b)
    (h : a ≤ u+(c/b)*b) (hc : c ≤ v) :
    a ≤ u+v := by
  rw [div_mul_cancel₀ c hb.ne'] at h
  linarith

theorem iid_loss {x j m : ℝ} (hx : x = 1-m) (hj : m = j) :
    x = 1-j := by linarith

theorem moment_ratio {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : p+q = p*q) : 1/p + 1/q = 1 := by
  field_simp
  linarith

theorem tail_exponent {t : ℝ} (ht : 0 < t) :
    -(1-t)+(1/t-1)*t^2 = -(1-t)^2 := by
  field_simp
  ring

theorem window_cost {v u b w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h : v ≤ u+b+w) : v-b ≤ u+w ∧ 0 ≤ u+w := by
  constructor <;> linarith

theorem entropy_modulus {d x y : ℝ} (h : d ≤ 4*(1+x+y)^2) : d ≤ 12*(1+x^2+y^2) := by
  nlinarith [sq_nonneg (1-x), sq_nonneg (1-y), sq_nonneg (x-y)]

end UnifiedTheory.Audit.WilsonMidpointWindows
