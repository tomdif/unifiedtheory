/-
Finite contact from a pair of measurements. The hypotheses on the
principal square root and the absolute complex error are analytic inputs.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.ContactReadout

theorem invert {w u : ℂ} (h : u*(1-w)=1+w) (ne : u+1≠0) :
    (u-1)/(u+1)=w := by
  rw [div_eq_iff ne]
  calc
    _ = u-(1+w)+w := by ring
    _ = u-(u*(1-w))+w := by rw [h]
    _ = _ := by ring

theorem perturb (u a : ℂ) :
    (a*u-1)*(u+1)-(u-1)*(a*u+1)=2*u*(a-1) := by ring

theorem tolerance {e : ℝ} (h : 0 ≤ e) (h' : e ≤ 1/1000) :
    0 ≤ 4*e/(1-e) ∧ 4*e/(1-e)<1/200 := by
  have hp : 0<1-e := by linarith
  exact ⟨div_nonneg (by linarith) hp.le,(div_lt_iff₀ hp).2 (by linarith)⟩

def W (n : ℝ) (r : ℝ) := (n+1)^2*r^2-n^2

theorem low {r : ℝ} (hl : 0≤r) (hu : r≤8/100) : W 1 r ≤ -(1/20) := by
  unfold W
  nlinarith

theorem middle {r : ℝ} (hl : 513/1000≤r) (hu : r≤638/1000) :
    1/20 ≤ W 1 r ∧ W 2 r ≤ -(1/20) := by
  unfold W
  constructor <;> nlinarith

theorem upper {r : ℝ} (hl : 697/1000≤r) (hu : r≤714/1000) :
    1/20 ≤ W 2 r ∧ W 3 r ≤ -(1/20) := by
  unfold W
  constructor <;> nlinarith

theorem separated {r n : ℝ} (hn : 1≤n) (h : -(1/20) ≤ W (n+1) r) :
    1/20 < W n r := by
  unfold W at *
  by_contra! hle
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg (n+1))
  have h₂ := mul_le_mul_of_nonneg_left hle (sq_nonneg (n+2))
  nlinarith only [h₁,h₂,hn,sq_nonneg n]

theorem sum_of_weights (s t : ℝ) : (1-s)+(s-t)+t=1 := by ring

theorem two_dark_points (v : ℂ) :
    ((1/2:ℂ)*v+(1/2:ℂ)*(-v))=0 := by ring

theorem loss (q : ℝ) (s : ℕ) :
    (q^s-q^(s+1))^2=(1-q)^2*q^(2*s) := by
  rw [pow_succ,mul_comm 2 s,pow_mul]
  ring

theorem depth_shift {q L x b : ℝ} (hx : 0<x) (h : b=L^2/x) :
    L^2*((1-q)^2/2)*(2/5)/x=(1-q)^2*b/5 := by
  rw [h]
  field_simp

end UnifiedTheory.Audit.ContactReadout
