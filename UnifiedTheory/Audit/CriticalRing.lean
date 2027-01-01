/-
Real scalar identities used in the centered one-ring calculation.
The integral, Schrödinger form and heat estimates are written proofs.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.CriticalRing

theorem hop_quadratic {a b c d u v : ℝ} (h : u^2+v^2=1) :
    (c-(u*a-v*b))^2+(d-(u*b+v*a))^2 - ((c-a)^2+(d-b)^2) =
    (1-u)*(a^2+b^2+c^2+d^2-((c-a)^2+(d-b)^2))+2*v*(b*c-a*d) := by
  linarith only [congrArg (fun t => t*(a^2+b^2)) h]

theorem local_current (a b c d : ℝ) :
    (b*c-a*d)^2+ (a*(c-a)+b*(d-b))^2 =
    (a^2+b^2)*((c-a)^2+(d-b)^2) := by ring

theorem absorption {a b t : ℝ} (ht : 0<t) :
    2*a*b ≤ t*a^2+b^2/t := by
  rw [← sub_le_iff_le_add',le_div_iff₀ ht]
  nlinarith only [sq_nonneg (t*a-b)]

theorem bend_variance {k z₃ z₄ c i : ℝ}
    (hk : k^2 = 1/2) (h₃ : z₃=104) (h₄ : z₄=1008)
    (hD : 2*k*c = (1+k^2)*z₄-z₃) (hI : c=8*k*i) :
    i/(2*z₃) = 11/13 := by
  rw [hI,hk,h₃,h₄] at hD
  have hi : i=176 := by
    linarith only [hD,congrArg (fun t => 16*t*i) hk]
  rw [hi,h₃]
  norm_num

theorem frequency_shift {j G L : ℝ} (hj : 0<j) (hg : 0<G) :
    L^2*(j/(2*G)*(11/26))/j/2 = 11/104*L^2/G := by
  field_simp
  ring

theorem critical_clock {x G L c : ℝ} (hx : 0<x) (hc : 0<c) (hL : 0<L)
    (h : G=c*L^2/x) : 11/104*L^2/(G*x)=11/(104*c) := by
  rw [h]
  field_simp

theorem retained_mass {g t : ℝ} (ht : 0<t) :
    g^2/2 < g^2/2+11/104*t := by
  exact lt_add_of_pos_right _ (by positivity)

theorem tilted_average {a b m l h : ℝ} (hm : 0<m)
    (ha : l*m ≤ a) (hb : a ≤ h*m) (ht : b=a/m) : l ≤ b ∧ b ≤ h := by
  rw [ht]
  exact ⟨(le_div_iff₀ hm).2 ha,(div_le_iff₀ hm).2 hb⟩

end UnifiedTheory.Audit.CriticalRing
