/-
Finite inequalities for WILSON_ROUGH_BOUNDARY.md.
Operator comparison, differentiating in the tilt and Arb computations are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonRoughBoundary

theorem single_link {u p n b c a v m d : ℝ}
    (hp : p ≤ (1-u)*b+u*c) (hm : 0 < m)
    (h₁ : a*n ≤ m*(1-u)*(1-b)) (h₂ : m*u*(c-1) ≤ v*(d-n)) :
    (a*n-v*(d-n))/m ≤ 1-p := by
  rw [div_le_iff₀ hm]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hp hm.le]

theorem prices {r u : ℝ} (hr : 1 < r) (hu : 0 < u) (hu' : u < 1) :
    u*(r-1) / ((1-u)*(1-1/r)+u*(r-1)) = u*r/(1-u+u*r) := by
  have hr' : 0 < r := by linarith
  have h : 0 < 1-u := by linarith
  have h' : 0 < 1-1/r := sub_pos.mpr ((div_lt_one hr').mpr hr)
  have h'' : 0 < r-1 := by linarith
  field_simp

theorem excluded_price {a v z m : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hz : z ≤ m) :
    a*z-v*(m-z) ≤ a*m := by
  nlinarith only [mul_le_mul_of_nonneg_left hz ha,mul_le_mul_of_nonneg_left hz hv]

theorem counted {a v P Z M m : ℝ} (hm : 0 < m) :
    (4*(a*Z-v*(P-Z))-a*M)/m =
      4*((a+v)*((Z-M/4)/m)-v*((P-M/4)/m)) := by
  field_simp
  ring

theorem chord_sum {ι : Type*} (s : Finset ι) (n p : ι → ℝ) (a v : ℝ)
    {P Z : ℝ} (hp : ∑ j ∈ s, p j = 4*P) (hz : ∑ j ∈ s, n j = 4*Z) :
    ∑ j ∈ s, (a*n j-v*(p j-n j)) = 4*(a*Z-v*(P-Z)) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hp, hz]
  ring

theorem tilt_slope {a v x N : ℝ} (h : 0 < a+v) :
    (a+v)*(x-v/(a+v)*N)=(a+v)*x-v*N := by
  field_simp

theorem weight_cancellation (B J e q : ℝ) :
    (12-q*J)*B-12*e=12*(B-e)-q*J*B := by ring

theorem target_price {B J e q G α w : ℝ}
    (ha : 0 < α) (hb : B ≤ G) (hq : 0 ≤ q) (hc : 0 < 12-q*J)
    (hw : w ≤ 1+α*J*G)
    (h : α*((12-q*J)*B-12*e)=q) :
    q*w ≤ 12*α*(G-e) := by
  have h₁ := mul_le_mul_of_nonneg_left hw hq
  have h₂ := mul_nonneg (mul_pos ha hc).le (sub_nonneg.mpr hb)
  linarith only [h,h₁,h₂]

theorem bounded_loss {a g g₀ e w : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hg₀ : g₀ ≤ e) (he : 0 ≤ e) (hw : 1 ≤ w) :
    -(12*e*a) ≤ 12*a*(g-g₀)/w := by
  have h : 0 < w := by linarith
  rw [le_div_iff₀ h]
  linarith only [mul_nonneg (mul_nonneg ha he) (sub_nonneg.mpr hw),
    mul_nonneg ha hg,mul_le_mul_of_nonneg_left hg₀ ha]

theorem input_efficiency {a h : ℝ} : max (2*h*a-h^2) 0 ≤ a^2 := by
  apply max_le
  · nlinarith only [sq_nonneg (a-h)]
  · exact sq_nonneg _

theorem negative_coefficient {c g X : ℝ} (hg : g ≤ 1) (hx : 0 ≤ X) :
    c*X - max c 0*((1-g)*X) ≤ c*g*X := by
  have h := mul_le_mul_of_nonneg_right (le_max_left c 0)
    (mul_nonneg (sub_nonneg.mpr hg) hx)
  linarith only [h]

theorem reserve {ι : Type*} (s : Finset ι) (a b c : ι → ℝ)
    (h : ∀ i ∈ s, c i ≤ (a i-b i)^2)
    {D A : ℝ} (ha : ∑ i ∈ s, (a i)^2 = D)
    (hb : ∑ i ∈ s, (b i)^2 = D) (hc : ∑ i ∈ s, a i*b i = A)
    (hd : 0 < D) :
    (∑ i ∈ s, c i)/(2*D) ≤ 1-A/D := by
  have hh : ∑ i ∈ s, c i ≤ D+D-2*A := by
    calc
      _ ≤ ∑ i ∈ s, ((a i)^2+(b i)^2-2*(a i*b i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        linarith only [h i hi]
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
                    ← Finset.mul_sum, ha, hb, hc]
  field_simp
  linarith

theorem settle {E X R M p l₀ l s e : ℝ}
    (h₂ : s*l*E-p ≤ X)
    (h₃ : p ≤ e/2*E+M) (h₄ : M-s*l₀*E ≤ R) :
    (s*(l-l₀)-e/2)*E ≤ X+R := by
  linarith only [h₂,h₃,h₄]

end UnifiedTheory.Audit.WilsonRoughBoundary
