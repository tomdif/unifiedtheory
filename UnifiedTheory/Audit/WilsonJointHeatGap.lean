import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Finite algebra for the two-collar pressure comparison, localized diffusion,
and ordered heat bath. The analytic, probabilistic and geometric hypotheses
are inputs. No uniform mixing of the refining theories is asserted.
-/

namespace UnifiedTheory.Audit.WilsonJointHeatGap

theorem reverse_cycle (a b : ℝ) :
    a^2 + b^2 - 2 * (a*b) = (a-b)^2 := by ring

theorem fourth_cycle {ι : Type} [Fintype ι] (a b : ι → ℝ)
    (same : (∑ i, a i ^ 2) = ∑ i, b i ^ 2) :
    (∑ i, a i * b i) ≤ ∑ i, a i ^ 2 := by
  have h : (∑ i, 2*(a i*b i)) ≤ ∑ i, (a i^2+b i^2) := by
    apply Finset.sum_le_sum
    intro i _
    linarith [sq_nonneg (a i - b i)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← same] at h
  linarith

theorem pair_bound (z₂ z₄ d ℓ : ℝ)
    (h : 2*z₂+4*ℓ ≤ z₄) (ha : -2*ℓ ≤ d) :
    2*z₂-z₄ ≤ 2*d := by linarith

theorem action_cancellation (z₂ z₄ a₂ a₄ d e u v : ℝ)
    (h : 2*a₂-a₄ ≤ 2*e) (hd : e ≤ d+u+a₂-z₂)
    (hp : a₄-z₄ ≤ v) : 2*z₂-z₄ ≤ 2*d+2*u+v := by
  linarith

theorem force_separation (n r : ℝ) : (n-r)-(2*r-1)=n-3*r+1 := by
  ring

theorem mixed_sign (f₀₀ f₁₀ f₀₁ f₁₁ : ℝ) :
    (f₁₁-f₀₁)-(f₁₀-f₀₀)=f₀₀+f₁₁-f₀₁-f₁₀ := by ring

theorem drift_cost (x v : ℝ) : -v^2+x*v ≤ x^2/4 := by
  linarith [sq_nonneg (x-2*v)]

theorem flow_duality (p q a d b w g u : ℝ)
    (hp : 0 < p) (hq : 0 < q)
    (h₁ : g ≤ p*a+(p/4)*u) (h₂ : q*a ≤ d+b)
    (h₃ : p*b ≤ q*w) :
    q*(g-w) ≤ p*d+q*(p/4)*u := by
  have x := mul_le_mul_of_nonneg_left h₁ hq.le
  have y := mul_le_mul_of_nonneg_left h₂ hp.le
  linarith

theorem scalar_return (g a c w u : ℝ)
    (h : g ≤ 2*a+u/2) (hc : 2*a ≤ c+w) :
    g-w ≤ c+u/2 := by linarith

theorem time_balance (M lam t R : ℝ)
    (h : (M+lam)*t=R) : 2*M*t-2*R = -2*lam*t := by
  linarith

theorem area_decay (z d₀ d e u a b : ℝ)
    (h : z ≤ 2*d+a) (hd : d ≤ 2*e*d₀+u/2) (hu : u ≤ b*e) :
    z ≤ (4*d₀+b)*e+a := by linarith

theorem binary_pinsker_constant (p : ℝ) :
    4*p*(1-p) ≤ 1 := by
  linarith [sq_nonneg (2*p-1)]

theorem conditional_shift (c x y d : ℝ)
    (hx : 0 ≤ x) (hy : x ≤ c*y) (hd : 2*y^2 ≤ d) :
    2*x^2 ≤ c^2*d := by
  have hu := mul_nonneg (sub_nonneg.mpr hy) (add_nonneg (hx.trans hy) hx)
  have hv := mul_le_mul_of_nonneg_left hd (sq_nonneg c)
  linarith

theorem sweep_contraction (m lam d e i b : ℝ)
    (hs : 2*i ≤ m*(d-e)) (hl : 2*lam*(e-b) ≤ i) :
    (m+4*lam)*e ≤ m*d+4*lam*b := by
  linarith

theorem sweep_iteration (u : ℕ → ℝ) (b k : ℝ) (hk : 0 ≤ k)
    (h : ∀ j : ℕ, u (j+1) ≤ k*u j+(1-k)*b) (n : ℕ) :
    u n ≤ k^n*u 0+(1-k^n)*b := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    have h₁ := mul_le_mul_of_nonneg_left ih hk
    linarith [h j]

theorem sweep_geometry (r j k s : ℝ) (hr : 0 ≤ r) (hj : j ≤ k)
    (hs : 2*k*r < s) : 2*((j-1)*r)+r < s := by
  have h := mul_le_mul_of_nonneg_right hj hr
  linarith

theorem loop_count (b : ℝ) : 6*3*(2*b) = 36*b := by ring

end UnifiedTheory.Audit.WilsonJointHeatGap
