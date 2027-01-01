import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The inverse clock-profile calculation after the two high-frequency coefficients
have been obtained. The coefficient identities are inputs; the conserved quantity,
its selected value, and the pole location are consequences. -/

set_option autoImplicit false

namespace UnifiedTheory.Audit.GowdyClockProfileRigidity
open Set

variable {I : Set ℝ} {x p a : ℝ → ℝ} {B D : ℝ}

/-- The first vanishing coefficient yields a conserved quantity on an interval. -/
theorem first_integral (ho : IsOpen I) (hc : IsPreconnected I)
    (hx : ∀ t ∈ I, HasDerivAt x (p t) t)
    (hp : ∀ t ∈ I, HasDerivAt p (a t) t)
    (h₁ : ∀ t ∈ I, (a t - 3 * (B - 1) * (x t)^2) / 4 = 0) :
    ∃ C : ℝ, ∀ t ∈ I, (p t)^2 - 2*(B-1)*(x t)^3 = C := by
  let F := fun t => (p t)^2 - 2*(B-1)*(x t)^3
  have hf : ∀ t ∈ I, HasDerivAt F 0 t := by
    intro t ht
    have ha : a t = 3*(B-1)*(x t)^2 := by linarith [h₁ t ht]
    convert ((hp t ht).pow 2).sub (((hx t ht).pow 3).const_mul (2*(B-1))) using 1
    simp [ha]
    ring
  exact ho.exists_is_const_of_deriv_eq_zero hc
    (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hf t ht).deriv)

/-- On a nonempty open interval positive acceleration forces a nonzero velocity somewhere. -/
private theorem exists_moving_point (ho : IsOpen I) (hn : I.Nonempty) (hB : 1 < B)
    (hpos : ∀ t ∈ I, 0 < x t) (hp : ∀ t ∈ I, HasDerivAt p (a t) t)
    (h₁ : ∀ t ∈ I, (a t - 3 * (B - 1) * (x t)^2) / 4 = 0) :
    ∃ t ∈ I, p t ≠ 0 := by
  by_contra! hz
  have he : I.EqOn p (fun _ => 0) := fun t ht => hz t ht
  obtain ⟨t, ht⟩ := hn
  have hd := he.deriv ho ht
  rw [(hp t ht).deriv, deriv_const] at hd
  have hacc : 0 < 3 * (B-1) * (x t)^2 := by
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hB)) (pow_pos (hpos t ht) 2)
  linarith [h₁ t ht]

/-- Both coefficients force the zero first-integral constant and the sixth moment. -/
theorem selected_integral_and_moment (ho : IsOpen I) (hc : IsPreconnected I)
    (hn : I.Nonempty) (hB : 1 < B) (hpos : ∀ t ∈ I, 0 < x t)
    (hx : ∀ t ∈ I, HasDerivAt x (p t) t)
    (hp : ∀ t ∈ I, HasDerivAt p (a t) t)
    (h₁ : ∀ t ∈ I, (a t - 3 * (B - 1) * (x t)^2) / 4 = 0)
    (h₂ : ∀ t ∈ I, (4-9*B+5*D)*(x t)^3/8 + (1-6*B)*(p t)^2/16
                        + (1-3*B)*x t*a t/8 = 0) :
    D = 3*B^2 - 2*B ∧ ∀ t ∈ I, (p t)^2 = 2*(B-1)*(x t)^3 := by
  obtain ⟨C, hC⟩ := first_integral ho hc hx hp h₁
  let A := 10*(D+2*B-3*B^2)
  have hlin : I.EqOn (fun t => A*(x t)^3) (fun _ => -(1-6*B)*C) := by
    intro t ht
    dsimp [A]
    linear_combination 16 * h₂ t ht - (1-6*B) * hC t ht - 8*(1-3*B)*x t * h₁ t ht
  obtain ⟨t, ht, hm⟩ := exists_moving_point ho hn hB hpos hp h₁
  have hd := hlin.deriv ho ht
  change deriv (fun y => A*(x^3) y) t = deriv (fun _ : ℝ => -(1-6*B)*C) t at hd
  rw [(((hx t ht).pow 3).const_mul A).deriv, deriv_const] at hd
  have hA : A = 0 := by
    simpa [mul_eq_zero, hm, (hpos t ht).ne'] using hd
  have hD : D = 3*B^2 - 2*B := by dsimp [A] at hA; linarith
  have htz := hlin ht
  change A*(x t)^3 = -(1-6*B)*C at htz
  rw [hA, zero_mul] at htz
  have hfac : -(1-6*B) ≠ 0 := by linarith
  have hz : C = 0 := (mul_eq_zero.mp htz.symm).resolve_left hfac
  exact ⟨hD, fun s hs => by linarith [hC s hs]⟩

/-- Integrating the derivative of the ratio x/p locates the single pole,
including either time orientation. The pole is outside the clock interval. -/
theorem inverse_square_profile (ho : IsOpen I) (hc : IsPreconnected I)
    (hn : I.Nonempty) (hB : 1 < B) (hpos : ∀ t ∈ I, 0 < x t)
    (hx : ∀ t ∈ I, HasDerivAt x (p t) t)
    (hp : ∀ t ∈ I, HasDerivAt p (a t) t)
    (h₁ : ∀ t ∈ I, (a t - 3 * (B - 1) * (x t)^2) / 4 = 0)
    (h₂ : ∀ t ∈ I, (4-9*B+5*D)*(x t)^3/8 + (1-6*B)*(p t)^2/16
                        + (1-3*B)*x t*a t/8 = 0) :
    D = 3*B^2 - 2*B ∧ ∃ t₀ : ℝ, t₀ ∉ I ∧
      ∀ t ∈ I, x t = 2 / ((B-1)*(t-t₀)^2) := by
  obtain ⟨hD, hkin⟩ := selected_integral_and_moment ho hc hn hB hpos hx hp h₁ h₂
  have hv : ∀ t ∈ I, p t ≠ 0 := by
    intro t ht hz
    have h := hkin t ht
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at h
    have : 0 < 2*(B-1)*(x t)^3 :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hB)) (pow_pos (hpos t ht) 3)
    linarith
  let F := fun t => t + 2 * (x t / p t)
  have hf : ∀ t ∈ I, HasDerivAt F 0 t := by
    intro t ht
    have ha : a t = 3*(B-1)*(x t)^2 := by linarith [h₁ t ht]
    convert (hasDerivAt_id t).add (((hx t ht).div (hp t ht) (hv t ht)).const_mul 2) using 1
    field_simp [hv t ht]
    nlinarith [hkin t ht, congrArg (x t * ·) ha]
  obtain ⟨t₀, hF⟩ := ho.exists_is_const_of_deriv_eq_zero hc
    (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hf t ht).deriv)
  have hloc (t : ℝ) (ht : t ∈ I) : (t-t₀)*p t = -2*x t := by
    have h := hF t ht
    change t + 2 * (x t / p t) = t₀ at h
    field_simp [hv t ht] at h
    linarith
  refine ⟨hD, t₀, ?_, ?_⟩
  · intro ht
    have := hloc t₀ ht
    simp at this
    linarith [hpos t₀ ht]
  · intro t ht
    have h := congrArg (fun r : ℝ => r^2) (hloc t ht)
    change ((t-t₀)*p t)^2 = (-2*x t)^2 at h
    rw [mul_pow, hkin t ht] at h
    have hpole : t-t₀ ≠ 0 := by
      intro hzero
      have hcoord := hloc t ht
      rw [hzero, zero_mul] at hcoord
      linarith [hpos t ht]
    apply (eq_div_iff (mul_ne_zero (by linarith) (pow_ne_zero 2 hpole))).2
    have heq : (x t)^2 * (x t * ((B-1)*(t-t₀)^2) - 2) = 0 := by
      linear_combination h/2
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (pow_ne_zero 2 (hpos t ht).ne'))

/-- The pole formula above gives a single signed affine reciprocal square root
on the whole interval, with the squared slope fixed by the fourth moment. -/
theorem affine_reciprocal_sqrt (hc : IsPreconnected I) (hn : I.Nonempty) (hB : 1 < B)
    {t₀ : ℝ} (hout : t₀ ∉ I)
    (hprofile : ∀ t ∈ I, x t = 2 / ((B-1)*(t-t₀)^2)) :
    ∃ m : ℝ, m^2 = (B-1)/2 ∧ ∀ t ∈ I, 1/Real.sqrt (x t) = m*(t-t₀) := by
  let k := Real.sqrt (B-1) / Real.sqrt 2
  have hk : k^2 = (B-1)/2 := by
    dsimp [k]
    rw [div_pow, Real.sq_sqrt (sub_pos.mpr hB).le, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hh (t : ℝ) (ht : t ∈ I) : 1/Real.sqrt (x t) = k*|t-t₀| := by
    rw [hprofile t ht, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_mul (sub_pos.mpr hB).le, Real.sqrt_sq_eq_abs, one_div_div]
    dsimp [k]
    ring
  obtain ⟨r, hr⟩ := hn
  by_cases h : r < t₀
  · refine ⟨-k, by simpa using hk, ?_⟩
    intro t ht
    have hside : t < t₀ := by
      by_contra! hother
      exact hout (hc.Icc_subset hr ht ⟨h.le, hother⟩)
    rw [hh t ht, abs_of_neg (sub_neg.mpr hside)]
    ring
  · refine ⟨k, hk, ?_⟩
    intro t ht
    have hside : t₀ ≤ t := by
      by_contra! hother
      exact hout (hc.Icc_subset ht hr ⟨hother.le, le_of_not_gt h⟩)
    rw [hh t ht, abs_of_nonneg (sub_nonneg.mpr hside)]

end UnifiedTheory.Audit.GowdyClockProfileRigidity
