import Mathlib

/-! Finite path reversal, the symmetric endpoint predictor, and the
single-mass spin-two polarization used in the accompanying notes. -/

namespace WilsonUnorderedWalls

variable {Ω : Type*} [Fintype Ω]

/-- Every reversal-invariant predictor pays the exact squared half-difference.
The weights may be unnormalized. -/
theorem reversal_prediction_cost (R : Equiv.Perm Ω) (w f g : Ω → ℝ)
    (hw : ∀ x, w (R x) = w x) (hg : ∀ x, g (R x) = g x) :
    ∑ x, w x * (f x - g x)^2 =
      (∑ x, w x * ((f x - f (R x))/2)^2) +
      ∑ x, w x * ((f x + f (R x))/2 - g x)^2 := by
  have h : ∑ x, w x * (f (R x) - g x)^2 = ∑ x, w x * (f x - g x)^2 := by
    calc
      _ = ∑ x, w (R x) * (f (R x) - g (R x))^2 := by simp only [hw, hg]
      _ = _ := Equiv.sum_comp R (fun x => w x * (f x - g x)^2)
  have hsq :
      (∑ x, w x * (f x - g x)^2) + (∑ x, w x * (f (R x) - g x)^2) =
        2 * ((∑ x, w x * ((f x - f (R x))/2)^2) +
          ∑ x, w x * ((f x + f (R x))/2 - g x)^2) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  linarith only [h, hsq]

/-- Optimizing the additive endpoint predictor leaves this scalar residual.
Here t is the collar multiplier and u the mark-to-mark multiplier. -/
theorem even_prediction_residual {t u : ℝ} (hu : 0 ≤ u) :
    (1+u)/2 - (t*(1+u))^2/(2*(1+t^2*u)) =
      (1+u)*(1-t^2)/(2*(1+t^2*u)) := by
  have hd : 0 < 1+t^2*u := by positivity
  field_simp
  ring

/-- The first m geometric weights lose relative weight under any increased
spectral multiplier. This controls collar errors on later preparations. -/
theorem initial_geometric_weight {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (m k : ℕ) :
    (∑ i ∈ Finset.range m, y^i) * (∑ j ∈ Finset.range k, x^(m+j)) ≤
    (∑ i ∈ Finset.range m, x^i) * (∑ j ∈ Finset.range k, y^(m+j)) := by
  have hy := hx.trans hxy
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i hi
  have hij : i ≤ m+j := by have := Finset.mem_range.mp hi; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  rw [hd, pow_add, pow_add]
  calc
    y^i * (x^i * x^d) = (x^i * y^i) * x^d := by ring
    _ ≤ (x^i * y^i) * y^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy d) (by positivity)
    _ = _ := by ring

/-- With E'=1 and r'=E/r, forming E*w'-7*w cancels both upper powers. -/
theorem shear_shell_dilation {E r m : ℝ} (hm : m ≠ 0) (h : E^2=r^2+m^2) :
    E * (4*E*r^3 + 8*E*r^5/(5*m^2)) -
        7 * ((4/5)*r^5 + (8/35)*r^7/m^2) = 4*m^2*r^3 := by
  field_simp
  nlinarith only [congrArg (fun v : ℝ => v * r^3 * m^2) h,
    congrArg (fun v : ℝ => v * r^5) h]

/-- Full-path Hellinger distances with and without the sign mark combine
to give exactly the squared difference of the two original readings. -/
theorem sign_mark_square (u v : ℝ) :
    2*((max u 0-max v 0)^2 + (max (-u) 0-max (-v) 0)^2) -
      (|u|-|v|)^2 = (u-v)^2 := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
    simp [abs_of_nonneg, abs_of_nonpos, *] <;> ring

/-- The bounded endpoint statistic's second-moment estimate, before
dividing by the squared difference of the signed densities. -/
theorem signed_density_weight (u v : ℝ) :
    (u-v)^2 * (u^2+v^2) ≤ 2*(u*|u|-v*|v|)^2 := by
  have same (h : 0 ≤ u*v) : (u-v)^2*(u^2+v^2) ≤ 2*(u^2-v^2)^2 := by
    have hpos : 0 ≤ u^2+v^2+4*(u*v) := by positivity
    nlinarith only [mul_nonneg (sq_nonneg (u-v)) hpos]
  have opposite : (u-v)^2*(u^2+v^2) ≤ 2*(u^2+v^2)^2 := by
    nlinarith only [mul_nonneg (add_nonneg (sq_nonneg u) (sq_nonneg v)) (sq_nonneg (u+v))]
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv]
    nlinarith only [same (mul_nonneg hu hv)]
  · rw [abs_of_nonneg hu, abs_of_nonpos hv]
    nlinarith only [opposite]
  · rw [abs_of_nonpos hu, abs_of_nonneg hv]
    nlinarith only [opposite]
  · rw [abs_of_nonpos hu, abs_of_nonpos hv]
    nlinarith only [same (mul_nonneg_of_nonpos_of_nonpos hu hv)]

end WilsonUnorderedWalls
