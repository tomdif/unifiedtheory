import WilsonCrossRatio

/-! A bound on the four-entry ratio from just a range for the interaction.
The endpoint energies cancel, and no lower bound on an atom is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix

def contrast (a : ℝ) := (Real.exp a - 1) / (Real.exp a + 1)

theorem contrast_nonneg {a : ℝ} (h : 0 ≤ a) : 0 ≤ contrast a :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr h)) (by positivity)

theorem contrast_lt (a : ℝ) : contrast a < 1 :=
  (div_lt_one (by positivity : 0 < Real.exp a + 1)).mpr (by linarith)

theorem contrast_le {a : ℝ} (h : 0 ≤ a) : contrast a ≤ a/2 := by
  have t := Real.le_log_one_add_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr h))
  rw [show 1 + (Real.exp a - 1) = Real.exp a by ring, Real.log_exp,
    show Real.exp a - 1 + 2 = Real.exp a + 1 by ring, mul_div_assoc] at t
  unfold contrast
  linarith only [t]

theorem contrast_half {a x y : ℝ} (h : x ≤ Real.exp a * y) :
    x - y ≤ contrast a * (x + y) := by
  unfold contrast
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < Real.exp a + 1)).mpr
  linarith only [h]

variable {I U : Type} [Fintype U]
variable (v : I → ℝ) (w : U → ℝ) (c : I → I → U → ℝ) (β : ℝ)

def localKernel := Matrix.of fun i x =>
  v i * v x * ∑ g, w g * Real.exp (-β * c i x g)

theorem local_compare {b : ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ g, 0 < w g)
    (hc : ∀ i x g, 0 ≤ c i x g ∧ c i x g ≤ b) (i j x y : I) :
    localKernel v w c β i x * localKernel v w c β j y ≤
    Real.exp (2*b*|β|) * (localKernel v w c β i y * localKernel v w c β j x) := by
  let f (i x : I) (g : U) := v i * v x * (w g * Real.exp (-β * c i x g))
  have he (i x : I) : localKernel v w c β i x = ∑ g, f i x g := by
    simp only [localKernel, of_apply, Finset.mul_sum, f]
  rw [he, he, he, he, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  have hx : -β * c i x g + -β * c j y l ≤ 2*b*|β| + (-β * c i y g + -β * c j x l) := by
    have ha : |c i y g + c j x l - c i x g - c j y l| ≤ 2*b := by
      obtain ⟨h1,h2⟩ := hc i y g
      obtain ⟨h3,h4⟩ := hc j x l
      obtain ⟨h5,h6⟩ := hc i x g
      obtain ⟨h7,h8⟩ := hc j y l
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ht := (le_abs_self ((c i y g + c j x l - c i x g - c j y l)*β)).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right ha (abs_nonneg β)))
    linarith only [ht]
  have hpos := mul_pos (mul_pos (mul_pos (hv i) (hv x)) (hw g))
    (mul_pos (mul_pos (hv j) (hv y)) (hw l))
  have hl := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hpos.le
  simp only [Real.exp_add] at hl
  unfold f
  convert hl using 1 <;> ring

theorem local_cross {b : ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ g, 0 < w g)
    (hc : ∀ i x g, 0 ≤ c i x g ∧ c i x g ≤ b) :
    CrossBound (localKernel v w c β) (contrast (2*b*|β|)) := by
  intro i j x y
  exact abs_le.mpr ⟨by linarith only [contrast_half (local_compare v w c β hv hw hc i j y x)],
    contrast_half (local_compare v w c β hv hw hc i j x y)⟩

end UnifiedTheory.Clay.YangMills.WilsonBox
end
