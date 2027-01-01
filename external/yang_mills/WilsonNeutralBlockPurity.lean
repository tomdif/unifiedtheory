import Mathlib

/-! Scalar partition comparisons for the center-flux box calculation.
The sector decomposition and four-axis classification are in the
accompanying AllAxisPositiveCenterFluxFiltersForOnePhysicalWilsonBox note. -/

namespace WilsonNeutralBlockPurity

/-- At purity at least one half, adjoining positive sector weights below
the same Perron eigenvalue cannot improve the neutral block's purity. -/
theorem purity_le_neutral {a b c d : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a)
    (hc : 0 ≤ c) (hdc : d ≤ c)
    (hp : (a+c)^2 ≤ 2*(b+d)) :
    (b+d)/(a+c)^2 ≤ b/a^2 := by
  have ht : b+d ≤ a+c := add_le_add hba hdc
  have ha' : 0 < a := by linarith
  have hs : 0 < a+c := by linarith
  have hcap : a+c ≤ 2 := by
    by_contra! h
    nlinarith [mul_pos hs (sub_pos.mpr h)]
  have hdiff : 0 ≤ 2*b-a := by linarith
  apply (div_le_div_iff₀ (sq_pos_of_pos hs) (sq_pos_of_pos ha')).2
  nlinarith [mul_nonneg (mul_nonneg ha'.le hc) hdiff,
    mul_nonneg (by linarith : 0 ≤ b) (sq_nonneg c),
    mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hdc)]

/-- The three-edge star is the only possibly negative term in the
untwisted neutral Fourier coefficient. One substar already covers it. -/
theorem neutral_star_floor {empty substar rest star : ℝ}
    (hr : 0 ≤ rest) (hs : |star| ≤ substar) :
    empty ≤ empty + substar + rest + star := by
  linarith [neg_le_abs star]

#print axioms purity_le_neutral
#print axioms neutral_star_floor

end WilsonNeutralBlockPurity
