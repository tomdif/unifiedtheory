import Mathlib

/-! Scalar estimates for a segment in the projected quaternion disk
and the barrier separating two wells of the seven-link Wilson star. -/

namespace UnifiedTheory.Clay.YangMills.WilsonTwoLinkDiskGeometry

/-- The inverse disk metric along a chord, multiplied by the interpolation
weight, loses only one power of the distance to the chosen boundary point. -/
theorem weighted_chord_metric (τ D v z l : ℝ)
    (ht : 0 < τ) (ht₁ : τ ≤ 1) (hD : 0 < D) (hv : 0 ≤ v)
    (hchord : τ*v ≤ D) (hcs : z^2 ≤ (1-D)*v)
    (hproj : (2*τ*z)^2 ≤ D^2) (hl : D ≤ l^2) :
    (v+z^2/D)^2*τ^3 ≤ 2*l^2 := by
  let A := v+z^2/D
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hid : A*D = v*D+z^2 := by dsimp [A]; field_simp
  have ha : A*τ ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_right hD).mp
    calc
      A*τ*D = τ*(v*D+z^2) := by rw [← hid]; ring
      _ ≤ τ*v := mul_le_mul_of_nonneg_left (by linarith only [hcs]) ht.le
      _ ≤ 1*D := by simpa using hchord
  have hz : τ^2*z^2 ≤ D^2/4 := by nlinarith only [hproj]
  have htv : τ^2*v*D ≤ D^2 := calc
    τ^2*v*D = (τ*v)*(τ*D) := by ring
    _ ≤ D*(τ*D) := mul_le_mul_of_nonneg_right hchord (by positivity)
    _ ≤ D^2 := by nlinarith only [mul_le_mul_of_nonneg_right ht₁ (sq_nonneg D)]
  have hb : A*τ^2 ≤ 2*l^2 := by
    apply (mul_le_mul_iff_of_pos_right hD).mp
    calc
      A*τ^2*D = τ^2*v*D+τ^2*z^2 := by
        calc
          A*τ^2*D = τ^2*(A*D) := by ring
          _ = _ := by rw [hid]; ring
      _ ≤ 2*D^2 := by nlinarith only [hz, htv, sq_nonneg D]
      _ ≤ 2*l^2*D := by nlinarith only [mul_le_mul_of_nonneg_right hl hD.le]
  change A^2*τ^3 ≤ _
  calc
    A^2*τ^3 = (A*τ)*(A*τ^2) := by ring
    _ ≤ 1*(A*τ^2) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ 2*l^2 := by simpa using hb

/-- Quadratic upper envelope on the two opposing square-root fields. -/
theorem opposing_fields (x : ℝ) (hl : -1 ≤ x) (hr : x ≤ 1) :
    Real.sqrt (1+x) + Real.sqrt (1-x) ≤ 2-x^2/4 := by
  have ha := Real.sq_sqrt (show 0 ≤ 1+x by linarith)
  have hb := Real.sq_sqrt (show 0 ≤ 1-x by linarith)
  have hl' : 0 ≤ 1+x := by linarith
  have hr' : 0 ≤ 1-x := by linarith
  have hx : x^2 ≤ 1 := by nlinarith only [mul_nonneg hl' hr']
  have hp : (Real.sqrt (1+x)*Real.sqrt (1-x))^2 = 1-x^2 := by
    rw [mul_pow,ha,hb]
    ring
  have hprod : Real.sqrt (1+x)*Real.sqrt (1-x) ≤ 1-x^2/2 := by
    by_contra! h
    have hs := mul_self_lt_mul_self (by linarith : 0 ≤ 1-x^2/2) h
    nlinarith [hp, sq_nonneg (x^2)]
  by_contra! h
  have hs := mul_self_lt_mul_self (by linarith : 0 ≤ 2-x^2/4) h
  nlinarith [sq_nonneg (x^2)]

/-- The chord error of one axial leaf costs at most half its smaller
field strength. Written using the exact nonnegative shift to avoid
dividing on the null-field fiber. -/
theorem axial_chord_cost (A B x shift : ℝ) (hB : 0 ≤ B)
    (hBA : B ≤ A) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1)
    (hs : 0 ≤ shift) (hshift : 2*A*shift = B^2) :
    A+B*x ≤ Real.sqrt (A^2+B^2+2*A*B*x) ∧
    Real.sqrt (A^2+B^2+2*A*B*x) ≤ A+B*x+shift := by
  have hbase : 0 ≤ A+B*x := by nlinarith [mul_nonneg hB (show 0 ≤ 1+x by linarith)]
  have hx : x^2 ≤ 1 := by
    have := mul_nonneg (show 0 ≤ 1+x by linarith) (show 0 ≤ 1-x by linarith)
    nlinarith
  have hlo : (A+B*x)^2 ≤ A^2+B^2+2*A*B*x := by
    nlinarith only [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hx)]
  have hrad : 0 ≤ A^2+B^2+2*A*B*x := le_trans (sq_nonneg _) hlo
  have hhi : A^2+B^2+2*A*B*x ≤ (A+B*x+shift)^2 := by
    nlinarith only [sq_nonneg (B*x+shift), hshift]
  constructor
  · exact (Real.le_sqrt hbase hrad).2 hlo
  · exact (Real.sqrt_le_iff).2 ⟨by linarith, hhi⟩

/-- Combining the effective energy and the fast-sector gap on the two
orthogonal components of a unit vector. -/
theorem effective_gap_lower (effective fast energy retained erased : ℝ)
    (he : 0 < effective) (hf : 0 < fast) (hunit : retained+erased=1)
    (hp : effective*retained ≤ energy) (hq : fast*erased ≤ energy) :
    effective*fast/(effective+fast) ≤ energy := by
  apply (div_le_iff₀ (by positivity)).2
  have h₁ := mul_le_mul_of_nonneg_left hp hf.le
  have h₂ := mul_le_mul_of_nonneg_left hq he.le
  calc
    effective*fast = effective*fast*(retained+erased) := by rw [hunit]; ring
    _ ≤ energy*(effective+fast) := by linarith only [h₁,h₂]

end UnifiedTheory.Clay.YangMills.WilsonTwoLinkDiskGeometry
