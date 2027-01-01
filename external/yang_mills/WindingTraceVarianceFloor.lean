import Mathlib

namespace YangMillsMassGap.WindingTraceVarianceFloor

private theorem product_le_squares {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hsmall : u^2 + v^2 + w^2 ≤ 3 / 4) :
    6 * (u*v*w) ≤ u^2 + v^2 + w^2 := by
  have hpair : u*v + v*w + w*u ≤ u^2 + v^2 + w^2 := by
    nlinarith only [sq_nonneg (u-v), sq_nonneg (v-w), sq_nonneg (w-u)]
  have hsum : u+v+w ≤ 3/2 := by
    by_contra! h
    nlinarith only [hsmall, hpair,
      mul_pos (show 0 < u+v+w-3/2 by linarith) (show 0 < u+v+w+3/2 by linarith)]
  have hprod : 9*(u*v*w) ≤ (u+v+w)*(u*v+v*w+w*u) := by
    nlinarith only [mul_nonneg hu (sq_nonneg (v-w)), mul_nonneg hv (sq_nonneg (w-u)),
      mul_nonneg hw (sq_nonneg (u-v))]
  have hbound := mul_le_mul hsum hpair
    (show 0 ≤ u*v+v*w+w*u by positivity) (show (0:ℝ) ≤ 3/2 by norm_num)
  linarith

/-- Scalar part of the winding variance bound. Here x, y and z are the
half traces of A, B and AB, and d is the half-trace defect of their commutator.
The Fricke identity is supplied explicitly. -/
theorem three_trace_floor {x y z d : ℝ} (hd : 0 ≤ d)
    (hFricke : 1-d/2 = x^2+y^2+z^2-2*x*y*z) :
    (3/4)*(1-d/2) ≤ x^2+y^2+z^2 := by
  by_cases hsmall : x^2+y^2+z^2 ≤ 3/4
  · have hs : |x|^2 + |y|^2 + |z|^2 ≤ 3/4 := by simpa only [sq_abs] using hsmall
    have hp := product_le_squares (abs_nonneg x) (abs_nonneg y) (abs_nonneg z) hs
    simp only [sq_abs, ← abs_mul] at hp
    nlinarith only [hp, neg_abs_le (x*y*z), hFricke]
  · linarith

/-- Fricke's trace identity in half-trace coordinates, with scale factors
included so the quaternion inputs need no normalization. -/
theorem fricke_identity (A B : Quaternion ℝ) :
    (Quaternion.normSq A * Quaternion.normSq B + (A*B*star A*star B).re)/2 =
      Quaternion.normSq B*A.re^2 + Quaternion.normSq A*B.re^2 +
      (A*B).re^2 - 2*A.re*B.re*(A*B).re := by
  simp only [Quaternion.normSq_def', Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- The pointwise variance price on actual SU(2) holonomies. -/
theorem unit_quaternion_winding_floor (a b : unitary (Quaternion ℝ)) :
    3/4*(1-(1-((↑(a*b*a⁻¹*b⁻¹) : Quaternion ℝ).re))/2) ≤
      (a : Quaternion ℝ).re^2 + (b : Quaternion ℝ).re^2 +
        ((a : Quaternion ℝ)*(b : Quaternion ℝ)).re^2 := by
  have hu (u : unitary (Quaternion ℝ)) : Quaternion.normSq (u : Quaternion ℝ) = 1 := by
    rw [Quaternion.normSq_def, u.property.2]
    rfl
  let c := a*b*a⁻¹*b⁻¹
  have hn := hu c
  rw [Quaternion.normSq_def'] at hn
  have hd : 0 ≤ 1-(c : Quaternion ℝ).re := by
    nlinarith only [hn, sq_nonneg (1-(c : Quaternion ℝ).re),
      sq_nonneg (c : Quaternion ℝ).imI, sq_nonneg (c : Quaternion ℝ).imJ,
      sq_nonneg (c : Quaternion ℝ).imK]
  apply three_trace_floor hd
  have hf := fricke_identity (a : Quaternion ℝ) (b : Quaternion ℝ)
  rw [hu a, hu b, one_mul, one_mul, one_mul] at hf
  change 1-(1-((a : Quaternion ℝ)*(b : Quaternion ℝ)*star (a : Quaternion ℝ)*
    star (b : Quaternion ℝ)).re)/2 = _
  linarith only [hf]

/-- The constant 3/4 is attained on a commuting SU(2) pair with angles π/3. -/
theorem commuting_equality :
    let x : ℝ := 1/2
    let y : ℝ := 1/2
    let z : ℝ := -(1/2)
    x^2+y^2+z^2-2*x*y*z = 1 ∧ x^2+y^2+z^2 = 3/4 := by norm_num

#print axioms three_trace_floor
#print axioms fricke_identity
#print axioms unit_quaternion_winding_floor
#print axioms commuting_equality

end YangMillsMassGap.WindingTraceVarianceFloor
