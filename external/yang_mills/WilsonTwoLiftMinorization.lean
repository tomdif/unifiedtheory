import Mathlib

/-! Real-variable estimates for the two lifts of an oriented adjoint Wilson
plaquette. The geometric fiber maps and conditional Haar disintegration are
described separately in UniformAdjointWilsonPlaquetteMinorizationOnPhysicalLines. -/

namespace WilsonTwoLiftMinorization

open Real

/-- With target angle θ = π/2 − 4v, the two edge angles are π/8 − v and
π/8 + v. This is the imbalance between their two probabilities. -/
noncomputable def imbalance (v : ℝ) : ℝ :=
  cos (π / 8) * sin v / (sin (π / 8) * cos v)

private theorem fourAngle (v : ℝ) :
    sin (4 * v) = 4 * sin v * cos v * cos (2 * v) := by
  rw [show 4 * v = 2 * (2 * v) by ring, sin_two_mul, sin_two_mul]
  ring

/-- The tilt of the two probabilities is at most the cosine of the target angle. -/
theorem imbalance_bounds {v : ℝ} (hv : 0 ≤ v) (hm : v ≤ π / 8) :
    0 ≤ imbalance v ∧ imbalance v ≤ cos (π / 2 - 4 * v) := by
  have hp := Real.pi_pos
  have hS : 0 < sin (π / 8) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hC : 0 < cos (π / 8) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hV : cos (π / 8) ≤ cos v :=
    cos_le_cos_of_nonneg_of_le_pi hv (by linarith) hm
  have hV2 : cos (2 * (π / 8)) ≤ cos (2 * v) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hC2 : 0 < cos (2 * (π / 8)) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : 0 ≤ sin v := sin_nonneg_of_nonneg_of_le_pi hv (by linarith)
  have hend : 4 * sin (π / 8) * cos (π / 8) * cos (2 * (π / 8)) = 1 := by
    rw [← fourAngle, show 4 * (π / 8) = π / 2 by ring, sin_pi_div_two]
  have hprod : 1 ≤ 4 * sin (π / 8) * cos v * cos (2 * v) := by
    rw [← hend]
    gcongr
    exact mul_nonneg (by positivity) (hC.le.trans hV)
  have haux : cos (π / 8) ≤ (4 * sin (π / 8) * cos v * cos (2 * v)) * cos v := by
    calc
      _ ≤ 1 * cos v := by simpa using hV
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod (hC.le.trans hV)
  unfold imbalance
  constructor
  · exact div_nonneg (mul_nonneg hC.le hsin) (mul_nonneg hS.le (hC.le.trans hV))
  · rw [cos_pi_div_two_sub, fourAngle, div_le_iff₀ (mul_pos hS (hC.trans_le hV))]
    convert mul_le_mul_of_nonneg_right haux hsin using 1
    ring

/-- In every private link's rotation plane the sine terms cancel, and the
averaged cosine is at least cos(π/8). Both weights are nonnegative. -/
theorem weighted_surgery {v : ℝ} (hv : 0 ≤ v) (hm : v ≤ π / 8) :
    let l := (1 + imbalance v) / 2
    0 ≤ l ∧ l ≤ 1 ∧
    l * sin (π / 8 - v) - (1-l) * sin (π / 8 + v) = 0 ∧
    l * cos (π / 8 - v) + (1-l) * cos (π / 8 + v) = cos (π / 8) / cos v ∧
    cos (π / 8) ≤ cos (π / 8) / cos v := by
  dsimp only
  have hp := Real.pi_pos
  have hS : 0 < sin (π / 8) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hC : 0 < cos (π / 8) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hV : 0 < cos v := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨hw, hw'⟩ := imbalance_bounds hv hm
  have hw1 := hw'.trans (cos_le_one _)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [sin_sub, sin_add]
    unfold imbalance
    field_simp [ne_of_gt hS, ne_of_gt hV]
    ring
  · rw [cos_sub, cos_add]
    unfold imbalance
    field_simp [ne_of_gt hS, ne_of_gt hV]
    linear_combination (2 * sin (π / 8) * cos (π / 8)) * (sin_sq_add_cos_sq v)
  · rw [le_div_iff₀ hV]
    exact (mul_le_mul_of_nonneg_left (cos_le_one v) hC.le).trans_eq (mul_one _)

/-- The probability above is exactly the sine weight from the two lift maps,
including both endpoints of the angle interval. -/
theorem sine_weight {v : ℝ} (hv : 0 ≤ v) (hm : v ≤ π/8) :
    (1 + imbalance v)/2 = sin (π/8+v) / (sin (π/8-v) + sin (π/8+v)) := by
  have hp := Real.pi_pos
  have ha : 0 ≤ sin (π/8-v) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hb : 0 < sin (π/8+v) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨_, _, hs, _, _⟩ := weighted_surgery hv hm
  apply (eq_div_iff (ne_of_gt (add_pos_of_nonneg_of_pos ha hb))).2
  linarith only [hs]

/-- The central score loses at most one over the full unit disk of possible
components of the initial quaternion. -/
theorem central_score_loss {u z w θ : ℝ} (hd : u^2 + z^2 ≤ 1)
    (hw : 0 ≤ w) (hwθ : w ≤ cos θ) :
    u - w * (u * cos θ + z * sin θ) ≤ 1 := by
  let x := 1-w*cos θ
  let y := -(w*sin θ)
  have hxy : x^2 + y^2 ≤ 1 := by
    dsimp [x, y]
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hwθ), mul_nonneg hw (hw.trans hwθ),
      congrArg (fun k : ℝ => w^2 * k) (sin_sq_add_cos_sq θ)]
  have hprod : (u^2 + z^2) * (x^2 + y^2) ≤ 1 :=
    (mul_le_mul hd hxy (by positivity) zero_le_one).trans_eq (one_mul _)
  have hcs : (u*x+z*y)^2 ≤ 1 := by nlinarith [sq_nonneg (u*y-z*x)]
  have hlin : u*x+z*y ≤ 1 := by nlinarith [sq_nonneg (u*x+z*y-1)]
  calc
    _ = u*x+z*y := by dsimp [x, y]; ring
    _ ≤ 1 := hlin

/-- Pointwise weighted comparison of Wilson weights. The aggregate real score
of the twenty exterior faces is at most 20. Its signed sine coefficient is
unrestricted; the same averaging weights cancel it exactly. -/
theorem weighted_wilson_comparison {v u z X Y b : ℝ} (hv : 0 ≤ v) (hm : v ≤ π/8)
    (hd : u^2 + z^2 ≤ 1) (hX : X ≤ 20) (hb : 0 ≤ b) :
    let w := imbalance v
    let l := (1+w)/2
    let θ := π/2 - 4*v
    let t := u*cos θ + z*sin θ
    let plus := t + X*cos (π/8-v) + Y*sin (π/8-v)
    let minus := -t + X*cos (π/8+v) - Y*sin (π/8+v)
    exp (b * (u + X - (1 + 20*(1-cos (π/8))))) ≤
      l * exp (b*plus) + (1-l) * exp (b*minus) := by
  dsimp only
  let w := imbalance v
  let l := (1+w)/2
  let θ := π/2 - 4*v
  let t := u*cos θ + z*sin θ
  let plus := t + X*cos (π/8-v) + Y*sin (π/8-v)
  let minus := -t + X*cos (π/8+v) - Y*sin (π/8+v)
  let c := cos (π/8) / cos v
  change exp (b * (u + X - (1 + 20*(1-cos (π/8))))) ≤
      l * exp (b*plus) + (1-l) * exp (b*minus)
  obtain ⟨hl, hl1, hs, hc, hc0⟩ := weighted_surgery hv hm
  change 0 ≤ l at hl
  change l ≤ 1 at hl1
  change l*sin (π/8-v) - (1-l)*sin (π/8+v) = 0 at hs
  change l*cos (π/8-v) + (1-l)*cos (π/8+v) = c at hc
  change cos (π/8) ≤ c at hc0
  have hc1 : c ≤ 1 := by
    rw [← hc]
    nlinarith [mul_nonneg hl (sub_nonneg.mpr (cos_le_one (π/8-v))),
      mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr (cos_le_one (π/8+v)))]
  have hcentral : u - w*t ≤ 1 := by
    obtain ⟨hlo, hhi⟩ := imbalance_bounds hv hm
    exact central_score_loss hd hlo hhi
  have havg : l*plus + (1-l)*minus = w*t + X*c := by
    dsimp only [plus, minus]
    have hwl : 2*l-1 = w := by dsimp only [l]; ring
    linear_combination X*hc + Y*hs + t*hwl
  have hscore : u + X - (1 + 20*(1-cos (π/8))) ≤ l*plus + (1-l)*minus := by
    rw [havg]
    nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hc1)]
  calc
    _ ≤ exp (l*(b*plus) + (1-l)*(b*minus)) := by
      apply Real.exp_le_exp.mpr
      convert mul_le_mul_of_nonneg_left hscore hb using 1
      ring
    _ ≤ _ := convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hl
       (sub_nonneg.mpr hl1) (by ring)

/-- The full exponent is strictly below the inverse logarithmic coupling slope. -/
theorem surgery_cost_lt_threshold :
    1 + 20 * (1 - cos (π/8)) < 3 * π^2 / 11 := by
  have hp := Real.pi_gt_three
  have hcos := Real.one_sub_sq_div_two_le_cos (x := π/8)
  nlinarith [sq_nonneg (π-3)]

#print axioms imbalance_bounds
#print axioms weighted_surgery
#print axioms sine_weight
#print axioms central_score_loss
#print axioms weighted_wilson_comparison
#print axioms surgery_cost_lt_threshold

end WilsonTwoLiftMinorization
