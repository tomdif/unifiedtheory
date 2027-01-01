import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Scalar action certificates for three- and four-plaquette Wilson estimates.
The Gibbs and variational arguments are in the accompanying note. -/
namespace WilsonPlaquetteHemisphereAndFourWayOverlap

private def traceCos (x : ℝ) := 8*x^4 - 8*x^2 + 1
private def denominator (x : ℝ) := x*(2*x^2 - 1)

private theorem price_polynomial (x : ℝ) (hx : 7/8 ≤ x) :
    0 ≤ ((25-240*(1-x)-36*traceCos x)*denominator x
          - 4 + 36*(traceCos x)^2) := by
  let z := x - 7/8
  let y := x - 15/16
  have hz : 0 ≤ z := sub_nonneg.mpr hx
  let remainder : ℝ := (151364047/65536 - 2000) + 31302385/2048*z +
    10875765/256*z^2 + 118377/2*z^3 + 43227*z^4 + 15840*z^5 + 2304*z^6
  have hc : (0 : ℝ) ≤ 151364047/65536 - 2000 := by norm_num
  have hr : 0 ≤ remainder := by dsimp only [remainder]; positivity
  have hconst : (0 : ℝ) ≤ 1668077/16777216 - (5569199/262144)^2/8000 := by
    norm_num
  have cert : (25-240*(1-x)-36*traceCos x)*denominator x - 4 + 36*(traceCos x)^2 =
      (1668077/16777216 - (5569199/262144)^2/8000)
      + 2000*(y+(5569199/262144)/4000)^2 + y^2*remainder := by
    dsimp [traceCos, denominator, y, z, remainder]
    ring
  rw [cert]
  positivity

theorem hemisphere_cost {u x : ℝ} (hx : 7/8 ≤ x)
    (hhemisphere : u ≤ 3*(8*x^4-8*x^2+1))
    (hden : 0 < x*(2*x^2-1)) (hcos : 8*x^4-8*x^2+1 ≤ x*(2*x^2-1)) :
    u - 1/3 + 20*(1-x) - (u*(8*x^4-8*x^2+1)-1/3)/(x*(2*x^2-1)) ≤ 7/4 := by
  have h := price_polynomial x hx
  dsimp only [denominator, traceCos] at h
  have hproduct := mul_nonneg (sub_nonneg.mpr hhemisphere) (sub_nonneg.mpr hcos)
  suffices hdiv : u - 1/3 + 20*(1-x) - 7/4 ≤
      (u*(8*x^4-8*x^2+1)-1/3)/(x*(2*x^2-1)) by linarith only [hdiv]
  apply (le_div_iff₀ hden).mpr
  nlinarith only [h, hproduct]

theorem three_cost_below_box_scale :
    (21/4 : ℝ) * (11 / (3*Real.pi^2)) < 2 := by
  have hp := Real.pi_gt_d2
  have hsq : (3.14 : ℝ)^2 < Real.pi^2 :=
    pow_lt_pow_left₀ hp (by norm_num) (by decide)
  field_simp
  nlinarith only [hsq]

private def overlapPoly (k x : ℝ) :=
  (77-840*(1-x))*denominator x - 21 -
     3*(k*traceCos x-9)*(denominator x-traceCos x)

private theorem quadratic_floor (a d y : ℝ) (h : d^2 ≤ 6000*a) :
    0 ≤ a + d*y + 1500*y^2 := by
  nlinarith only [h, sq_nonneg (3000*y+d)]

private theorem lower_secant (x : ℝ) (hx : 27/32 ≤ x) : 0 ≤ overlapPoly 10 x := by
  let z := x - 27/32
  let y := x - 7/8
  have hz : 0 ≤ z := sub_nonneg.mpr hx
  let r : ℝ := (14196033863/8388608-1500) + 1224122231/131072*z +
    216537873/8192*z^2 + 2604825/64*z^3 + 259065/8*z^4 + 12600*z^5 + 1920*z^6
  have hc : (0 : ℝ) ≤ 14196033863/8388608-1500 := by norm_num
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hq := quadratic_floor (269981/131072) (-532981/8192) y (by norm_num)
  have cert : overlapPoly 10 x =
      (269981/131072 + (-532981/8192)*y + 1500*y^2) + y^2*r := by
    dsimp [overlapPoly, denominator, traceCos, y, z, r]
    ring
  rw [cert]
  exact add_nonneg hq (mul_nonneg (sq_nonneg _) hr)

private theorem upper_secant (x : ℝ) (hx : 27/32 ≤ x) : 0 ≤ overlapPoly 22 x := by
  let z := x - 27/32
  let y := x - 15/16
  have hz : 0 ≤ z := sub_nonneg.mpr hx
  let r : ℝ := (35804857953/8388608-1500) + 3258272795/131072*z +
    563223471/8192*z^2 + 6328773/64*z^3 + 598191/8*z^4 + 28248*z^5 + 4224*z^6
  have hc : (0 : ℝ) ≤ 35804857953/8388608-1500 := by norm_num
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hq := quadratic_floor (203599461/33554432) (82811351/524288) y (by norm_num)
  have cert : overlapPoly 22 x =
      (203599461/33554432 + (82811351/524288)*y + 1500*y^2) + y^2*r := by
    dsimp [overlapPoly, denominator, traceCos, y, z, r]
    ring
  rw [cert]
  exact add_nonneg hq (mul_nonneg (sq_nonneg _) hr)

theorem four_axis_secant_cost {u x k : ℝ} (hx : 27/32 ≤ x)
    (hk : k = 10 ∨ k = 22)
    (hsec : 14*u ≤ k*(8*x^4-8*x^2+1)-9)
    (hden : 0 < x*(2*x^2-1)) (hcos : 8*x^4-8*x^2+1 ≤ x*(2*x^2-1)) :
    u - 1/2 + 20*(1-x) - (u*(8*x^4-8*x^2+1)-1/2)/(x*(2*x^2-1)) ≤ 4/3 := by
  have h : 0 ≤ overlapPoly k x := by
    rcases hk with rfl | rfl
    · exact lower_secant x hx
    · exact upper_secant x hx
  dsimp only [overlapPoly, denominator, traceCos] at h
  have hproduct := mul_nonneg (sub_nonneg.mpr hsec) (sub_nonneg.mpr hcos)
  suffices hdiv : u - 1/2 + 20*(1-x) - 4/3 ≤
      (u*(8*x^4-8*x^2+1)-1/2)/(x*(2*x^2-1)) by linarith only [hdiv]
  apply (le_div_iff₀ hden).mpr
  nlinarith only [h, hproduct]

theorem four_cost_below_box_scale :
    (16/3 : ℝ) * (11 / (3*Real.pi^2)) < 2 := by
  have hsq : (3.14 : ℝ)^2 < Real.pi^2 :=
    pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by decide)
  field_simp
  nlinarith only [hsq]

theorem five_price_floor {z : ℝ} (hz : 0 ≤ z) :
    (11/10 : ℝ) ≤ 38/25 - z + (14/25)*z^2 + z^3/7 := by
  by_cases h : z ≤ 3/5
  · have hfac : 0 ≤ 1-(14/25)*(z+3/5) := by linarith
    have hp := mul_nonneg (sub_nonneg.mpr h) hfac
    nlinarith only [hp, pow_nonneg hz 3]
  · have hc : (3/5 : ℝ)^3 ≤ z^3 :=
      pow_le_pow_left₀ (by norm_num) (le_of_not_ge h) 3
    nlinarith only [hc, sq_nonneg (z-25/28)]

theorem five_cost_above_box_scale :
    2 < (11/2 : ℝ) * (11 / (3*Real.pi^2)) := by
  have hsq : Real.pi^2 < (3.15 : ℝ)^2 :=
    pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide)
  field_simp
  nlinarith only [hsq]

end WilsonPlaquetteHemisphereAndFourWayOverlap
