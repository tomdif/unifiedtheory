/-
Scalar verification for WILSON_MAGNETIC_HEXAGONS.
The matrix, geometry, moment and weight bounds are supplied separately.
-/
import UnifiedTheory.Audit.WilsonEigenvalueBudget
open UnifiedTheory.Audit.WilsonEigenvalueBudget
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonMagneticHexagons

theorem collapse (x a w : ℝ) :
    (1+a*w*x)^2-(1+a*w*a)*(1+a*w*x) = a*w*(1+a*w*x)*(x-a) := by ring

theorem partial_delete (w a x y : ℝ) :
    (1+a^2*w)*(1+w*x*y)-(1+a*w*x)*(1+a*w*y) = w*(x-a)*(y-a) := by ring

theorem row_bound (a b c d t : ℝ)
    (h : (a-d)^2+4*b*c ≤ (2*t-a-d)^2) : b*c ≤ (t-a)*(t-d) := by
  linarith

theorem counts : 556+42+24+6=648-20 ∧ 570+28+28+4=648-18 ∧
     1296+2592=3888 := by decide

theorem price_split (x y p q m u : ℝ) (hp : x+y ≤ p) (hy : y ≤ u)
    (hq : 0 ≤ q) (hm : q ≤ m) :
    q*x+m*y ≤ q*p+(m-q)*u := by
  linarith [mul_le_mul_of_nonneg_left hp hq, mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hm)]

def Valid (m x y : ℝ) : Prop :=
    0 ≤ x ∧ x^3 ≤ y ∧ 0.31858^3 ≤ y+m*(0.31858-x)

theorem lower {m x y X Y : ℝ} (h : Valid m X Y) (hm : 0 ≤ m)
    (hx : 0 ≤ x) (hX : x ≤ X) (hY : Y ≤ y) : Valid m x y := by
  obtain ⟨_,hp,hq⟩ := h
  exact ⟨hx,le_trans (pow_le_pow_left₀ hx hX 3) (le_trans hp hY),
    by linarith [mul_le_mul_of_nonneg_left hX hm]⟩

theorem line {m x y X Y : ℝ} (h : Valid m x y) (k : Valid m X Y)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Valid m ((1-t)*x+t*X) ((1-t)*y+t*Y) := by
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨ka,kb,kc⟩ := k
  have hh := sub_nonneg.mpr hu
  have hh' : 0 ≤ 2-t := by linarith
  have e : 0 ≤ t*(1-t)*(x-X)^2*((2-t)*x+(1+t)*X) := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hb hh, mul_le_mul_of_nonneg_left kb ht,
      cubic_identity x X t, e]
  · linarith only [mul_le_mul_of_nonneg_left hc hh, mul_le_mul_of_nonneg_left kc ht]

theorem cubic {m x y z : ℝ} (h : Valid m x y) (hz : x ≤ z) (hu : z ≤ 0.31858) :
    z^3 ≤ y+m*(z-x) := by
  obtain ⟨hx,hp,hq⟩ := h
  have hz' := le_trans hx hz
  have hl : z^2+z*x+x^2 ≤ 0.31858^2+0.31858*x+x^2 := by
    linarith [pow_le_pow_left₀ hz' hu 2, mul_le_mul_of_nonneg_right hu hx]
  have hs := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hz)
  by_cases he : 0.31858^2+0.31858*x+x^2 ≤ m
  · linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hz)]
  · linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (le_of_not_ge he))]

theorem direction {m x y z r : ℝ} (h : Valid m x y) (hm : 0 ≤ m)
    (hz : 0 ≤ z) (hu : z ≤ 0.31858) (hr : 0 ≤ r) (hd : z^2 ≤ z*x+r) :
    (z^2)^2 ≤ z*y+m*r := by
  rcases le_total x z with he|he
  · linarith [mul_le_mul_of_nonneg_left (cubic h he hu) hz,
      mul_le_mul_of_nonneg_left hd hm]
  · have k := lower h hm hz he (le_refl y)
    linarith [mul_le_mul_of_nonneg_left k.2.1 hz, mul_nonneg hm hr]

theorem cost :
    (0.00616:ℝ)*0.191773+0.01362*0.037778+(0.16085-0.01362)*0.01829+
      0.16085*(0.00146+(0.05805+0.000876)/1.67219)+0.004532^2/3 < 0.01030 ∧
    (0.00709:ℝ)*0.191773+0.01421*0.037778+(0.16422-0.01421)*0.01829+
      0.16422*(0.00146+0.012988*8/7+(0.02940+0.000876)/1.67219)+0.004532^2/3 <
      0.01030 := by norm_num


theorem basic_0 : Valid 0.16085 0.0000000000 0.0000000000 := by norm_num [Valid]

theorem basic_1 : Valid 0.16085 0.0470625545 0.0002087392 := by norm_num [Valid]

theorem basic_2 : Valid 0.16085 0.0675965930 0.0004560652 := by norm_num [Valid]

theorem basic_3 : Valid 0.16085 0.0927365930 0.0007984720 := by norm_num [Valid]

theorem basic_4 : Valid 0.16085 0.1166448488 0.0015890971 := by norm_num [Valid]

theorem basic_5 : Valid 0.16085 0.1378866296 0.0032765700 := by norm_num [Valid]

theorem basic_6 : Valid 0.16085 0.1540963931 0.0059822420 := by norm_num [Valid]

theorem basic_7 : Valid 0.16085 0.3185800000 0.0372341273 := by norm_num [Valid]

theorem octagons_0 : Valid 0.16422 0.0000000000 0.0000000000 := by norm_num [Valid]

theorem octagons_1 : Valid 0.16422 0.0487109279 0.0002402534 := by norm_num [Valid]

theorem octagons_2 : Valid 0.16422 0.0707317158 0.0005249192 := by norm_num [Valid]

theorem octagons_3 : Valid 0.16422 0.0958717158 0.0008821586 := by norm_num [Valid]

theorem octagons_4 : Valid 0.16422 0.1214202616 0.0017921476 := by norm_num [Valid]

theorem octagons_5 : Valid 0.16422 0.1443807426 0.0037343850 := by norm_num [Valid]

theorem octagons_6 : Valid 0.16422 0.1620163761 0.0068485433 := by norm_num [Valid]

theorem octagons_7 : Valid 0.16422 0.3185800000 0.0365956318 := by norm_num [Valid]

end UnifiedTheory.Audit.WilsonMagneticHexagons
