/-
Finite checks for WILSON_SIX_PAIRS. The geometric, conditional and
representation-theoretic estimates are separate hypotheses here.
-/
import UnifiedTheory.Audit.WilsonMagneticHexagons
open UnifiedTheory.Audit.WilsonMagneticHexagons
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSixPairs

theorem lower_count : 4860*4859/2-648*(45*44/2) = 11165850 ∧
    7647642 < 11165850 := by decide

theorem count :
    (758160+37584+8424)+(3032640+155520+20736)+(1005696+62208)+(125712+7776+1296)+
    (3036528+168480+24624)+(2016576+124416+10368)+(251424+10368+2592)+
    (335232+20736+2592)+(82944+5184)+(5130+648) = 11313594 := by decide

theorem skew :
    (1005696+62208)+(2016576+124416+10368)+(335232+20736+2592)+(82944+5184)
    = 11313594 - 7647642 := by decide

theorem joint (w q r : ℝ) :
    w*q*r = w + w*(q-1) + w*(r-1) + w*(q-1)*(r-1) := by ring

theorem penalty (w a b d v x y e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) :
    w*v + w*x+a*v+a*x + w*y+b*v+b*y + w*e+d*v ≤
    (w+a+b+d)*(v+x+y+e) := by
  nlinarith [mul_nonneg ha hy, mul_nonneg ha he, mul_nonneg hb hx,
    mul_nonneg hb he, mul_nonneg hd hx, mul_nonneg hd hy, mul_nonneg hd he]

theorem upward (v x y b : ℝ) (hb : b ≤ x) (h : x ≤ y) :
    x^2-2*b*(x-v) ≤ y^2-2*b*(y-v) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb),
    sq_nonneg (y-x)]

theorem neutral_sum :
    111593446167337128+135769756197358944+87748170740031816+16603282047348 <
    3352*10^14 := by decide

theorem nontrivial_sum :
    8730039401375472+1716144411553632+1725544113976800+
    2115559659205296+9363456124560+4863835310472 < 144*10^14 := by decide

theorem flux (b e : ℝ) (hb : 0 ≤ b) (he : 0 ≤ e) :
    3*b^2+2*b*e+e^2 ≤ 3*(b+e)^2 := by
  nlinarith [mul_nonneg hb he, sq_nonneg e]

theorem vertex_0 : Valid 0.16888 0.0000000000 0.0000000000 := by norm_num [Valid]

theorem vertex_1 : Valid 0.16888 0.0225040001 0.0000114095 := by norm_num [Valid]

theorem vertex_2 : Valid 0.16888 0.0666066973 0.0003850053 := by norm_num [Valid]

theorem vertex_3 : Valid 0.16888 0.0987566973 0.0011398873 := by norm_num [Valid]

theorem vertex_4 : Valid 0.16888 0.1165269147 0.0015825446 := by norm_num [Valid]

theorem vertex_5 : Valid 0.16888 0.1258769147 0.0019948796 := by norm_num [Valid]

theorem vertex_6 : Valid 0.16888 0.1472739096 0.0034099189 := by norm_num [Valid]

theorem vertex_7 : Valid 0.16888 0.1651569463 0.0064301118 := by norm_num [Valid]

theorem vertex_8 : Valid 0.16888 0.1931181522 0.0112726499 := by norm_num [Valid]

theorem vertex_9 : Valid 0.16888 0.3185800001 0.0413834933 := by norm_num [Valid]

theorem final_bound :
    (0.011025:ℝ)*0.191773+0.000507*0.043084+(0.16888-0.000507)*0.009815+
    0.02348*0.04667+(0.16888-0.02348)*0.005960+
    0.04410*0.012044+(0.16888-0.04410)*0.002065+
    0.16888*(0.00146+0.003352+(0.02820+0.000876)/1.67219)+
    3*(0.004532/3+0.000144)^2 < 0.01030 := by norm_num

end UnifiedTheory.Audit.WilsonSixPairs
