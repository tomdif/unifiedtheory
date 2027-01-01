/-
Scalar and Schur-vector checks for WILSON_LOOP_ORBITS. The orbit counts,
integrals and outward-rounded coefficients are supplied separately.
-/
import UnifiedTheory.Audit.WilsonMagneticHexagons
import Mathlib.Tactic.FieldSimp

open UnifiedTheory.Audit.WilsonMagneticHexagons
open Finset
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonLoopOrbits

theorem pressure_mixed (s t z : ℝ) (h : 2*z ≤ s+t) :
    0.006*(s+t)+0.0074*z ≤ 0.0097*(s+t) := by
  linarith

theorem mixture (a b r : ℝ) (hr : 0 < r) : 1+(a/r)*(r*b)=1+a*b := by
  field_simp

theorem quadratic_charge (x y p q m u : ℝ) (hx : x+y ≤ p)
    (hy : y ≤ u) (hq : 0 ≤ q) (hm : q ≤ m) :
    q*x+m*y ≤ q*p+(m-q)*u := by
  linarith [mul_le_mul_of_nonneg_left hx hq, mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hm)]

theorem schur_factor (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2*x*y ≤ b/a*x^2+a/b*y^2 := by
  field_simp
  linarith [sq_nonneg (b*x-a*y)]

theorem weighted_schur {ι : Type*} (s : Finset ι) (K : ι → ι → ℝ) (u x : ι → ℝ)
    (cap : ℝ) (pos : ∀ i ∈ s, 0 < u i)
    (symm : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i)
    (nonneg : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (h : ∀ i ∈ s, ∑ j ∈ s, K i j * u j ≤ cap * u i) :
    ∑ i ∈ s, ∑ j ∈ s, K i j * (x i * x j) ≤ cap * ∑ i ∈ s, (x i)^2 := by
  let F (i j : ι) := K i j * u j * (x i^2 / u i)
  have hs : ∀ i ∈ s, ∑ j ∈ s, F i j ≤ cap * x i^2 := by
    intro i hi
    have hu := pos i hi
    unfold F
    rw [← sum_mul]
    calc
      _ ≤ cap * u i * (x i^2 / u i) := mul_le_mul_of_nonneg_right (h i hi) (by positivity)
      _ = _ := by field_simp
  have ht : (∑ i ∈ s, ∑ j ∈ s, F i j) ≤ cap * ∑ i ∈ s, x i^2 := by
    rw [mul_sum]
    exact sum_le_sum hs
  have hr : (∑ i ∈ s, ∑ j ∈ s, F j i) = ∑ i ∈ s, ∑ j ∈ s, F i j := sum_comm
  have hl : 2 * (∑ i ∈ s, ∑ j ∈ s, K i j * (x i*x j)) ≤
      (∑ i ∈ s, ∑ j ∈ s, F i j)+(∑ i ∈ s, ∑ j ∈ s, F j i) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro i hi
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro j hj
    unfold F
    rw [← symm i hi j hj]
    have h0 := mul_le_mul_of_nonneg_left
      (schur_factor (u i) (u j) (x i) (x j) (pos i hi) (pos j hj)) (nonneg i hi j hj)
    simp only [div_eq_mul_inv] at h0 ⊢
    linarith only [h0]
  linarith

theorem trace_sum : 19391389458+611257609+3537897940+1472175723+3537897940+7057935861+4973888646+100344616+639846297+639846297+2456028828+2250329057 < 46670000000 := by decide

theorem positive_sum : 4123171556+158680426+872551714+377173317+830136750+1700586685+1266348415+24980046+153049006+153049006+588497523+508192266 < 10757000000 := by decide

theorem row_0 :
    138383574*78569804+
    6554035*43010428+
    33106030*53568998+
    14616540*47824837+
    33740260*54364507+
    66666731*53886307+
    55997738*45065254+
    1948193*26093824+
    10132279*33275682+
    10249105*33367570+
    20534119*65693055+
    16011136*100000001 <
    321500000*78569804 := by decide

theorem row_1 :
    73019819*78569804+
    4299752*43010428+
    18870877*53568998+
    8682785*47824837+
    18672882*54364507+
    37793061*53886307+
    30568591*45065254+
    1205855*26093824+
    5740198*33275682+
    5638776*33367570+
    11383291*65693055+
    8904341*100000001 <
    321500000*43010428 := by decide

theorem row_2 :
    92210231*78569804+
    4717720*43010428+
    23498702*53568998+
    10443409*47824837+
    23406808*54364507+
    46503583*53886307+
    38460993*45065254+
    1432514*26093824+
    7127601*33275682+
    7108527*33367570+
    14156143*65693055+
    10610831*100000001 <
    321500000*53568998 := by decide

theorem row_3 :
    81422904*78569804+
    4341393*43010428+
    20886818*53568998+
    10011025*47824837+
    20797223*54364507+
    42003850*53886307+
    34154096*45065254+
    1458241*26093824+
    6419113*33275682+
    6331408*33367570+
    12642077*65693055+
    9656072*100000001 <
    321500000*47824837 := by decide

theorem row_4 :
    93976753*78569804+
    4668221*43010428+
    23406808*53568998+
    10398612*47824837+
    24097100*54364507+
    47057728*53886307+
    39186798*45065254+
    1416322*26093824+
    7246298*33275682+
    7227222*33367570+
    14330974*65693055+
    10681404*100000001 <
    321500000*54364507 := by decide

theorem row_5 :
    92843429*78569804+
    4724133*43010428+
    23251792*53568998+
    10500963*47824837+
    23528864*54364507+
    47117281*53886307+
    38748033*45065254+
    1443413*26093824+
    7287066*33275682+
    7195412*33367570+
    14219702*65693055+
    10582286*100000001 <
    321500000*53886307 := by decide

theorem row_6 :
    77985255*78569804+
    3821074*43010428+
    19230497*53568998+
    8538524*47824837+
    19593399*54364507+
    38748033*53886307+
    32794642*45065254+
    1166043*26093824+
    6035415*33275682+
    6100143*33367570+
    11875420*65693055+
    9107485*100000001 <
    321500000*45065254 := by decide

theorem row_7 :
    43410406*78569804+
    2411709*43010428+
    11460111*53568998+
    5832963*47824837+
    11330572*54364507+
    23094594*53886307+
    18656687*45065254+
    1217974*26093824+
    3548159*33275682+
    3482418*33367570+
    6883752*65693055+
    5614142*100000001 <
    321500000*26093824 := by decide

theorem row_8 :
    56442874*78569804+
    2870099*43010428+
    14255202*53568998+
    6419113*47824837+
    14492595*54364507+
    29148262*53886307+
    24141659*45065254+
    887040*26093824+
    4898922*33275682+
    4684770*33367570+
    8751462*65693055+
    7042731*100000001 <
    321500000*33275682 := by decide

theorem row_9 :
    57093667*78569804+
    2819388*43010428+
    14217054*53568998+
    6331408*47824837+
    14454443*54364507+
    28781647*53886307+
    24400572*45065254+
    870605*26093824+
    4684770*33275682+
    4883862*33367570+
    8747447*65693055+
    7024354*100000001 <
    321500000*33367570 := by decide

theorem row_10 :
    114387372*78569804+
    5691646*43010428+
    28312285*53568998+
    12642077*47824837+
    28661947*54364507+
    56878808*53886307+
    47501677*45065254+
    1720938*26093824+
    8751462*33275682+
    8747447*33367570+
    17253472*65693055+
    12392739*100000001 <
    321500000*65693055 := by decide

theorem row_11 :
    178383277*78569804+
    8904341*43010428+
    42443323*53568998+
    19312144*47824837+
    42725613*54364507+
    84658286*53886307+
    72859874*45065254+
    2807071*26093824+
    14085461*33275682+
    14048707*33367570+
    24785477*65693055+
    17436568*100000001 <
    321500000*100000001 := by decide

theorem vertex_0 : Valid 0.1712 0.0000000000 0.0000000000 := by norm_num [Valid]

theorem vertex_1 : Valid 0.1712 0.0321500001 0.0000794104 := by norm_num [Valid]

theorem vertex_2 : Valid 0.1712 0.0792125545 0.0004979056 := by norm_num [Valid]

theorem vertex_3 : Valid 0.1712 0.0997465930 0.0009937621 := by norm_num [Valid]

theorem vertex_4 : Valid 0.1712 0.1248865930 0.0019495849 := by norm_num [Valid]

theorem vertex_5 : Valid 0.1712 0.1487948488 0.0035346855 := by norm_num [Valid]

theorem vertex_6 : Valid 0.1712 0.1700366296 0.0069178495 := by norm_num [Valid]

theorem vertex_7 : Valid 0.1712 0.1862463931 0.0123423705 := by norm_num [Valid]

theorem vertex_8 : Valid 0.1712 0.3185800001 0.0599824690 := by norm_num [Valid]

theorem budget :
    (0.01235:ℝ)*0.191773+0.03802*0.037778+(0.1712-0.03802)*0.01829+
    0.00247*0.04667+(0.1712-0.00247)*0.010757+
    0.1712*(0.00146+(0.017411+0.000876)/1.67219)+0.004532^2/3 < 0.01030 := by
  norm_num

end UnifiedTheory.Audit.WilsonLoopOrbits

