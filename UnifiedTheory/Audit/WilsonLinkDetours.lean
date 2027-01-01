/-
Finite comparisons for the spatial detour bound. The Haar identities,
the interval estimates and the tree enumeration are separate inputs.
-/
import UnifiedTheory.Audit.WilsonMagneticHexagons
import Mathlib.Tactic.FieldSimp
open UnifiedTheory.Audit.WilsonMagneticHexagons Finset
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonLinkDetours

theorem series_step (j u : ℝ) (hj : 0 ≤ j) :
    2*(j+1)*(u/(4*(j+1)*(j+2))) = (1/4:ℝ)*(4/(4+2*j))*u := by
  have h : 0 < j+1 := by linarith
  have h' : 0 < j+2 := by linarith
  have h'' : 0 < 4+2*j := by linarith
  field_simp
  ring

theorem lift_noise (a s l z : ℝ) :
    (l^2 * (a*(2+2*z)+(s-a)*2))/2-s =
      s*(l^2-1)+a*l^2*z := by ring

theorem covariance (x y f g : ℝ) (hm : 0 ≤ (x-y)*(f-g)) :
    x*g+y*f ≤ x*f+y*g := by linarith

theorem one_step (p q a b m : ℝ) (h₁ : 0 ≤ p) (h₂ : q=p*m) (h₃ : a*m ≤ b) :
    q*a ≤ p*b := by
  rw [h₂, mul_assoc, mul_comm m]
  exact mul_le_mul_of_nonneg_left h₃ h₁

theorem moment_sum {ι : Type*} (s : Finset ι) (z p t : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (p i*z j-p j*z i)*(t i-t j)) :
    (∑ i ∈ s, z i*t i)*(∑ i ∈ s, p i) ≤ (∑ i ∈ s, p i*t i)*(∑ i ∈ s, z i) := by
  have hs : (∑ i ∈ s, ∑ j ∈ s, (z i*t i*p j+p i*(z j*t j))) ≤
      ∑ i ∈ s, ∑ j ∈ s, (p i*t i*z j+z i*(p j*t j)) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    linarith only [h i hi j hj]
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at hs
  linarith

theorem divided_sum (x y p z : ℝ) (hp : 0 < p) (hz : 0 < z) (h : x*p ≤ y*z) :
    x/z ≤ y/p := (div_le_div_iff₀ hz hp).mpr h

theorem detour_ratio (h x y : ℝ) (hx : 0 < x) :
    (h*x)*(y/x)=h*y := by field_simp

theorem variance_floor (r x a d : ℝ) (hr : r^2*(1-x^2) ≥ 0.525)
    (hd : 0 ≤ d) (hx : 0 ≤ 1-x^2) (ha : d*r^2 ≤ a) :
    (21/40)*d ≤ (1-x^2)*a := by
  linarith [mul_le_mul_of_nonneg_right hr hd, mul_le_mul_of_nonneg_left ha hx]

theorem fixed_overflow : 4*10^18+10^6 < 2^64 ∧ 3*10^20+10^8 < 2^128 := by decide

theorem fresh_first :
    let A : ℝ := 21/10
    let C := A/8
    let D := A^2/192
    let E := A^3/9216
    (1+4*C/6+4*D/8+4*E/10)/(1+C+D+E) < 0.922589 := by norm_num

theorem row_0 :
    68569830*100000001+
    2921878*51758916+
    13786701*59843055+
    5975149*52822266+
    15435785*66332004+
    28356418*61917015+
    24707615*53153464+
    833206*30690356+
    4553689*40892588+
    4365147*38936504+
    7685321*66354611+
    5151743*88699638 ≤
    135904635*100000001 := by decide

theorem row_1 :
    32553222*100000001+
    2252757*51758916+
    7741759*59843055+
    3718303*52822266+
    8132730*66332004+
    16244402*61917015+
    13237947*53153464+
    563159*30690356+
    2722322*40892588+
    2540735*38936504+
    4137653*66354611+
    2837220*88699638 ≤
    135904635*51758916 := by decide

theorem row_2 :
    38400101*100000001+
    1935440*51758916+
    9197522*59843055+
    3938268*52822266+
    9624369*66332004+
    18206900*61917015+
    15188396*53153464+
    562373*30690356+
    2922089*40892588+
    2774652*38936504+
    4867218*66354611+
    3309379*88699638 ≤
    135904635*59843055 := by decide

theorem row_3 :
    33285164*100000001+
    1859152*51758916+
    7876536*59843055+
    4255061*52822266+
    8283250*66332004+
    16549741*61917015+
    13481751*53153464+
    697451*30690356+
    2787753*40892588+
    2593199*38936504+
    4189703*66354611+
    2849979*88699638 ≤
    135904635*52822266 := by decide

theorem row_4 :
    42993293*100000001+
    2033183*51758916+
    9624369*59843055+
    4141625*52822266+
    11179579*66332004+
    19848950*61917015+
    16853765*53153464+
    583632*30690356+
    3171936*40892588+
    3001195*38936504+
    5444019*66354611+
    3646468*88699638 ≤
    135904635*66332004 := by decide

theorem row_5 :
    39490569*100000001+
    2030551*51758916+
    9103450*59843055+
    4137436*52822266+
    9924475*66332004+
    19290599*61917015+
    15923413*53153464+
    622556*30690356+
    3278137*40892588+
    3035475*38936504+
    4983301*66354611+
    3339373*88699638 ≤
    135904635*61917015 := by decide

theorem row_6 :
    34409063*100000001+
    1654744*51758916+
    7594198*59843055+
    3370438*52822266+
    8426883*66332004+
    15923413*61917015+
    14372804*53153464+
    522172*30690356+
    2794686*40892588+
    2751531*38936504+
    4231702*66354611+
    2679286*88699638 ≤
    135904635*53153464 := by decide

theorem row_7 :
    18565810*100000001+
    1126318*51758916+
    4498980*59843055+
    2789801*52822266+
    4669051*66332004+
    9960885*61917015+
    8354743*53153464+
    874023*30690356+
    1787043*40892588+
    1677453*38936504+
    2423377*66354611+
    1611401*88699638 ≤
    135904635*30690356 := by decide

theorem row_8 :
    25366777*100000001+
    1361161*51758916+
    5844177*59843055+
    2787753*52822266+
    6343872*66332004+
    13112548*61917015+
    11178741*53153464+
    446761*30690356+
    2772438*40892588+
    2396870*38936504+
    3266386*66354611+
    2134665*88699638 ≤
    135904635*40892588 := by decide

theorem row_9 :
    24316489*100000001+
    1270368*51758916+
    5549304*59843055+
    2593199*52822266+
    6002390*66332004+
    12141900*61917015+
    11006121*53153464+
    419364*30690356+
    2396870*40892588+
    2585470*38936504+
    3092436*66354611+
    1955793*88699638 ≤
    135904635*38936504 := by decide

theorem row_10 :
    42811849*100000001+
    2068827*51758916+
    9734435*59843055+
    4189703*52822266+
    10888038*66332004+
    19933201*61917015+
    16926808*53153464+
    605845*30690356+
    3266386*40892588+
    3092436*38936504+
    5675754*66354611+
    3612779*88699638 ≤
    135904635*66354611 := by decide

theorem row_11 :
    57396602*100000001+
    2837220*51758916+
    13237514*59843055+
    5699958*52822266+
    14585869*66332004+
    26714982*61917015+
    21434282*53153464+
    805701*30690356+
    4269329*40892588+
    3911586*38936504+
    7225557*66354611+
    5444558*88699638 ≤
    135904635*88699638 := by decide

theorem vertex_0 : Valid 0.12831 0.0000000000 0.0000000000 := by norm_num [Valid]

theorem vertex_1 : Valid 0.12831 0.0180895130 0.0000070222 := by norm_num [Valid]

theorem vertex_2 : Valid 0.12831 0.0201170086 0.0000086758 := by norm_num [Valid]

theorem vertex_3 : Valid 0.12831 0.0337170086 0.0000406222 := by norm_num [Valid]

theorem vertex_4 : Valid 0.12831 0.0359288134 0.0000464196 := by norm_num [Valid]

theorem vertex_5 : Valid 0.12831 0.0381758589 0.0000599821 := by norm_num [Valid]

theorem vertex_6 : Valid 0.12831 0.0564698589 0.0001801554 := by norm_num [Valid]

theorem vertex_7 : Valid 0.12831 0.0658198589 0.0002852401 := by norm_num [Valid]

theorem vertex_8 : Valid 0.12831 0.0676029456 0.0003090886 := by norm_num [Valid]

theorem vertex_9 : Valid 0.12831 0.0688453075 0.0003426084 := by norm_num [Valid]

theorem vertex_10 : Valid 0.12831 0.0695285988 0.0003822066 := by norm_num [Valid]

theorem vertex_11 : Valid 0.12831 0.0698593191 0.0004221211 := by norm_num [Valid]

theorem vertex_12 : Valid 0.12831 0.3185800001 0.0377302233 := by norm_num [Valid]

theorem aggregation :
    2*((0.003045:ℝ)/3+0.004792)+0.000454+0.031/1.67219 < 0.12831 := by norm_num

theorem price :
    let m : ℝ := 0.12831
    let x : ℝ := 0.003045/3
    0.000549*0.191773+0.006569*0.034859+(m-0.006569)*0.007890+
    0.002349*0.04667+(m-0.002349)*0.005960+
    0.011239*0.012044+(m-0.011239)*0.002065+
    m*(0.00146+0.003352+0.007614+0.033393+(0.02327+0.000876)/1.67219)+
    3*x^2+2*x*0.004792+0.004792^2 < 0.01030 := by norm_num

end UnifiedTheory.Audit.WilsonLinkDetours


