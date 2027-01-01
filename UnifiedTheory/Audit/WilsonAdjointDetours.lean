/-
Finite checks for WILSON_ADJOINT_DETOURS. The Haar formulas, geometry,
and computed bounds on matrices and traces are separate inputs.
-/
import UnifiedTheory.Audit.WilsonMagneticHexagons
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open UnifiedTheory.Audit.WilsonMagneticHexagons
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonAdjointDetours

theorem supports : (520992+124416+2592+41472+69984+18144:ℕ) =
    520992+256608 := by decide

theorem winding (j : ℤ) (h : |12*j| ≤ 10) : j = 0 := by
  have a := (abs_le.mp h).1
  have b := (abs_le.mp h).2
  omega

theorem four_path : (2/3:ℝ)^2*(6*4+3*16) = 32 := by norm_num

theorem coefficient (j : ℝ) (hj : 0 ≤ j) :
    (1/24)*(4/(4+2*j))*(6/(6+2*j)) = 1/(4*(j+2)*(j+3)) := by
  have a : 0 < 4+2*j := by linarith
  have b : 0 < 6+2*j := by linarith
  have c : 0 < j+2 := by linarith
  have d : 0 < j+3 := by linarith
  field_simp
  ring

theorem pair_of_faces (p q : ℝ) :
    (p/4)*(q/4)*(2/3) = p*q/24 ∧
    (p/4)*(q/4)*(4/3) = 2*p*q/24 := by constructor <;> ring

theorem telescoping (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a*(b/a)*(c/b)=c := by field_simp

theorem power_bound (s d : ℕ) (h : s+2*d ≤ 8) :
    20+2*s+4*d ≤ 36 := by omega

theorem node_sum : (10*10^6*10^12:ℕ) < 2^64 := by decide

theorem row_sum : (10368*10^12:ℕ) < 2^64 := by decide

theorem simple_rest :
    (2111368247:ℝ)/10^12 ≤ 0.002112 := by norm_num

theorem branch_rest :
    (998863301624487159:ℝ)/10^20*(1.080704/0.967086) ≤ 0.011163 := by norm_num

theorem neutral :
    (0.001460:ℝ)+0.003352+0.002112+0.011163+0.007968+0.010765=0.036820 := by norm_num

theorem odd :
    (0.00231:ℝ)+0.000959+0.001384+0.000912=0.005565 := by norm_num

theorem aggregate :
    2*((0.003045:ℝ)/3+0.005565)+0.000454+0.031/1.67219 < 0.131970 := by norm_num

theorem conversion : (0.01795:ℝ)*1.67219 < 0.03002 := by norm_num

theorem vertex_0 : Valid 0.131970 0.0000000000 0.0000000000 := by norm_num [Valid]

theorem vertex_1 : Valid 0.131970 0.0180895130 0.0000086211 := by norm_num [Valid]

theorem vertex_2 : Valid 0.131970 0.0201170086 0.0000106512 := by norm_num [Valid]

theorem vertex_3 : Valid 0.131970 0.0312870086 0.0000306455 := by norm_num [Valid]

theorem vertex_4 : Valid 0.131970 0.0316250086 0.0000316490 := by norm_num [Valid]

theorem vertex_5 : Valid 0.131970 0.0338368134 0.0000387664 := by norm_num [Valid]

theorem vertex_6 : Valid 0.131970 0.0367228134 0.0000495514 := by norm_num [Valid]

theorem vertex_7 : Valid 0.131970 0.0371428134 0.0000512705 := by norm_num [Valid]

theorem vertex_8 : Valid 0.131970 0.0554368134 0.0001753404 := by norm_num [Valid]

theorem vertex_9 : Valid 0.131970 0.0576838589 0.0001919909 := by norm_num [Valid]

theorem vertex_10 : Valid 0.131970 0.0614038589 0.0002315717 := by norm_num [Valid]

theorem vertex_11 : Valid 0.131970 0.0707538589 0.0003542624 := by norm_num [Valid]

theorem vertex_12 : Valid 0.131970 0.0733928589 0.0003956604 := by norm_num [Valid]

theorem vertex_13 : Valid 0.131970 0.0751759456 0.0004249389 := by norm_num [Valid]

theorem vertex_14 : Valid 0.131970 0.0755799456 0.0004318255 := by norm_num [Valid]

theorem vertex_15 : Valid 0.131970 0.0768223075 0.0004729773 := by norm_num [Valid]

theorem vertex_16 : Valid 0.131970 0.0775055988 0.0005215915 := by norm_num [Valid]

theorem vertex_17 : Valid 0.131970 0.0778363191 0.0005705940 := by norm_num [Valid]

theorem vertex_18 : Valid 0.131970 0.3185800001 0.0487193302 := by norm_num [Valid]

theorem price :
    let m : ℝ := 0.131970
    let x : ℝ := 0.003045/3
    0.000674*0.191773+
    0.006782*0.034859+(m-0.006782)*0.007890+
    0.001790*0.046670+(m-0.001790)*0.005960+
    0.013122*0.012044+(m-0.013122)*0.002065+
    0.010640*0.005127+(m-0.010640)*0.000710+
    0.015687*0.001813+(m-0.015687)*0.000266+
    0.003737*0.005030+(m-0.003737)*0.000599+
    0.004093*0.000727+(m-0.004093)*0.000091+
    0.017046*0.000208+(m-0.017046)*0.000039+
    0.002969*0.001331+(m-0.002969)*0.000142+
    m*(0.036820+(0.03002+0.000876)/1.67219)+3*x^2+2*x*0.005565+0.005565^2 <
    0.01030 := by norm_num

end UnifiedTheory.Audit.WilsonAdjointDetours
