/-
Checks for WILSON_MARKED_FACES. The conditional measure and integration
estimates, geometry and Bessel bounds are supplied separately.
-/
import UnifiedTheory.Audit.WilsonMagneticHexagons
open Finset
open UnifiedTheory.Audit.WilsonMagneticHexagons
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonMarkedFaces

theorem real_pair (x y a b : ℝ) :
    2*(a*x)*(b*y) ≤ (a*x)^2+(b*y)^2 := by
  nlinarith [sq_nonneg (a*x-b*y)]

theorem outer_pair {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (2*∑ i ∈ s, x i*y i)^2 =
    ∑ i ∈ s, ∑ j ∈ s, (2*x i*x j)*(2*y i*y j) := by
  rw [mul_pow, sq (∑ i ∈ s, x i*y i), sum_mul, mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_sum, mul_sum]
  refine sum_congr rfl ?_
  intro j _
  ring

theorem sign_weight (a b x y : ℝ) :
    (a*x+b*y)^2 - (a*x-b*y)^2 = 4*a*b*x*y := by ring

theorem harmonic_pair (a b h : ℝ) :
    (2*a+h*b)^2 ≤ (4+h^2)*(a^2+b^2) := by
  nlinarith [sq_nonneg (2*b-h*a)]

theorem trace_split (o p u v t : ℝ) (h : o+p ≤ t) (hp : p ≤ u) (hv : 0 ≤ v)
    (hm : v ≤ 0.16270) : v*o+0.16270*p ≤ v*t+(0.16270-v)*u :=
  price_split o p t v 0.16270 u h hp hv hm

theorem marked_sum : 2378811375+86888480+486004122+200171609+436125310+890025041+688466442+14685325+102826329+105475274+323346571+246493903 < 5960000000 := by decide

theorem cap :
    (0.0025722774:ℝ) < 0.022504 ∧ (0.0205845585:ℝ) < 0.022504 ∧
    (0.0073040203:ℝ)*0.0052368827 <
        (0.022504-0.0025722774)*(0.022504-0.0205845585) := by norm_num

theorem vertex_0 : Valid 0.16270 0.0000000000 0.0000000000 := by norm_num [Valid]

theorem vertex_1 : Valid 0.16270 0.0225040001 0.0000114095 := by norm_num [Valid]

theorem vertex_2 : Valid 0.16270 0.0666066973 0.0003713492 := by norm_num [Valid]

theorem vertex_3 : Valid 0.16270 0.0843769147 0.0007978259 := by norm_num [Valid]

theorem vertex_4 : Valid 0.16270 0.1165269147 0.0015829289 := by norm_num [Valid]

theorem vertex_5 : Valid 0.16270 0.1379239096 0.0029462438 := by norm_num [Valid]

theorem vertex_6 : Valid 0.16270 0.1558069463 0.0058560388 := by norm_num [Valid]

theorem vertex_7 : Valid 0.16270 0.1837681522 0.0105215661 := by norm_num [Valid]

theorem vertex_8 : Valid 0.16270 0.3185800001 0.0428764096 := by norm_num [Valid]

theorem flux :
    (2:ℝ)*0.004532/3+0.000454+0.05/1.67219 < 0.16270 := by norm_num

theorem budget :
    (0.010622:ℝ)*0.191773+0.000507*0.043084+(0.16270-0.000507)*0.009815+
    0.024420*0.04667+(0.16270-0.024420)*0.005960+
    0.16270*(0.00146+(0.04476+0.000876)/1.67219)+0.004532^2/3 < 0.01030 := by
  norm_num

end UnifiedTheory.Audit.WilsonMarkedFaces
