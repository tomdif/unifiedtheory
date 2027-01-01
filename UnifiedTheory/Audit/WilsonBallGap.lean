/-
Scalar algebra for WILSON_BALL_GAP.md. The analytic arguments for the
projection complex, conditional generators and transfer are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonBallGap

theorem ball_ratio {V : ℝ} (hv : 0 < V) :
    (V/3)^2/(V*(V/6))=2/3 := by
  field_simp
  ring

theorem diffusion_loss {V R : ℝ} (hv : 0 < V) (hr : 0 < R) :
    (6*(V/(3*R^2))+12*(V/(6*R^2)))/(V/6)=24/R^2 := by
  field_simp
  ring

theorem decorrelation {t c : ℝ}
    (h : (t/3)^2 ≤ 2*(1/6+t^2/4)*(2*(1/6-c))) :
    2*t^2/(2+3*t^2) ≤ 1-6*c := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2+3*t^2)]
  nlinarith only [h]

theorem moment_increases {x y : ℝ} (h : x^2 ≤ y^2) :
    2*x^2/(2+3*x^2) ≤ 2*y^2/(2+3*y^2) := by
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2+3*x^2)
      (by positivity : (0:ℝ) < 2+3*y^2)]
  nlinarith

theorem match_pairs {O A : ℝ} (h : 0 < O) :
    (1+(A/O-1))*O=A := by
  field_simp
  ring

theorem projection_loss {D O R : ℝ} (ho : 0 < O)
    (hr' : 2 < R^2) (h : (D-O)*R^2 ≤ 2*D) :
    (D-O)/O ≤ 2/(R^2-2) := by
  rw [div_le_div_iff₀ ho (sub_pos.mpr hr')]
  nlinarith

theorem nonadjacent {C O D d k : ℝ} (ho : 0 < O) (hd : O ≤ D)
    (hl : D-O ≤ d*D) (hc : C ≤ (1-k)*D) (hk : d ≤ k) :
    k-d ≤ 1-C/O := by
  rw [le_sub_comm, div_le_iff₀ ho]
  nlinarith only [hl, hc, mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hd)]

theorem volume_fraction : (81:ℝ)/100 < (9/10)^5*(3-2*(9/10)^2) := by norm_num

theorem shell_factor {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/128) :
    3*((1+t)^4-1) ≤ 13*t := by
  have h₁ := mul_nonneg ht (sub_nonneg.mpr ht')
  have h₂ := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht')
  have h₃ := mul_nonneg (mul_nonneg ht (sq_nonneg t)) (sub_nonneg.mpr ht')
  nlinarith only [ht,h₁,h₂,h₃]

theorem good_change {p r x p₀ r₀ : ℝ}
    (hp : p₀^2=p) (hr : r₀^2=r) (h : p₀ ≤ r₀+x)
    (ha : 0 ≤ p₀) :
    p ≤ r + 2*r₀*x+x^2 := by
  nlinarith

/-- Lower bound on a*r^2+K*x^2 with (u+x)^2 >= p and u^2=r. -/
theorem smoothing_reserve {a K h p u x : ℝ}
    (ha : 0 < a) (hK : 0 < K) (hh : 0 < h)
    (hp : p ≤ (u+x)^2) :
    2*a*h*p*K/(K+2*a*h) - a*h^2 ≤ a*(u^2)^2+K*x^2 := by
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : (0:ℝ) < K+2*a*h)]
  have h₁ := mul_nonneg (show 0 ≤ 2*a*h*K by positivity) (sub_nonneg.mpr hp)
  have h₂ := mul_nonneg (show 0 ≤ a*(K+2*a*h) by positivity) (sq_nonneg (u^2-h))
  nlinarith only [h₁,h₂,sq_nonneg (2*a*h*u-K*x)]

theorem residual_increasing {K L a b : ℝ}
    (hK : 0 < K) (h : K ≤ L) (ha : 0 < a) (hb : 0 ≤ b) :
    b*K/(K+a) ≤ b*L/(L+a) := by
  have hl : 0 < L := lt_of_lt_of_le hK h
  rw [div_le_div_iff₀ (by positivity : (0:ℝ)<K+a) (by positivity : (0:ℝ)<L+a)]
  nlinarith only [mul_nonneg (mul_nonneg hb ha.le) (sub_nonneg.mpr h)]

theorem shell_constants :
    (374:ℝ) < (2/203-2/128^2)*1000000/26 ∧
    (3780:ℝ) < (2/203)*10000000/26 := by norm_num

theorem heat_constant :
    (0.535:ℝ) < 2*4*0.8*0.81*374/(374+2*4*0.8)-4*0.8^2-2/(1-2/128^2) := by
  norm_num

theorem diffusion_constants :
    (6.24:ℝ) < 2*48*0.8*0.81*3780/(3780+2*48*0.8)-48*0.8^2-24 ∧
    (34.1:ℝ) < 2*96*0.8*0.81*3780/(3780+2*96*0.8)-96*0.8^2-24 := by norm_num

end UnifiedTheory.Audit.WilsonBallGap
