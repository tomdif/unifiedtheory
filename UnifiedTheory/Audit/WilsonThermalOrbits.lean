/-
Scalar polynomial, overlap and trace estimates for WILSON_THERMAL_ORBITS.md.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonThermalOrbits

theorem cubic_positive {R : ℝ} (hr : 1 ≤ R) :
    0 ≤ R^3 - 4*R+4 := by
  nlinarith [mul_nonneg (show 0 ≤ R by linarith) (sq_nonneg (R-2)), sq_nonneg (R-1)]

theorem gram_factor {R c w : ℝ} (hc : R^2=2+2*c) :
    R^3*(w-w^2)+4*(R-1)*(w^2-1+c^2) =
    (R-w)*((R^3-4*R+4)*(w-1)+(R^2-2)^2) := by
  have he : c=(R^2-2)/2 := by linarith
  rw [he]
  ring

theorem small_sum {R a b : ℝ} (hr : 1 ≤ R) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hw : a+b ≤ 1) :
    0 ≤ R*(a+b-(a+b)^2)+4*(R-1)*a*b := by
  have hv : 0 ≤ a+b-(a+b)^2 := by nlinarith
  have hp : 0 ≤ R-1 := by linarith
  have hp' : 0 ≤ R := by linarith
  positivity

theorem large_sum {R c a b : ℝ} (hr : 1 ≤ R) (hc : R^2=2+2*c)
    (hw : 1 ≤ a+b) (hu : a+b ≤ R)
    (hg : (a+b)^2-1+c^2 ≤ R^2*a*b) :
    0 ≤ R*(a+b-(a+b)^2)+4*(R-1)*a*b := by
  have hrp : 0 < R := by linarith
  have hm := mul_nonneg (sub_nonneg.mpr hu)
    (add_nonneg (mul_nonneg (cubic_positive hr) (sub_nonneg.mpr hw))
      (sq_nonneg (R^2-2)))
  rw [← gram_factor hc] at hm
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hrp)).mp
  linarith only [hm, mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hr)]

theorem overlap {R c a b : ℝ} (hr : 1 ≤ R) (hc : R^2=2+2*c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a+b ≤ R)
    (hg : (a+b)^2-1+c^2 ≤ R^2*a*b) :
    2*(2/R-1)*a*b ≤ a*(1-a)+b*(1-b) := by
  have hs : 0 ≤ R*(a+b-(a+b)^2)+4*(R-1)*a*b := by
    rcases le_total (a+b) 1 with h|h
    · exact small_sum hr ha hb h
    · exact large_sum hr hc h hu hg
  have hrp : 0 < R := by linarith
  field_simp
  linarith only [hs]

theorem coefficient_lower {R c : ℝ} (hr : 0 < R) (hu : R ≤ 2)
    (hc : R^2=2+2*c) :
    (1-c)/4 ≤ 2/R-1 := by
  have h : 0 ≤ (2-R)*(8-R*(2+R)) := by
    apply mul_nonneg
    · linarith
    · nlinarith
  field_simp
  linarith only [h,congrArg (fun x => R*x) hc]

theorem crossing_poly {c : ℝ} (hl : 1/2 ≤ c) (hu : c ≤ 51/100) :
    169*c^3-143*c^2+27*c+1 ≤ 0 := by
  have hp : 0 ≤ 169*((51/100)^2+51/100*c+c^2)-143*(51/100+c)+27 := by
    nlinarith
  have h := mul_nonneg (sub_nonneg.mpr hu) hp
  linarith only [h]

theorem crossing_coeff {R c : ℝ} (hr : 0 < R) (hc : R^2=2+2*c)
    (hl : 1/2 ≤ c) (hu : c ≤ 51/100) : 1/13 ≤ c*(2/R-1) := by
  have hs : (R*(1+13*c))^2 ≤ (26*c)^2 := by
    rw [mul_pow, hc]
    linarith only [crossing_poly hl hu]
  have hc' : 0 < c := by linarith
  have h : R*(1+13*c) ≤ 26*c := le_of_sq_le_sq hs (by positivity)
  field_simp
  linarith only [h]

theorem crossing_cost {c eta G v : ℝ} (he : 0 ≤ eta) (hG : 0 ≤ G)
    (hl : 1/2 ≤ c) (hv : 1/13 ≤ c*v) (hp : v*(c-eta) ≤ G) :
    1 ≤ 13*G+2*eta := by
  rcases le_total eta c with h|h
  · have hm := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr h)
    have hc := mul_le_mul_of_nonneg_right hp (show 0 ≤ c by linarith)
    apply (mul_le_mul_iff_right₀ (show 0 < c by linarith)).mp
    linarith only [hm,hc,mul_le_mul_of_nonneg_right hl he]
  · linarith

theorem near_cost {c eta G v : ℝ} (he : 0 ≤ eta) (hG : 0 ≤ G)
    (hl : 1/2 ≤ c) (hv : (1-c)/4 ≤ v) (hp : v*(c-eta) ≤ G) :
    1-c ≤ 8*G+eta := by
  rcases le_total eta c with h|h
  · have hm := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr h)
    apply (mul_le_mul_iff_right₀ (show 0 < c by linarith)).mp
    linarith only [hm,hp,mul_le_mul_of_nonneg_right hl he,
      mul_le_mul_of_nonneg_right hl hG]
  · linarith

theorem single_step {x y : ℝ} (hl : 1/2 ≤ x) (hr : y < 1/2)
    (hd : x-y ≤ 1/100) : 1/2 ≤ x ∧ x ≤ 51/100 := by
  exact ⟨hl,by linarith⟩

theorem generator_exception {d : ℝ} (hd : 1/100 ≤ d) :
    1 ≤ 10000*d^2 := by nlinarith

theorem orbit_sum {ι : Type*} (I : Finset ι) (m g e cost : ι → ℝ)
    (d b : ℝ) (hg : ∑ i ∈ I, g i ≤ d) (he : ∑ i ∈ I, e i = d)
    (hb : ∑ i ∈ I, cost i = 2*b)
    (hm : ∀ i ∈ I, m i ≤ 13*g i+2*e i+10000*cost i) :
    ∑ i ∈ I, m i ≤ 15*d+20000*b := by
  have h := Finset.sum_le_sum hm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,he,hb] at h
  linarith

theorem trace_ratio {z d a k r y : ℝ} (hr : 0 ≤ r)
    (hy : y ≤ k + d*z/a) (hm : z ≤ 15*d*z+r*y) :
    z*(1-(15+r/a)*d) ≤ r*k := by
  simp only [div_eq_mul_inv] at hy ⊢
  linarith only [hm,mul_le_mul_of_nonneg_left hy hr]

theorem half_budget {d a r : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (ha : 0 < a) (ha1 : a ≤ 1)
    (h : d/a ≤ 1/(2*(15+r))) : (15+r/a)*d ≤ 1/2 := by
  have hp : 0 < 2*(15+r) := by positivity
  rw [le_div_iff₀ hp] at h
  have hj : d ≤ d/a := (le_div_iff₀ ha).mpr (by nlinarith)
  simp only [div_eq_mul_inv] at h hj ⊢
  linarith only [h,hj]

theorem double_bound {z x r k : ℝ} (hz : 0 ≤ z) (hx : x ≤ 1/2)
    (hb : z*(1-x) ≤ r*k) : z ≤ 2*r*k := by
  nlinarith

theorem half_round {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) :
    (w ≤ 1/2 → w ≤ 2*w*(1-w)) ∧
    (1/2 ≤ w → 1-w ≤ 2*w*(1-w)) := by
  constructor <;> intro h <;> nlinarith

theorem cube_round {w i : ℝ} (h1 : w-i ≤ 2*w*(1-w)) (h2 : i-w ≤ 2*w*(1-w))
    :
    w^2-i ≤ 3*w*(1-w) ∧ i-w^2 ≤ 3*w*(1-w) := by
  constructor <;> nlinarith

theorem entropy_error {m y h d : ℝ} (hm : 0 ≤ m) (hm2 : m ≤ 2*d)
    (hy : y ≤ 3*d) (hy2 : -3*d ≤ y) (he : h = m+y) :
    -5*d ≤ h ∧ h ≤ 5*d := by constructor <;> linarith

end UnifiedTheory.Audit.WilsonThermalOrbits
