/-
Scalar estimates in WILSON_SPARSE_ASPECTS.md.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSparseAspects

theorem midpoint_ratio {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) :
    1/2 ≤ ((s+t)/2-s/2)/(t-s/2) := by
  apply (le_div_iff₀ (by linarith : 0 < t-s/2)).2
  linarith

theorem midpoint_gap {g q h d : ℝ} (hq : 0 ≤ q) (hd : 1/2 ≤ d)
    (hh : h ≤ q/6) (hg : d*q-h ≤ g) : q/3 ≤ g := by
  linarith only [hh,hg,mul_le_mul_of_nonneg_right hd hq]

theorem sampled_ratio {s t x u : ℝ} (hs : 0 < s) (hu : 0 < u) (ht : s ≤ t)
    (hx : s ≤ x) (hb : t ≤ 256*s*u) : 1/(512*u) ≤ (x-s/2)/(t-s/2) := by
  have h : 0 < t-s/2 := by linarith
  apply (div_le_div_iff₀ (by positivity : 0 < 512*u) h).2
  linarith only [hb,hs,mul_le_mul_of_nonneg_right hx hu.le]

theorem sampled_gap {d g p q u : ℝ} (hu : 0 < u)
    (hq : 0 ≤ q) (hp : 512*p ≤ q*u) (hd : 1/(512*u) ≤ d)
    (hg : d*q-p/(2*u^2) ≤ g) : q/(1024*u) ≤ g := by
  have hh : q/(1024*u)+p/(2*u^2) ≤ (1/(512*u))*q := by
    field_simp
    linarith
  linarith only [hh,hg,mul_le_mul_of_nonneg_right hd hq]

theorem range_budget {R v B : ℝ} (hv : v ≤ R/2) (hr : R ≤ 2*B) (hr0 : 0 ≤ R) :
    v+8*R/3 ≤ 4*R ∧ v+8*R/3 ≤ 8*B := by
  constructor <;> linarith

theorem radial_budget {R v u : ℝ} (hu : u ≤ R^2-3*v^2) :
    u ≤ R^2 := by nlinarith

theorem cubed_sector {x P y g R b : ℝ} (hx : 0 < x)
    (hg : 0 < g)
    (h : g*x*y^2 ≤ 2048*P*b)
    (h3 : 81920000*P*b*R^2 < g*x^3) :
    100*y*R < x/2 := by
  by_contra! hh
  have hs : x^2 ≤ (200*y*R)^2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left hs (show 0 ≤ g*x by positivity)
  linarith only [h3,h4,mul_le_mul_of_nonneg_right h (sq_nonneg R)]

theorem curved_image_small {x L R : ℝ} (hx : 2*L ≤ x)
    (hr : R ≤ 4*L) : R/2 ≤ x := by linarith

theorem curved_image_large {x L r v z : ℝ} (hl : 0 ≤ L)
    (h : L*r/4 ≤ x) (hv : v ≤ 4*r) (hz : z=L*v) :
    z/16 ≤ x := by
  linarith only [h,hz,mul_le_mul_of_nonneg_left hv hl]

theorem slit_range {x L y B : ℝ} (hl : 0 < L) (hb : 0 ≤ B)
    (hx : 6*B/5 ≤ x) (hy : 0 ≤ y) : B ≤ 2*L+x+y := by linarith

theorem real_image (L : ℝ) : 2*L+L+L=4*L := by ring

theorem return_exponent {c g Q L : ℝ} (hL : 0 ≤ L)
    (h : g ≤ c*Q) : g*(4*L)/4 ≤ c*Q*L := by
  linarith only [mul_le_mul_of_nonneg_right h hL]

end UnifiedTheory.Audit.WilsonSparseAspects

