/-
Algebra and Hilbert-space inequalities used in WILSON_UNEQUAL_LINKS.md.
The integral disintegrations, pair bounds and finite certificates are external.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonUnequalLinks

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ip" => inner ℝ

theorem residual_single (q p h f : E) (l : ℝ)
    (h₁ : ip q p = ip h p) (h₂ : ip f p = ip p p) :
    l^2 * ip p p + 2*l*ip (h-l • f) p ≤ ip q q := by
  have t := real_inner_self_nonneg (x := q - l • p)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm q p] at t
  rw [h₁] at t
  rw [inner_sub_left, real_inner_smul_left, h₂]
  linarith only [t]

theorem residual_square (x y : E) (l r : ℝ) (hr : 0 < r) :
    -(l^2*ip y y/r) - r * ip x x ≤ 2*l*ip x y := by
  have h := real_inner_self_nonneg (x := r • x + l • y)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x y] at h
  field_simp
  linarith only [h]

theorem pad_gradient (p q : E) {η m z : ℝ} (hm : m < η) :
    2*(m-z) * ip p q ≤ (m-z)^2/(η-m)*ip p p + (η-m)*ip q q := by
  have h := real_inner_self_nonneg (x := (m-z) • p - (η-m) • q)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm p q] at h
  have he : 0 < η-m := sub_pos.mpr hm
  field_simp
  linarith only [h]

theorem mean_increment (x y z : E) (a b : ℝ)
    (h : ip x x = ip y y) :
    ip (a • (z+x)-b • (z+y)) (x-y) =
       (a+b)/2 * ip (x-y) (x-y) + (a-b)*ip z (x-y) := by
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,
    inner_add_left,real_inner_comm y x,h]
  ring

theorem distance_lower (x y : E) (k : ℝ) (h : k * ip y y ≤ ip x y)
    (hk : 0 ≤ k) : k^2*ip y y ≤ ip x x := by
  have t := real_inner_self_nonneg (x := x - k • y)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x y] at t
  linarith only [t,mul_le_mul_of_nonneg_left h hk]

theorem mean_loss (x y : E) (u : ℝ)
    (h : 2 * ip x y ≤ u * (ip x x + ip y y)) :
    (1-u)*(ip x x + ip y y) ≤ ip (x-y) (x-y) := by
  simp only [inner_sub_left,inner_sub_right,real_inner_comm x y]
  linarith

end Hilbert

theorem failure_test {g h j l d c t r : ℝ}
    (h₁ : 4*(4-7*c+3*t) < 4*g*(1-c) - d)
    (h₂ : 4*l - r*(4*(4-7*c+3*t)-8*h*(1-c)+h^2) ≤ d)
    (hj : j = 1) :
    0 < g*(j-c)-(4*j-7*c+3*t)-l+r*((4*j-7*c+3*t)-2*h*(j-c)+h^2*j/4) := by
  subst j
  linarith only [h₁,h₂]

theorem separation {a x b : ℝ} (ha : a ≤ 1) (hb : b < 0)
    (hs : x + b*a < 0) : x + b < 0 := by
  linarith only [hs,mul_nonpos_of_nonpos_of_nonneg hb.le (sub_nonneg.mpr ha)]

theorem zero_separation {b x : ℝ} (h : b < 0) (e : x = 0) : x + b < 0 := by
  linarith

theorem slope_loss {a b k t s v r : ℝ}
    (hu : k ≤ (a+b)/2) (hv : 0 ≤ v) (h : -(t^2/48) ≤ (a-b)*t)
    (hc : t^2 ≤ s^2*v) (hr : r = (a+b)/2*v+(a-b)*t) :
    (k-s^2/48)*v ≤ r := by
  linarith only [hr,h,hc,mul_le_mul_of_nonneg_right hu hv]

theorem cf_difference {a b c d x y : ℝ}
    (hy : x ≤ y) (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hc : c = 1/a) (hd : d = 1/b) (he : a ≤ b) (hf : b-a ≤ (y-x)/6) :
    0 ≤ c-d ∧ c-d ≤ (y-x)/96 := by
  have h1 : 0 < a := by linarith
  have h2 : 0 < b := by linarith
  have h3 : (16:ℝ) ≤ a*b := by nlinarith
  subst c d
  constructor
  · field_simp
    linarith
  · field_simp
    linarith only [hf,mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hy)]

theorem chord {a d m : ℝ} (ha : 0 < a) (h : 0 ≤ d) (hd : d ≤ m) :
    1/(a+d) ≤ (a+m-d)/(a*(a+m)) := by
  have hm : 0 ≤ m := h.trans hd
  field_simp
  nlinarith only [mul_nonneg h (sub_nonneg.mpr hd)]

theorem chord_mean {t u m : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hum : u ≤ m)
    (s : ℝ) (hs : s = t*u/(t+m)) :
    s < t ∧ t*((t-s+m-u)/((t-s)*(t-s+m))) ≤ 1 := by
  have hm : 0 ≤ m := hu.trans hum
  have h : s < t := by
    rw [hs, div_lt_iff₀ (by positivity : 0 < t+m)]
    nlinarith
  refine ⟨h, ?_⟩
  have h1 : 0 < t-s := sub_pos.mpr h
  have h2 : s*(t+m) = t*u := (eq_div_iff (by positivity : t+m ≠ 0)).mp hs
  field_simp
  nlinarith only [h2,sq_nonneg s]

theorem mixed_price {V E D w : ℝ} (hV : 0 ≤ V*E) (hD : 0 ≤ D)
    (hw : 0 < w) :
    2*Real.sqrt (V*E*D) ≤ (V/w)*E+w*D := by
  have h := sq_nonneg (Real.sqrt (V*E) - w*Real.sqrt D)
  rw [Real.sqrt_mul hV]
  have h1 := Real.sq_sqrt hV
  have h2 := Real.sq_sqrt hD
  field_simp
  linarith only [h,h1,congrArg (fun x => w^2 * x) h2]

theorem budget {a b x z : ℝ} (ha : 0 < a) (hz : 0 < z)
    (h : x ≤ (1/z-b)/a-1) : z*(a+b+a*x) ≤ 1 := by
  have h1 : x+1 ≤ (1/z-b)/a := by linarith
  rw [le_div_iff₀ ha] at h1
  have h2 : (x+1)*a+b ≤ 1/z := by linarith
  rw [le_div_iff₀ hz] at h2
  linarith

theorem pair_ceiling : (18427198:ℝ)/100000000 < 185/1000 := by norm_num
theorem complement_ceiling :
    22/25 < 2*(1-3*(185/1000:ℝ))/(1-185/1000) := by norm_num

theorem last_sum {Y E S : ℝ} (hE : 0 ≤ E)
    (h : 684/1000*Y ≤ 684/1000*(391653721/1000000000)*E + S) :
    12/1000*E ≤ (6*(22/25)-5)*E - 6*(114/1000)*Y + S := by
  linarith

end UnifiedTheory.Audit.WilsonUnequalLinks
