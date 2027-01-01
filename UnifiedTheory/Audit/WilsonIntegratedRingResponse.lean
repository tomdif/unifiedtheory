/-
  Finite steps for WILSON_INTEGRATED_RING_RESPONSE.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonIntegratedRingResponse
open Real Finset


theorem derivative_recovery {d s k x y f h : ℝ} (hk : 0 < k)
    (hf : f = 2*d*s*x) (hh : h = 2*k*d*s*y) :
    f - h/k = 2*d*s*(x-y) := by
  rw [hf,hh]
  field_simp

theorem sign_band {v w A : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hv' : v ≤ A) (hw' : w ≤ A) : -A ≤ v-w ∧ v-w ≤ A := by
  constructor <;> linarith

theorem level_upper {x y z F G A : ℝ} (hy : y*(z-x) ≤ G)
    (hc : G-F ≤ A) : y*(z-x) - F ≤ A := by
  linarith only [hy,hc]

theorem level_lower {x y z F G A : ℝ} (hy : G ≤ y*(x-z))
    (hc : F-G ≤ A) : F - y*(x-z) ≤ A := by
  linarith only [hy,hc]

theorem positive_area (x u : ℝ) :
    (u^2/2-x*u) - (x^2/2-x*x) = (u-x)^2/2 := by ring

theorem both_areas {u x l y : ℝ} (h : l ≤ y) (h' : y ≤ u)
    : (y-x)^2 ≤ (u-x)^2+(x-l)^2 := by
  rcases le_total y x with hy|hy
  · nlinarith [sq_nonneg (u-x)]
  · nlinarith [sq_nonneg (x-l)]

theorem band_cost {p n A a b : ℝ} (hp : p/2 ≤ A*(b-a)) (hn : n/2 ≤ A*(b-a)) :
    p+n ≤ 4*A*(b-a) := by linarith

theorem upper_shift {h a x y : ℝ} (hh : 0 < h) (hd : h*(x-y) ≤ a) :
    x ≤ y+a/h := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hh]
  linarith only [hd]

theorem lower_shift {h a x y : ℝ} (hh : 0 < h) (hd : h*(y-x) ≤ a) :
    y-a/h ≤ x := by
  rw [sub_le_comm, le_div_iff₀ hh]
  linarith only [hd]

theorem middle_range {l h u v : ℝ} (hl : 0 < l) (hh : h ≤ l)
    (hv : v-u ≤ 4/l) (hn : 0 ≤ h) :
    h*(v-u) ≤ 4 := by
  have hb := (le_div_iff₀ hl).mp hv
  by_cases hc : v ≤ u
  · have : h*(v-u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn (by linarith)
    linarith
  · nlinarith

theorem cover_mass {x y z t a e : ℝ} (he : 0 < e)
    (h : e^2*z ≤ x+y) (h1 : x ≤ 2*a*t) (h2 : y ≤ 2*a*t) :
    z ≤ 4*a*t/e^2 := by
  rw [le_div_iff₀ (by positivity : 0 < e^2)]
  linarith

theorem ring_scale (x : ℝ) (hx : 0 < x) :
    x^18 / (x^8)^3 = (1/x^3)^2 := by
  field_simp

theorem paired_eigenvalues (v : ℝ) :
    (v^2+1)/2-v = (v-1)^2/2 ∧ (v^2+1)/2+v = (v+1)^2/2 := by
  constructor <;> ring

theorem fourth_response (v : ℝ) :
    1 + v^4 - v^3*(1+v) = 1-v^3 := by ring

theorem interior_obstruction :
    let x := ((24:ℚ)/25)^8/3
    (19:ℚ)/100 < x - x^2/2 - x^4/4 - ((2:ℚ)/3)^8/2 ∧
        32*(2903/1000000:ℚ) < 19/100 := by norm_num

end UnifiedTheory.Audit.WilsonIntegratedRingResponse
