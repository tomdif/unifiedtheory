/-
Scalar checks for WILSON_TWO_LENGTH_FOLD.md.
The spectral comparisons and analytic continuation are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonTwoLengthFold

theorem offset_gap {δ h w : ℝ} (hd : 0 ≤ δ) (hw : w ≤ 1/8)
    (hc : 2*w*h ≤ δ/32) : δ/2 ≤ (1-2*w)*δ-2*w*h := by
  linarith only [hd,hc,mul_le_mul_of_nonneg_right hw hd]

theorem half_gap {δ h : ℝ} (hd : 0 ≤ δ) (hh : h ≤ δ/10^8) :
    δ/3 ≤ δ/2-h/2 := by linarith

theorem clock_one {a B δ R : ℝ} (hd : 0 ≤ δ) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (ha : 10^8*R ≤ (a-B)*δ) : 10^6*R ≤ (a-B/4)*δ/2-8*R := by
  linarith only [ha,hr,mul_nonneg hb hd]

theorem clock_two {A B δ Q R : ℝ} (hd : δ ≤ Q) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (hc : 10^60*R ≤ Q*B) (ha : 32*Q*B ≤ A*δ) : Q*B ≤ (A-B/4)*δ/3-8*R := by
  linarith only [ha,hr,hc,mul_le_mul_of_nonneg_right hd hb]

theorem first_fold_budget {u v T R : ℝ} (hr : 0 ≤ R) (hu : u ≤ 2*R+10^8*v)
    (hv : 10^60*v ≤ T) (hT : 10^60*R ≤ T) : u+8*R ≤ T/1000 := by
  linarith

theorem second_fold_budget {u T R : ℝ} (hr : 0 ≤ R)
    (hu : u ≤ 33*T/10^8) (hT : 10^60*R ≤ T) : u+8*R ≤ T/1000 := by
  linarith

theorem folded_tail {z r s T : ℝ} (ht : 0 ≤ T) (hz : z ≤ T/1000)
    (hs : s-r ≥ T/4) : z-(s-r)/4 ≤ -T/32 := by linarith

theorem compare_readings {A B u v ε : ℝ} (hu : (1-ε)*A ≤ u)
    (hv : v ≤ (1+ε)*B) (hk : u ≤ v+ε) (hB : 1 ≤ B)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) : A ≤ (1+6*ε)*B := by
  have h : (1-ε)*A ≤ (1+2*ε)*B := by
    linarith only [hu,hv,hk,mul_le_mul_of_nonneg_left hB he]
  have hp : 0 < 1-ε := by linarith
  apply le_of_mul_le_mul_left _ hp
  have hm : 0 ≤ 3*ε*(1-2*ε) :=
    mul_nonneg (by positivity) (by linarith)
  linarith only [h,mul_nonneg hm (show 0 ≤ B by linarith)]

theorem monotone_exponents {x y z w : ℝ} (hh : y ≤ (1-w)*x)
    (hz : x-y ≤ z) : w*x ≤ z := by linarith

theorem real_slope {hB hs w : ℝ} (hw : 0 < w)
    (hn : 0 ≤ hs) (hh : hB ≤ (1-w)*hs) : w*hB ≤ hs-hB := by
  linarith only [hh,mul_le_mul_of_nonneg_left (show hB ≤ hs by
    linarith only [hh,mul_nonneg hw.le hn]) hw.le]

theorem interval_mass {t : ℝ} (hu : t ≤ 1/3) :
    (11/9)*(2/3+t) ≤ 1+t*(2/3) := by linarith

theorem slit_fraction : 1-(9:ℝ)/11 > 1/6 ∧ (1:ℝ)/3*(1/6)/3 = 1/54 := by norm_num

theorem disc_window {x : ℝ} (hl : 1-3/4 ≤ x) (hh : x ≤ 1+3/4) :
    1/8 ≤ x-1/8 ∧ x-1/8 ≤ 13/8 := by constructor <;> linarith

theorem disc_room : 13*100 < (2:ℕ)^50 ∧ 16*3^100 < (10:ℕ)^60 := by decide

theorem propagated_value {R p z : ℝ} (hr : 0 ≤ R) (hp : 1/54 ≤ p) (hz : z ≤ R) :
    z-10^5*R*p ≤ -1000*R := by
  linarith only [hr,hz,mul_le_mul_of_nonneg_left hp hr]

theorem cube_gap {B g δ h : ℝ} (h0 : 0 ≤ g)
    (hc : h*B ≤ δ/4) (hg : δ ≤ (g+h)*(2*B-1)) (hh : 0 ≤ h) :
    δ/4 ≤ g*B := by linarith

theorem cube_time {t B δ Q P : ℝ} (hb : 1 ≤ B) (hd : 0 ≤ δ)
    (hu : δ ≤ Q) (hp : 0 ≤ P) (ht : 10^6*B*(P+Q) ≤ t*δ) :
    40000*B*(P+Q) ≤ (t-1/8)*δ := by
  linarith only [ht,hd,hu,mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ Q by linarith),
    mul_nonneg hp (show 0 ≤ B by linarith)]

end UnifiedTheory.Audit.WilsonTwoLengthFold
