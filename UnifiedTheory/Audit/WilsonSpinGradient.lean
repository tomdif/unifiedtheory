/-
Scalar part of WILSON_SPIN_GRADIENT.md. The representation and operator
arguments are in the accompanying text.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSpinGradient

def c (n : ℝ) := n*(n+2)
def w (n : ℝ) := 2*c n/(n+1)
def p (n : ℝ) := n/(2*(n+1))
def q (n : ℝ) := (n+2)/(2*(n+1))

theorem fund_prob {n : ℝ} (hn : 0 < n) : p n + q n = 1 := by
  unfold p q
  field_simp
  ring

theorem fund_marks {n : ℝ} (hn : 0 < n) :
    p n * (n+2) = w n /4 ∧ q n * n = w n /4 := by
  unfold p q w c
  constructor <;> field_simp <;> ring

theorem fund_edge {n : ℝ} (hn : 0 < n) :
    p n * (n+2)+q n * n = w 1*w n/6 := by
  rw [(fund_marks hn).1,(fund_marks hn).2]
  norm_num [w,c]
  ring

theorem shared_path {n : ℝ} (hn : 0 < n) :
    p n ^2*(n+2)+q n ^2*n = (w 1*w n/6)/2 := by
  unfold p q w c
  field_simp
  ring

theorem weight_dom {n : ℝ} (hn : 1 ≤ n) : w n ≤ c n := by
  have hp : 0 < n := by linarith
  unfold w c
  rw [div_le_iff₀ (by positivity : 0 < n+1)]
  linarith only [mul_nonneg (show 0 ≤ n*(n+2) by positivity) (sub_nonneg.mpr hn)]

theorem higher_weight {n : ℝ} (hn : 2 ≤ n) : 32*c n ≤ 9*(w n)^2 := by
  have hp : 0 < n := by linarith
  unfold w
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (n+1)^2)]
  unfold c
  have h0 := mul_nonneg (sub_nonneg.mpr hn) (by positivity : 0 ≤ (n+4)*n*(n+2))
  linarith only [h0]

theorem nonfund_edge {n m v : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h : 3*v^2 ≤ c n*c m) : 6*v ≤ w n*w m := by
  have hn' : 0 < n := by linarith
  have hm' : 0 < m := by linarith
  have h0 : 0 ≤ w n*w m := by unfold w c; positivity
  have h1 := mul_le_mul (higher_weight hn) (higher_weight hm)
    (show 0 ≤ 32*c m by unfold c; positivity) (by positivity)
  have h2 : (6*v)^2 ≤ (w n*w m)^2 := by
    linarith only [h,h1,sq_nonneg (w n*w m)]
  by_contra hneg
  have h3 := lt_of_not_ge hneg
  linarith only [h2,mul_pos (sub_pos.mpr h3) (show 0 < 6*v+w n*w m by linarith)]

theorem self_cost : (9:ℝ)/(4*6)*(w 2/c 2) = 1/4 := by norm_num [c,w]

theorem adjoint_channel : (6*w 1+w 2)/(6*c 1+c 2) = 35/39 := by norm_num [c,w]

def a : ℝ := 161/208
def b : ℝ := 145/1664
def D (x : ℝ) := 9-6*x+(1-a)*x^2+b*x^3/3
def seed (x : ℝ) := x+a*x^2/6

theorem second_cost : (3:ℝ)/8+(3:ℝ)/8*(35/39)+1/4*1/4 = a := by norm_num [a]

theorem eligible_links :
    (3:ℝ)/8 + 35/104*(6*w 1/(6*w 1+w 2)) + 1/16 = 145/208 := by norm_num [c,w]

theorem third_gain : (145:ℝ)/208*(1/4)*(1/2) = b := by norm_num [b]

theorem completion_square (x s : ℝ) :
    6*(x+(s^2-(1-a)*x^2-b*x^3/3)/6-s) = (3-s)^2-D x := by
  unfold D
  ring

theorem tail_identity (x t : ℝ) :
    let y := a*x^2/6
    (x+y+t)^2-(1-a)*x^2-b*x^3/3 =
      6*y+2*x*((a-b)*x^2/6)+2*x*t+(y+t)^2 := by
  dsimp
  ring

theorem seed_room {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 202/125) :
    seed x < 3 ∧ D x ≤ (3-seed x)^2 := by
  unfold seed D a b
  constructor
  · nlinarith only [hx,hu,mul_le_mul hu hu hx (by norm_num)]
  · linarith only [show 0 ≤ x^3 by positivity,show 0 ≤ x^4 by positivity]

theorem D_decreasing {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    D y ≤ D x := by
  have hx' : x ≤ 2 := hxy.trans hy
  have hy' := hx.trans hxy
  have h1 := mul_le_mul hx' hx' hx (by norm_num)
  have h2 := mul_le_mul hy hy hy' (by norm_num)
  have h3 := mul_le_mul hx' hy hy' (by norm_num)
  have h4 : 0 ≤ 6-(1-a)*(x+y)-b*(x*x+x*y+y*y)/3 := by
    unfold a b
    linarith only [hx',hy,h1,h2,h3]
  unfold D
  linarith only [mul_nonneg h4 (sub_nonneg.mpr hxy)]

theorem profile_endpoint : D (202/125) = 4062829/243750000 ∧
    (387/1000:ℝ)^2 < 9*D (202/125) ∧ (387:ℝ)/1000 < 2*(1-a)*(202/125) := by
  norm_num [D,a,b]

theorem profile_four_tenths : D (8/5) = 19/195 ∧
    (936/1000:ℝ)^2 < 9*D (8/5) ∧
    ((936:ℝ)/1000-2*(1-a)*(8/5))^2 < 4*D (8/5) := by norm_num [D,a,b]

theorem radius_mapping {x s : ℝ} (h : (3-s)^2=D x) :
    x+(s^2-(1-a)*x^2-b*x^3/3)/6 = s := by
  linarith only [completion_square x s,h]

theorem gap_combination {l h r x g : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h) (hn : 0 < l+h)
    (hg : g < 2*r+2*(1-a)*x) (hu : g < 3*r) :
    ((3-r-(1-a)*x)*l+(3-r)*h)/3 + g*(l/6+h/9) < l+h := by
  rcases lt_or_eq_of_le hl with hp|hp
  · linarith only [mul_lt_mul_of_pos_right hg hp,mul_le_mul_of_nonneg_right hu.le hh]
  · have hh' : 0 < h := by linarith
    linarith only [mul_le_mul_of_nonneg_right hg.le hl,mul_lt_mul_of_pos_right hu hh']

end UnifiedTheory.Audit.WilsonSpinGradient
