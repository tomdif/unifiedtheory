/-
  Finite steps for WILSON_SIX_LINK_LABELS.md.
  The transfer estimates, probabilities and limits are analytic inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSixLinkLabels
open Real Finset

theorem short_even_size {k : ℕ} (he : 2 ∣ k) (hl : 4 ≤ k) (hu : k ≤ 7) :
    k=4 ∨ k=6 := by omega

theorem odd_edge_budget {e p k : ℕ} (he : 2 ∣ e) (hl : 4 ≤ e)
    (hu : k ≤ 7) (h : e+2*p ≤ k) :
    (e=4 ∧ p ≤ 1) ∨ (e=6 ∧ p=0) := by omega

theorem parity_crossing_pairs {black white cross : ℕ}
    (hb : 2*black+cross=3) (hw : 2*white+cross=3) :
    (cross=3 ∧ black=0 ∧ white=0) ∨ (cross=1 ∧ black=1 ∧ white=1) := by
  omega

theorem square_coefficient : (1:ℚ)/2^4*(1/4)^3 = 1/2^10 := by norm_num

theorem six_coefficient : (1:ℚ)/2^6*(1/4)^5 = 1/2^16 := by norm_num

theorem moment_product (t x y : ℝ) :
    ((1+t*x)/2-(1-t*x)/2)*((1+t*y)/2-(1-t*y)/2)=t^2*x*y := by
  ring

theorem grid_square {x y z : ℝ} :
    (x-z)^2 ≤ 2*(x-y)^2+2*(y-z)^2 := by
  linarith only [sq_nonneg (x-2*y+z)]

theorem affine_divergence {a b u v d : ℝ} (hd : 0 < d)
    (h : d ≤ a+b*v) :
    ((a+b*u)-(a+b*v))^2/(a+b*v) ≤ b^2*(u-v)^2/d := by
  rw [show ((a+b*u)-(a+b*v))^2=b^2*(u-v)^2 by ring]
  exact div_le_div_of_nonneg_left (by positivity) hd h

theorem sample_powers {x : ℝ} (hx : 0 < x) :
    let V := x^8
    let j := x^7
    let p := j/V
    V*p^4=x^4 ∧ V*p^6=x^2 ∧ V*p^8=1 := by
  dsimp
  repeat' apply And.intro
  all_goals field_simp

theorem cost_powers {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let V := x^8
    let b := y^4
    let R := x^2*y^2
    b*(x^4)^2/(V*b^2)=1/b ∧
      R^2*(x^2)^2/(b^3*V)=1/b^2 ∧ y*x^2/R=1/y := by
  dsimp
  repeat' apply And.intro
  all_goals field_simp

theorem count_variance (k p r : ℝ) :
    k*p+k*(k-1)*r-(k*p)^2=k*p*(1-p)+k*(k-1)*(r-p^2) := by
  ring

theorem empty_ratio (x : ℝ) :
    (1-x)^2-(1-2*x)=x^2 := by ring

theorem contrast_damping (a x y : ℝ) :
    (1-(a*x)^2)+(1-(a*y)^2)=2-a^2*(x^2+y^2) := by
  ring

theorem frequency_cutoff {s x : ℝ} (hs : |s| ≤ 1) (hx : 2 ≤ |x|) :
    1/2 ≤ 1-s/x := by
  have hh := div_le_div_of_nonneg_left (abs_nonneg s) (by norm_num : (0:ℝ) < 2) hx
  have ht := le_abs_self (s/x)
  rw [abs_div] at ht
  linarith

theorem shared_center {ι : Type} (s : Finset ι) (p f : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hn : ∑ i ∈ s, p i=1)
    (ε : ℝ) (hc : ∑ i ∈ s, p i*f i < ε) :
    ∃ i ∈ s, f i < ε := by
  by_contra! h
  have ha : ∑ i ∈ s, p i*ε ≤ ∑ i ∈ s, p i*f i :=
    sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hp i hi))
  rw [← sum_mul,hn,one_mul] at ha
  exact (not_lt_of_ge ha) hc

theorem length_scale {k n : ℝ} (hn : 0 < n) (x : ℝ)
    (he : x^4=k/n) : n*x^4=k := by
  rw [he]
  field_simp

theorem quarter_trace (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^4+y^4 ≤ (x+y)^4 := by
  have h1 := mul_nonneg (pow_nonneg hx 3) hy
  have h2 := mul_nonneg hx (pow_nonneg hy 3)
  linarith only [h1,h2,sq_nonneg (x*y)]

theorem fourth_tail_term {x c : ℝ} (hx : 0 ≤ x) (hc : x ≤ c) :
    x^4 ≤ c^3*x := by
  rw [show x^4=x^3*x by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hc 3) hx

theorem fourth_tail {ι : Type} (s : Finset ι) (x : ι → ℝ)
    {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hu : ∀ i ∈ s, x i ≤ c/m) (hs : ∑ i ∈ s, x i ≤ c) :
    ∑ i ∈ s, x i ^ 4 ≤ c^4/m^3 := by
  calc
    _ ≤ ∑ i ∈ s, (c/m)^3*x i :=
      sum_le_sum (fun i hi => fourth_tail_term (hx i hi) (hu i hi))
    _ = (c/m)^3 * ∑ i ∈ s, x i := by rw [mul_sum]
    _ ≤ (c/m)^3*c := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = c^4/m^3 := by field_simp

theorem long_tail {p q r z : ℝ} (h : q ≤ z*p) (hk : p ≤ r) (hz : 0 ≤ z) :
    q ≤ z*r := h.trans (mul_le_mul_of_nonneg_left hk hz)

theorem cycle_rates :
    (144:ℚ)/(12*4^7) = 3/4096 ∧
    (576:ℚ)/(12*4^7) = 3/1024 ∧
    (192:ℚ)/(12*4^7) = 1/1024 := by norm_num

theorem product_variance (a x : ℝ) :
    (1+a*x)/2*(1-a*x)^2 + (1-a*x)/2*(-1-a*x)^2 = 1-a^2*x^2 := by ring

theorem gaussian_precision {c : ℝ} (hc : 0 < c) :
    1/(((1:ℝ)-(1/65536)^2)/(c*(1/65536)^2)) = c/(2^32-1) := by
  field_simp
  ring

theorem midpoint_squares (x a b : ℝ) :
    ((x-a)^2+(x-b)^2)/4 = (x-(a+b)/2)^2/2 + (a-b)^2/8 := by ring

theorem product_loss (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) :
    1-x*y ≤ (1-x)+(1-y) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem finite_prefix_allowance :
    (3:ℚ)/1024/(2^32-1)/4*10^11 < 17054/10^6 ∧
    (17054:ℚ)/10^6+2375/10^5 < 4082/10^5 := by norm_num

end UnifiedTheory.Audit.WilsonSixLinkLabels
