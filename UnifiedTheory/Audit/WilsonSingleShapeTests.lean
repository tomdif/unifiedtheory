/-
Finite algebra in the longer-ring correction, anchoring, one-shape
pressure estimates and parity-slab test. The law of a ring, validity
of the analytic estimates, physical hypotheses and Wilson inputs are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonSingleShapeTests

theorem changed_lags (a b c d z Z u : ℝ) :
    (a + u + b - z) - (c + u + d - Z) = a-c+(b-d)+(Z-z) := by ring

theorem entropy_cost (i t y z m : ℝ)
    (hi : i ≤ 32*m) (ht : t ≤ 2*m) (hz : z ≤ y) :
    i+t+(z-y) ≤ 34*m := by linarith

theorem reversal_slack (e h m : ℝ) (he : 0 ≤ e) (hm : 0 ≤ m)
    (hh : h ≤ 40*m) :
    e*h*32 ≤ e*m*32*64 := by
  nlinarith [mul_le_mul_of_nonneg_left hh he, mul_nonneg he hm]

theorem root_triangular (x y : ℝ) :
    (x^2-y^2)^2 ≤ 2*(x-y)^2*(x^2+y^2) := by
  nlinarith [sq_nonneg ((x-y)^2)]

theorem entropy_telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, (f k-f (k+1))) = f 0-f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

theorem paired_telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, (f k-f (k+1))) +
    (∑ k ∈ range n, (f (n+k)-f (n+(k+1)))) = f 0-f (n+n) := by
  have h := entropy_telescope (fun k => f (n+k)) n
  simp only [Nat.add_zero] at h
  rw [entropy_telescope, h]
  ring

theorem affine_removed (a b t : ℝ) :
    (a+b*(t/4))-(a+b*t)+3*t*b/4 = 0 := by ring

theorem two_tilts (x y v w e : ℝ)
    (h : |x-y| ≤ e) (k : |v-w| ≤ e) :
    |(x-v)-(y-w)| ≤ 2*e := by
  rw [abs_le] at h k ⊢
  constructor <;> linarith

theorem common_mass_margin (x y m : ℝ)
    (hm : 0 < m) (hx : x ≤ m) (hy : y ≤ m) :
    (20*x+y)/(768*m) < 1/8 := by
  rw [div_lt_iff₀ (by positivity : 0 < 768*m)]
  linarith

theorem three_pressures (p q r a : ℝ)
    (h : p ≤ a+q) (k : q ≤ a+r) (l : r ≤ a) : p ≤ 3*a := by linarith

theorem scaled_secant (z v w s r : ℝ)
    (h : z ≤ v+(s-3/4)*(4*(v-w))+r)
    (hs : 0 ≤ s) (ht : s ≤ 1/2) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    z ≤ 3*w+r := by
  nlinarith [mul_nonneg hs hw, mul_nonneg (sub_nonneg.mpr ht) hv]

theorem short_transport (y z : ℝ) (hy : y ≤ 8192*z) :
    16*(4/10^7)*y ≤ 2^17*(4/10^7)*z := by linarith

theorem control_short (z x c l w r : ℝ) (hr : 0 ≤ r)
    (hz : z ≤ 3*x+21*c+(4/10^7)*l+2^17*(4/10^7)*w)
    (hx : x ≤ r) (hc : c ≤ 12*r/(128*19))
    (hl : l ≤ r) (hw : w ≤ 4*r) : z ≤ 4*r := by linarith

theorem growth_product (r s x z : ℝ) (hx : 0 ≤ x)
    (hs : s ≤ r+18*x*z/128+x) (hz : z ≤ 4*r) :
    s+16/9 ≤ (1+9*x/16)*(r+16/9) := by
  nlinarith [mul_le_mul_of_nonneg_left hz hx]

theorem average_bound (n b z : ℝ) (hn : 2 ≤ n) (hb : 0 ≤ b)
    (hz : z ≤ b+(15/2)*(12/128)*(n/(n-1))*b) : z ≤ 3*b := by
  have he : n/(n-1) ≤ 2 := (div_le_iff₀ (by linarith : 0 < n-1)).mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right he hb]

theorem purity_margin (y z : ℝ) (hy : y < 24/1000)
    (hz : z-y ≤ 20/1000) : 2*z-y < 64/1000 := by linarith

theorem superlevel (a b x e : ℝ)
    (h : (2/3)*b-16*e ≤ 2*x) (k : 2*x/3 ≤ a+b/9) :
    b/9-16*e/3 ≤ a := by linarith

theorem median_sum (a b c d e p q : ℝ)
    (hp : p/9-16*e/3 ≤ c) (hq : q/9-16*e/3 ≤ d)
    (he : (a+b)/2 ≤ p+q) : (a+b)/18-32*e/3 ≤ c+d := by linarith

theorem agreement_covariance (a b c e : ℝ)
    (h : (a+b)/18-32*e/3 ≤ a+b-2*c) :
    c ≤ (17/18)/2*(a+b)+16*e/3 := by linarith

theorem channel_allowance (x y v w a b c d t : ℝ)
    (hx : x ≤ y+6*t) (hv : v ≤ a+6*t) (hw : w ≤ b+6*t)
    (hy : y ≤ c/2*(v+w)+d)
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    x ≤ c/2*(a+b)+(d+12*t) := by
  nlinarith [mul_le_mul_of_nonneg_left hv hc,
    mul_le_mul_of_nonneg_left hw hc, mul_le_mul_of_nonneg_right hc' ht]

theorem alternation_A (q r d : ℝ) (h : r ≤ (q+r)/4+d) :
    r ≤ q/3+4*d/3 := by linarith

theorem alternation_B (q r d : ℝ) (h : r ≤ 17/36*(q+r)+d) :
    r ≤ (17/19)*q+36*d/19 := by linarith

theorem iterate (q : ℕ → ℝ) (b d : ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (h0 : q 0 ≤ 1)
    (h : ∀ k, q (k+1) ≤ b*q k+(1-b)*d) (k : ℕ) :
    q k ≤ b^k+d := by
  induction k with
  | zero => rw [pow_zero]; linarith
  | succ k ih =>
    rw [pow_succ]
    nlinarith [h k, mul_le_mul_of_nonneg_left ih hb]

theorem closing_pair (a b c t : ℝ)
    (ha : a ≤ t) (hb : b ≤ t) (ht : 0 ≤ t) (h : 0 ≤ b)
    (hc : c^2 ≤ a*b) : |c| ≤ t := by
  have h1 : c^2 ≤ t^2 := by
    rw [sq t]
    exact hc.trans (mul_le_mul ha hb h ht)
  rw [abs_le]
  constructor <;> nlinarith

theorem agreement_margin : (16:ℝ)/3/10^23 + 12/10^24 < 1/10^22 := by norm_num

theorem variance_margin : (1:ℝ)/10^21 + 12/10^24 < 2/10^21 := by norm_num

theorem sweep_margin_A : (1/3:ℝ)^47+4/10^21 < 1/10^20 := by norm_num

theorem sweep_margin_B : (17/19:ℝ)^511+18/10^22 < 1/10^20 := by
  rw [show (511:ℕ) = 7*73 by norm_num, pow_mul]
  norm_num

end UnifiedTheory.Audit.WilsonSingleShapeTests
