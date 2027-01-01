/-
WILSON_FOLDED_MOMENTA.md
Scalar estimates only. The positive kernel and the limiting spectra are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonFoldedMomenta

theorem half_power (x y : ℝ) :
    x^2-y^2=(x-y)*(x+y) := by ring

theorem midpoint_loss (x y : ℝ) :
    x^2+y^2-2*(x*y)=(x-y)^2 := by ring

theorem midpoint_sum (x y : ℝ) :
    x^2+y^2+2*(x*y)=(x+y)^2 := by ring

theorem modulus_average {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : X^2 ≤ 2) (h' : Y ≤ 2*X/3) : Y^2 ≤ 8/9 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 2*X/3+Y by positivity)]

theorem overlap_lower {E D a : ℝ} (hD : 0 < D) (hE : E < D/9)
    (h : D*(1-a^2) ≤ E) : 8/9 < a^2 := by
  apply lt_of_mul_lt_mul_left _ hD.le
  linarith

theorem multiplicity_cut {a b : ℝ} (h : a^2 ≤ 8/9)
    (hb : 0 ≤ b) (ha : b ≤ a) (g : 8/9 < b^2) : False := by nlinarith

theorem folded_variation {x y z f u : ℝ} (hu' : u ≤ 1)
    (hx : x ≤ 1+u) (hy : y ≤ 1+u) (hz : 1-u ≤ z) (hz' : z ≤ 1+u)
    (hl : 0 ≤ x+y-2*z) (hs : f^2 ≤ (x+y-2*z)*(x+y+2*z)) :
    f^2 ≤ 32*u := by
  have h1 : x+y-2*z ≤ 4*u := by linarith
  have h2 : x+y+2*z ≤ 8 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hl
  linarith

theorem carry_error {f u : ℝ} (hf : f^2 ≤ 32*u) (hu : 4096*u ≤ 1) :
    f < 1/10 := by nlinarith

theorem signed_carry {x y u : ℝ} (hx : 3/4-u ≤ |x|)
    (hu : u ≤ 1/100) (hxy : |x-y| ≤ 1/10) :
    1/2 < |y| := by
  have h := abs_add_le (x-y) y
  rw [sub_add_cancel] at h
  linarith

theorem exclude_upper {x u : ℝ} (hx : |x| ≤ 2/5+u)
    (hu : u ≤ 1/100) : |x| < 1/2 := by linarith

theorem step_tail {a b c : ℝ} (hc : 0 ≤ c)
    (ha : a ≤ c/1000) (hb : b ≤ c/100) :
    a/2+b-c/18 ≤ -c/30 := by linarith

theorem restored_entry {t x E : ℝ} (hE : 0 ≤ E)
    (h : 4*x ≤ t) (ht : t*E ≤ 1) : x*E ≤ 1/4 := by
  linarith only [ht,mul_le_mul_of_nonneg_right h hE]

theorem aspect_power {S L t : ℝ} (hS : 0 ≤ S)
    (hL : S^3 ≤ L^2) (ht : t^8=S^7) : t^24 ≤ L^14 := by
  have h := pow_le_pow_left₀ (show 0 ≤ S^3 by positivity) hL 7
  calc
    t^24 = (t^8)^3 := by ring
    _ = (S^3)^7 := by rw [ht]; ring
    _ ≤ (L^2)^7 := h
    _ = L^14 := by ring

theorem harmonic_transfer {x y e t : ℝ} (ht : 0 ≤ t)
    (h : e ≤ 1000*x) (hg : 4000*t*x ≤ y) : t*e ≤ y/4 := by
  linarith only [hg,mul_le_mul_of_nonneg_left h ht]

theorem harmonic_exponent :
    (7:ℝ)/12+1/5-1 = -13/60 := by norm_num

theorem rank_contradiction {J B C : ℝ} (hj : J ≤ C)
    (hb : B ≤ J+1) (hc : C+1 < B) : False := by linarith

theorem long_budget {B Q P R k : ℝ} (hB : 0 < B)
    (h : k*P*R ≤ Q*B) : k*P*R ≤ Q*(1/B)*B^2 := by
  have h' : Q*(1/B)*B^2=Q*B := by
    rw [sq, ← mul_assoc, mul_assoc Q, one_div, inv_mul_cancel₀ hB.ne',mul_one]
  rwa [h']

theorem unfolded_top {x p h : ℝ} (h1 : 2*h=x-p)
    (h2 : p ≤ 7*x/16) : x ≤ 32*h/9 := by linarith



/- Product estimates used in §8 of the dyadic comparison. -/

theorem first_odd_place {j k l : ℤ} :
    2*j + (2*k+1) ≠ 2*l := by omega

theorem modulus_clip {x y d : ℝ} (hx : x ≤ 1)
    (h : 1-x^2 ≤ d) (ha : y ≤ 2-2*x) (h0 : 0 ≤ x) :
    y ≤ 2*d := by
  linarith only [ha,h, mul_nonneg h0 (sub_nonneg.mpr hx)]

theorem unit_product_loss {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    1-x*y ≤ 1-x+(1-y) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem norm_reserve {x e n : ℝ} (hx : 1-x ≤ n*e)
    (h : 4*n^2*e^2 ≤ 1) : 1/2 ≤ x := by
  have hq : (n*e)^2 ≤ 1/4 := by linarith
  nlinarith

theorem product_cost {x y A : ℝ} (hx : 1/2 ≤ x) (ha : 0 ≤ A)
    (hy : y ≤ 2*A) : y ≤ 8*A*x^2 := by
  have hb : 1/4 ≤ x^2 := by nlinarith
  linarith only [hy,mul_le_mul_of_nonneg_left hb ha]

theorem binary_count {W n P c d : ℝ} (hW : 2 ≤ W) (hn : 4*W ≤ n)
    (hp : P ≤ W) (hc : c ≤ 1/4) (hd : d ≤ 1/4) :
    P+d < n*(1/2)-c := by linarith

end UnifiedTheory.Audit.WilsonFoldedMomenta
