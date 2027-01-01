/-
Finite inequalities in WILSON_SEAM_PAIRS.md. The two integral kernels,
Bessel recurrences, trace theorem, supremum argument and Bernstein
verification are treated in the accompanying note and script.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSeamPairs

theorem radial_deficit (t p q u : ℝ)
    (h : q=p+1-4*p-t^2*p^2) (hp : 0 ≤ p) (hu : p ≤ u)
    (h₂ : (8+t^2)*u^2+2*u ≤ 1) :
    2*(4*p)^2 ≤ 4*p+4*q := by
  have a := pow_le_pow_left₀ hp hu 2
  linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ 8+t^2 by positivity)]

theorem riccati (r t : ℝ) (h : r^2=9+t^2) (hr : 0 < r) :
    -t^2/(r*(1+r)^2)-1+4/(1+r)+t^2/(1+r)^2 =
          (r-3)^2/(r*(1+r)^2) := by
  field_simp
  linarith [congrArg (fun x : ℝ => x*r) h]

theorem radial_product (p q a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a ≤ p-q) (hs : b ≤ p+q) : a*b ≤ p^2-q^2 := by
  have x := mul_le_mul he hs hb (ha.trans he)
  linarith

theorem six_ball (h : ℝ) :
    1/6-h^2/96 ≤ 1/(6+h^2/8)-h^2/144 := by
  field_simp
  linarith [show 0 ≤ h^4 by positivity]

theorem weighted_den (s u D : ℝ) (h : s=u^4) (hu : 0 ≤ u)
    (hs : s ≤ 1) (_hD : 0 ≤ D) (hm : D ≤ 4/13) :
    u*(1-D/4) ≤ 1-(1-3*s/4)*D := by
  have b : u ≤ (3+s)/4 := by
    have k := mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ u^2+2*u+3 by positivity)
    linarith
  have c := mul_le_mul_of_nonneg_right b (show 0 ≤ 1-D/4 by linarith)
  linarith [mul_nonneg (show 0 ≤ 4-13*D by linarith)
    (show 0 ≤ 1-s by linarith)]

theorem weighted_square (s u D E : ℝ) (h : s=u^4) (hu : 0 ≤ u)
    (hs : s ≤ 1) (hD : 0 ≤ D) (hm : D ≤ 4/13)
    (hE : 1 ≤ (1+E*D)*(1-D/4)^2) :
    u^6 ≤ s*(1+E*D)*(1-(1-3*s/4)*D)^2 := by
  have a := weighted_den s u D h hu hs hD hm
  have b := pow_le_pow_left₀ (show 0 ≤ u*(1-D/4) from
    mul_nonneg hu (by linarith)) a 2
  have c : 0 ≤ 1+E*D := nonneg_of_mul_nonneg_left
      (show 0 ≤ (1+E*D)*(1-D/4)^2 by linarith)
      (pow_pos (by linarith) _)
  have hs' : 0 ≤ s := by rw [h]; positivity
  have d := mul_le_mul_of_nonneg_left b (mul_nonneg hs' c)
  have e := mul_le_mul_of_nonneg_left hE (mul_nonneg hs' (sq_nonneg u))
  rw [h] at d e ⊢
  linarith

theorem separate (s R r A D B : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hR : R ≤ 1) (hr : R ≤ 1-r) (hA : 0 ≤ A) (hD : 0 ≤ D) (hB : 0 ≤ B) :
    s*(1+A*(D+B))*R ≤ s*(1-r+A*D)+A*B := by
  have a := mul_le_mul_of_nonneg_left hr hs
  have b := mul_le_mul_of_nonneg_left hR (mul_nonneg hs (mul_nonneg hA hD))
  have c := mul_le_mul_of_nonneg_left (show s*R ≤ 1 by nlinarith) (mul_nonneg hA hB)
  linarith

theorem conditional_pair (r a b x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : r^2*y ≤ a^2*x) (h₂ : r^2*x ≤ b^2*y) :
    r^2 ≤ a*b := by
  have h := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have h' : (r^2)^2 ≤ (a*b)^2 := by
    apply le_of_mul_le_mul_right _ (mul_pos hx hy)
    linarith
  nlinarith [mul_nonneg ha hb]

theorem avg_den (w g v c u : ℝ) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hw : v ≤ (w+g)^2) (hu : u ≤ v) :
    u/(1+c*(w+g)^2) ≤ v/(1+c*v) := by
  exact (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ 1+c*(w+g)^2)).trans
    (div_le_div_of_nonneg_left hv (by positivity) (by nlinarith))

theorem deleted_lengths (r g d₁ d₂ d₃ d₄ d₅ : ℝ)
    (h : g*(d₁+d₂+d₃+d₄+d₅)=r^2) :
    ((r^2+g^2-2*g*d₁)+(r^2+g^2-2*g*d₂)+(r^2+g^2-2*g*d₃)+
     (r^2+g^2-2*g*d₄)+(r^2+g^2-2*g*d₅))/5 = g^2+3*r^2/5 := by linarith

theorem missing (q n R : ℝ) (hn : 0 ≤ n) (hn' : n ≤ 4) (hq : 0 ≤ q)
    (h : 4+30*q ≤ 5*R) : n+(30-n)*q ≤ 5*R := by nlinarith

theorem row_block (l q R : ℝ) (h : 1-l/5+5*q ≤ R) :
    5-l+(30-5)*q ≤ 5*R := by linarith

theorem row_total (x y z r g : ℝ) (h : x^2 ≤ 30*y)
    (h₂ : y ≤ 6*z) (h₃ : z ≤ 5*r) :
    (g^2*x/16)^2 ≤ (30*g^2/16)^2*r := by
  have a : x^2 ≤ 30^2*r := by linarith
  linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ g^4 by positivity)]

theorem last_row :
    ((30:ℝ)*(7453/10000)^2/16)^2*(9215/10000) <
      (1-204484/1000000000)^2 := by norm_num

theorem last_star :
    (18522:ℝ)/1000000000 ≤
      ((204484:ℝ)/1000000000*(1-245/100*(7453/10000)/4))/
      (6+204484/1000000000*(1-245/100*(7453/10000)/4)) := by norm_num

theorem derivative_obstruction :
    (1:ℝ) < 30*(74/100)^2/(4*(4+(74/100)^2/6)) := by norm_num

end UnifiedTheory.Audit.WilsonSeamPairs
