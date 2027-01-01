/-
  Finite sums, determinant arithmetic and error propagation for a shifted transverse seam.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonScrewSquares
open Finset
open scoped RealInnerProductSpace


theorem basis (A D p q : ℤ) (h : A*p + D*q = 1) :
    A*(-p)-D*q = -1 := by linarith

theorem seam_twice (a n t : ℤ) : 1+2*a-(1+2*a-t+n)+n = t := by ring

theorem translated_reflection (z a : ℤ) : 1-(z-a)+a = 1+2*a-z := by ring

theorem change_generators (t s θ p q b A D : ℝ)
    (h : A*p + D*q = 1) (hq : q ≠ 0) :
    q*(p/q*θ+b) - p*θ=q*b ∧
    A*(p/q*θ+b)+D*θ= θ/q+A*b ∧
    A*(p/q*s)+D*s=s/q ∧ q*t- p*0=q*t := by
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    nlinarith only [congrArg (fun z => z*θ) h]
  constructor
  · field_simp
    nlinarith only [congrArg (fun z => z*s) h]
  · ring

theorem enough_at_end (B Q h H : ℝ) (hB : 0 < B) (hQ : 0 < Q)
    (hc : h ≤ Q/100) (hg : H ≤ -Q)
    (x : ℝ) (hx : B/4 ≤ x) (hx' : x ≤ 3*B/4) :
    (1- (x-B/8)/(3*B/4-B/8))*h + ((x-B/8)/(3*B/4-B/8))*H ≤ -Q/6 := by
  have hpos : 0 < 3*B/4-B/8 := by linarith
  let d := (x-B/8)/(3*B/4-B/8)
  have hd : 1/5 ≤ d := by rw [le_div_iff₀ hpos]; linarith
  have hle : d ≤ 1 := by rw [div_le_iff₀ hpos]; linarith
  change (1-d)*h+d*H ≤ _
  have h1 := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hle)
  have h2 := mul_le_mul_of_nonneg_left hg (show 0 ≤ d by linarith)
  nlinarith

theorem power_cancel (x e w : ℝ) :
    (x+e)^2-(x^2+w) = (2*x+e)*e-w := by ring

theorem clock_error (x y z M err : ℝ)
    (h1 : |x-y| ≤ err) (h2 : |z-y^2| ≤ err)
    (ha : |x| ≤ M) (hb : |y| ≤ M) :
    |x^2-z| ≤ 2*M*err+err := by
  have h : |x+y| ≤ 2*M := by linarith [abs_add_le x y]
  rw [show x^2-z=(x+y)*(x-y)-(z-y^2) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul h h1 (abs_nonneg _) (le_trans (abs_nonneg _) h)) h2

theorem vacuum_cancels (c x y : ℝ) (h : x*y=1) :
    x*(c*y)+y*(c*x)-2*c=0 := by nlinarith only [congrArg (fun z => 2*c*z) h]

theorem square_term (x y a b c : ℝ)
    (h : x*y=1) (hm : b^2 ≤ a*c) :
    (x*a-y*c)^2 ≤ x^2*a^2+y^2*c^2-2*b^2 := by
  nlinarith only [hm, congrArg (fun z => z*a*c) h]

variable {ι : Type*}

theorem square_sum (s : Finset ι) (x y : ℝ) (a b c : ι → ℝ)
    (h : x*y=1) (hm : ∀ i ∈ s, b i^2 ≤ a i*c i) :
    ∑ i ∈ s, (x*a i-y*c i)^2 ≤
      x^2 * (∑ i ∈ s, a i^2) + y^2 * (∑ i ∈ s, c i^2) - 2*(∑ i ∈ s, b i^2) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i hi => square_term _ _ _ _ _ h (hm i hi)

theorem point_recovery (s : Finset ι) (x y : ℝ) (a b c : ι → ℝ)
    (h : x*y=1) (hm : ∀ i ∈ s, b i^2 ≤ a i*c i)
    (ε : ℝ)
    (he : x^2 * (∑ i ∈ s, a i^2) + y^2 * (∑ i ∈ s, c i^2) - 2*(∑ i ∈ s, b i^2) ≤ ε) :
    (x*(∑ i ∈ s, a i)-y*(∑ i ∈ s, c i))^2 ≤ (s.card:ℝ)*ε := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact le_trans sq_sum_le_card_mul_sum_sq (mul_le_mul_of_nonneg_left
      ((square_sum s x y a b c h hm).trans he) (by positivity))

theorem split_estimate (x y u v w a b c e r : ℝ)
    (hu : x*u+y*w-2*v ≤ e)
    (ha : x*(a-u)+y*(c-w)-2*(b-v) ≤ r) :
    x*a + y*c - 2*b ≤ e+r := by linarith

theorem add_tail (x y a b c d δ ε : ℝ)
    (hx : 1 ≤ x) (hy : 0 ≤ y) (he : |x*a-y*b| ≤ δ)
    (hb : 0 ≤ d) (hc : c ≤ ε) :
    x*(a+c)-y*(b+d) ≤ δ+x*ε := by
  linarith [le_trans (le_abs_self _) he, mul_nonneg hy hb,
    mul_le_mul_of_nonneg_left hc (show 0 ≤ x by linarith)]

theorem unweight (x y a b ε : ℝ)
    (hx : 1 ≤ x) (hy : y ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x*a-y*b ≤ ε) : a-b ≤ ε := by nlinarith

theorem log_gain (a b : ℝ) (h : 0 ≤ b) (hh : b ≤ a) :
    a-b ≤ Real.exp a - Real.exp b := by
  have h₁ := Real.add_one_le_exp (a-b)
  have h₂ : 1 ≤ Real.exp b := by linarith [Real.add_one_le_exp b]
  have h₃ : Real.exp (a-b)*Real.exp b=Real.exp a := by
    rw [← Real.exp_add, sub_add_cancel]
  nlinarith [mul_le_mul_of_nonneg_right h₁ (Real.exp_pos b).le,
    mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h₂)]

theorem pressure_step (B u v : ℝ)
    (h : (3*B/4)*v ≤ (B/4)*u) :
    2*B*v ≤ B*u-B*v := by nlinarith

theorem pressure_midpoint (B u v w : ℝ) (h : B/2*v ≤ B/4*u) :
    B*w ≤ B*(u+w-2*v) := by nlinarith

theorem folded_cover (d a τ r e : ℝ) (hd : 0 < d)
    (hτ : τ=d/4) (hr : r=d^2/16)
    (hb : τ*(a+3*d/4) ≤ r+τ*e) : a+d/2 ≤ e := by
  rw [hτ,hr] at hb
  by_contra! he
  nlinarith [mul_lt_mul_of_pos_left he hd]

theorem phase_odd (s : ℝ) (hs : s^2=1) (k : ℕ) :
    s^(2*k+1)=s := by rw [pow_succ, pow_mul, hs, one_pow, one_mul]

end UnifiedTheory.Audit.WilsonScrewSquares

