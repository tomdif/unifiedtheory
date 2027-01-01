/-
  Doubled join, variance of the rates and absolute-threshold estimates.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSelectedScrewBounds
open Finset
open scoped RealInnerProductSpace


theorem second_join (e g w v : ℝ) (h : w*v = e*g) (he : e^2 = 1) :
    w*v*e = g := by
  rw [h]
  calc
    _ = g*e^2 := by ring
    _ = _ := by rw [he,mul_one]

theorem translated_join (w x y z e f : ℝ)
    (h : w*x = e) (k : y*z = f) :
    (w*y)*(x*z) = e*f := by rw [← h, ← k]; ring

theorem odd_leading_power (a r : ℝ) (k : ℕ) (ha : a^2 = 1) :
    (a*r)^(2*k+3) = a*r^(2*k+3) := by
  rw [mul_pow,show 2*k+3 = 2*(k+1)+1 by omega, pow_succ a, pow_mul, ha, one_pow,one_mul]

theorem extra_pair (a g p d : ℝ) (hp : a^2 ≤ p*d)
    (hd : d ≤ 1) (h : 0 ≤ p) (ha : a = g) : g^2 ≤ p := by
  rw [← ha]
  exact hp.trans (mul_le_of_le_one_right h hd)

theorem rate_spacing (w r s : ℝ) (hw : 0 ≤ w)
    (hr : 0 ≤ r) (h : r ≤ s) :
    w*r*(s-r) ≤ w*s^2-w*r^2 := by
  have he : 0 ≤ w*s*(s-r) :=
    mul_nonneg (mul_nonneg hw (hr.trans h)) (sub_nonneg.mpr h)
  linarith

theorem one_node_per_interval (a b x d : ℝ) (hd : 0 < d)
    (hab : d ≤ b-a) (ha : |x-a| ≤ d/3) (hb : |x-b| ≤ d/3) : False := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  linarith

theorem avoid_nodes {k : ℕ} (x : Fin k → ℝ) (z : Fin (k+1) → ℝ) (d : ℝ)
    (hd : 0 < d) (h : ∀ i j, i < j → d ≤ z j-z i) :
    ∃ i, ∀ j, d/3 < |x j-z i| := by
  by_contra! he
  choose f hf using he
  have hin : Function.Injective f := by
    intro i j e
    have hx := hf i
    rw [e] at hx
    rcases lt_trichotomy i j with hl|heq|hg
    · exact (one_node_per_interval _ _ _ _ hd (h i j hl) hx (hf j)).elim
    · exact heq
    · exact (one_node_per_interval _ _ _ _ hd (h j i hg) (hf j) hx).elim
  have hn := Fintype.card_le_of_injective f hin
  simp only [Fintype.card_fin] at hn
  omega

theorem two_rates (a b r s : ℝ) :
    (a+b)*(a*r^2+b*s^2)-(a*r+b*s)^2 = a*b*(r-s)^2 := by ring

theorem variance_identity {ι : Type*} [Fintype ι] (p x : ι → ℝ) :
    2*((∑ i, p i)*(∑ j, p j*x j^2)-(∑ i, p i*x i)^2) =
      ∑ i, ∑ j, p i*p j*(x i-x j)^2 := by
  calc
    _ = (∑ i, p i*x i^2)*(∑ j, p j) + (∑ i, p i)*(∑ j, p j*x j^2) -
        (∑ i, 2*(p i*x i))*(∑ j, p j*x j) := by rw [← mul_sum]; ring
    _ = _ := by
      simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem affine_cancellation (a h L u v w : ℝ) :
    (-a-L*h+u)+(-a-3*L*h+w)-2*(-a-2*L*h+v) = u+w-2*v := by ring

theorem normalized_variance (a b c q : ℝ) (hb : q ≤ b)
    (hq : 0 < q) (hv : a*c-b^2 ≤ q^6) : a*c ≤ (1+q^4)*b^2 := by
  have h2 := pow_le_pow_left₀ hq.le hb 2
  nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg hq.le 4)]

theorem initial_length_fraction (k L : ℝ) (hk : 1 ≤ k) (hl : 0 < L) :
    (L-L/2)/((2*k+1)*L-L/2) = 1/(4*k+1) := by
  have hd : 0 < (2*k+1)*L-L/2 := by nlinarith
  have he : 0 < 4*k+1 := by linarith
  exact (div_eq_div_iff hd.ne' he.ne').mpr (by ring)

theorem modulus_slack (k d g : ℝ) (hk : 1 ≤ k) (hd : 0 ≤ d)
    (hg : g ≤ d/k) : 19*d/k ≤ 100*d/(4*k+1)-g := by
  have h : 20*d/k ≤ 100*d/(4*k+1) := by
    have hk' : 0 < k := by linarith
    have he : 0 < 4*k+1 := by linarith
    apply (div_le_div_iff₀ hk' he).mpr
    nlinarith
  have heq : 19*d/k = 20*d/k-d/k := by ring
  linarith

theorem folded_distance (k L Q : ℝ) (hk : 1 ≤ k) (hl : 0 ≤ L) (hq : 0 ≤ Q) :
    k^2*(Q*((2*k+1)*L))/12 ≤ k^3*Q*L/4 := by
  have hp := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg k) hq) hl) (sub_nonneg.mpr hk)
  linarith

theorem propagation_margin (A R : ℝ) (ha : A ≤ R/48) :
    A-R/12 ≤ -R/16 := by linarith

theorem pressure_tail (u v w e : ℝ) (hm : 2*v ≤ u)
    (he : u+w-2*v ≤ e) : w ≤ e := by linarith

theorem pressure_return (B L t u v e : ℝ)
    (hb : 3*L ≤ B) (ht : B ≤ t) (hv : 0 ≤ v)
    (hm : B*u ≤ 3*L*v) (he : t*v ≤ e) : B*u ≤ e :=
  hm.trans ((mul_le_mul_of_nonneg_right (hb.trans ht) hv).trans he)

end UnifiedTheory.Audit.WilsonSelectedScrewBounds

