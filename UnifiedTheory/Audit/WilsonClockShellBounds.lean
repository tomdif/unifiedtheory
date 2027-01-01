/-
  Scalar bounds for the mass and speed implications after scaling.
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
namespace UnifiedTheory.Audit.WilsonClockShellBounds
open Finset
open scoped RealInnerProductSpace


theorem cosine_mass (A a b c h : ℝ)
    (hc : 0 ≤ c) (hh : 0 ≤ h)
    (hid : 2*(a^2-b^2)=A^2*(1+c*h)) : A^2/2 ≤ a^2-b^2 := by
  nlinarith [mul_nonneg (sq_nonneg A) (mul_nonneg hc hh)]

theorem common_edge (m d : ℝ)
    (ht : d^2/2 ≤ m^2) (hd : 2*m^2 ≤ d^2) : d^2=2*m^2 := by
  linarith

theorem common_frame (m d zero : ℝ)
    (h : d^2=2*m^2) (ha : 4*m^2 ≤ zero)
    (hb : zero ≤ 2*d^2) : zero=4*m^2 := by
  linarith

theorem cap_lower_bound (g a k v : ℝ)
    (hg : 0 ≤ g) 
    (hsmall : k*v < 1) (h : -(k*v)*g ≤ a) :
    0 ≤ g+a := by
  nlinarith [mul_le_mul_of_nonneg_right hsmall.le hg]

theorem lower_ratio (t u v : ℝ) (ht : 0 < t)
    (hu : 0 ≤ u) (huv : u ≤ v) :
    (u/t)^2 ≤ (v/t)^2 := by
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right huv ht.le) _

theorem small_energy_mean (H A X t L : ℝ) (hH : 0 < H)
    (hx : H*X ≤ t) (h : 2*A ≤ X+L) : 2*A-t/H ≤ L := by
  have hh : X ≤ t/H := by
    rw [le_div_iff₀ hH]
    linarith
  linarith

theorem quadratic_loss (a b k u : ℝ)
    (ha : 0 ≤ a) (hk : k^2 ≤ 1)
    (hl : 2*a ≤ u) (h : (1-k^2)*u^2 ≤ 2*(a^2-b^2)) :
    2*(1-k^2)*a^2 ≤ a^2-b^2 := by
  have hq := pow_le_pow_left₀ (show 0 ≤ 2*a by positivity) hl 2
  nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hk)]

theorem double_deficit (t d : ℝ) (ht : t^2 ≤ 1) (hd : d^2 ≤ 1)
    (h1 : 2*(1-t^2) ≤ 1-d^2) (h2 : 2*(1-d^2) ≤ 1-t^2) :
    t^2=1 ∧ d^2=1 := by
  constructor <;> linarith

theorem odd_poisson (a b t : ℝ) (ha : 0 < a) :
    2*a/((t-b)^2+a^2) - 2*a/((t+b)^2+a^2) =
    8*a*b*t/(((t-b)^2+a^2)*((t+b)^2+a^2)) := by
  field_simp
  ring

theorem force_shell (x y m u r : ℝ) (hm : 0 < m)
    (he : r ≤ u) (h : m*u ≤ x-y) (hs : x-y < m*r) :
    False := by
  nlinarith [mul_le_mul_of_nonneg_left he hm.le]

theorem spectator_gain (E p m q s : ℝ)
    (h : m^2+q^2+s^2 ≤ E^2-p^2) :
    m^2+p^2+q^2+s^2 ≤ E^2 := by
  linarith

theorem shell_test (m p E L : ℝ)
    (h : E^2=m^2+p^2) (hp : 0 ≤ p)
    (hgap : L^2*m^2 < (1-L^2)*p^2) :
    L*E < p := by
  by_contra! hh
  have hq := pow_le_pow_left₀ hp hh 2
  nlinarith [congrArg (fun x : ℝ => L^2*x) h]

theorem reverse_shell_test (m p E L B : ℝ)
    (h : m^2+p^2 ≤ E^2) (he : 0 ≤ E) (hp : p ≤ B)
    (hl : 0 ≤ L) (hL : L ≤ 1) (hsp : L*E ≤ p) :
    L^2*m^2 ≤ (1-L^2)*B^2 := by
  have hp' : 0 ≤ p := le_trans (by positivity) hsp
  have hq := pow_le_pow_left₀ hp' hp 2
  have hLL : 0 ≤ 1-L^2 := by nlinarith [mul_nonneg hl (sub_nonneg.mpr hL)]
  have hq' := pow_le_pow_left₀ (by positivity) hsp 2
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg L),
    mul_le_mul_of_nonneg_left hq hLL]

theorem visible_mass (E s p m : ℝ) (hs : 0 ≤ s) (hv : s ≤ E)
    (h : E^2=m^2+p^2) : s^2-p^2 ≤ m^2 := by
  nlinarith [pow_le_pow_left₀ hs hv 2]

end UnifiedTheory.Audit.WilsonClockShellBounds

