/-
Finite arguments for WILSON_SHORT_WIRINGS.md and WILSON_WIRING_LENGTH.md.
The reflection geometry, trace interpolation and measure arguments
are given separately in the notes.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonWiringLength
open scoped RealInnerProductSpace

theorem mirror_mean (a b c d : ℝ) :
    (a-b)*(d-c) ≤ ((a-c)+(d-b))^2/4 := by
  nlinarith [sq_nonneg ((a-b)-(d-c))]

theorem diagonal_drop (x y z : ℝ) :
    (x-y)^2 + (x-z)^2 - 2*(x-y)*(x-z) = (y-z)^2 := by ring

theorem time_parity (a b c d : ℝ) (ha : b ≤ a) (hd : c ≤ d) :
    0 ≤ (a-b)*(d-c) ∧ (a-b)*(d-c) ≤ ((a-c)^2+(d-b)^2)/2 := by
  refine ⟨mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd), ?_⟩
  nlinarith [mirror_mean a b c d, sq_nonneg ((a-c)-(d-b))]

theorem linear_loss (p q x y : ℝ) (hp : 0 ≤ p) (hq : q ≤ 1)
    (hx : p ≤ 1) (hy : 0 ≤ q) (h1 : p-x ≤ y) (h2 : q-x ≤ y)
    (h3 : x-p ≤ y) (h4 : x-q ≤ y) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |p*q-x^2| ≤ 2*y := by
  have := show 0 ≤ y by linarith
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h3 hy, mul_le_mul_of_nonneg_left h4 hx0]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hy, mul_le_mul_of_nonneg_left h2 hx0]

theorem tail_halving {P Q C d h e : ℝ} (hq : 0 ≤ Q)
    (hh : 0 < h) (hb : h*P ≤ C*(2*d*Q+2*e)) (hc : 4*C*d ≤ h) :
    P ≤ Q/2 + 2*C*e/h := by
  rw [add_comm (Q/2), ← sub_le_iff_le_add, le_div_iff₀ hh]
  nlinarith [mul_le_mul_of_nonneg_right hc hq]

theorem iterate_halving (P : ℕ → ℝ) (e : ℝ) {n : ℕ}
    (h : ∀ i, i < n → P i ≤ P (i+1)/2 + e) :
    P 0 ≤ (1/2)^n * P n + (2-2*(1/2)^n)*e := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h' := h n (Nat.lt_succ_self n)
    have hi := ih fun i hi => h i (by omega)
    have hb := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (1/2:ℝ)^n)
    rw [pow_succ]
    linarith

theorem four_products (u v x y : ℝ) : (u*x)*(v*y)=(u*y)*(v*x) := by ring

theorem min_cross {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a*b=c*d) : 2*min a b ≤ c+d := by
  have hu : 0 ≤ min a b := le_min ha hb
  have hm := mul_le_mul (min_le_left a b) (min_le_right a b) hu ha
  nlinarith [sq_nonneg (c-d), mul_self_nonneg (min a b)]

theorem min_split (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min (a+b) c ≤ min a c + min b c := by
  rcases le_total c a with h|h
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min hb hc))
  rcases le_total c b with k|k
  · rw [min_eq_right k]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left (le_min ha hc))
  rw [min_eq_left h, min_eq_left k]
  exact min_le_left _ _

theorem min_rows (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    min (a+b) (c+d) ≤ min a c + min a d + (min b c + min b d) := by
  refine (min_split _ _ _ ha hb (add_nonneg hc hd)).trans ?_
  rw [min_comm a (c+d), min_comm b (c+d), min_comm a c, min_comm a d,
      min_comm b c, min_comm b d]
  exact add_le_add (min_split _ _ _ hc hd ha) (min_split _ _ _ hc hd hb)

theorem decision_error {a b c d e : ℝ} (hu : a ≤ 2*e) (hv : b ≤ 2*e)
    (hw : c ≤ 3*e) (hz : d ≤ 3*e) :
    (a+b+c+d)/2 ≤ 5*e := by linarith

theorem posterior_cost {m : ℝ} (hm : |m| ≤ 1) :
    (1-m^2)^2 ≤ 1-m^2 := by
  have : m^2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr this)]

theorem signs_low {r a b e : ℝ} (hr : 0 ≤ r) (ha : 1-e ≤ a) (hb : 1-e ≤ b) :
    2 - 2*e ≤ a+b+2*r := by linarith

theorem bridge_loss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G X : E) (h : ⟪G-X,X⟫ = 0) :
    ‖F‖^2 - ‖X‖^2 = (‖F‖^2-‖G‖^2) + ‖G-X‖^2 := by
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real]
  linarith

theorem first_loss (a b : ℝ) : a^2-(a*b)^2=a^2*(1-b^2) := by ring

theorem loss_bound {a b : ℝ} (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) :
    a^2*(1-b^2) ≤ 1-b^2 :=
  mul_le_of_le_one_left (sub_nonneg.mpr hb) ha

theorem two_clock_identity {p : ℝ} (hp : 0 ≤ p) :
    1-(1-p)/(1+p) = 2*p/(1+p) := by
  field_simp
  ring

theorem comparison_upper {a b c : ℝ} (ha : 1 ≤ a)
    (hc : 2 ≤ c) (h : b ≤ c) :
    ((a-1)*b)/c^2 ≤ (a-1)/2 := by
  have h1 : 2*b ≤ c^2 := by nlinarith
  rw [div_le_div_iff₀ (by nlinarith : 0 < c^2) (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ha)]

theorem dyadic_cost :
    ((1:ℝ)+1/2+1/4+1/8)/(1-1/16) = 2 := by norm_num

theorem side_cost {N t s : ℝ} (h : t > 0) :
    t*N^3*(s/(t*(2*t)^3)+2*s^2/(2*t)^4)=(N/(2*t))^3*s*(1+s) := by
  field_simp

theorem strong_purity {p : ℝ} (hp : 0 ≤ p) (h : (1-p)/(1+p) ≤ 1/60100) :
    (60099:ℝ)/60101 ≤ p := by
  rw [div_le_iff₀ (by positivity : 0 < 1+p)] at h
  linarith



section Alternating
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem parity_moments (P Q : E →ₗ[ℝ] E) (hP : ∀ x y, ⟪x,P y⟫ = ⟪P x,y⟫)
    (hQ : ∀ x y, ⟪Q x,Q y⟫ = ⟪x,Q y⟫)
    (Y : ℕ → E) (step : ∀ j, Y (j+1) = P (Q (Y j))) {F : E} (hf : P F = F)
    {m : ℕ} (h : ∀ j, j < m → ⟪Q F,Q (Y j)⟫ = ⟪F,Y j⟫)
    {k : ℕ} (hk : k ≤ m) : ⟪F,Y k⟫ = ⟪F,Y 0⟫ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [step k, hP, hf, ← hQ, h k hk, ih (by omega)]

theorem update_energy (P Q : E →ₗ[ℝ] E) (hP : ∀ x y, ⟪x,P y⟫ = ⟪P x,y⟫)
    (hQ : ∀ x y, ⟪Q x,Q y⟫ = ⟪x,Q y⟫) {F : E} (hf : P F = F) :
    ⟪F, F - P (Q F)⟫ = ‖F-Q F‖^2 := by
  have h := hQ F F
  rw [real_inner_self_eq_norm_sq] at h
  rw [inner_sub_right, hP, hf, real_inner_self_eq_norm_sq, norm_sub_sq_real, h]
  ring

theorem polarize (R : E →ₗ[ℝ] E) (hR : ∀ x y, ⟪R x,y⟫ = ⟪x,R y⟫) (F G : E) :
    ⟪F+G, R (F+G)⟫ - ⟪F-G, R (F-G)⟫ = 4*⟪F,R G⟫ := by
  have h : ⟪G,R F⟫ = ⟪F,R G⟫ := by rw [real_inner_comm, hR]
  rw [map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right,
      inner_add_right, inner_sub_right, inner_sub_right, h]
  ring

end Alternating

theorem weak_filter {p : ℝ} (hp : 0 ≤ p)
    (h : (1-p)/(1+p) ≤ 0.116/4 + 1/548) :
    0.94 ≤ p := by
  rw [div_le_iff₀ (by positivity : 0 < 1+p)] at h
  linarith

theorem strong_filter {p : ℝ} (hp : 0 ≤ p)
    (h : (1-p)/(1+p) ≤ 0.000048/4+1/221200) :
    (60099:ℝ)/60101 ≤ p := by
  apply strong_purity hp
  linarith

end UnifiedTheory.Audit.WilsonWiringLength
