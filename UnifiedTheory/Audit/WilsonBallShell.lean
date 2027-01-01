/-
Scalar and finite-sum parts of WILSON_BALL_SHELL.md.
The geometric, spectral and operator steps are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace UnifiedTheory.Audit.WilsonBallShell

theorem axial {t c : ℝ} (ht : -1 ≤ t) (hc : -1 ≤ c) :
    -2 ≤ 2*(1+t)*c+2*t := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hc)]

theorem odd_axial {t : ℝ} (ht : t ≤ 1) :
    -2 ≤ 2*(1+t)*0-2*t := by linarith

theorem even_transverse {t c : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : -1 ≤ c) :
    -2 ≤ 4*t*c+2 := by
  nlinarith only [ht', mul_nonneg ht (sub_nonneg.mpr hc)]

theorem vertex_price (u v : ℝ) : (u+v)^2 ≤ 2*(u^2+v^2) := by
  nlinarith [sq_nonneg (u-v)]

theorem signed_cost {A O X Y E : ℝ} (ho : 0 ≤ O) (h : O ≤ 2*A)
    (hx : -12*E ≤ X) (hy : -16*E ≤ X+2*Y) :
    -(12*A+2*O)*E ≤ A*X+O*Y := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx),
    mul_nonneg ho (sub_nonneg.mpr hy)]

theorem derivative_square {A O D : ℝ} (hd : 0 < D) (h : 0 ≤ 4*D*(2*A-O)) :
    O ≤ 2*A := by
  by_contra! hh
  linarith [mul_neg_of_pos_of_neg (by positivity : (0:ℝ) < 4*D) (sub_neg.mpr hh)]

theorem flow_bound (z : Fin 8 → Fin 8 → ℝ) (s : Fin 8 → ℝ)
    (hz : ∀ i j, z i j = -z j i) (hs : ∀ i, ∑ j, z i j = s i)
    (ht : ∑ i, s i = 0) :
    (2:ℝ)/8 * (∑ i, (s i)^2) ≤ ∑ i, ∑ j, (z i j)^2 := by
  have col : ∀ j, ∑ i, z i j = -s j := by
    intro j
    calc
      _ = ∑ i, -z j i := Finset.sum_congr rfl fun i _ => hz i j
      _ = _ := by rw [Finset.sum_neg_distrib, hs j]
  have rowprod : ∑ i, ∑ j, s i * z i j = ∑ i, (s i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, hs i, sq]
  have colprod : ∑ i, ∑ j, s j * z i j = -∑ j, (s j)^2 := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, col j]
    ring
  have cross : ∑ i, ∑ j, s i * s j = 0 := by
    simp_rw [← Finset.mul_sum, ht, mul_zero, Finset.sum_const_zero]
  have left : ∑ i, ∑ _j : Fin 8, (s i)^2 = 8*(∑ i, (s i)^2) := by
    simp [Finset.mul_sum]
  have right : ∑ _i : Fin 8, ∑ j, (s j)^2 = 8*(∑ i, (s i)^2) := by
    simp
  have h : 0 ≤ ∑ i, ∑ j, ((z i j)^2 - s i*z i j/4 + s j*z i j/4 +
      (s i)^2/64 + (s j)^2/64 - (s i*s j)/32) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    nlinarith only [sq_nonneg (z i j - (s i - s j)/8)]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul] at h
  rw [left, right, cross, rowprod, colprod] at h
  linarith

theorem flow_weight {d h e v : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h) (he : v ≤ e) :
    (d+h)*v ≤ d*e+h*e := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left he (add_nonneg hd hh)

theorem local_minorant {X Y W l h a : ℝ}
    (hh : W ≤ l*h^2*Y) (hs : 0 ≤ X-2*l*h*a*Y+W) :
    l*(2*h*a-h^2)*Y ≤ X := by linarith

theorem best_minorant {B N D : ℝ} (hn : 0 < N) (hd : 0 < D) :
    (2*(B/N)*B-(B/N)^2*N)/D = B^2/(N*D) := by
  field_simp
  ring

theorem form_supply (a b : ℝ) :
    (a-b)^2+2*a*b=a^2+b^2 := by ring

theorem schur_pair (x y : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2*x*y ≤ x^2*b/a+y^2*a/b := by
  field_simp
  nlinarith only [sq_nonneg (x*b-y*a)]

theorem sweep_comparison {D S V : ℝ}
    (hs : 0 ≤ S) (h₁ : D^2 ≤ S*V) (h₂ : V ≤ 2*D) :
    D ≤ 2*S := by
  by_contra! h
  have hd : 0 < D := by linarith
  nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ hs,
    mul_pos hd (sub_pos.mpr h)]

theorem sweep_weight {r m q p : ℝ} (hm : m < r) (hq : 0 ≤ q)
    (h : m*(r+q-m) ≤ r*q*p) :
    r*((1-p)/(r-m)+p/(r+q-m)) ≤ 1 := by
  have ha : 0 < r-m := sub_pos.mpr hm
  have hb : 0 < r+q-m := by linarith
  field_simp
  linarith

theorem shell_reserve {d c K : ℝ} (hk : 0 < K) (h : c ≤ K*d) :
    0 ≤ d-c/K := by
  rw [sub_nonneg, div_le_iff₀ hk]
  linarith

theorem combination {X W F E cp cm K l m : ℝ} (hk : 0 < K)
    (h : cp*(m*E)/K+cm*l*E+W*E-F*E ≤ X) :
    (cp/K*m+cm*l-F+W)*E ≤ X := by
  field_simp at h ⊢
  linarith

end UnifiedTheory.Audit.WilsonBallShell
