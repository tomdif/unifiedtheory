/-
The four-link heat-bath test in WILSON_FOUR_LINKS.md.
Abstract Hilbert space deductions and scalar inequalities. The SU(2)
kernel estimates, finite certificates and infinite-volume limits are separate.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonFourLinks
open scoped InnerProductSpace
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The only use of the off-intersection angle in the one-form argument. -/
theorem pair_bound {x y p q : E} {c : ℝ} (hc : 0 ≤ c)
    (hx : ⟪x,q⟫_ℝ=⟪p,q⟫_ℝ) (hy : ⟪p,y⟫_ℝ=⟪p,q⟫_ℝ)
    (hp : ‖x-p‖^2=‖x‖^2-‖p‖^2) (hq : ‖y-q‖^2=‖y‖^2-‖q‖^2)
    (hang : -(c*‖x-p‖*‖y-q‖) ≤ ⟪x-p,y-q⟫_ℝ) :
    -4*⟪x,y⟫_ℝ-2*c*(‖x‖^2+‖y‖^2) ≤ (1-c)*‖p-q‖^2 := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hx, hy] at hang
  have ab := mul_nonneg hc (sq_nonneg (‖x-p‖-‖y-q‖))
  rw [sub_sq, hp, hq] at ab
  have pq := mul_nonneg (add_nonneg zero_le_one hc) (sq_nonneg ‖p+q‖)
  rw [norm_add_sq_real] at pq
  rw [norm_sub_sq_real]
  linarith

/-- Sum the pair bounds on the kernel of the adjoint of the link gradient.
The right side uses ordered pairs so the energy is half of the sum. -/
theorem coclosed_bound {v : Fin 4 → E} {w : Fin 4 → Fin 4 → ℝ} {c : ℝ}
    (h : ∑ i, v i = 0)
    (hb : ∀ i j, j ≠ i → -4*⟪v i,v j⟫_ℝ-2*c*(‖v i‖^2+‖v j‖^2) ≤ (1-c)*w i j) :
    4*(1-3*c)*(∑ i, ‖v i‖^2) ≤
      (1-c)*(∑ i, ∑ j ∈ univ.erase i, w i j) := by
  let T := ∑ i, ‖v i‖^2
  have row (i : Fin 4) :
      4*‖v i‖^2 - 2*c*(2*‖v i‖^2 + T) ≤ (1-c)*∑ j ∈ univ.erase i, w i j := by
    have r := sum_le_sum (s:=univ.erase i)
      (fun j hj => hb i j (mem_erase.mp hj).1)
    have h1 : ∑ j ∈ univ.erase i, ⟪v i,v j⟫_ℝ = -‖v i‖^2 := by
      rw [sum_erase_eq_sub (mem_univ i), ← inner_sum, h, inner_zero_right,
        real_inner_self_eq_norm_sq, zero_sub]
    have h2 : ∑ j ∈ univ.erase i, ‖v j‖^2 = T-‖v i‖^2 :=
       sum_erase_eq_sub (mem_univ i)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h1, sum_add_distrib, h2,
        sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum] at r
    norm_num at r ⊢
    linarith
  have r := sum_le_sum (s:=univ) (fun i _ => row i)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at r
  dsimp [T] at r
  norm_num at r ⊢
  linarith

theorem coexact_numeric {W T : ℝ} (ht : 0 ≤ T)
    (h : 4*(1-3*(163/1000))*T ≤ (1-163/1000)*W) :
    167/200*T ≤ W/2 := by linarith

/-- Test the sum of four conditional means on F = sum G_i. The inner
product hypothesis holds when G_i already omits variable i. -/
theorem dual_face {F : E} {G P : Fin 4 → E} {r : ℝ} (hr : 0 < r)
    (hs : ∑ i, G i = F)
    (hp : ∀ i, ⟪P i,G i⟫_ℝ = ⟪F,G i⟫_ℝ)
    (hm : r*(∑ i, ‖G i‖^2) < ‖F‖^2) :
    4*‖F‖^2 - (∑ i, ‖P i‖^2) < (4-r)*‖F‖^2 := by
  have aux (i : Fin 4) : 2*r*⟪F,G i⟫_ℝ-r^2*‖G i‖^2 ≤ ‖P i‖^2 := by
    have a := sq_nonneg ‖P i-r • G i‖
    rw [norm_sub_sq_real, real_inner_smul_right, hp, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at a
    linarith
  have t := sum_le_sum (s:=univ) (fun i _ => aux i)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← inner_sum, hs,
      real_inner_self_eq_norm_sq] at t
  linarith only [t,mul_lt_mul_of_pos_left hm hr]

theorem average_difference {x y : E} :
    2*⟪x,y⟫_ℝ - ‖y‖^2 ≤ ‖x‖^2 := by
  have h := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at h
  linarith

theorem face_to_global {E0 N : ℝ}
    (hf : 167/200*(6*E0) ≤ N+5*E0) : 1/100*E0 ≤ N := by linarith

theorem projection_descend {a c d : ℝ}
    (hc : c^2 ≤ 1) (ha : a ≤ d) : c^2+(1-c^2)*a ≤ c^2+(1-c^2)*d :=
  add_le_add_right (mul_le_mul_of_nonneg_left ha (by linarith)) _

theorem shifted_row {a b s : ℝ} (hb : 0 < b) (hs : a/(3*b) ≤ s) :
    a ≤ 3*s*b := by
  rw [div_le_iff₀ (by positivity : 0 < 3*b)] at hs
  linarith

theorem radial_cut {a b x t : ℝ} (ha : a ≤ x) (hb : b ≤ x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : (1-t)*a+t*b ≤ x := by
  nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hb ht]

theorem resolvent_margin {y : ℝ} (h : y < 1+10/489) :
    0 < 1/100 - 3*(163/1000)*(y-1) := by linarith

theorem incidence_rate {x y : ℝ} (hs : x-1 ≤ (y-1)/4) :
    12*(x-1) ≤ 3*(y-1) ∧ 4*(x-1)+2*(y-1) ≤ 3*(y-1) := by
  constructor <;> linarith

theorem exterior_resultant {b : ℝ} (hb : 737/1000 ≤ b) :
    let x := ((737/200)/b-1)/4
    (-1) ≤ x ∧ x ≤ 1 ∧ b*(1+4*x)=737/200 := by
  have h : 0 < b := by linarith
  dsimp
  have hy : 737/200/b ≤ 5 := (div_le_iff₀ h).mpr (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · linarith [show (0:ℝ) < 737/200/b by positivity]
  · linarith
  · field_simp
    ring

theorem moment_ratio_increases {x y n : ℝ} (hn : 0 ≤ n) (hx : n ≤ x)
    (h : x ≤ y) : (x-n)/(x+3+n) ≤ (y-n)/(y+3+n) := by
  have h1 : 0 < x+3+n := by linarith
  have h2 : 0 < y+3+n := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

theorem tail_minimum {v q t : ℝ} (hq : q ≤ t) (ht : t ≤ 1) :
    min v (v*q) ≤ v*t := by
  rcases le_total 0 v with h | h
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hq h)
  · exact (min_le_left _ _).trans (by nlinarith)

theorem strict_obstruction :
    (4:ℝ) - 7917/2500 = 2083/2500 ∧ 6*(2083/2500:ℝ)-5 < 0 := by norm_num

end UnifiedTheory.Audit.WilsonFourLinks
