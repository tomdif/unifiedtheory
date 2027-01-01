import WilsonCrossTick
import WilsonRectPressure

/-! The constants do not depend on quadrature resolution. The bound
on a seed rectangle therefore holds for the Haar integral itself. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice Filter

variable (G : YM.Gauge) (β : ℝ) (D : Side)

def sliceRate (p : ℕ) := linkFactor β (((ticks D p).val)^3 * 3)

theorem torus_cost_cross (k p t : ℕ) (ht : 0 < t) :
    cost ((torusBoxes G k β D).atSide p p p) t ≤
      2*(sliceRate β D p)^(D.val*(2*t))/(1-(sliceRate β D p)^(D.val*(2*t))) := by
  let d := spaceShift (ticks D p) (ticks D p) (ticks D p)
  have he : Fintype.card (TripleSite (ticks D p) (ticks D p) (ticks D p) × Fin 3) =
      ((ticks D p).val)^3 * 3 := by
    simp only [TripleSite, Fintype.card_prod, Fintype.card_fin]
    ring
  unfold sliceRate
  rw [← he]
  exact tick_cost_cross G k Prod.fst (incident d) β (spatialEnergy G k d) D.val D.property t ht

theorem rect_cross (m : Side) :
    rectLoss G β D m ≤ 2*(sliceRate β D (2*m.val))^(D.val*(2*m.val))/
      (1-(sliceRate β D (2*m.val))^(D.val*(2*m.val))) := by
  apply le_of_tendsto (rectLoss_limit G β D m)
  exact Eventually.of_forall fun k => torus_cost_cross G β D k _ m.val m.property

theorem first_rect : rectLoss G β 1 1 ≤ 2*(linkFactor β 192)^2/(1-(linkFactor β 192)^2) :=
  rect_cross G β 1 1

theorem small_beta_seed (B : Row) (h : (2+B.size)*(384*|β|)^2 < B.size) :
    rectLoss G β 1 1 < B.size := by
  have hn := linkFactor_nonneg β 192
  have hu := linkFactor_lt β 192
  have hc : linkFactor β 192 ≤ 384 * |β| := by
    convert linkFactor_le β 192 using 1
    norm_num
  refine lt_of_le_of_lt (first_rect G β)
    ((div_lt_iff₀ (sub_pos.mpr (pow_lt_one₀ hn hu (by decide : 2 ≠ 0)))).mpr ?_)
  have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hc 2)
    (show 0 ≤ 2+B.size from add_nonneg (by norm_num) B.pos.le)
  linarith only [hx,h]

theorem small_beta_wide (h : |β| ≤ 1/3700) : rectLoss G β 1 1 < wide.size := by
  apply small_beta_seed
  change (2+16/700)*(384*|β|)^2 < (16:ℝ)/700
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 384)) 2)
    (by positivity)) (by norm_num)

theorem small_beta_fast (h : |β| ≤ 1/5500) : rectLoss G β 1 1 < fast.size := by
  apply small_beta_seed
  change (2+16/1500)*(384*|β|)^2 < (16:ℝ)/1500
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 384)) 2)
    (by positivity)) (by norm_num)


end UnifiedTheory.Clay.YangMills.WilsonBox
end
