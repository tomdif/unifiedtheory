import WilsonDyadic
import WilsonHaarRect

/-!
Pressure propagation on actual finite Wilson integrals. No continuum,
observable, extraction, or existence hypothesis is used. The short side
of the initial rectangle is 2 R D, the other three are 4 R D.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice Filter
open scoped Topology

variable (G : YM.Gauge) (β : ℝ) (D R : Side)

def cubeDrop :=
  16 * Real.log (YM.Wilson.partition G (2*R*D) β) -
    Real.log (YM.Wilson.partition G (2*(2*R)*D) β)

def rectLoss :=
  let m := 2*(2*R)*D
  2 * Real.log (haarRect G β m m m (2*R*D)) - Real.log (YM.Wilson.partition G m β)

theorem cubeDrop_limit :
    Tendsto (fun k => 16 * cube (torusBoxes G k β D) R.val -
      cube (torusBoxes G k β D) (2*R.val)) atTop (𝓝 (cubeDrop G β D R)) := by
  have h := (((partition_limit G (2*R*D) β).log (YM.Wilson.partition_pos _).ne').const_mul
    (16 : ℝ)).sub ((partition_limit G (2*(2*R)*D) β).log (YM.Wilson.partition_pos _).ne')
  refine h.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [← torus_cube, ← torus_cube]
  rfl

theorem rectLoss_limit :
    Tendsto (fun k => defect (torusBoxes G k β D) R.val) atTop
      (𝓝 (rectLoss G β D R)) := by
  let m := 2*(2*R)*D
  have h := ((rectLog_limit G β m m m (2*R*D)).const_mul (2 : ℝ)).sub
    ((partition_limit G m β).log (YM.Wilson.partition_pos _).ne')
  refine h.congr' (Eventually.of_forall fun k => ?_)
  change 2 * Real.log (rectZ G k β m m m (2*R*D)) - Real.log (approxPartition G m β k) =
    2 * value (asCell (torusStrip G k β D (2*R : Side).val (2*R : Side).val
      (2*R : Side).val)) R.val - cube (torusBoxes G k β D) (2*R : Side).val
  rw [torus_cube, torus_value G k β D _ _ _ R.val R.property, ticks_eq D (2*R), ticks_eq D R]

theorem rectLoss_nonneg : 0 ≤ rectLoss G β D R := by
  apply ge_of_tendsto (rectLoss_limit G β D R)
  refine Eventually.of_forall fun k => ?_
  dsimp only [defect]
  rw [cost_eq]
  exact short_nonneg _

theorem rectLoss_le : rectLoss G β D R ≤ cubeDrop G β D R :=
  le_of_tendsto_of_tendsto (rectLoss_limit G β D R) (cubeDrop_limit G β D R)
    (Eventually.of_forall fun k => base (torusBoxes G k β D) R.property)

theorem cubeDrop_nonneg : 0 ≤ cubeDrop G β D R :=
  (rectLoss_nonneg G β D R).trans (rectLoss_le G β D R)

/-- A single strict bound controls all dyadic larger cubes at fixed
coupling, with constants independent of the gauge and mesh. -/
theorem haar_dyadic (B : Row) (h : rectLoss G β D R < B.size) (j : ℕ) :
    cubeDrop G β D (R*2^(j+1)) ≤ 15 * B.size * B.q ^ (2^(j+1)-1 : ℕ) := by
  apply le_of_tendsto (cubeDrop_limit G β D (R*2^(j+1)))
  filter_upwards [(rectLoss_limit G β D R).eventually (gt_mem_nhds h)] with k hk
  have h₁ := dyadic_cube (torusBoxes G k β D) B R.property hk.le j
  simp only [PNat.mul_coe, PNat.pow_coe, PNat.val_ofNat]
  exact h₁

theorem haar_from_cube (B : Row) (h : cubeDrop G β D R < B.size) (j : ℕ) :
    cubeDrop G β D (R*2^(j+1)) ≤ 15 * B.size * B.q ^ (2^(j+1)-1 : ℕ) :=
  haar_dyadic G β D R B ((rectLoss_le G β D R).trans_lt h) j

end UnifiedTheory.Clay.YangMills.WilsonBox
end
