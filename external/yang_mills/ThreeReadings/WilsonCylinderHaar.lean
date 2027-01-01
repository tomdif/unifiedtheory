import WilsonCylinderEdge

/-!
Three ordinary periodic partition functions on a common spatial cube.
The coefficient and atom index are unchanged at the shifted times.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology ComplexConjugate

variable (G : YM.Gauge) (β : ℝ) (D : Side) (p d : ℕ)

def cylinder (t : ℕ) :=
  haarRect G β (ticks D p) (ticks D p) (ticks D p) (ticks D t)

def cylinderLoss :=
  minorLoss (cylinder G β D p p) (cylinder G β D p (p+d)) (cylinder G β D p (p+2*d))

theorem cylinder_limit (t : ℕ) (ht : 0 < t) :
    Tendsto (fun l => partitionTrace (torusStrip G l β D p p p).Q (2*t)) atTop
      (𝓝 (cylinder G β D p t)) := by
  simp_rw [torus_trace G _ β D p p p t ht]
  exact rectZ_limit G β _ _ _ _

theorem cylinderLoss_limit (hp : 0 < p) :
    Tendsto (fun l => spreadLoss ((torusBoxes G l β D).atSide p p p) p d) atTop
      (𝓝 (cylinderLoss G β D p d)) := by
  have ht (t : ℕ) : 0 < cylinder G β D p t := haarRect_pos G β _ _ _ _
  have h₁ := cylinder_limit G β D p p hp
  have h₂ := cylinder_limit G β D p (p+d) (by omega)
  have h₃ := cylinder_limit G β D p (p+2*d) (by omega)
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub
    ((h₂.pow 2).div (h₁.mul h₃) (mul_pos (ht _) (ht _)).ne')
  refine h.congr' (Eventually.of_forall fun l => ?_)
  exact (strip_minor p d (torusStrip G l β D p p p)).symm

theorem cylinder_nonneg (hp : 0 < p) : 0 ≤ cylinderLoss G β D p d :=
  ge_of_tendsto (cylinderLoss_limit G β D p d hp)
    (Eventually.of_forall fun _ => spread_nonneg _ _ _)

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order)

def cylinderAt (b i d : ℕ) :=
  cylinderLoss G (C.beta (f.mesh i) (f.per b)) (C.S.denominator (f.mesh i)) (halfPeriod C f b) d

theorem measurement_spread (u : Index) (d : ℕ) :
    Tendsto (fun l => spreadLoss ((comparisons C f u l).atSide (halfPeriod C f u.2.1)
        (halfPeriod C f u.2.1) (halfPeriod C f u.2.1)) (halfPeriod C f u.2.1) d)
      atTop (𝓝 (cylinderAt C f u.2.1 u.2.2 d)) :=
  cylinderLoss_limit G _ _ _ d (clock_positive C f u.2.1)

end UnifiedTheory.Clay.YangMills.WilsonBox
end
