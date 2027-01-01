import AxisLineTransport
import SU2Circle

/- One exact route in the actual patch sees the accumulated line rotation. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalAxisLinePatch
open YM YM.Lattice YM.Wilson YM.RG
open ExternalAxisLineTransport ExternalSparseWilsonEnergy ExternalSU2ConstantField ExternalSU2Circle
open ExternalSU2RouteCostGrowth ExternalMaxRoutePrediction ExternalMaxCappedAlignment
open ExternalTransportGaugeAlignment

def corner (P : Patch) : P.Points := ⟨![(P.radius : ℤ),1,0,0],by
  have hr := radius_pos P
  apply box_test.mpr
  constructor <;> intro i <;> fin_cases i <;> simp
  all_goals omega⟩

theorem line_via (G : Gauge) (n : Side) (P : Patch) (g : G.El) (h10 : (1 : Per n) ≠ 0) :
    P.via (P.axial (expandAt 0 (axisField g : Config G n)) (P.center,1))
      (expandAt 0 (axisField g : Config G n)) (corner P) P.center 1=g^P.radius := by
  unfold Patch.via Patch.axial
  rw [travel_at,travel_at,travel_at,travel_route,travel_route,travel_route]
  simp [Patch.center,corner,wrap,axisField,OnAxis,h10]

theorem line_routeMaximum (n : Side) (P : Patch) (h10 : (1 : Per n) ≠ 0) :
    4 ≤ routeMaximum SU2 P
      (expandAt 0 (axisField (rotation (Real.pi/(P.radius : ℝ))) : Config SU2 n)) 1 := by
  have hh := transport_sq_le_maximum SU2 P
    (expandAt 0 (axisField (rotation (Real.pi/(P.radius : ℝ))) : Config SU2 n)) 1 (corner P) P.center 1
  rw [line_via SU2 n P _ h10,rotation_root P.radius (radius_pos P),chord_z_square] at hh
  exact hh

variable {c f : Side} (S : StepData c f)

def witness : Config SU2 f := axisField (rotation (Real.pi/(S.patch.radius : ℝ)))

theorem witness_energy : energy (witness S) ≤
    48*(f.val : ℝ)*(Real.pi/(S.patch.radius : ℝ))^2 := by
  exact (line_energy_bound SU2 f _).trans
    (mul_le_mul_of_nonneg_left (rotation_chord_bound _) (by positivity))

theorem witness_prediction (h10 : (1 : Per f) ≠ 0) :
    6400 ≤ maxPredictionCost SU2 S (witness S) 1 (0,0) := by
  have h0 : S.ratio.embed (0 : Site c)=0 := by
    change S.ratio.root 0=0
    exact map_zero _
  have hh := line_routeMaximum f S.patch h10
  have ht := routeMaximum_nonneg SU2 S.patch
    (expandAt (S.ratio.embed (0+step 0 : Site c)) (witness S)) 1
  have ha := axialMaximum_nonneg SU2 S (witness S) 1 (0,0)
  unfold maxPredictionCost
  rw [h0]
  change 4 ≤ routeMaximum SU2 S.patch (expandAt 0 (witness S)) 1 at hh
  nlinarith

theorem witness_edge_cap (h10 : (1 : Per f) ≠ 0)
    (a : Config SU2 f → (Site f → SU2.El)) :
    maxCappedEdgeEnergy SU2 S 1 a (witness S) (0,0)=4 := by
  unfold maxCappedEdgeEnergy
  apply min_eq_right
  have hh := witness_prediction S h10
  nlinarith [sq_nonneg (SU2.chord (loopResidual SU2 S a (witness S) (0,0)))]

theorem witness_cost (h10 : (1 : Per f) ≠ 0) (A : Finset (Edge (Site c)))
    (hA : (0,0) ∈ A) (a : Config SU2 f → (Site f → SU2.El)) :
    8 ≤ maxCappedAlignmentEnergy SU2 S A 1 a (witness S) := by
  have hh := Finset.single_le_sum (s := A)
    (f := fun e => maxCappedEdgeEnergy SU2 S 1 a (witness S) e)
    (fun e _ => maxCappedEdgeEnergy_nonneg SU2 S 1 a (witness S) e) hA
  rw [witness_edge_cap S h10 a] at hh
  unfold maxCappedAlignmentEnergy
  linarith

end UnifiedTheory.Clay.YangMills.ExternalAxisLinePatch
