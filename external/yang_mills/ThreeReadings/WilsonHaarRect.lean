import WilsonTorus

/-!
Rectangular Wilson partition integrals for product probability Haar.
At fixed side lengths the atomic quadratures converge at the same bare
coefficient on every rectangle. This identifies the native cube and
transfers the two generating axis permutations to the Haar integral.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open YM YM.Lattice MeasureTheory Filter
open scoped Topology

variable (G : YM.Gauge) (β : ℝ)

def haarRect (x y z t : Side) : ℝ :=
  ∫ U, Real.exp (-β * gridEnergy G (rectShift x y z t) U)
    ∂Measure.pi (fun _ : (Fin t.val × TripleSite x y z) × Axis => G.probHaar)

theorem gridBoltzmann_cont {X : Type} [Fintype X] (d : Axis → X → X) :
    Continuous (fun U => Real.exp (-β * gridEnergy G d U)) := by
  unfold gridEnergy
  fun_prop

theorem haarRect_pos (x y z t : Side) : 0 < haarRect G β x y z t := by
  unfold haarRect
  apply integral_exp_pos
  exact (gridBoltzmann_cont G β (rectShift x y z t)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem rectZ_limit (x y z t : Side) :
    Tendsto (fun k => rectZ G k β x y z t) atTop (𝓝 (haarRect G β x y z t)) :=
  integral_approx G (gridBoltzmann_cont G β (rectShift x y z t))

theorem rectLog_limit (x y z t : Side) :
    Tendsto (fun k => Real.log (rectZ G k β x y z t)) atTop
      (𝓝 (Real.log (haarRect G β x y z t))) :=
  (rectZ_limit G β x y z t).log (haarRect_pos G β x y z t).ne'

theorem haarRect_cube (n : Side) :
    haarRect G β n n n n = YM.Wilson.partition G n β :=
  tendsto_nhds_unique_of_eventuallyEq (rectZ_limit G β n n n n) (partition_limit G n β)
    (Eventually.of_forall fun k => rectZ_cube G k β n)

theorem haarRect_turn (x y z t : Side) :
    haarRect G β x y z t = haarRect G β y z t x :=
  tendsto_nhds_unique_of_eventuallyEq (rectZ_limit G β x y z t) (rectZ_limit G β y z t x)
    (Eventually.of_forall fun k => rectZ_turn G k β x y z t)

theorem haarRect_spin (x y z t : Side) :
    haarRect G β x y z t = haarRect G β y z x t :=
  tendsto_nhds_unique_of_eventuallyEq (rectZ_limit G β x y z t) (rectZ_limit G β y z x t)
    (Eventually.of_forall fun k => rectZ_spin G k β x y z t)

end UnifiedTheory.Clay.YangMills.WilsonBox
end
