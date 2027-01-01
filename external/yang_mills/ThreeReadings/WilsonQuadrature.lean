import YM.Wilson.Law
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
One finite, inversion-symmetric single-link law for every box and every
observable at a given accuracy. Sample two independent Haar elements,
round both by the same measurable simple function and take their quotient.
No equivariance of the rounding is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Frobenius

variable (G : YM.Gauge)

theorem finite_rounding (X : Type) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [One X] :
    ∃ r : ℕ → SimpleFunc X X, ∀ x, Tendsto (fun k => r k x) atTop (𝓝 x) := by
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  refine ⟨SimpleFunc.approxOn id measurable_id univ 1 (mem_univ _),fun x => ?_⟩
  exact SimpleFunc.tendsto_approxOn (f := id) measurable_id (show (1:X) ∈ univ from mem_univ _)
    (x := x) (subset_closure (mem_univ _))

def rounded : ℕ → SimpleFunc G.El G.El := (finite_rounding G.El).choose

theorem rounded_limit (x : G.El) : Tendsto (fun k => rounded G k x) atTop (𝓝 x) :=
  (finite_rounding G.El).choose_spec x

def pairLaw := G.probHaar.prod G.probHaar

instance pair_probability : IsProbabilityMeasure (pairLaw G) := by
  unfold pairLaw
  infer_instance

def draw (k : ℕ) (x : G.El × G.El) := (rounded G k x.1)⁻¹ * rounded G k x.2
def exactDraw (x : G.El × G.El) := x.1⁻¹ * x.2

theorem draw_meas (k : ℕ) : Measurable (draw G k) :=
  ((rounded G k).measurable.comp measurable_fst).inv.mul
    ((rounded G k).measurable.comp measurable_snd)

theorem exact_law : MeasurePreserving (exactDraw G) (pairLaw G) G.probHaar :=
  measurePreserving_snd.comp (measurePreserving_prod_inv_mul G.probHaar G.probHaar)

theorem draw_limit (x : G.El × G.El) :
    Tendsto (fun k => draw G k x) atTop (𝓝 (exactDraw G x)) :=
  (rounded_limit G x.1).inv.mul (rounded_limit G x.2)

def atoms (k : ℕ) := (pairLaw G).map (draw G k)

instance atoms_probability (k : ℕ) : IsProbabilityMeasure (atoms G k) :=
  Measure.isProbabilityMeasure_map (draw_meas G k).aemeasurable

theorem draw_finite (k : ℕ) : (range (draw G k)).Finite := by
  have h := (rounded G k).finite_range
  refine ((h.prod h).image (exactDraw G)).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨(rounded G k x.1,rounded G k x.2), ⟨⟨x.1,rfl⟩,⟨x.2,rfl⟩⟩,rfl⟩

theorem atoms_finite (k : ℕ) : ∃ s : Set G.El, s.Finite ∧ atoms G k sᶜ = 0 := by
  refine ⟨range (draw G k),draw_finite G k,?_⟩
  rw [atoms, Measure.map_apply (draw_meas G k) (draw_finite G k).measurableSet.compl]
  simp

theorem inversion (k : ℕ) : (atoms G k).map Inv.inv = atoms G k := by
  have he : Inv.inv ∘ draw G k = draw G k ∘ Prod.swap := by
    funext x
    simp [draw]
  rw [atoms, Measure.map_map measurable_inv (draw_meas G k), he,
    ← Measure.map_map (draw_meas G k) measurable_swap, pairLaw, Measure.prod_swap]

variable {ι : Type} [Fintype ι]

def scatter (d : G.El × G.El → G.El) (x : ι → G.El × G.El) := fun i => d (x i)

omit [Fintype ι] in
theorem scatter_meas {d : G.El × G.El → G.El} (hd : Measurable d) :
    Measurable (scatter G (ι := ι) d) :=
  measurable_pi_lambda _ fun i => hd.comp (measurable_pi_apply i)

def fieldLaw (ι : Type) [Fintype ι] (k : ℕ) := Measure.pi (fun _ : ι => atoms G k)

theorem joint_draw (k : ℕ) :
    (Measure.pi fun _ : ι => pairLaw G).map (scatter G (draw G k)) = fieldLaw G ι k :=
  Measure.pi_map_pi (f := fun _ => draw G k) (fun _ => (draw_meas G k).aemeasurable)

theorem joint_exact :
    (Measure.pi fun _ : ι => pairLaw G).map (scatter G (exactDraw G)) =
       Measure.pi (fun _ : ι => G.probHaar) := by
  have h := Measure.pi_map_pi (μ := fun _ : ι => pairLaw G)
    (f := fun _ => exactDraw G) (fun _ => (exact_law G).measurable.aemeasurable)
  simp only [(exact_law G).map_eq] at h
  exact h

theorem integral_approx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : (ι → G.El) → E} (hF : Continuous F) :
    Tendsto (fun k => ∫ x, F x ∂fieldLaw G ι k) atTop
      (𝓝 (∫ x, F x ∂Measure.pi (fun _ : ι => G.probHaar))) := by
  let μ := Measure.pi (fun _ : ι => pairLaw G)
  have h₁ (k) : (∫ x, F x ∂fieldLaw G ι k) =
      ∫ x, F (scatter G (draw G k) x) ∂μ := by
    rw [← joint_draw, integral_map (scatter_meas G (draw_meas G k)).aemeasurable
      hF.aestronglyMeasurable]
  have h₂ : (∫ x, F x ∂Measure.pi (fun _ : ι => G.probHaar)) =
      ∫ x, F (scatter G (exactDraw G) x) ∂μ := by
    rw [← joint_exact, integral_map (scatter_meas G (exact_law G).measurable).aemeasurable
      hF.aestronglyMeasurable]
  simp_rw [h₁,h₂]
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro k
    exact hF.stronglyMeasurable.comp_measurable (scatter_meas G (draw_meas G k))
      |>.aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Eventually.of_forall fun x => hC _ (mem_univ _)
  · exact Eventually.of_forall fun x => hF.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i => draw_limit G (x i))

def approxPartition (n : Side) (β : ℝ) (k : ℕ) :=
  ∫ U : YM.Wilson.Config G n, YM.Wilson.bare β U ∂fieldLaw G (Edge (Site n)) k

theorem partition_limit (n : Side) (β : ℝ) :
    Tendsto (approxPartition G n β) atTop (𝓝 (YM.Wilson.partition G n β)) :=
  integral_approx G (ι := Edge (Site n)) (YM.Wilson.bare_cont β)

def approxMoment {n : Side} (β : ℝ) (F : YM.Wilson.Config G n → ℂ) (k : ℕ) :=
  (approxPartition G n β k : ℂ)⁻¹ *
    ∫ U, (YM.Wilson.bare β U : ℂ) * F U ∂fieldLaw G (Edge (Site n)) k

theorem moment_limit {n : Side} (β : ℝ) {F : YM.Wilson.Config G n → ℂ} (hF : Continuous F) :
    Tendsto (approxMoment G β F) atTop (𝓝 (YM.Wilson.moment β F)) := by
  rw [YM.Wilson.moment_formula β F (YM.Wilson.continuous_integrable β hF)]
  have hZ := Complex.continuous_ofReal.continuousAt.tendsto.comp (partition_limit G n β)
  apply Tendsto.mul (hZ.inv₀ (Complex.ofReal_ne_zero.mpr (YM.Wilson.partition_pos (G := G) (n := n) β).ne'))
  exact integral_approx G (ι := Edge (Site n))
    ((Complex.continuous_ofReal.comp (YM.Wilson.bare_cont β)).mul hF)

end UnifiedTheory.Clay.YangMills.WilsonBox
end
