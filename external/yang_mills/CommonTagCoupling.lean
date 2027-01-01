import CoupledTagVariance

/- A concrete measurable coupling: match common tag mass on the diagonal,
then pair the remaining masses independently. No transport optimality or
uniform exponential cost is claimed. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalCommonTagCoupling
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set
open ExternalCoupledTagComparison ExternalCoupledTagVariance
open ExternalBoundedKernelTransfer ExternalGaugeAlignedContraction
open ExternalNormalizedGaugeContraction ExternalKernelVarianceContraction ExternalPushedLaw
open ExternalBoundedLocalCovariance

section Finite
variable {τ : Type*} [Fintype τ] [DecidableEq τ]

def residual (u v : τ → ℝ) (t : τ) : ℝ := u t-min (u t) (v t)
def residualMass (u v : τ → ℝ) : ℝ := 1-∑ t, min (u t) (v t)
def matched (u v : τ → ℝ) (t s : τ) : ℝ :=
  (if t=s then min (u t) (v t) else 0)+residual u v t*residual v u s/residualMass u v

omit [Fintype τ] [DecidableEq τ] in
theorem residual_nonneg (u v : τ → ℝ) (t : τ) : 0 ≤ residual u v t :=
  sub_nonneg.mpr (min_le_left _ _)

omit [DecidableEq τ] in
theorem residual_sum (u v : τ → ℝ) (hu : ∑ t, u t=1) :
    (∑ t, residual u v t)=residualMass u v := by
  simp only [residual,Finset.sum_sub_distrib,hu,residualMass]

omit [DecidableEq τ] in
theorem residualMass_symm (u v : τ → ℝ) : residualMass u v=residualMass v u := by
  simp only [residualMass,min_comm]

omit [DecidableEq τ] in
theorem residualMass_nonneg (u v : τ → ℝ) (hu : ∑ t, u t=1) : 0 ≤ residualMass u v := by
  rw [← residual_sum u v hu]
  exact Finset.sum_nonneg (fun t _ => residual_nonneg u v t)

omit [DecidableEq τ] in
theorem residual_le_mass (u v : τ → ℝ) (hu : ∑ t, u t=1) (t : τ) :
    residual u v t ≤ residualMass u v := by
  rw [← residual_sum u v hu]
  exact Finset.single_le_sum (fun s _ => residual_nonneg u v s) (Finset.mem_univ t)

theorem matched_nonneg (u v : τ → ℝ) (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t)
    (hsum : ∑ t, u t=1) (t s : τ) : 0 ≤ matched u v t s := by
  apply add_nonneg
  · split_ifs
    · exact le_min (hu t) (hv t)
    · exact le_rfl
  · exact div_nonneg (mul_nonneg (residual_nonneg u v t) (residual_nonneg v u s))
      (residualMass_nonneg u v hsum)

theorem matched_row (u v : τ → ℝ) (hu : ∑ t, u t=1) (hv : ∑ t, v t=1) (t : τ) :
    (∑ s, matched u v t s)=u t := by
  unfold matched
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq,← Finset.sum_div,← Finset.mul_sum,
    residual_sum v u hv,residualMass_symm v u]
  have hid : min (u t) (v t)+residual u v t=u t := by unfold residual; ring
  by_cases hm : residualMass u v=0
  · have hr0 : residual u v t=0 := by
      have hh := residual_le_mass u v hu t
      have hn := residual_nonneg u v t
      rw [hm] at hh
      linarith
    rw [hm,div_zero,add_zero]
    simpa only [hr0,add_zero] using hid
  · rw [mul_div_cancel_right₀ _ hm]
    exact hid

theorem matched_symm (u v : τ → ℝ) (t s : τ) : matched u v t s=matched v u s t := by
  unfold matched
  rw [residualMass_symm v u,mul_comm (residual v u s) (residual u v t)]
  by_cases h : t=s
  · subst s; simp [min_comm]
  · simp [h,Ne.symm h]

theorem matched_col (u v : τ → ℝ) (hu : ∑ t, u t=1) (hv : ∑ t, v t=1) (s : τ) :
    (∑ t, matched u v t s)=v s := by
  simp_rw [matched_symm u v]
  exact matched_row v u hv hu s

theorem matched_self (u : τ → ℝ) (t s : τ) : matched u u t s=if t=s then u t else 0 := by
  simp [matched,residual]

end Finite

variable {c f : Side} (S : StepData c f) {G : Gauge}
local instance : DecidableEq S.Choices := Classical.decEq _

def sharedCoupling (U W : Config G f) : S.Choices → S.Choices → ℝ :=
  matched (S.likelihood U) (S.likelihood W)

theorem shared_couples (h : S.patch.Branches S.kernel G) (U W : Config G f) :
    Couples S U W (sharedCoupling S U W) :=
  ⟨matched_nonneg _ _ (S.likelihood_pos U) (S.likelihood_pos W) (S.chosen h U),
    matched_row _ _ (S.chosen h U) (S.chosen h W),matched_col _ _ (S.chosen h U) (S.chosen h W)⟩

theorem shared_self (U : Config G f) : sharedCoupling S U U=diagonal S U := by
  funext t s
  exact matched_self (S.likelihood U) t s

theorem shared_measurable (h : S.patch.Branches S.kernel G) (t s : S.Choices) :
    Measurable (fun z : Config G f × Config G f => sharedCoupling S z.1 z.2 t s) := by
  have hu (t : S.Choices) : Measurable (fun z : Config G f × Config G f => S.likelihood z.1 t) :=
    (S.likelihood_meas h t).comp measurable_fst
  have hv (t : S.Choices) : Measurable (fun z : Config G f × Config G f => S.likelihood z.2 t) :=
    (S.likelihood_meas h t).comp measurable_snd
  have hd : Measurable (fun z : Config G f × Config G f =>
      residualMass (S.likelihood z.1) (S.likelihood z.2)) := by
    apply Measurable.const_sub
    apply Finset.measurable_fun_sum
    intro t _
    exact (hu t).min (hv t)
  have hl : Measurable (fun z : Config G f × Config G f =>
      residual (S.likelihood z.1) (S.likelihood z.2) t) := (hu t).sub ((hu t).min (hv t))
  have hr : Measurable (fun z : Config G f × Config G f =>
      residual (S.likelihood z.2) (S.likelihood z.1) s) := (hv s).sub ((hv s).min (hu s))
  have hdiag : Measurable (fun z : Config G f × Config G f =>
      if t=s then min (S.likelihood z.1 t) (S.likelihood z.2 t) else 0) := by
    by_cases hts : t=s
    · simpa only [if_pos hts] using (hu t).min (hv t)
    · simp only [if_neg hts]; exact measurable_const
  exact hdiag.add ((hl.mul hr).div hd)

theorem shared_cost_self (A : Finset (Edge (Site c))) (β : ℝ)
    (h : S.patch.Branches S.kernel G) (U : Config G f) :
    coupledExpCost S G A β U U (sharedCoupling S U U)=0 := by
  rw [shared_self]
  exact coupled_cost_diagonal S G A β h U

variable (G) (μ : Measure (Config G f)) [IsProbabilityMeasure μ]

theorem local_variance_shared (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Envelope F)
    (hInv : GaugeInvariant (fun V : Config G c => F (fun i : A => V i)))
    (g : Config G f × Config G f → (Site f → G.El)) (hg : Measurable g) :
    variance μ (kernelMean G S β (fun V => F (fun i => V i))) ≤
      contractionRatio (∫ U, ∫ W, coupledExpCost S G A β U
        (gaugeRepresentative G g (U,W)) (sharedCoupling S U W) ∂μ ∂μ)*
      variance (pushedLaw G S μ β) (fun V => F (fun i => V i)) :=
  local_variance_gauge_coupled G S μ A β hβ h F hF hInv g hg
    (fun z => sharedCoupling S z.1 z.2) (fun z => shared_couples S h z.1 z.2) (shared_measurable S h)

end UnifiedTheory.Clay.YangMills.ExternalCommonTagCoupling
