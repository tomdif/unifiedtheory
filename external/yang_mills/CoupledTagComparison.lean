import MaxMomentObstruction

/- Compare the actual mixtures using any coupling of their original tag
weights. Independent tags are only one choice; diagonal matching costs
zero for identical inputs. No uniform coupling cost is assumed proved. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalCoupledTagComparison
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set
open ExternalFrameAlignment ExternalQuadraticNoiseComparison ExternalLocalKernelNoise
open ExternalLocalPairwiseContraction ExternalBoundedKernelTransfer
open ExternalTransportGaugeAlignment ExternalGaugeAlignedContraction
open ExternalNormalizedGaugeContraction ExternalBoundedLocalCovariance ExternalPushedLaw

theorem weighted_ratio {τ : Type*} [Fintype τ] (w p q : τ → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hq : ∀ t, 0 < q t) (hQ : 0 < ∑ t, w t*q t) :
    (∑ t, w t*p t)^2/(∑ t, w t*q t) ≤ ∑ t, w t*(p t^2/q t) := by
  let P := ∑ t, w t*p t
  let Q := ∑ t, w t*q t
  let m := P/Q
  have hn : 0 ≤ ∑ t, w t*(p t-m*q t)^2/q t :=
    Finset.sum_nonneg (fun t _ => div_nonneg (mul_nonneg (hw t) (sq_nonneg _)) (hq t).le)
  have he (t : τ) : w t*(p t-m*q t)^2/q t=
      w t*(p t^2/q t)-2*m*(w t*p t)+m^2*(w t*q t) := by
    field_simp [(hq t).ne']
    ring
  simp_rw [he] at hn
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at hn
  have hm : m*Q=P := div_mul_cancel₀ P hQ.ne'
  have hsq : m^2*Q=m*P := by rw [pow_two,mul_assoc,hm]
  change 0 ≤ (∑ t, w t*(p t^2/q t))-2*m*P+m^2*Q at hn
  rw [hsq] at hn
  have hd : P^2/Q=m*P := by dsimp [m]; ring
  change P^2/Q ≤ _
  rw [hd]
  linarith

variable {c f : Side} (S : StepData c f) {G : Gauge}
local instance : DecidableEq S.Choices := Classical.decEq _

structure Couples (U W : Config G f) (p : S.Choices → S.Choices → ℝ) : Prop where
  nonneg : ∀ t s, 0 ≤ p t s
  row : ∀ t, ∑ s, p t s=S.likelihood U t
  col : ∀ s, ∑ t, p t s=S.likelihood W s

theorem coupling_left {U W : Config G f} {p : S.Choices → S.Choices → ℝ}
    (hp : Couples S U W p) (v : S.Choices → ℝ) :
    (∑ t, ∑ s, p t s*v t)=∑ t, S.likelihood U t*v t := by
  simp_rw [← Finset.sum_mul,hp.row]

theorem coupling_right {U W : Config G f} {p : S.Choices → S.Choices → ℝ}
    (hp : Couples S U W p) (v : S.Choices → ℝ) :
    (∑ t, ∑ s, p t s*v s)=∑ s, S.likelihood W s*v s := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,hp.col]

theorem coupling_mass (h : S.patch.Branches S.kernel G)
    {U W : Config G f} {p : S.Choices → S.Choices → ℝ} (hp : Couples S U W p) :
    (∑ t, ∑ s, p t s)=1 := by simp_rw [hp.row]; exact S.chosen h U

theorem coupling_le_one (h : S.patch.Branches S.kernel G)
    {U W : Config G f} {p : S.Choices → S.Choices → ℝ} (hp : Couples S U W p)
    (t s : S.Choices) : p t s ≤ 1 := by
  have hs := Finset.single_le_sum (s := Finset.univ) (f := p t)
    (fun s _ => hp.nonneg t s) (Finset.mem_univ s)
  rw [hp.row] at hs
  have ht := Finset.single_le_sum (s := Finset.univ) (f := S.likelihood U)
    (fun t _ => S.likelihood_pos U t) (Finset.mem_univ t)
  rw [S.chosen h] at ht
  exact hs.trans ht

def independent (U W : Config G f) (t s : S.Choices) : ℝ := S.likelihood U t*S.likelihood W s

theorem independent_couples (h : S.patch.Branches S.kernel G) (U W : Config G f) :
    Couples S U W (independent S U W) := by
  refine ⟨fun t s => mul_nonneg (S.likelihood_pos U t) (S.likelihood_pos W s),?_,?_⟩
  · intro t; simp [independent,← Finset.mul_sum,S.chosen h]
  · intro s; simp [independent,← Finset.sum_mul,S.chosen h]

def diagonal (U : Config G f) (t s : S.Choices) : ℝ := if t=s then S.likelihood U t else 0

theorem diagonal_couples (U : Config G f) : Couples S U U (diagonal S U) := by
  refine ⟨?_,?_,?_⟩
  · intro t s; unfold diagonal; split_ifs; exact S.likelihood_pos U t; exact le_rfl
  · intro t; exact Fintype.sum_ite_eq t (fun _ => S.likelihood U t)
  · intro s; exact Fintype.sum_ite_eq' s (S.likelihood U)

theorem couples_gauge_right (h : S.patch.Branches S.kernel G)
    {U W : Config G f} {p : S.Choices → S.Choices → ℝ} (hp : Couples S U W p)
    (k : Site f → G.El) : Couples S U (Lattice.gauge k W) p := by
  refine ⟨hp.nonneg,hp.row,?_⟩
  intro s
  rw [hp.col,likelihood_gauge G S h]

variable (G)
local instance (ι : Type*) [Fintype ι] : IsFiniteMeasure (productPrior G ι) := ⟨by simp⟩

def coupledExpCost (A : Finset (Edge (Site c))) (β : ℝ) (U W : Config G f)
    (p : S.Choices → S.Choices → ℝ) : ℝ :=
  (∑ t, ∑ s, p t s*Real.exp ((β*S.kernel.penalty)*
    shiftEnergy G (fun i : A => S.prediction U t i) (fun i : A => S.prediction W s i)))-1

theorem coupled_cost_independent (A : Finset (Edge (Site c))) (β : ℝ) (U W : Config G f) :
    coupledExpCost S G A β U W (independent S U W)=pairExpCost G S A β U W := rfl

theorem coupled_cost_diagonal (A : Finset (Edge (Site c))) (β : ℝ)
    (h : S.patch.Branches S.kernel G) (U : Config G f) :
    coupledExpCost S G A β U U (diagonal S U)=0 := by
  unfold coupledExpCost
  simp only [diagonal,ite_mul,zero_mul,Fintype.sum_ite_eq]
  simp [shiftEnergy,distance,S.chosen h]

theorem coupled_ratio_pointwise (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U W : Config G f)
    (p : S.Choices → S.Choices → ℝ) (hp : Couples S U W p) (v : A → G.El) :
    localDensity G S A β U v^2/localDensity G S A β W v ≤
      ∑ t, ∑ s, p t s*(productNoise G S β (fun i : A => S.prediction U t i) v^2/
        productNoise G S β (fun i : A => S.prediction W s i) v) := by
  let P := fun t : S.Choices => productNoise G S β (fun i : A => S.prediction U t i) v
  let Q := fun s : S.Choices => productNoise G S β (fun i : A => S.prediction W s i) v
  have hq : 0 < ∑ ts : S.Choices × S.Choices, p ts.1 ts.2*Q ts.2 := by
    rw [Fintype.sum_prod_type,coupling_right S hp Q]
    exact lt_of_lt_of_le (retention_pos β S.kernel.penalty A.card) (localDensity_lower G S A β hβ h W v)
  have hh := weighted_ratio (fun ts : S.Choices × S.Choices => p ts.1 ts.2)
    (fun ts => P ts.1) (fun ts => Q ts.2) (fun ts => hp.nonneg ts.1 ts.2)
    (fun ts => productNoise_pos G S β _ v) hq
  rw [Fintype.sum_prod_type (fun ts : S.Choices × S.Choices => p ts.1 ts.2*P ts.1),
    Fintype.sum_prod_type (fun ts : S.Choices × S.Choices => p ts.1 ts.2*Q ts.2),
    Fintype.sum_prod_type (fun ts : S.Choices × S.Choices => p ts.1 ts.2*(P ts.1^2/Q ts.2))] at hh
  rw [coupling_left S hp P,coupling_right S hp Q] at hh
  exact hh

theorem localPairChi_coupled_bound (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U W : Config G f)
    (p : S.Choices → S.Choices → ℝ) (hp : Couples S U W p) :
    localPairChi G S A β U W ≤ coupledExpCost S G A β U W p := by
  have hi (t s : S.Choices) : Integrable (fun v => p t s*
      (productNoise G S β (fun i : A => S.prediction U t i) v^2/
        productNoise G S β (fun i : A => S.prediction W s i) v)) (productPrior G A) :=
    (product_ratio_integrable G S β _ _).const_mul _
  have hs (t : S.Choices) := integrable_finsetSum Finset.univ (fun s _ => hi t s)
  have hh := integral_mono (local_pair_ratio_integrable G S A β hβ h U W)
    (integrable_finsetSum Finset.univ (fun t _ => hs t)) (coupled_ratio_pointwise S G A β hβ h U W p hp)
  rw [integral_finsetSum _ (fun t _ => hs t)] at hh
  simp_rw [integral_finsetSum _ (fun s _ => hi _ s),integral_const_mul] at hh
  rw [localPairChi_identity G S A β hβ h U W]
  unfold coupledExpCost
  apply sub_le_sub_right
  apply hh.trans
  apply Finset.sum_le_sum
  intro t _
  apply Finset.sum_le_sum
  intro s _
  exact mul_le_mul_of_nonneg_left (product_density_chi_bound G S β hβ _ _) (hp.nonneg t s)

theorem coupled_cost_nonneg (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U W : Config G f)
    (p : S.Choices → S.Choices → ℝ) (hp : Couples S U W p) :
    0 ≤ coupledExpCost S G A β U W p :=
  (localPairChi_nonneg G S A β U W).trans (localPairChi_coupled_bound S G A β hβ h U W p hp)

end UnifiedTheory.Clay.YangMills.ExternalCoupledTagComparison
