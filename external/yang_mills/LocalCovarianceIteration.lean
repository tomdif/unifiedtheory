import BoundedLocalCovariance

/- Exact finite iteration of the support-dependent covariance bound.
Separation is required at each transferred support, and every loss factor
is retained. A common exponential rate is not a premise or conclusion. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalLocalCovarianceIteration
open YM YM.Lattice YM.Wilson YM.RG YM.Cells MeasureTheory
open ExternalPushedIteration ExternalPushedLaw ExternalLocalKernelNoise
open ExternalKernelVarianceContraction ExternalBoundedKernelTransfer ExternalBoundedLocalCovariance
open BlockingChain

namespace BlockingChain
variable (G : Gauge) {f c : Side}

def pull : {c : Side} → BlockingChain f c → (Config G c → ℝ) → (Config G f → ℝ)
  | _, .nil, F => F
  | _, .snoc T S β _, F => pull T (kernelMean G S β F)

def support : {c : Side} → BlockingChain f c → Set (Site c) → Set (Site f)
  | _, .nil, A => A
  | _, .snoc T S _ _, A => support T (YM.Next.UVStress.shadow S A)

def nonnegative : {c : Side} → BlockingChain f c → Prop
  | _, .nil => True
  | _, .snoc T _ β _ => nonnegative T ∧ 0 ≤ β

def separated : {c : Side} → BlockingChain f c → Set (Site c) → Set (Site c) → Prop
  | _, .nil, _, _ => True
  | _, .snoc T S _ _, A, B => Disjoint A B ∧
      separated T (YM.Next.UVStress.shadow S A) (YM.Next.UVStress.shadow S B)

def loss : {c : Side} → BlockingChain f c → Set (Site c) → ℝ
  | _, .nil, _ => 1
  | _, .snoc T S β _, A =>
      (1-retention β S.kernel.penalty (readEdges A).card)*loss T (YM.Next.UVStress.shadow S A)

theorem loss_nonneg (T : BlockingChain f c) (hβ : nonnegative T) :
    ∀ A : Set (Site c), 0 ≤ loss T A := by
  induction T with
  | nil => intro A; exact zero_le_one
  | snoc T S β l ih =>
    intro A
    exact mul_nonneg (contraction_range β S.kernel.penalty hβ.2 S.kernel.penalty_pos.le _).1
      (ih hβ.1 _)

theorem loss_le_one (T : BlockingChain f c) (hβ : nonnegative T) :
    ∀ A : Set (Site c), loss T A ≤ 1 := by
  induction T with
  | nil => intro A; exact le_rfl
  | snoc T S β l ih =>
    intro A
    have hq := contraction_range β S.kernel.penalty hβ.2 S.kernel.penalty_pos.le (readEdges A).card
    exact (mul_le_mul hq.2.le (ih hβ.1 _) (loss_nonneg T hβ.1 _) zero_le_one).trans_eq (one_mul 1)

theorem pull_interior (T : BlockingChain f c) (h : valid G T) :
    ∀ (A : Set (Site c)) (F : Config G c → ℝ), Interior A (fun V => (F V : ℂ)) →
      Interior (support T A) (fun U => (pull G T F U : ℂ)) := by
  induction T with
  | nil => intro A F hF; exact hF
  | snoc T S β l ih =>
    intro A F hF
    exact ih h.1 _ _ (kernelMean_interior G S h.2 β A F hF)

theorem pull_variance (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
    (T : BlockingChain f c) (h : valid G T) (hβ : nonnegative T) :
    ∀ (A : Set (Site c)) (F : Config G c → ℝ), Interior A (fun V => (F V : ℂ)) →
      variance μ (pull G T F) ≤ loss T A*variance (output G μ T) F := by
  induction T with
  | nil => intro A F hF; exact (one_mul _).ge
  | snoc T S β l ih =>
    intro A F hF
    letI := output_probability G μ T h.1
    have hTF := kernelMean_interior G S h.2 β A F hF
    have hp := ih h.1 hβ.1 _ _ hTF
    have hq := interior_variance_contraction G S (output G μ T) h.2 β hβ.2 A F hF
    have hh := mul_le_mul_of_nonneg_left hq (loss_nonneg T hβ.1 (YM.Next.UVStress.shadow S A))
    exact hp.trans (hh.trans_eq (by dsimp only [loss, output]; ring))

theorem pull_covariance (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
    (T : BlockingChain f c) (h : valid G T) :
    ∀ (A B : Set (Site c)), separated T A B →
    ∀ (F H : Config G c → ℝ), Interior A (fun V => (F V : ℂ)) → Interior B (fun V => (H V : ℂ)) →
      covariance (output G μ T) F H = covariance μ (pull G T F) (pull G T H) := by
  induction T with
  | nil => intro A B hs F H hF hH; rfl
  | snoc T S β l ih =>
    intro A B hs F H hF hH
    letI := output_probability G μ T h.1
    have he := separated_covariance_transport G S (output G μ T) h.2 β A B hs.1 F H hF hH
    exact he.trans (ih h.1 _ _ hs.2 _ _ (kernelMean_interior G S h.2 β A F hF)
      (kernelMean_interior G S h.2 β B H hH))

theorem covariance_bound (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
    (T : BlockingChain f c) (h : valid G T) (hβ : nonnegative T)
    (A B : Set (Site c)) (hs : separated T A B) (F H : Config G c → ℝ)
    (hF : Interior A (fun V => (F V : ℂ))) (hH : Interior B (fun V => (H V : ℂ))) :
    (covariance (output G μ T) F H)^2 ≤
      (loss T A*loss T B)*variance (output G μ T) F*variance (output G μ T) H := by
  letI : IsFiniteMeasure μ := ⟨by simp⟩
  rw [pull_covariance G μ T h A B hs F H hF hH]
  have hc := covariance_square_le μ _ _
    (interior_envelope G _ _ (pull_interior G T h A F hF))
    (interior_envelope G _ _ (pull_interior G T h B H hH))
  have hf := pull_variance G μ T h hβ A F hF
  have hg := pull_variance G μ T h hβ B H hH
  have hn : 0 ≤ loss T A*variance (output G μ T) F :=
    mul_nonneg (loss_nonneg T hβ A) (variance_nonneg _ _)
  exact hc.trans ((mul_le_mul hf hg (variance_nonneg _ _) hn).trans_eq (by ring))

end BlockingChain
section LossFloor
open scoped BigOperators

/-- A summable sequence of small minorization constants need not yield
vanishing products. This concerns the estimate, not actual covariances. -/
theorem one_sub_sum_le_product {ι : Type*} (s : Finset ι) (η : ι → ℝ)
    (hη : ∀ i ∈ s, 0 ≤ η i ∧ η i ≤ 1) :
    1-∑ i ∈ s, η i ≤ ∏ i ∈ s, (1-η i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs (j) (hj : j ∈ s) := hη j (Finset.mem_insert_of_mem hj)
    have hiη := hη i (Finset.mem_insert_self i s)
    have hp := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hiη.2)
    have hn := Finset.sum_nonneg (fun j hj => (hs j hj).1)
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    nlinarith [mul_nonneg hiη.1 hn]

theorem product_lower_of_sum {ι : Type*} (s : Finset ι) (η : ι → ℝ) (r : ℝ)
    (hη : ∀ i ∈ s, 0 ≤ η i ∧ η i ≤ 1) (hs : ∑ i ∈ s, η i ≤ r) :
    1-r ≤ ∏ i ∈ s, (1-η i) :=
  (sub_le_sub_left hs 1).trans (one_sub_sum_le_product s η hη)

theorem geometric_retention_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, (1/2 : ℝ)^(j+2)) = 1/2-(1/2 : ℝ)^(n+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show n+1+1=(n+1)+1 from rfl, pow_succ, show n+2=(n+1)+1 by omega, pow_succ]
    ring

theorem geometric_loss_floor (n : ℕ) :
    (1/2 : ℝ) ≤ ∏ j ∈ Finset.range n, (1-(1/2 : ℝ)^(j+2)) := by
  have hr (j : ℕ) : 0 ≤ (1/2 : ℝ)^(j+2) ∧ (1/2 : ℝ)^(j+2) ≤ 1 :=
    ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hs : (∑ j ∈ Finset.range n, (1/2 : ℝ)^(j+2)) ≤ 1/2 := by
    rw [geometric_retention_sum]
    exact sub_le_self _ (pow_nonneg (by norm_num) _)
  simpa only [show (1 : ℝ)-1/2=1/2 by norm_num] using
    product_lower_of_sum (Finset.range n) (fun j => (1/2 : ℝ)^(j+2)) (1/2) (fun j _ => hr j) hs

/-- Even linear support growth can exhaust this minorization estimate. -/
theorem retention_le_geometric (β κ : ℝ) (hβ : 0 ≤ β) (hκ : 0 ≤ κ)
    (hscale : Real.log 2 ≤ 2*β*κ) (j k : ℕ) (hk : j+2 ≤ k) :
    retention β κ k ≤ (1/2 : ℝ)^(j+2) := by
  have hprod : Real.log 2*(j+2 : ℕ) ≤ (2*β*κ)*k := by
    exact (mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity))
  have he : Real.exp (-(Real.log 2)*(j+2 : ℕ)) = (1/2 : ℝ)^(j+2) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ)<2)]
    norm_num
  rw [← he]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem support_loss_floor (β κ : ℝ) (hβ : 0 ≤ β) (hκ : 0 ≤ κ)
    (hscale : Real.log 2 ≤ 2*β*κ) (k : ℕ → ℕ) (n : ℕ)
    (hk : ∀ j ∈ Finset.range n, j+2 ≤ k j) :
    (1/2 : ℝ) ≤ ∏ j ∈ Finset.range n, (1-retention β κ (k j)) := by
  apply (geometric_loss_floor n).trans
  apply Finset.prod_le_prod
  · intro j _
    exact sub_nonneg.mpr (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
  intro j hj
  exact sub_le_sub_left (retention_le_geometric β κ hβ hκ hscale j (k j) (hk j hj)) 1

end LossFloor

end UnifiedTheory.Clay.YangMills.ExternalLocalCovarianceIteration
