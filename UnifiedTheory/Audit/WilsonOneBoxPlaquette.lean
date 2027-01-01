/-
Plaquette bounds uniform in the volume.

Inserting a group element `h` in one plaquette of the Wilson weight cannot increase the partition
function: `E exp (β (χ(h P) - χ(P))) ≤ 1`, for every plaquette of every four-torus with sides at
least three. The proof is Cauchy–Schwarz for one time step: the kinetic kernel is positive
definite, so is the rest of the torus, and the Schur product of the two is positive definite.
-/
import UnifiedTheory.Audit.WilsonOneBoxKernel
import UnifiedTheory.Audit.WilsonOneBoxMassGap
import UnifiedTheory.Clay.YangMills.PositiveKernelInsertion

set_option autoImplicit false
set_option linter.style.whitespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open MeasureTheory Filter Topology
open UnifiedTheory.Clay.YangMills
open UnifiedTheory.Clay.YangMills.PositiveKernelForm
open UnifiedTheory.Clay.YangMills.KernelHilbertCompletion
open UnifiedTheory.Clay.YangMills.CountableCorrelationCompactness
open UnifiedTheory.Clay.YangMills.RegulatedGauge
open scoped ENNReal InnerProductSpace ComplexConjugate

lemma int_sub3 {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {a b c : Y → ℝ}
    (ha : Integrable a ν) (hb : Integrable b ν) (hc : Integrable c ν) :
    ∫ y, (a y - b y - c y) ∂ν = ∫ y, a y ∂ν - ∫ y, b y ∂ν - ∫ y, c y ∂ν := by
  have h := integral_sub (ha.sub hb) hc
  simp only [Pi.sub_apply] at h
  rw [h, integral_sub ha hb]

lemma int_lin4 {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {a b c d : Y → ℝ} (r s t : ℝ)
    (ha : Integrable a ν) (hb : Integrable b ν) (hc : Integrable c ν) (hd : Integrable d ν) :
    ∫ y, (a y - r * b y - s * c y + t * d y) ∂ν
      = ∫ y, a y ∂ν - r * ∫ y, b y ∂ν - s * ∫ y, c y ∂ν + t * ∫ y, d y ∂ν := by
  have h := integral_add ((ha.sub (hb.const_mul r)).sub (hc.const_mul s)) (hd.const_mul t)
  simp only [Pi.sub_apply] at h
  rw [h, int_sub3 ha (hb.const_mul r) (hc.const_mul s), integral_const_mul, integral_const_mul,
    integral_const_mul]

/-! ### Splitting a closed path at its first step -/
section split
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ] {K : C(X × X, ℝ)}

lemma int_cons (n : ℕ) {F : X × (Fin n → X) → ℝ} (hF : Continuous F) :
    ∫ u : Fin (n+1) → X, F (u 0, fun i => u i.succ) ∂(Measure.pi fun _ => μ)
      = ∫ x, ∫ r, F (x, r) ∂(Measure.pi fun _ => μ) ∂μ := by
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
  have e : ∀ u : Fin (n+1) → X, F (u 0, fun i => u i.succ)
      = F (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0 u) := fun u => rfl
  simp_rw [e]
  rw [hp.integral_comp', integral_prod _ (integrable_of_cont _ hF)]

/-- The first step carries an arbitrary kernel, the remaining `n+2` steps carry `K`. -/
lemma split_first (hK : ∀ x y, K (x, y) = K (y, x)) (n : ℕ) (H : C(X × X, ℝ)) :
    ∫ u : Fin (n+3) → X, H (u 0, u 1) * ∏ i : Fin (n+2), K (u i.succ, u (i.succ + 1))
        ∂(Measure.pi fun _ => μ)
      = ∫ p, H p * steps μ K n p.2 p.1 ∂(μ.prod μ) := by
  let F : X × (Fin (n+2) → X) → ℝ := fun p => H (p.1, p.2 0) * stepF K n (p.2 0) p.1
    (fun i => p.2 i.succ)
  have hF : Continuous F := by simp only [F, stepF]; fun_prop
  have e1 : ∀ u : Fin (n+3) → X, H (u 0, u 1) * ∏ i : Fin (n+2), K (u i.succ, u (i.succ + 1))
      = F (u 0, fun i => u i.succ) := by
    intro u
    simp only [F, stepF]
    congr 1
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    have a1 : ((Fin.last (n+1)).succ + 1 : Fin (n+3)) = 0 := by
      rw [Fin.succ_last]; exact Fin.last_add_one _
    have a2 : ((0 : Fin (n+1)).castSucc.succ + 1 : Fin (n+3)) = (0 : Fin (n+1)).succ.succ := by
      apply Fin.ext; simp [Fin.val_add]
    have a3 : ∀ i : Fin n, ((i.succ).castSucc.succ + 1 : Fin (n+3)) = i.succ.succ.succ := by
      intro i; apply Fin.ext
      simp only [Fin.val_add, Fin.val_succ, Fin.val_castSucc, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [a1, a2, hK (u (Fin.last (n+1)).succ) (u 0)]
    simp_rw [a3]
    rfl
  simp_rw [e1]
  rw [int_cons (μ := μ) (n+2) hF]
  have hs : Continuous fun p : X × X => H p * steps μ K n p.2 p.1 :=
    H.continuous.mul ((steps_continuous μ K n).comp continuous_swap)
  rw [integral_prod _ (integrable_of_cont _ hs)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  let F' : X × (Fin (n+1) → X) → ℝ := fun p => H (x, p.1) * stepF K n p.1 x p.2
  have hF' : Continuous F' := by simp only [F', stepF]; fun_prop
  refine (int_cons (μ := μ) (n+1) hF').trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact integral_const_mul (H (x, y)) (fun r => stepF K n y x r)

lemma steps_swap (n : ℕ) : Continuous fun p : X × X => steps μ K n p.2 p.1 :=
  (steps_continuous μ K n).comp continuous_swap

/-- A continuous positive kernel has nonnegative double integral. -/
lemma double_nonneg (k : PositiveKernel X) (hk : Continuous k.value) {r : X × X → ℝ}
    (hr : ∀ p, k.value p = (r p : ℂ)) : 0 ≤ ∫ p, r p ∂(μ.prod μ) := by
  have hc := WilsonSlabPositivity.continuous_canonical k hk
  haveI : SecondCountableTopologyEither X (Hilbert k) := secondCountableTopologyEither_of_left _ _
  have hi : Integrable (fun x => canonical k x) μ := integrable_of_cont _ hc
  have e : ((∫ p, r p ∂(μ.prod μ) : ℝ) : ℂ)
      = inner ℂ (∫ x, canonical k x ∂μ) (∫ x, canonical k x ∂μ) := by
    rw [← CompactKernelOperatorPositivity.integral_inner_left _ hi, ← integral_complex_ofReal]
    have h1 : Continuous fun p : X × X => (r p : ℂ) := by simpa only [← hr] using hk
    rw [integral_prod _ (integrable_of_cont _ h1)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_inner (𝕜 := ℂ) hi (canonical k x)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [canonical_inner, hr]
  have h2 : (0:ℝ) ≤ (inner ℂ (∫ x, canonical k x ∂μ) (∫ x, canonical k x ∂μ)).re :=
    inner_self_nonneg (𝕜 := ℂ) (x := ∫ x, canonical k x ∂μ)
  rw [← e, Complex.ofReal_re] at h2
  exact h2

local notation "τ" => CompactKernelOperator.operator μ K
local notation "κ" => CompactKernelOperator.row μ K

/-- Multi-step kernels are positive definite. -/
def stepsPK (hpos : (τ).IsPositive) (n : ℕ) : PositiveKernel X where
  value p := (steps μ K n p.1 p.2 : ℂ)
  positive N u z := by
    have hsym : (τ).toLinearMap.IsSymmetric := hpos.isSymmetric
    set f := ∑ i, z i • κ (u i) with hf
    have e : gramValue (fun i j => (i, j)) (fun p : X × X => (steps μ K n p.1 p.2 : ℂ)) N u z
        = inner ℂ f ((τ ^ n) f) := by
      unfold gramValue
      rw [hf, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, inner_smul_left, inner_smul_right, ← steps_eq]
      simp only [starRingEnd_apply]; ring
    rw [e]
    refine ⟨?_, pow_re_nonneg hpos n f⟩
    have h := inner_conj_symm (𝕜 := ℂ) f ((τ ^ n) f)
    rw [pow_symm hsym] at h
    exact Complex.conj_eq_iff_im.mp h

end split

/-! ### Slicing with observables -/
section measure
variable {G : Type} [Group G] {d : Type} [Fintype d] [DecidableEq d]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (ρ : G →* Matrix.unitaryGroup d ℂ) (hρ : Continuous (chi ρ)) (β : ℝ)

section slicing
variable {Sl : Type} [Fintype Sl] (sstep : Fin 3 → Sl → Sl)

/-- Spatial slices of a configuration. -/
def slices (n : ℕ) (U : (Fin (n+1) × Sl) × Fin 4 → G) : Fin (n+1) → Sl × Fin 3 → G :=
  fun τ p => U ((τ, p.1), p.2.succ)
/-- Temporal links of a configuration. -/
def temps (n : ℕ) (U : (Fin (n+1) × Sl) × Fin 4 → G) : Fin (n+1) → Sl → G := fun τ s => U ((τ, s), 0)

lemma assemble_split (n : ℕ) (U : (Fin (n+1) × Sl) × Fin 4 → G) :
    assemble n (temps n U, slices n U) = U := by
  funext l
  obtain ⟨⟨τ, s⟩, m⟩ := l
  refine Fin.cases ?_ (fun e => ?_) m <;> rfl

/-- One-step kernel with the left slice moved by `J` in the kinetic term. -/
def kernJ (J : (Sl × Fin 3 → G) → Sl × Fin 3 → G) (u v : Sl × Fin 3 → G) : ℝ :=
  Real.exp (β / 2 * pot ρ sstep u) * Real.exp (β / 2 * pot ρ sstep v) *
    ∫ h : Sl → G, Real.exp (β * kin ρ (J u) (gs sstep h v)) ∂(Measure.pi fun _ => compactHaar G)

lemma kernJ_id (u v : Sl × Fin 3 → G) : kernJ ρ β sstep id u v = kern ρ β sstep u v := rfl

lemma action_slices (n : ℕ) (U : (Fin (n+1) × Sl) × Fin 4 → G) : action ρ (tstep sstep n) U =
    ∑ τ, (pot ρ sstep (slices n U τ) +
      kin ρ (slices n U τ) (gs sstep (temps n U τ) (slices n U (τ+1)))) := by
  conv_lhs => rw [← assemble_split n U]
  exact action_assemble ρ sstep n _ _

include hρ in
/-- Transfer-matrix form with a slice observable and moved slices. -/
lemma sliced (n : ℕ) {Φ : (Fin (n+1) → Sl × Fin 3 → G) → ℝ} (hΦ : Continuous Φ)
    (J : Fin (n+1) → (Sl × Fin 3 → G) → Sl × Fin 3 → G) (hJ : ∀ τ, Continuous (J τ)) :
    ∫ U, Φ (slices n U) * Real.exp (β * ∑ τ, (pot ρ sstep (slices n U τ) +
      kin ρ (J τ (slices n U τ)) (gs sstep (temps n U τ) (slices n U (τ+1)))))
        ∂(Measure.pi fun _ => compactHaar G) =
    ∫ u : Fin (n+1) → Sl × Fin 3 → G, Φ u * ∏ τ, kernJ ρ β sstep (J τ) (u τ) (u (τ+1))
      ∂(Measure.pi fun _ => Measure.pi fun _ => compactHaar G) := by
  let W : (Fin (n+1) → Sl → G) × (Fin (n+1) → Sl × Fin 3 → G) → ℝ := fun p =>
    Φ p.2 * Real.exp (β * ∑ τ, (pot ρ sstep (p.2 τ) +
      kin ρ (J τ (p.2 τ)) (gs sstep (p.1 τ) (p.2 (τ+1)))))
  have hW : Continuous W := by
    refine (hΦ.comp continuous_snd).mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finset_sum _ fun τ _ => ?_)))
    refine ((pot_continuous ρ hρ sstep).comp ((continuous_apply τ).comp continuous_snd)).add ?_
    have h1 : Continuous fun p : (Fin (n+1) → Sl → G) × (Fin (n+1) → Sl × Fin 3 → G) =>
        J τ (p.2 τ) := (hJ τ).comp ((continuous_apply τ).comp continuous_snd)
    unfold kin gs
    exact continuous_finset_sum _ fun e _ => hρ.comp
      (((continuous_apply e).comp h1).inv.mul (by fun_prop))
  have hU : ∀ U : (Fin (n+1) × Sl) × Fin 4 → G, Φ (slices n U) *
      Real.exp (β * ∑ τ, (pot ρ sstep (slices n U τ) +
      kin ρ (J τ (slices n U τ)) (gs sstep (temps n U τ) (slices n U (τ+1)))))
      = W (temps n U, slices n U) := fun U => rfl
  simp_rw [hU]
  have hc : Continuous fun U : (Fin (n+1) × Sl) × Fin 4 → G => W (temps n U, slices n U) :=
    hW.comp ((by unfold temps; fun_prop : Continuous (temps (G := G) (Sl := Sl) n)).prodMk
      (by unfold slices; fun_prop))
  rw [← integral_preserving (assemble_preserving (G := G) (Sl := Sl) n) hc]
  refine (integral_prod_symm _ (integrable_of_cont _ hW)).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [W]
  have e1 : ∀ V : Fin (n+1) → Sl → G,
      Real.exp (β * ∑ τ, (pot ρ sstep (u τ) + kin ρ (J τ (u τ)) (gs sstep (V τ) (u (τ+1))))) =
      (∏ τ, Real.exp (β / 2 * pot ρ sstep (u τ)) * Real.exp (β / 2 * pot ρ sstep (u (τ+1)))) *
        ∏ τ, Real.exp (β * kin ρ (J τ (u τ)) (gs sstep (V τ) (u (τ+1)))) := by
    intro V
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hshift : ∑ τ : Fin (n+1), β / 2 * pot ρ sstep (u (τ+1))
        = ∑ τ, β / 2 * pot ρ sstep (u τ) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (n+1))) fun τ => β / 2 * pot ρ sstep (u τ)
    rw [hshift, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp_rw [e1]
  rw [integral_const_mul, integral_const_mul,
    integral_fintype_prod_eq_prod (fun τ (h : Sl → G) =>
      Real.exp (β * kin ρ (J τ (u τ)) (gs sstep h (u (τ+1))))), ← Finset.prod_mul_distrib]
  rfl

/-! ### Gauge invariance of one side -/

lemma gs_gs (h k : Sl → G) (u : Sl × Fin 3 → G) : gs sstep h (gs sstep k u) = gs sstep (h*k) u := by
  funext p; simp only [gs, Pi.mul_apply]; group

lemma gs_one (u : Sl × Fin 3 → G) : gs sstep 1 u = u := by funext p; simp [gs]

lemma gs_preserving (h : Sl → G) : MeasurePreserving (gs sstep h)
    (sliceMeasure Sl G) (sliceMeasure Sl G) := by
  refine measurePreserving_pi (fun _ : Sl × Fin 3 => compactHaar G) (fun _ => compactHaar G)
    (f := fun p x => h p.1 * x * (h (sstep p.2 p.1))⁻¹) fun p => ?_
  exact (measurePreserving_mul_right (compactHaar G) ((h (sstep p.2 p.1))⁻¹)).comp
    (measurePreserving_mul_left (compactHaar G) (h p.1))

lemma pot_gauge (h : Sl → G) (hc : ∀ e f s, sstep e (sstep f s) = sstep f (sstep e s))
    (u : Sl × Fin 3 → G) : pot ρ sstep (gs sstep h u) = pot ρ sstep u := by
  unfold pot
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun f _ => ?_
  congr 1
  rw [← chi_conj ρ (h s) (u (s, e) * u (sstep e s, f) * (u (sstep f s, e))⁻¹ * (u (s, f))⁻¹)]
  congr 1
  simp only [gs, hc f e s]
  group

lemma kern_gauge (h : Sl → G) (hc : ∀ e f s, sstep e (sstep f s) = sstep f (sstep e s))
    (u v : Sl × Fin 3 → G) : kern ρ β sstep (gs sstep h u) v = kern ρ β sstep u v := by
  unfold kern
  rw [pot_gauge ρ sstep h hc]
  congr 1
  have e : ∀ k : Sl → G, kin ρ (gs sstep h u) (gs sstep k v) = kin ρ u (gs sstep (h⁻¹ * k) v) :=
    fun k => kin_gauge ρ sstep h k u v
  simp_rw [e]
  exact integral_mul_left_eq_self (fun k : Sl → G => Real.exp (β * kin ρ u (gs sstep k v))) h⁻¹

include hρ in
omit [SecondCountableTopology G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
lemma expkin_cont {Y : Type} [TopologicalSpace Y] {f f' : Y → Sl × Fin 3 → G} (hf : Continuous f)
    (hf' : Continuous f') : Continuous fun y => Real.exp (β * kin ρ (f y) (f' y)) := by
  unfold kin
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ fun e _ =>
    hρ.comp (((continuous_apply e).comp hf).inv.mul ((continuous_apply e).comp hf'))))

/-! ### Domination in one time step -/
variable [DecidableEq Sl]

/-- Multiply one link on the left. -/
def lsh (e : Sl × Fin 3) (h : G) (u : Sl × Fin 3 → G) : Sl × Fin 3 → G :=
  fun p => if p = e then h * u p else u p

lemma lsh_continuous (e : Sl × Fin 3) (h : G) : Continuous (lsh e h) := by
  unfold lsh
  refine continuous_pi fun p => ?_
  split_ifs
  · exact continuous_const.mul (continuous_apply p)
  · exact continuous_apply p

lemma kin_lsh_lsh (e : Sl × Fin 3) (h : G) (u v : Sl × Fin 3 → G) :
    kin ρ (lsh e h u) (lsh e h v) = kin ρ u v := by
  unfold kin lsh
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · congr 1; group
  · rfl

lemma kin_symm (u v : Sl × Fin 3 → G) : kin ρ u v = kin ρ v u := by
  unfold kin
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← chi_inv]; congr 1; group

lemma kin_lsh (e : Sl × Fin 3) (h : G) (u v : Sl × Fin 3 → G) :
    kin ρ (lsh e h u) v = kin ρ u v + (chi ρ (h⁻¹ * (v e * (u e)⁻¹)) - chi ρ (v e * (u e)⁻¹)) := by
  have hs : ∀ w : Sl × Fin 3 → G, kin ρ w v = chi ρ ((w e)⁻¹ * v e)
      + ∑ p ∈ Finset.univ.erase e, chi ρ ((w p)⁻¹ * v p) := fun w =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ e)).symm
  rw [hs (lsh e h u), hs u]
  have h1 : ∑ p ∈ Finset.univ.erase e, chi ρ ((lsh e h u p)⁻¹ * v p)
      = ∑ p ∈ Finset.univ.erase e, chi ρ ((u p)⁻¹ * v p) :=
    Finset.sum_congr rfl fun p hp => by rw [lsh, if_neg (Finset.ne_of_mem_erase hp)]
  have h2 : chi ρ ((lsh e h u e)⁻¹ * v e) = chi ρ (h⁻¹ * (v e * (u e)⁻¹)) := by
    rw [lsh, if_pos rfl, ← mul_assoc, chi_comm ρ (h⁻¹ * v e), ← mul_assoc, mul_inv_rev]
  have h3 : chi ρ ((u e)⁻¹ * v e) = chi ρ (v e * (u e)⁻¹) := chi_comm ρ _ _
  rw [h1, h2, h3]; ring

variable (hβ : 0 ≤ β)

local notation "KK" => kernC ρ hρ β sstep
local notation "μs" => sliceMeasure Sl G

set_option maxHeartbeats 1000000 in
include hβ in
/-- **One-step domination.** Moving one link in one kinetic term lowers the closed path integral. -/
lemma step_domination (hc : ∀ e f s, sstep e (sstep f s) = sstep f (sstep e s))
    (e : Sl × Fin 3) (h : G) (n : ℕ) :
    ∫ p, kernJ ρ β sstep (lsh e h) p.1 p.2 * steps μs KK n p.2 p.1 ∂((μs).prod μs)
      ≤ ∫ p, kernJ ρ β sstep id p.1 p.2 * steps μs KK n p.2 p.1 ∂((μs).prod μs) := by
  have hpos : (CompactKernelOperator.operator μs KK).IsPositive := transfer_positive ρ hρ β sstep hβ
  have hsym : (CompactKernelOperator.operator μs KK).toLinearMap.IsSymmetric := hpos.isSymmetric
  set A : (Sl × Fin 3 → G) → ℝ := fun u => Real.exp (β / 2 * pot ρ sstep u) with hA
  have hAc : Continuous A := Real.continuous_exp.comp
    (continuous_const.mul (pot_continuous ρ hρ sstep))
  set E : (Sl × Fin 3 → G) → (Sl × Fin 3 → G) → ℝ := fun u v => Real.exp (β * kin ρ u v) with hE
  have hEc : ∀ {f f' : (Sl × Fin 3 → G) × (Sl × Fin 3 → G) → Sl × Fin 3 → G}, Continuous f →
      Continuous f' → Continuous fun p => E (f p) (f' p) := fun hf hf' =>
    expkin_cont ρ hρ β hf hf'
  have hsc := steps_continuous μs KK n
  have hsw := steps_swap (μ := μs) (K := KK) n
  have hMg : ∀ (V : Sl → G) u v, steps μs KK n (gs sstep V v) u = steps μs KK n v u := by
    intro V u v
    unfold steps stepF
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : KK (gs sstep V v, x 0) = KK (v, x 0) := kern_gauge ρ β sstep V hc v (x 0)
    simp only [this]
  -- integrate out the temporal links
  have hflat : ∀ J : (Sl × Fin 3 → G) → Sl × Fin 3 → G, Continuous J →
      ∫ p, kernJ ρ β sstep J p.1 p.2 * steps μs KK n p.2 p.1 ∂((μs).prod μs)
      = ∫ p, A p.1 * A p.2 * E (J p.1) p.2 * steps μs KK n p.2 p.1 ∂((μs).prod μs) := by
    intro J hJ
    let r : (Sl × Fin 3 → G) × (Sl × Fin 3 → G) → ℝ := fun p =>
      A p.1 * A p.2 * E (J p.1) p.2 * steps μs KK n p.2 p.1
    have hr : Continuous r := (((hAc.comp continuous_fst).mul (hAc.comp continuous_snd)).mul
      (hEc (hJ.comp continuous_fst) continuous_snd)).mul hsw
    have e1 : ∀ p : (Sl × Fin 3 → G) × (Sl × Fin 3 → G),
        kernJ ρ β sstep J p.1 p.2 * steps μs KK n p.2 p.1
        = ∫ V : Sl → G, r (p.1, gs sstep V p.2) ∂(Measure.pi fun _ => compactHaar G) := by
      intro p
      simp only [r, hMg, hA, hE, pot_gauge ρ sstep _ hc]
      rw [integral_mul_const, integral_const_mul]; rfl
    simp_rw [e1]
    have hjoint : Continuous fun q : ((Sl × Fin 3 → G) × (Sl × Fin 3 → G)) × (Sl → G) =>
        r (q.1.1, gs sstep q.2 q.1.2) :=
      hr.comp ((continuous_fst.comp continuous_fst).prodMk ((gs_continuous sstep).comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
    rw [integral_integral_swap (integrable_of_cont _ hjoint)]
    have e2 : ∀ V : Sl → G, ∫ p : (Sl × Fin 3 → G) × (Sl × Fin 3 → G), r (p.1, gs sstep V p.2)
        ∂((μs).prod μs) = ∫ p, r p ∂((μs).prod μs) := fun V =>
      integral_preserving ((MeasurePreserving.id μs).prod (gs_preserving sstep V)) hr
    simp_rw [e2]
    have e3 : ∫ _V : Sl → G, (∫ p, r p ∂((μs).prod μs)) ∂(Measure.pi fun _ => compactHaar G)
        = ∫ p, r p ∂((μs).prod μs) := by rw [integral_const, probReal_univ, one_smul]
    exact e3
  rw [hflat _ (lsh_continuous e h), hflat _ continuous_id]
  -- positivity of the doubled kernel
  set ψ := canonical (kinPK (E := Sl × Fin 3) ρ β hβ) with hψ
  have hψc : Continuous ψ := canonical_cont ρ hρ β hβ
  let c : (Sl × Fin 3 → G) → Hilbert (kinPK (E := Sl × Fin 3) ρ β hβ) := fun u =>
    ((A u : ℝ) : ℂ) • (ψ u - ψ (lsh e h u))
  have hcc : Continuous c := (Complex.continuous_ofReal.comp hAc).smul
    (hψc.sub (hψc.comp (lsh_continuous e h)))
  let N : PositiveKernel (Sl × Fin 3 → G) := KernelHilbertRealization.vectorKernel c
  have hNv : ∀ u v, N.value (u, v) = ((A u * A v * (E u v + E (lsh e h u) (lsh e h v)
      - E (lsh e h u) v - E u (lsh e h v)) : ℝ) : ℂ) := by
    intro u v
    change inner ℂ (c u) (c v) = _
    have hin : ∀ a b, inner ℂ (ψ a) (ψ b) = ((E a b : ℝ) : ℂ) := fun a b => canonical_inner _ a b
    simp only [c]
    rw [inner_smul_left (𝕜 := ℂ) (ψ u - ψ (lsh e h u)) (((A v : ℝ) : ℂ) • (ψ v - ψ (lsh e h v)))
        ((A u : ℝ) : ℂ),
      inner_smul_right (𝕜 := ℂ) (ψ u - ψ (lsh e h u)) (ψ v - ψ (lsh e h v)) ((A v : ℝ) : ℂ),
      inner_sub_left, inner_sub_right, inner_sub_right, hin, hin, hin, hin, Complex.conj_ofReal]
    push_cast; ring
  let k := PositiveKernelInsertion.product N (stepsPK hpos n)
  have hkv : ∀ p : (Sl × Fin 3 → G) × (Sl × Fin 3 → G), k.value p
      = ((A p.1 * A p.2 * (E p.1 p.2 + E (lsh e h p.1) (lsh e h p.2)
      - E (lsh e h p.1) p.2 - E p.1 (lsh e h p.2)) * steps μs KK n p.1 p.2 : ℝ) : ℂ) := by
    rintro ⟨u, v⟩
    rw [PositiveKernelInsertion.product_value, hNv]
    change _ * ((steps μs KK n u v : ℝ) : ℂ) = _
    push_cast; ring
  have hl := lsh_continuous (Sl := Sl) e h
  have c0 : Continuous fun p : (Sl × Fin 3 → G) × (Sl × Fin 3 → G) => A p.1 * A p.2 :=
    (hAc.comp continuous_fst).mul (hAc.comp continuous_snd)
  have c1 := hEc continuous_fst continuous_snd
  have c2 := hEc (hl.comp continuous_fst) (hl.comp continuous_snd)
  have c3 := hEc (hl.comp continuous_fst) continuous_snd
  have c4 := hEc continuous_fst (hl.comp continuous_snd)
  have hkc : Continuous k.value := by
    have : k.value = fun p => _ := funext hkv
    rw [this]
    exact Complex.continuous_ofReal.comp ((c0.mul (((c1.add c2).sub c3).sub c4)).mul hsc)
  have hpos2 := double_nonneg (μ := μs) k hkc hkv
  have hst : ∀ u v, steps μs KK n u v = steps μs KK n v u := steps_symm hsym n
  -- the four terms
  let I : ((Sl × Fin 3 → G) → Sl × Fin 3 → G) → ℝ := fun J =>
    ∫ p, A p.1 * A p.2 * E (J p.1) p.2 * steps μs KK n p.2 p.1 ∂((μs).prod μs)
  have i1 : ∀ {f : (Sl × Fin 3 → G) × (Sl × Fin 3 → G) → ℝ}, Continuous f →
      Integrable (fun p => A p.1 * A p.2 * f p * steps μs KK n p.1 p.2) ((μs).prod μs) :=
    fun hf => integrable_of_cont _ ((c0.mul hf).mul hsc)
  have hsum : ∫ p, A p.1 * A p.2 * (E p.1 p.2 + E (lsh e h p.1) (lsh e h p.2)
      - E (lsh e h p.1) p.2 - E p.1 (lsh e h p.2)) * steps μs KK n p.1 p.2 ∂((μs).prod μs)
      = 2 * I id - 2 * I (lsh e h) := by
    have t1 : ∀ p : (Sl × Fin 3 → G) × (Sl × Fin 3 → G),
        A p.1 * A p.2 * (E p.1 p.2 + E (lsh e h p.1) (lsh e h p.2)
        - E (lsh e h p.1) p.2 - E p.1 (lsh e h p.2)) * steps μs KK n p.1 p.2
        = (A p.1 * A p.2 * (2 * E p.1 p.2) * steps μs KK n p.1 p.2
          - A p.1 * A p.2 * E (lsh e h p.1) p.2 * steps μs KK n p.1 p.2)
          - A p.1 * A p.2 * E p.1 (lsh e h p.2) * steps μs KK n p.1 p.2 := by
      intro p
      have : E (lsh e h p.1) (lsh e h p.2) = E p.1 p.2 := by
        simp only [hE, kin_lsh_lsh]
      rw [this]; ring
    simp_rw [t1]
    have j1 : Integrable (fun p : (Sl × Fin 3 → G) × (Sl × Fin 3 → G) =>
        A p.1 * A p.2 * (2 * E p.1 p.2) * steps μs KK n p.1 p.2) ((μs).prod μs) :=
      i1 (f := fun p => 2 * E p.1 p.2) (continuous_const.mul c1)
    have j3 : Integrable (fun p : (Sl × Fin 3 → G) × (Sl × Fin 3 → G) =>
        A p.1 * A p.2 * E (lsh e h p.1) p.2 * steps μs KK n p.1 p.2) ((μs).prod μs) :=
      i1 (f := fun p => E (lsh e h p.1) p.2) c3
    have j4 : Integrable (fun p : (Sl × Fin 3 → G) × (Sl × Fin 3 → G) =>
        A p.1 * A p.2 * E p.1 (lsh e h p.2) * steps μs KK n p.1 p.2) ((μs).prod μs) :=
      i1 (f := fun p => E p.1 (lsh e h p.2)) c4
    rw [int_sub3 j1 j3 j4]
    have t2 : ∫ p, A p.1 * A p.2 * (2 * E p.1 p.2) * steps μs KK n p.1 p.2 ∂((μs).prod μs)
        = 2 * I id := by
      simp only [I]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [id, hst p.1 p.2]; ring
    have t3 : ∫ p, A p.1 * A p.2 * E (lsh e h p.1) p.2 * steps μs KK n p.1 p.2 ∂((μs).prod μs)
        = I (lsh e h) := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [hst p.1 p.2]
    have t4 : ∫ p, A p.1 * A p.2 * E p.1 (lsh e h p.2) * steps μs KK n p.1 p.2 ∂((μs).prod μs)
        = I (lsh e h) := by
      rw [← integral_prod_swap]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [Prod.fst_swap, Prod.snd_swap, hE, kin_symm ρ p.2 (lsh e h p.1)]; ring
    rw [t2, t3, t4]; ring
  rw [hsum] at hpos2
  change I (lsh e h) ≤ I id
  linarith

end slicing

/-! ### Expectations and relabelling -/

/-- Wilson expectation. -/
def Ex {A : Type} [Fintype A] (step : Fin 4 → A → A) (F : (A × Fin 4 → G) → ℝ) : ℝ :=
  (∫ U, F U * Real.exp (β * action ρ step U) ∂(Measure.pi fun _ => compactHaar G))
    / partition ρ β step

include hρ in
lemma weight_continuous {A : Type} [Fintype A] (step : Fin 4 → A → A) :
    Continuous fun U : A × Fin 4 → G => Real.exp (β * action ρ step U) :=
  Real.continuous_exp.comp (continuous_const.mul (action_continuous ρ hρ step))

include hρ in
lemma Ex_relabel {A A' : Type} [Fintype A] [Fintype A'] (step : Fin 4 → A → A)
    (step' : Fin 4 → A' → A') (e : A ≃ A') (σ : Equiv.Perm (Fin 4))
    (h : ∀ m x, step' (σ m) (e x) = e (step m x)) {F : (A × Fin 4 → G) → ℝ} (hF : Continuous F) :
    Ex ρ β step' (fun U => F fun p => U (e p.1, σ p.2)) = Ex ρ β step F := by
  unfold Ex
  rw [partition_relabel ρ hρ β step step' e σ h]
  congr 1
  have hc : Continuous fun U : A × Fin 4 → G => F U * Real.exp (β * action ρ step U) :=
    hF.mul (weight_continuous ρ hρ β step)
  rw [← integral_preserving (reindex_preserving (G := G) (e.prodCongr σ)) hc]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only
  rw [← action_relabel ρ step step' e σ h U]
  rfl

lemma plaq_relabel {A A' : Type} (step : Fin 4 → A → A)
    (step' : Fin 4 → A' → A') (e : A ≃ A') (σ : Equiv.Perm (Fin 4))
    (h : ∀ m x, step' (σ m) (e x) = e (step m x)) (U : A' × Fin 4 → G) (x : A) (m k : Fin 4) :
    plaq step (fun p => U (e p.1, σ p.2)) x m k = plaq step' U (e x) (σ m) (σ k) := by
  simp only [plaq, h]

/-- Insertion of `h` in a plaquette. -/
def ins {A : Type} (step : Fin 4 → A → A) (x : A) (m k : Fin 4) (h : G) (U : A × Fin 4 → G) : ℝ :=
  Real.exp (β * (chi ρ (h * plaq step U x m k) - chi ρ (plaq step U x m k)))

include hρ in
lemma ins_continuous {A : Type} (step : Fin 4 → A → A) (x : A) (m k : Fin 4) (h : G) :
    Continuous (ins ρ β step x m k h) := by
  unfold ins plaq
  exact Real.continuous_exp.comp (continuous_const.mul
    ((hρ.comp (by fun_prop)).sub (hρ.comp (by fun_prop))))

include hρ in
/-- Domination passes through relabelling. -/
lemma dom_relabel {A A' : Type} [Fintype A] [Fintype A'] (step : Fin 4 → A → A)
    (step' : Fin 4 → A' → A') (e : A ≃ A') (σ : Equiv.Perm (Fin 4))
    (h : ∀ m x, step' (σ m) (e x) = e (step m x)) (x : A) (m k : Fin 4) (g : G)
    (H : Ex ρ β step (ins ρ β step x m k g) ≤ 1) :
    Ex ρ β step' (ins ρ β step' (e x) (σ m) (σ k) g) ≤ 1 := by
  rw [← Ex_relabel ρ hρ β step step' e σ h (ins_continuous ρ hρ β step x m k g)] at H
  refine le_of_eq_of_le ?_ H
  congr 1; funext U
  simp only [ins, plaq_relabel step step' e σ h]

lemma boxStep_comm (a b c : ℕ) (e f : Fin 3) (s : Sp a b c) :
    boxStep a b c e (boxStep a b c f s) = boxStep a b c f (boxStep a b c e s) := by
  fin_cases e <;> fin_cases f <;> rfl

variable (hβ : 0 ≤ β)
include hρ hβ

set_option maxHeartbeats 1000000 in
/-- Temporal plaquettes of the first time layer. -/
lemma dom_zero (n a b c : ℕ) (s : Sp a b c) (e : Fin 3) (h : G) :
    Ex ρ β (tstep (boxStep a b c) (n+2)) (ins ρ β (tstep (boxStep a b c) (n+2)) (0, s) 0 e.succ h)
      ≤ 1 := by
  classical
  set ss := boxStep a b c
  have hsym := (transfer_positive ρ hρ β ss hβ).isSymmetric
  have hKs : ∀ u v, kernC ρ hρ β ss (u, v) = kernC ρ hρ β ss (v, u) := fun u v => by
    refine CompactKernelOperatorPositivity.gram_symm _ (feat ρ β ss hβ) ?_ u v
    exact feat_inner ρ hρ β ss hβ
  have key : ∀ g : G, ∫ U, ins ρ β (tstep ss (n+2)) (0, s) 0 e.succ g U *
      Real.exp (β * action ρ (tstep ss (n+2)) U) ∂(Measure.pi fun _ => compactHaar G)
      = ∫ p, kernJ ρ β ss (lsh (s, e) g⁻¹) p.1 p.2 *
        steps (sliceMeasure (Sp a b c) G) (kernC ρ hρ β ss) n p.2 p.1
          ∂((sliceMeasure (Sp a b c) G).prod (sliceMeasure (Sp a b c) G)) := by
    intro g
    let J : Fin (n+3) → (Sp a b c × Fin 3 → G) → Sp a b c × Fin 3 → G := fun τ =>
      if τ = 0 then lsh (s, e) g⁻¹ else id
    have hJ : ∀ τ, Continuous (J τ) := fun τ => by
      simp only [J]; split_ifs
      · exact lsh_continuous _ _
      · exact continuous_id
    have h1 := sliced ρ hρ β ss (n+2) (Φ := fun _ => 1) continuous_const J hJ
    simp only [one_mul] at h1
    have e1 : ∀ U, ins ρ β (tstep ss (n+2)) (0, s) 0 e.succ g U *
        Real.exp (β * action ρ (tstep ss (n+2)) U)
        = Real.exp (β * ∑ τ, (pot ρ ss (slices (n+2) U τ) +
          kin ρ (J τ (slices (n+2) U τ)) (gs ss (temps (n+2) U τ) (slices (n+2) U (τ+1))))) := by
      intro U
      rw [ins, ← Real.exp_add, action_slices, ← mul_add]
      congr 2
      rw [Fin.sum_univ_succ (n := n+2), Fin.sum_univ_succ (n := n+2), ← add_assoc]
      congr 1
      · simp only [J, if_true]
        rw [kin_lsh, inv_inv]
        have : plaq (tstep ss (n+2)) U (0, s) 0 e.succ
            = gs ss (temps (n+2) U 0) (slices (n+2) U (0+1)) (s, e) * (slices (n+2) U 0 (s, e))⁻¹ := rfl
        rw [this]; ring
    simp_rw [e1]
    rw [h1]
    have hkc : Continuous fun p : (Sp a b c × Fin 3 → G) × (Sp a b c × Fin 3 → G) =>
        kernJ ρ β ss (lsh (s, e) g⁻¹) p.1 p.2 := by
      have hi : Continuous (fun p : (Sp a b c × Fin 3 → G) × (Sp a b c × Fin 3 → G) =>
          ∫ h : Sp a b c → G, Real.exp (β * kin ρ (lsh (s, e) g⁻¹ p.1) (gs ss h p.2))
            ∂(Measure.pi fun _ => compactHaar G)) := by
        have h3 : Continuous (fun q : ((Sp a b c × Fin 3 → G) × (Sp a b c × Fin 3 → G)) ×
            (Sp a b c → G) => Real.exp (β * kin ρ (lsh (s, e) g⁻¹ q.1.1) (gs ss q.2 q.1.2))) :=
          expkin_cont ρ hρ β ((lsh_continuous _ _).comp (continuous_fst.comp continuous_fst))
            ((gs_continuous ss).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
        have := continuous_parametric_integral_of_continuous
          (μ := (Measure.pi fun _ : Sp a b c => compactHaar G))
          (f := fun (p : (Sp a b c × Fin 3 → G) × (Sp a b c × Fin 3 → G)) (h : Sp a b c → G) =>
            Real.exp (β * kin ρ (lsh (s, e) g⁻¹ p.1) (gs ss h p.2))) h3 isCompact_univ
        simpa only [Measure.restrict_univ] using this
      have hw : Continuous (fun u : Sp a b c × Fin 3 → G => Real.exp (β / 2 * pot ρ ss u)) :=
        Real.continuous_exp.comp (continuous_const.mul (pot_continuous ρ hρ ss))
      exact ((hw.comp continuous_fst).mul (hw.comp continuous_snd)).mul hi
    refine Eq.trans ?_ (split_first (μ := sliceMeasure (Sp a b c) G) (K := kernC ρ hρ β ss) hKs n
      ⟨fun p => kernJ ρ β ss (lsh (s, e) g⁻¹) p.1 p.2, hkc⟩)
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    rw [Fin.prod_univ_succ]
    congr 1
  have hZ : partition ρ β (tstep ss (n+2)) = ∫ p, kernJ ρ β ss id p.1 p.2 *
        steps (sliceMeasure (Sp a b c) G) (kernC ρ hρ β ss) n p.2 p.1
          ∂((sliceMeasure (Sp a b c) G).prod (sliceMeasure (Sp a b c) G)) := by
    have h1 := key 1
    have e1 : lsh (s, e) (1:G)⁻¹ = id := by
      funext u p; simp [lsh]
    rw [e1] at h1
    rw [← h1]
    unfold partition
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp [ins]
  unfold Ex
  rw [div_le_one (partition_pos ρ hρ β _), key, hZ]
  exact step_domination ρ hρ β ss hβ (boxStep_comm a b c) (s, e) h⁻¹ n

/-- All temporal plaquettes. -/
lemma dom_time (n a b c : ℕ) (hn : 2 ≤ n) (x : Fin (n+1) × Sp a b c) (e : Fin 3) (h : G) :
    Ex ρ β (tstep (boxStep a b c) n) (ins ρ β (tstep (boxStep a b c) n) x 0 e.succ h) ≤ 1 := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have := dom_relabel ρ hρ β (tstep (boxStep a b c) (n+2)) (tstep (boxStep a b c) (n+2))
    ((Equiv.addRight x.1).prodCongr (Equiv.refl _)) 1 (by
      intro m y
      refine Fin.cases ?_ (fun f => ?_) m
      · exact Prod.ext (add_right_comm y.1 x.1 1) rfl
      · rfl) (0, x.2) 0 e.succ h (dom_zero ρ hρ β hβ n a b c x.2 e h)
  simpa using this

/-- **Uniform domination** for every plaquette of every torus with sides at least three. -/
theorem domination (n a b c : ℕ) (hn : 2 ≤ n) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (x : Fin (n+1) × Sp a b c) (m k : Fin 4) (hmk : m ≠ k) (h : G) :
    Ex ρ β (tstep (boxStep a b c) n) (ins ρ β (tstep (boxStep a b c) n) x m k h) ≤ 1 := by
  have d0 : ∀ (n a b c : ℕ), 2 ≤ n → ∀ (x : Fin (n+1) × Sp a b c) (k : Fin 4), 0 ≠ k →
      Ex ρ β (tstep (boxStep a b c) n) (ins ρ β (tstep (boxStep a b c) n) x 0 k h) ≤ 1 := by
    intro n a b c hn x k hk
    obtain ⟨e, rfl⟩ := Fin.exists_succ_eq.mpr hk.symm
    exact dom_time ρ hρ β hβ n a b c hn x e h
  have d1 : ∀ (n a b c : ℕ), 2 ≤ a → ∀ (x : Fin (n+1) × Sp a b c) (k : Fin 4), 1 ≠ k →
      Ex ρ β (tstep (boxStep a b c) n) (ins ρ β (tstep (boxStep a b c) n) x 1 k h) ≤ 1 := by
    intro n a b c ha x k hk
    have := dom_relabel ρ hρ β (tstep (boxStep n b c) a) (tstep (boxStep a b c) n)
      ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩
      (Equiv.swap 0 1) (by intro m x; fin_cases m <;> rfl) (x.2.1, x.1, x.2.2) 0
      (Equiv.swap 0 1 k) h (d0 a n b c ha _ _ (by revert hk; fin_cases k <;> decide))
    simpa using this
  have d2 : ∀ (n a b c : ℕ), 2 ≤ b → ∀ (x : Fin (n+1) × Sp a b c) (k : Fin 4), 2 ≠ k →
      Ex ρ β (tstep (boxStep a b c) n) (ins ρ β (tstep (boxStep a b c) n) x 2 k h) ≤ 1 := by
    intro n a b c hb x k hk
    have := dom_relabel ρ hρ β (tstep (boxStep b a c) n) (tstep (boxStep a b c) n)
      ⟨fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2), fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2),
        fun _ => rfl, fun _ => rfl⟩
      (Equiv.swap 1 2) (by intro m x; fin_cases m <;> rfl) (x.1, x.2.2.1, x.2.1, x.2.2.2) 1
      (Equiv.swap 1 2 k) h (d1 n b a c hb _ _ (by revert hk; fin_cases k <;> decide))
    simpa using this
  have d3 : ∀ (n a b c : ℕ), 2 ≤ c → ∀ (x : Fin (n+1) × Sp a b c) (k : Fin 4), 3 ≠ k →
      Ex ρ β (tstep (boxStep a b c) n) (ins ρ β (tstep (boxStep a b c) n) x 3 k h) ≤ 1 := by
    intro n a b c hc x k hk
    have := dom_relabel ρ hρ β (tstep (boxStep a c b) n) (tstep (boxStep a b c) n)
      ⟨fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1), fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1),
        fun _ => rfl, fun _ => rfl⟩
      (Equiv.swap 2 3) (by intro m x; fin_cases m <;> rfl) (x.1, x.2.1, x.2.2.2, x.2.2.1) 2
      (Equiv.swap 2 3 k) h (d2 n a c b hc _ _ (by revert hk; fin_cases k <;> decide))
    simpa using this
  fin_cases m
  · exact d0 n a b c hn x k hmk
  · exact d1 n a b c ha x k hmk
  · exact d2 n a b c hb x k hmk
  · exact d3 n a b c hc x k hmk

end measure
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.domination
