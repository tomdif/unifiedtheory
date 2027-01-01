/-
Tests of the proposed shared clock. Only the first section concerns the
actual harmonic growth amplitudes. The curvature response is the finite
coordinate test described in AIRY_CLOCK_ATTACK.md. No smooth-limit or
polar-decomposition theorem is implicit here.
-/
import UnifiedTheory.Audit.KFCausalSetSourceQuantumEnsemble
import UnifiedTheory.Audit.KFCausalProduct3SheetBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace UnifiedTheory.Audit.AiryClockAttack
open UnifiedTheory.Audit.KFCausalSetTransitionEdges
open UnifiedTheory.Audit.KFCausalSetCompleteChiralLaw
open UnifiedTheory.Audit.KFCausalSetCriticalMultiplicity
open UnifiedTheory.Audit.KFCausalSetMultiplicityCorrectedRunning
open UnifiedTheory.Audit.KFCausalSetBellCausality
open UnifiedTheory.Audit.KFCausalSetSourceQuantumEnsemble
open UnifiedTheory.Audit.KFCausalProduct3SheetBridge

/-- Labels of singleton precursors do not distinguish unlabeled children. -/
theorem same_target {n : ℕ} (a b : Fin n) :
    causalTransitionTarget (cardinalCausalAntichain n) (singletonAntichainPast a) =
    causalTransitionTarget (cardinalCausalAntichain n) (singletonAntichainPast b) := by
  let s := Equiv.swap a b
  have h : ∀ i j, (cardinalCausalAntichain n).rel i j =
      (cardinalCausalAntichain n).rel (s i) (s j) := by
    intro i j
    simp [cardinalCausalAntichain]
  have hp : (singletonAntichainPast a).relabel s h = singletonAntichainPast b := by
    ext i
    simp [CausalPastSet.relabel, singletonAntichainPast, s]
    constructor
    · intro he
      exact (Equiv.swap a b).injective (he.trans (Equiv.swap_apply_right a b).symm)
    · rintro rfl
      exact Equiv.swap_apply_right _ _
  rw [← hp]
  exact (causalTransitionTarget_relabel s h (singletonAntichainPast a)).symm

def birth {n : ℕ} (r : ℝ) (ch : Fin 2) (a : Fin n) :=
  (interactingChiralCausalEdgeAmplitude r ch).amplitude
    (cardinalCausalAntichain n) (singletonAntichainPast a)

theorem birth_eq {n : ℕ} (r : ℝ) (ch : Fin 2) (a : Fin n) :
    birth r ch a = chiralMaximalEventPhase ch := by
  have h : (singletonAntichainPast a).ancestorCount = 1 := by
    rw [← antichainPastEquivFinset_card]
    have hs : antichainPastEquivFinset n (singletonAntichainPast a) = {a} := by
      ext i
      simp [antichainPastEquivFinset, singletonAntichainPast]
    rw [hs]
    simp
  change interactingChiralSignatureWeight r ch
    (singletonAntichainPast a).ancestorCount (singletonAntichainPast a).maximalCount = _
  rw [antichainPast_maximalCount_eq_ancestorCount, h]
  exact (interactingChiralSignatureWeight_elementary r ch).2

/-- Even retaining the three labels, feeding the normalized singleton
amplitudes to the existing directional-current prescription gives zero.
The common scalar z can include the inverse partition and a shape factor. -/
theorem harmonic_centered_zero (ch : Fin 2) (z : ℂ) :
    centeredDirectionalBirthCurrent (fun s =>
      z * birth (harmonicCriticalPairCoupling 3) ch (directionAtomEquiv.symm s)) = 0 := by
  apply Subtype.ext
  funext s
  rw [centeredDirectionalBirthCurrent_apply]
  simp only [birth_eq, Finset.sum_const, Finset.card_univ, tangentSheet3_card_eq_three]
  change z * _ - (3 : ℕ) • (z * chiralMaximalEventPhase ch) / 3 = (0 : ℂ)
  rw [nsmul_eq_mul]
  push_cast
  ring

/-- A first-order pure change of site frame has zero circulation. -/
theorem frame_curl_zero {V : Type} [AddCommGroup V] (a b c d : V) :
    (a-b) + (b-c) + (c-d) + (d-a) = 0 := by abel

abbrev Four := Fin 4 → ℝ

def minor (u v : Four) (i j : Fin 4) : ℝ := u i * v j - v i * u j

/-- The real and imaginary off-diagonal coordinates of 2F for the
shape-weighted edge clock. Removing the trace changes none of them. -/
def offDiagonalZero (u v : Four) : Prop :=
  minor u v 1 2 = 0 ∧ minor u v 1 3 = 0 ∧ minor u v 2 3 = 0 ∧
  minor u v 0 1 + minor u v 0 2 = 0 ∧
  minor u v 0 1 + minor u v 0 3 = 0 ∧
  minor u v 0 2 + minor u v 0 3 = 0

theorem zero_forces_minors (u v : Four) (h : offDiagonalZero u v) (i j : Fin 4) :
    minor u v i j = 0 := by
  rcases h with ⟨a,b,c,d,e,f⟩
  unfold minor at *
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> linarith

/-- At a flat point over the origin a nonzero derivative direction spans
all columns of the control Jacobian. -/
theorem flat_columns {m : ℕ} (J : Fin m → Four)
    (h : ∀ p q, offDiagonalZero (J p) (J q))
    (p : Fin m) (k : Fin 4) (hpk : J p k ≠ 0) :
    ∀ q, J q = (J q k / J p k) • J p := by
  intro q
  funext i
  change J q i = J q k / J p k * J p i
  rw [div_mul_eq_mul_div, eq_div_iff hpk]
  have hx := zero_forces_minors _ _ (h p q) k i
  unfold minor at hx
  linarith

/-- Contraction of the curvature with a fixed perturbation is linear
in the other argument. The resulting four link variations are collinear
modulo the change of site frame. -/
theorem flat_response {m : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (B : Four →ₗ[ℝ] V) (J : Fin m → Four)
    (h : ∀ p q, offDiagonalZero (J p) (J q))
    (p : Fin m) (k : Fin 4) (hpk : J p k ≠ 0) (q : Fin m) :
    B (J q) = (J q k / J p k) • B (J p) := by
  exact (congrArg B (flat_columns J h p k hpk q)).trans (B.map_smul _ _)

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
def circulation (M : Mat) : ℝ :=
  M 0 1 + M 1 2 + M 2 0 - M 1 0 - M 2 1 - M 0 2

/-- A derivative with respect to one component of a direction triplet
is fixed by the swap of the other two at an unmarked symmetric background.
A scalar derivative is fixed by all three swaps. -/
theorem fixed_swap_no_circulation (M : Mat)
    (h : (∀ i j, M (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) = M i j) ∨
         (∀ i j, M (Equiv.swap 0 2 i) (Equiv.swap 0 2 j) = M i j) ∨
         (∀ i j, M (Equiv.swap 1 2 i) (Equiv.swap 1 2 j) = M i j)) :
    circulation M = 0 := by
  unfold circulation
  rcases h with h | h | h <;>
    have a := h 0 1 <;> have b := h 1 2 <;> have c := h 2 0 <;>
    norm_num [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_ofNat] at a b c <;> linarith

theorem combination_no_circulation {ι : Type} [Fintype ι] (d : ι → Mat) (r : ι → ℝ)
    (h : ∀ i, circulation (d i) = 0) :
    circulation (∑ i, r i • d i) = 0 := by
  have hs : ∑ i, r i * circulation (d i) = 0 := by simp [h]
  simp only [circulation, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs ⊢
  exact hs

theorem missing_skew :
    let K : Mat := !![0,1,-1; -1,0,1; 1,-1,0]
    K.transpose = -K ∧ circulation K = 6 := by
  dsimp
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · change (1 : ℝ) + 1 + 1 - (-1) - (-1) - (-1) = 6
    norm_num
/-- Per real coordinate of the unit-rate ring. If the edge displacements
sum to M times their mean u, the constant choice gives the least cost. -/
theorem ring_square_identity {m : ℕ} (d : Fin m → ℝ) (u : ℝ)
    (h : ∑ i, d i = (m : ℝ) * u) :
    ∑ i, d i ^ 2 = (m : ℝ) * u ^ 2 + ∑ i, (d i - u)^2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem ring_minimum {m : ℕ} (d : Fin m → ℝ) (u : ℝ)
    (h : ∑ i, d i = (m : ℝ) * u) :
    (m : ℝ) * u ^ 2 ≤ ∑ i, d i ^ 2 := by
  rw [ring_square_identity d u h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- If a square response matrix R had isotropic output from independent
inputs with diagonal covariance D, its inverse B would force the Gram
matrix to be diagonal. This algebraic implication is separate from the
interval proof of a nonzero cross term in the proposed bond. -/
theorem independent_motion_test {n : ℕ} (R B D : Matrix (Fin n) (Fin n) ℝ)
    (h : B * R = 1) (iso : R * D * R.transpose = 1) :
    D * (R.transpose * R) = 1 := by
  have a := congrArg (fun W => B * W * R) iso
  dsimp at a
  simpa only [← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_one] using a

end UnifiedTheory.Audit.AiryClockAttack
