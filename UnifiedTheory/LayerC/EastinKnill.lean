/-
  UnifiedTheory/LayerC/EastinKnill.lean
  ─────────────────────────────────────

  **THE EASTIN–KNILL THEOREM** (Phys. Rev. Lett. 102, 110502 (2009), arXiv:0811.4262).

  A quantum code of dimension at least two that detects an arbitrary error on
  any single subsystem has no universal set of transversal logical gates.

  SETTING.  Finitely many sites `i : ι`, site `i` of any finite dimension with
  basis `X i`.  A code is an orthogonal projector `P`.  A transversal gate is a
  tensor product of one unitary per site (`siteTensor g`).

  MAIN RESULTS (Part I)
    • `transversalLogical_finite_mod_phase` — finitely many transversal logical
      gates, up to a scalar on the code.
    • `eastin_knill_gap` — some logical unitary stays at distance at least
      `ε > 0` from every transversal logical gate times every scalar.
    • `eastin_knill` — circuits of transversal logical gates are not universal.
    • `code422_transversal_not_universal` — the `[[4,2,2]]` code satisfies the
      hypotheses, so the theorem is not vacuous.

  PROOF.
    1. Near the identity each site's unitary is `Vᵢ diag(e^{iθᵢ}) Vᵢ⁻¹` with small
       angles.  If the gate is logical, the total-angle operator commutes with
       `P`; it is a sum of single-site operators, so detection makes it a scalar
       on the code, and the gate acts there as a scalar.
    2. The transversal logical gates form a compact set, so finitely many
       translates of that neighbourhood cover it.
    3. A code of dimension at least two has infinitely many logical unitaries up
       to scalars, so one of them misses the finitely many closed lines.

  EARLIER LEAN PROOFS.  This is not the first formalization.  See
  `xh-xihe/sslp-classification` (MainTheory/EastinKnill.lean, September 2026) and
  `zblore/eastin-knill-lean` (November 2026).  The overall outline here (scalar
  near the identity, then compactness) is the one described in the latter's
  README; step 1 is done differently, by diagonalising each site, and no code is
  taken from either.  The latter also pointed out that an earlier version of this
  file carried the theorem's name without proving it.

  Part II keeps the elementary lemmas from that earlier version, because other
  files import them.  They are facts about finite sets of `2 × 2` matrices, not
  the Eastin–Knill theorem.

  Zero `sorry`, zero custom `axiom`.
-/

import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Matrix Kronecker
open scoped Topology ComplexOrder

namespace UnifiedTheory.LayerC.EastinKnill

set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

/-! # Part I.  The Eastin–Knill theorem

## Site tensors, and the key step -/

section Theorem
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The tensor product of one matrix per site, `A₁ ⊗ ⋯ ⊗ Aₙ`, on basis states `x : ∀ i, X i`. -/
def siteTensor (A : ∀ i, Matrix (X i) (X i) ℂ) : Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

/-- The operator acting as `E` on site `i` and as the identity on every other site. -/
def onSite (i : ι) (E : Matrix (X i) (X i) ℂ) : Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  siteTensor (Function.update (fun _ => 1) i E)

/-- Mixed-product property: site tensors multiply site by site. -/
theorem siteTensor_mul (A B : ∀ i, Matrix (X i) (X i) ℂ) :
    siteTensor A * siteTensor B = siteTensor (fun i => A i * B i) := by
  ext x y
  simp only [siteTensor, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem siteTensor_diagonal (d : ∀ i, X i → ℂ) :
    siteTensor (fun i => diagonal (d i)) = diagonal (fun x => ∏ i, d i (x i)) := by
  ext x y
  simp [siteTensor, diagonal_apply, Finset.prod_ite_zero, funext_iff]

theorem siteTensor_one : siteTensor (fun i => (1 : Matrix (X i) (X i) ℂ)) = 1 := by
  simpa using siteTensor_diagonal (X := X) (fun _ _ => 1)

theorem siteTensor_conjTranspose (A : ∀ i, Matrix (X i) (X i) ℂ) :
    (siteTensor A)ᴴ = siteTensor (fun i => (A i)ᴴ) := by
  ext x y
  simp [siteTensor, conjTranspose_apply]

theorem onSite_diagonal (i : ι) (t : X i → ℂ) :
    onSite i (diagonal t) = diagonal (fun x => t (x i)) := by
  have h : Function.update (fun j => (1 : Matrix (X j) (X j) ℂ)) i (diagonal t)
      = fun j => diagonal (Function.update (fun (j : ι) (_ : X j) => (1 : ℂ)) i t j) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [onSite, h, siteTensor_diagonal]
  congr 1
  funext x
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Function.update_of_ne hj]
  · simp

/-- Conjugating a single-site operator by a site tensor leaves it on the same site. -/
theorem siteTensor_conj_onSite (V W : ∀ i, Matrix (X i) (X i) ℂ) (h : ∀ i, V i * W i = 1)
    (i : ι) (E : Matrix (X i) (X i) ℂ) :
    siteTensor V * onSite i E * siteTensor W = onSite i (V i * E * W i) := by
  rw [onSite, onSite, siteTensor_mul, siteTensor_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj, h j]

/-- **Key step.**  Write a transversal gate as `⊗ᵢ Vᵢ diag(e^{iθᵢ}) Vᵢ⁻¹`.  If all total angles
`∑ᵢ θᵢ(xᵢ)` lie in `(-π, π)` and the gate commutes with `P`, then it acts on the code as a scalar.

The bound on the angles makes the total angle a function of the eigenvalue, so the total-angle
operator commutes with `P` too.  That operator is a *sum of single-site operators*, so error
detection makes it a scalar on the code, and hence the gate is a scalar on the code. -/
theorem scalar_of_small_angles (P : Matrix (∀ i, X i) (∀ i, X i) ℂ) (hP : P * P = P)
    (hdet : ∀ i (E : Matrix (X i) (X i) ℂ), ∃ c : ℂ, P * onSite i E * P = c • P)
    (V W : ∀ i, Matrix (X i) (X i) ℂ) (hVW : ∀ i, V i * W i = 1) (hWV : ∀ i, W i * V i = 1)
    (θ : ∀ i, X i → ℝ) (hθ : ∀ x : ∀ i, X i, |∑ i, θ i (x i)| < Real.pi)
    (hU : siteTensor (fun i => V i * diagonal (fun a => Complex.exp (θ i a * Complex.I)) * W i) * P
      = P * siteTensor (fun i => V i * diagonal (fun a => Complex.exp (θ i a * Complex.I)) * W i)) :
    ∃ z : ℂ, siteTensor (fun i => V i * diagonal (fun a => Complex.exp (θ i a * Complex.I)) * W i) * P
      = z • P := by
  set Θ : (∀ i, X i) → ℝ := fun x => ∑ i, θ i (x i) with hΘ
  set v := siteTensor V with hv
  set w := siteTensor W with hw
  have hvw : v * w = 1 := by rw [hv, hw, siteTensor_mul]; simp only [hVW]; exact siteTensor_one
  have hwv : w * v = 1 := by rw [hv, hw, siteTensor_mul]; simp only [hWV]; exact siteTensor_one
  set D : Matrix (∀ i, X i) (∀ i, X i) ℂ := diagonal (fun x => Complex.exp (Θ x * Complex.I)) with hD
  have hUD : siteTensor (fun i => V i * diagonal (fun a => Complex.exp (θ i a * Complex.I)) * W i)
      = v * D * w := by
    rw [← siteTensor_mul, ← siteTensor_mul, siteTensor_diagonal]
    congr 3
    funext x
    rw [← Complex.exp_sum, hΘ]
    push_cast
    rw [Finset.sum_mul]
  rw [hUD] at hU ⊢
  set T : Matrix (∀ i, X i) (∀ i, X i) ℂ := diagonal (fun x => (Θ x : ℂ)) with hT
  set Q := w * P * v with hQ
  have hQQ : Q * Q = Q := by
    calc Q * Q = w * P * (v * w) * P * v := by simp only [hQ, mul_assoc]
      _ = w * (P * P) * v := by rw [hvw]; simp only [mul_assoc, one_mul]
      _ = Q := by rw [hP]
  have hPQ : v * Q * w = P := by
    calc v * Q * w = (v * w) * P * (v * w) := by simp only [hQ, mul_assoc]
      _ = P := by rw [hvw, one_mul, mul_one]
  have hDQ : D * Q = Q * D := by
    calc D * Q = (w * v) * D * (w * P * v) := by rw [hwv, one_mul]
      _ = w * (v * D * w * P) * v := by simp only [mul_assoc]
      _ = w * (P * (v * D * w)) * v := by rw [hU]
      _ = Q * D * (w * v) := by simp only [hQ, mul_assoc]
      _ = Q * D := by rw [hwv, mul_one]
  -- the phases separate the eigenspaces, so `Q` also commutes with the total angle
  have hTQ : T * Q = Q * T := by
    ext x y
    have h := congrFun (congrFun hDQ x) y
    rw [hD, diagonal_mul, mul_diagonal, mul_comm (Q x y)] at h
    rw [hT, diagonal_mul, mul_diagonal, mul_comm (Q x y)]
    rcases eq_or_ne (Q x y) 0 with h0 | h0
    · simp [h0]
    · have he := mul_right_cancel₀ h0 h
      have hx := abs_lt.1 (hθ x)
      have hy := abs_lt.1 (hθ y)
      have := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simpa using hx.1) (by simpa using hx.2.le)
        (by simpa using hy.1) (by simpa using hy.2.le) he
      rw [mul_right_cancel₀ Complex.I_ne_zero this]
  -- the total angle is a sum of single-site operators, so detection makes it a scalar
  obtain ⟨c, hc⟩ : ∃ c : ℂ, P * (v * T * w) * P = c • P := by
    choose c hc using fun i => hdet i (V i * diagonal (fun a => (θ i a : ℂ)) * W i)
    refine ⟨∑ i, c i, ?_⟩
    have hsum : T = ∑ i, onSite i (diagonal (fun a => (θ i a : ℂ))) := by
      simp only [onSite_diagonal]
      ext x y
      rw [Matrix.sum_apply, hT]
      by_cases hxy : x = y
      · subst hxy; simp [hΘ]
      · simp [diagonal_apply_ne _ hxy]
    rw [hsum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv, hw, siteTensor_conj_onSite V W hVW, hc]
  have hTc : T * Q = c • Q := by
    calc T * Q = T * (Q * Q) := by rw [hQQ]
      _ = Q * T * Q := by rw [← mul_assoc, hTQ]
      _ = w * (P * (v * T * w) * P) * v := by simp only [hQ, mul_assoc]
      _ = c • Q := by rw [hc]; simp [hQ]
  have hDc : D * Q = Complex.exp (c * Complex.I) • Q := by
    ext x y
    have h := congrFun (congrFun hTc x) y
    rw [hT, diagonal_mul, Matrix.smul_apply, smul_eq_mul] at h
    rw [hD, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    rcases eq_or_ne (Q x y) 0 with h0 | h0
    · simp [h0]
    · rw [mul_right_cancel₀ h0 h]
  refine ⟨Complex.exp (c * Complex.I), ?_⟩
  calc v * D * w * P = v * (D * Q) * w := by
        rw [hQ]; simp only [mul_assoc]; rw [hvw, mul_one]
    _ = Complex.exp (c * Complex.I) • P := by rw [hDc]; simp [hPQ]

end Theorem

/-! ## Near the identity, and compactness -/

section NearIdentity
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complex matrices with the operator norm form a C⋆-algebra. -/
noncomputable local instance matrixCStarAlgebra : CStarAlgebra (Matrix n n ℂ) where
  complete := (FiniteDimensional.complete ℂ (Matrix n n ℂ)).complete

/-- A unitary within distance `2` of the identity is unitarily diagonalisable with phases that
are bounded by its distance from the identity. -/
theorem exists_phases (u : unitary (Matrix n n ℂ)) (hu : ‖(u - 1 : Matrix n n ℂ)‖ < 2) :
    ∃ (V : Matrix n n ℂ) (θ : n → ℝ), V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      (u : Matrix n n ℂ) = V * diagonal (fun a => Complex.exp (θ a * Complex.I)) * Vᴴ ∧
      ∀ a, |θ a| ≤ Real.arccos (1 - ‖(u - 1 : Matrix n n ℂ)‖ ^ 2 / 2) := by
  have hH : (Unitary.argSelfAdjoint u : Matrix n n ℂ).IsHermitian := (Unitary.argSelfAdjoint u).2
  have h1 := mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2
  have h2 := mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  rw [star_eq_conjTranspose] at h1 h2
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, h1, h2, ?_, fun a => ?_⟩
  · have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hinv : (hH.eigenvectorUnitary : Matrix n n ℂ)⁻¹
        = (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := inv_eq_left_inv h2
    have hunit : IsUnit (hH.eigenvectorUnitary : Matrix n n ℂ) := ⟨⟨_, _, h1, h2⟩, rfl⟩
    have hI : Complex.I • (Unitary.argSelfAdjoint u : Matrix n n ℂ)
        = (hH.eigenvectorUnitary : Matrix n n ℂ)
          * diagonal (fun a => (hH.eigenvalues a : ℂ) * Complex.I)
          * (hH.eigenvectorUnitary : Matrix n n ℂ)⁻¹ := by
      conv_lhs => rw [hspec]
      rw [hinv, ← smul_mul_assoc, ← mul_smul_comm, star_eq_conjTranspose]
      congr 2
      ext a b
      by_cases hab : a = b
      · subst hab; simp [mul_comm]
      · simp [diagonal_apply_ne _ hab]
    have hexp := congrArg (Subtype.val) (expUnitary_argSelfAdjoint hu)
    rw [selfAdjoint.expUnitary_coe, hI, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv] at hexp
    rw [← hexp]
    congr 3
    funext a
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  · rw [← Unitary.norm_argSelfAdjoint hu]
    have hmem := hH.eigenvalues_mem_spectrum_real a
    cases isEmpty_or_nonempty n
    · exact isEmptyElim a
    · simpa using spectrum.norm_le_norm_of_mem hmem

/-- The unitary matrices are compact. -/
theorem isCompact_unitary : IsCompact {U : Matrix n n ℂ | U ∈ unitaryGroup n ℂ} := by
  have hK : IsCompact (Set.univ.pi fun _ : n => Set.univ.pi fun _ : n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset ?_ ?_
  · have : {U : Matrix n n ℂ | U ∈ unitaryGroup n ℂ} = {U | U * Uᴴ = 1} := by
      ext U; exact mem_unitaryGroup_iff
    rw [this]
    exact isClosed_eq (by fun_prop) continuous_const
  · intro U hU i _ j _
    simpa using entry_norm_bound_of_unitary hU i j

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Every logical transversal gate close enough to the identity acts on the code as a scalar. -/
theorem eventually_scalar (P : Matrix (∀ i, X i) (∀ i, X i) ℂ) (hP : P * P = P)
    (hdet : ∀ i (E : Matrix (X i) (X i) ℂ), ∃ c : ℂ, P * onSite i E * P = c • P) :
    ∀ᶠ k in 𝓝 (fun i => (1 : Matrix (X i) (X i) ℂ)),
      (∀ i, k i ∈ unitaryGroup (X i) ℂ) → siteTensor k * P = P * siteTensor k →
        ∃ z : ℂ, siteTensor k * P = z • P := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hpos : 0 < Real.pi / (N + 1) := by positivity
  have hev : ∀ i, ∀ᶠ k in 𝓝 (fun i => (1 : Matrix (X i) (X i) ℂ)),
      ‖k i - 1‖ < 2 ∧ Real.arccos (1 - ‖k i - 1‖ ^ 2 / 2) < Real.pi / (N + 1) := by
    intro i
    have hc : Continuous fun k : ∀ i, Matrix (X i) (X i) ℂ => ‖k i - 1‖ :=
      ((continuous_apply i).sub continuous_const).norm
    have hc' : Continuous fun k : ∀ i, Matrix (X i) (X i) ℂ =>
        Real.arccos (1 - ‖k i - 1‖ ^ 2 / 2) :=
      Real.continuous_arccos.comp (continuous_const.sub ((hc.pow 2).div_const 2))
    exact (hc.continuousAt.eventually_lt continuousAt_const (by simp)).and
      (hc'.continuousAt.eventually_lt continuousAt_const (by simpa using hpos))
  filter_upwards [Filter.eventually_all.2 hev] with k hk hu hcomm
  choose V θ h1 h2 h3 h4 using fun i => exists_phases (⟨k i, hu i⟩ : unitary _) (hk i).1
  obtain rfl : k = fun i => V i * diagonal (fun a => Complex.exp (θ i a * Complex.I)) * (V i)ᴴ :=
    funext h3
  refine scalar_of_small_angles P hP hdet V (fun i => (V i)ᴴ) h1 h2 θ (fun x => ?_) hcomm
  calc |∑ i, θ i (x i)| ≤ ∑ i, |θ i (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, Real.pi / (N + 1) :=
        Finset.sum_le_sum fun i _ => (h4 i (x i)).trans (hk i).2.le
    _ = N * (Real.pi / (N + 1)) := by simp [hN]
    _ < Real.pi := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
end NearIdentity

/-! ## Codes, logical gates, and finiteness -/

section Codes
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- A quantum code, given by the orthogonal projector `P` onto it. -/
structure IsCode (P : Matrix Y Y ℂ) : Prop where
  idem : P * P = P
  selfAdjoint : Pᴴ = P

/-- `U` is a logical operator: it maps the code into itself, `U P = P U P`
(the definition used by Eastin and Knill). -/
def PreservesCode (P U : Matrix Y Y ℂ) : Prop := U * P = P * U * P

/-- For a unitary, preserving the code is the same as commuting with its projector. -/
theorem preservesCode_iff_commute {P U : Matrix Y Y ℂ} (hP : IsCode P)
    (hU : U ∈ unitaryGroup Y ℂ) : PreservesCode P U ↔ U * P = P * U := by
  have hU1 : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  have hU2 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  constructor
  · intro h
    have hadj : P * Uᴴ = P * Uᴴ * P := by
      have := congrArg conjTranspose h
      simpa [conjTranspose_mul, hP.selfAdjoint, mul_assoc] using this
    have hM : P * U * (1 - P) = 0 := by
      rw [← trace_mul_conjTranspose_self_eq_zero_iff]
      have : P * U * (1 - P) * (P * U * (1 - P))ᴴ = P - U * P * Uᴴ := by
        calc P * U * (1 - P) * (P * U * (1 - P))ᴴ
            = P * U * ((1 - P) * (1 - P)) * Uᴴ * P := by
              simp [conjTranspose_mul, hP.selfAdjoint, mul_assoc]
          _ = P * (U * Uᴴ) * P - (P * U * P) * Uᴴ * P := by
              have : (1 - P) * (1 - P) = 1 - P := by
                simp [mul_sub, sub_mul, hP.idem]
              rw [this]; simp only [mul_sub, sub_mul, mul_one, mul_assoc]
          _ = P - U * (P * Uᴴ * P) := by
              rw [hU1, mul_one, hP.idem, ← h]; simp only [mul_assoc]
          _ = P - U * P * Uᴴ := by rw [← hadj, mul_assoc]
      rw [this, trace_sub, trace_mul_comm (U * P), ← mul_assoc, hU2, one_mul, sub_self]
    have : P * U = P * U * P := by
      rw [mul_sub, mul_one, sub_eq_zero] at hM; exact hM
    rw [this]; exact h
  · intro h
    rw [PreservesCode, ← h, mul_assoc, hP.idem]

/-- `S` is universal on the code `P`: every logical unitary is approximated on the code, to any
precision and up to a scalar, by an element of `S`.  (Allowing every complex scalar, not only
phases, makes the negative result below stronger.) -/
def IsUniversalOn (P : Matrix Y Y ℂ) (S : Set (Matrix Y Y ℂ)) : Prop :=
  ∀ V ∈ unitaryGroup Y ℂ, PreservesCode P V →
    ∀ ε > 0, ∃ U ∈ S, ∃ z : ℂ, ∀ x y, ‖(z • (U * P) - V * P) x y‖ < ε

/-- A code of dimension at least two contains two orthogonal nonzero vectors. -/
theorem exists_orthogonal_pair {P : Matrix Y Y ℂ} (hP : IsCode P) (hdim : 2 ≤ P.rank) :
    ∃ a b : Y → ℂ, P *ᵥ a = a ∧ P *ᵥ b = b ∧ a ≠ 0 ∧ b ≠ 0 ∧ star a ⬝ᵥ b = 0 := by
  have hfix : ∀ v ∈ LinearMap.range P.mulVecLin, P *ᵥ v = v := by
    rintro _ ⟨w, rfl⟩
    simp [mulVec_mulVec, hP.idem]
  rw [Matrix.rank] at hdim
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ LinearMap.range P.mulVecLin, a ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro h; rw [h, finrank_bot] at hdim; omega
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ LinearMap.range P.mulVecLin, b ∉ Submodule.span ℂ {a} := by
    by_contra h
    push_neg at h
    have := Submodule.finrank_mono (show LinearMap.range P.mulVecLin ≤ Submodule.span ℂ {a} from h)
    rw [finrank_span_singleton ha0] at this
    omega
  have haa : star a ⬝ᵥ a ≠ 0 := fun h => ha0 (dotProduct_star_self_eq_zero.1 h)
  refine ⟨a, b - ((star a ⬝ᵥ b) / (star a ⬝ᵥ a)) • a, hfix a ha, ?_, ha0, ?_, ?_⟩
  · rw [mulVec_sub, mulVec_smul, hfix a ha, hfix b hb]
  · intro h
    exact hba (Submodule.mem_span_singleton.2 ⟨_, (sub_eq_zero.1 h).symm⟩)
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ haa, sub_self]

end Codes

section Main
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The code detects an arbitrary error on any one site: `P E P = c P` for every single-site `E`.
Equivalently, it corrects the erasure of any one known site. -/
def DetectsSingleSiteErrors (P : Matrix (∀ i, X i) (∀ i, X i) ℂ) : Prop :=
  ∀ i (E : Matrix (X i) (X i) ℂ), ∃ c : ℂ, P * onSite i E * P = c • P

/-- The transversal logical gates: one unitary per site, jointly preserving the code. -/
def transversalLogical (P : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    Set (Matrix (∀ i, X i) (∀ i, X i) ℂ) :=
  {U | ∃ g : ∀ i, Matrix (X i) (X i) ℂ,
    (∀ i, g i ∈ unitaryGroup (X i) ℂ) ∧ U = siteTensor g ∧ PreservesCode P U}

theorem siteTensor_mem_unitaryGroup {g : ∀ i, Matrix (X i) (X i) ℂ}
    (hg : ∀ i, g i ∈ unitaryGroup (X i) ℂ) : siteTensor g ∈ unitaryGroup (∀ i, X i) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, siteTensor_conjTranspose, siteTensor_mul]
  have : (fun i => g i * (g i)ᴴ) = fun i => 1 := funext fun i => mem_unitaryGroup_iff.1 (hg i)
  rw [this, siteTensor_one]

theorem continuous_siteTensor :
    Continuous (siteTensor : (∀ i, Matrix (X i) (X i) ℂ) → Matrix (∀ i, X i) (∀ i, X i) ℂ) :=
  continuous_matrix fun x y => continuous_finset_prod _ fun i _ =>
    (continuous_apply i).matrix_elem (x i) (y i)

/-- **Finiteness.**  A code that detects single-site errors has only finitely many transversal logical
gates, up to a scalar on the code.  The scalar cannot be dropped: applying the same phase to one
site is always transversal and logical. -/
theorem transversalLogical_finite_mod_phase (P : Matrix (∀ i, X i) (∀ i, X i) ℂ) (hP : IsCode P)
    (hdet : DetectsSingleSiteErrors P) :
    ∃ S : Set (Matrix (∀ i, X i) (∀ i, X i) ℂ), S.Finite ∧ S ⊆ transversalLogical P ∧
      ∀ U ∈ transversalLogical P, ∃ T ∈ S, ∃ z : ℂ, U * P = z • (T * P) := by
  set K : Set (∀ i, Matrix (X i) (X i) ℂ) :=
    {g | (∀ i, g i ∈ unitaryGroup (X i) ℂ) ∧ siteTensor g * P = P * siteTensor g} with hKdef
  have hK : IsCompact K := by
    have h1 : IsCompact (Set.univ.pi fun i => {U : Matrix (X i) (X i) ℂ | U ∈ unitaryGroup (X i) ℂ}) :=
      isCompact_univ_pi fun i => isCompact_unitary
    have h2 : IsClosed {g : ∀ i, Matrix (X i) (X i) ℂ | siteTensor g * P = P * siteTensor g} :=
      isClosed_eq (continuous_siteTensor.matrix_mul continuous_const)
        (continuous_const.matrix_mul continuous_siteTensor)
    convert h1.inter_right h2 using 1
    ext g; simp [hKdef, Set.mem_pi]
  let φ : (∀ i, Matrix (X i) (X i) ℂ) → (∀ i, Matrix (X i) (X i) ℂ) → ∀ i, Matrix (X i) (X i) ℂ :=
    fun g h i => (g i)ᴴ * h i
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover
    (fun g => {h | (∀ i, φ g h i ∈ unitaryGroup (X i) ℂ) →
      siteTensor (φ g h) * P = P * siteTensor (φ g h) → ∃ z : ℂ, siteTensor (φ g h) * P = z • P})
    (fun g hg => by
      have hφ : Continuous (φ g) := continuous_pi fun i =>
        continuous_const.matrix_mul (continuous_apply i)
      have h1 : φ g g = fun i => 1 := funext fun i => mem_unitaryGroup_iff'.1 (hg.1 i)
      exact (hφ.tendsto' g _ h1).eventually (eventually_scalar P hP.idem hdet))
  refine ⟨siteTensor '' (t : Set _), t.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    have := htK g hg
    exact ⟨g, this.1, rfl,
      (preservesCode_iff_commute hP (siteTensor_mem_unitaryGroup this.1)).2 this.2⟩
  · rintro _ ⟨h, hh, rfl, hpres⟩
    have hhc := (preservesCode_iff_commute hP (siteTensor_mem_unitaryGroup hh)).1 hpres
    obtain ⟨g, hgt, hgood⟩ := Set.mem_iUnion₂.1 (hcov (show h ∈ K from ⟨hh, hhc⟩))
    obtain ⟨hgu, hgc⟩ := htK g hgt
    have hφ : siteTensor (φ g h) = (siteTensor g)ᴴ * siteTensor h := by
      rw [siteTensor_conjTranspose, siteTensor_mul]
    have hgc' : (siteTensor g)ᴴ * P = P * (siteTensor g)ᴴ := by
      have := congrArg conjTranspose hgc
      simpa [conjTranspose_mul, hP.selfAdjoint] using this.symm
    obtain ⟨z, hz⟩ := hgood (fun i => mul_mem (Unitary.star_mem (hgu i)) (hh i)) (by
      rw [hφ, mul_assoc, hhc, ← mul_assoc, hgc', mul_assoc])
    refine ⟨_, ⟨g, hgt, rfl⟩, z, ?_⟩
    have hgg : siteTensor g * (siteTensor g)ᴴ = 1 :=
      mem_unitaryGroup_iff.1 (siteTensor_mem_unitaryGroup hgu)
    calc siteTensor h * P = siteTensor g * (siteTensor g)ᴴ * siteTensor h * P := by
          rw [hgg, one_mul]
      _ = siteTensor g * (siteTensor (φ g h) * P) := by rw [hφ]; simp only [mul_assoc]
      _ = z • (siteTensor g * P) := by rw [hz, mul_smul_comm]
end Main

/-! ## Non-universality -/

section Universality
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The operator that multiplies the line through `a` by `t` and fixes its orthogonal complement. -/
noncomputable def lineRotation (a : Y → ℂ) (t : ℂ) : Matrix Y Y ℂ :=
  1 + ((t - 1) * (star a ⬝ᵥ a)⁻¹) • vecMulVec a (star a)

theorem lineRotation_mulVec (a v : Y → ℂ) (t : ℂ) :
    lineRotation a t *ᵥ v = v + ((t - 1) * (star a ⬝ᵥ a)⁻¹ * (star a ⬝ᵥ v)) • a := by
  rw [lineRotation, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  ring

theorem lineRotation_mem_unitaryGroup {a : Y → ℂ} (ha : a ≠ 0) {t : ℂ} (ht : t * star t = 1) :
    lineRotation a t ∈ unitaryGroup Y ℂ := by
  have haa : star a ⬝ᵥ a ≠ 0 := fun h => ha (dotProduct_star_self_eq_zero.1 h)
  have hreal : star (star a ⬝ᵥ a) = star a ⬝ᵥ a := by
    rw [← star_dotProduct_star, star_star]
  have hsq : vecMulVec a (star a) * vecMulVec a (star a)
      = (star a ⬝ᵥ a) • vecMulVec a (star a) := by
    rw [vecMulVec_mul_vecMulVec]; ext x y
    simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, lineRotation, conjTranspose_add,
    conjTranspose_one, conjTranspose_smul, conjTranspose_vecMulVec, star_star, star_mul',
    star_inv₀, hreal]
  rw [mul_add, mul_one, add_mul, one_mul, smul_mul_smul_comm, hsq, smul_smul, add_assoc,
    ← add_smul, ← add_smul]
  convert add_zero _
  convert zero_smul ℂ _
  have : star (t - 1) = star t - 1 := by simp
  rw [this]
  field_simp
  linear_combination ht

/-- Up to scalars, a code of dimension at least two has infinitely many logical unitaries: no finite
set `S` represents all of them. -/
theorem infinite_lines {P : Matrix Y Y ℂ} (hP : IsCode P) (hdim : 2 ≤ P.rank)
    (S : Set (Matrix Y Y ℂ)) (hS : S.Finite) :
    ∃ V ∈ unitaryGroup Y ℂ, PreservesCode P V ∧ ∀ T ∈ S, ∀ z : ℂ, V * P ≠ z • (T * P) := by
  obtain ⟨a, b, ha, hb, ha0, hb0, hab⟩ := exists_orthogonal_pair hP hdim
  have haa : star a ⬝ᵥ a ≠ 0 := fun h => ha0 (dotProduct_star_self_eq_zero.1 h)
  have hVa : ∀ t, lineRotation a t *ᵥ a = t • a := fun t => by
    rw [lineRotation_mulVec, inv_mul_cancel_right₀ haa]
    ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hVb : ∀ t, lineRotation a t *ᵥ b = b := fun t => by
    rw [lineRotation_mulVec, hab]; simp
  have hcomm : ∀ t, lineRotation a t * P = P * lineRotation a t := fun t => by
    have h1 : vecMulVec a (star a) * P = vecMulVec a (star a) := by
      rw [vecMulVec_mul]; congr 1
      have := congrArg star ha
      rwa [star_mulVec, hP.selfAdjoint] at this
    have h2 : P * vecMulVec a (star a) = vecMulVec a (star a) := by rw [mul_vecMulVec, ha]
    rw [lineRotation, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h1, h2]
  by_contra hcon
  push_neg at hcon
  have hphase : ∀ θ : ℝ, Complex.exp (θ * Complex.I) * star (Complex.exp (θ * Complex.I)) = 1 := by
    intro θ
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp
  choose T hTS z hz using fun θ : ℝ => hcon (lineRotation a (Complex.exp (θ * Complex.I)))
    (lineRotation_mem_unitaryGroup ha0 (hphase θ))
    ((preservesCode_iff_commute hP (lineRotation_mem_unitaryGroup ha0 (hphase θ))).2 (hcomm _))
  obtain ⟨r, hr, s, hs, hrs, hT⟩ := (Set.Ioc_infinite (show -Real.pi < Real.pi by
    linarith [Real.pi_pos])).exists_ne_map_eq_of_mapsTo (fun θ _ => hTS θ) hS
  have key : ∀ θ : ℝ, z θ • ((T θ * P) *ᵥ b) = b := fun θ => by
    rw [← smul_mulVec, ← hz θ, ← mulVec_mulVec, hb, hVb]
  have key' : ∀ θ : ℝ, z θ • ((T θ * P) *ᵥ a) = Complex.exp (θ * Complex.I) • a := fun θ => by
    rw [← smul_mulVec, ← hz θ, ← mulVec_mulVec, ha, hVa]
  have hw : (T r * P) *ᵥ b ≠ 0 := fun h => hb0 (by rw [← key r, h, smul_zero])
  have hzz : z r = z s := by
    have h1 := (key r).trans (key s).symm
    rw [← hT] at h1
    exact smul_left_injective ℂ hw h1
  have hVV : Complex.exp (r * Complex.I) • a = Complex.exp (s * Complex.I) • a := by
    rw [← key' r, ← key' s, hzz, hT]
  have he := smul_left_injective ℂ ha0 hVV
  have := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simpa using hr.1) (by simpa using hr.2)
    (by simpa using hs.1) (by simpa using hs.2) he
  exact hrs (by exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero this)

/-- Finitely many gates, even up to scalars, all stay a fixed distance from some logical unitary. -/
theorem exists_gap {P : Matrix Y Y ℂ} (hP : IsCode P) (hdim : 2 ≤ P.rank)
    (S : Set (Matrix Y Y ℂ)) (hS : S.Finite) :
    ∃ V ∈ unitaryGroup Y ℂ, PreservesCode P V ∧ ∃ ε > 0, ∀ T ∈ S, ∀ z : ℂ,
      ∃ x y, ε ≤ ‖(z • (T * P) - V * P) x y‖ := by
  obtain ⟨V, hV, hVP, hne⟩ := infinite_lines hP hdim S hS
  refine ⟨V, hV, hVP, ?_⟩
  set F : Set (Matrix Y Y ℂ) := ⋃ T ∈ S, (Submodule.span ℂ {T * P} : Set (Matrix Y Y ℂ)) with hF
  have hclosed : IsClosed F :=
    hS.isClosed_biUnion fun T _ => Submodule.closed_of_finiteDimensional _
  have hmem : V * P ∉ F := by
    simp only [hF, Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_span_singleton, not_exists]
    exact fun T hT z h => hne T hT z h.symm
  obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff (α := Y → Y → ℂ) (s := Fᶜ)).1
    hclosed.isOpen_compl (V * P) hmem
  refine ⟨ε, hε, fun T hT z => ?_⟩
  by_contra hlt
  push_neg at hlt
  have hdist : dist (α := Y → Y → ℂ) (z • (T * P) : Matrix Y Y ℂ) (V * P : Matrix Y Y ℂ) < ε :=
    (dist_pi_lt_iff hε).2 fun x => (dist_pi_lt_iff hε).2 fun y => by
      rw [dist_eq_norm]; exact hlt x y
  exact hball hdist (Set.mem_biUnion hT (Submodule.mem_span_singleton.2 ⟨z, rfl⟩))
end Universality

section EK
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- **Eastin–Knill, quantitative form.**  Some logical unitary `V` and some `ε > 0` satisfy: every
transversal logical gate, times any scalar, differs from `V` on the code by at least `ε` in some
matrix entry. -/
theorem eastin_knill_gap (P : Matrix (∀ i, X i) (∀ i, X i) ℂ) (hP : IsCode P)
    (hdet : DetectsSingleSiteErrors P) (hdim : 2 ≤ P.rank) :
    ∃ V ∈ unitaryGroup (∀ i, X i) ℂ, PreservesCode P V ∧ ∃ ε > 0,
      ∀ U ∈ transversalLogical P, ∀ z : ℂ, ∃ x y, ε ≤ ‖(z • (U * P) - V * P) x y‖ := by
  obtain ⟨S, hS, -, hcov⟩ := transversalLogical_finite_mod_phase P hP hdet
  obtain ⟨V, hV, hVP, ε, hε, hgap⟩ := exists_gap hP hdim S hS
  refine ⟨V, hV, hVP, ε, hε, fun U hU z => ?_⟩
  obtain ⟨T, hT, w, hw⟩ := hcov U hU
  obtain ⟨x, y, hxy⟩ := hgap T hT (z * w)
  exact ⟨x, y, by rwa [hw, smul_smul]⟩

/-- The identity is a transversal logical gate. -/
theorem one_mem_transversalLogical (P : Matrix (∀ i, X i) (∀ i, X i) ℂ) (hP : IsCode P) :
    1 ∈ transversalLogical P :=
  ⟨fun _ => 1, fun _ => one_mem _, siteTensor_one.symm, by simp [PreservesCode, hP.idem]⟩

/-- Transversal logical gates are closed under composition. -/
theorem mul_mem_transversalLogical {P U V : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hU : U ∈ transversalLogical P) (hV : V ∈ transversalLogical P) :
    U * V ∈ transversalLogical P := by
  obtain ⟨g, hg, rfl, hgP⟩ := hU
  obtain ⟨h, hh, rfl, hhP⟩ := hV
  refine ⟨fun i => g i * h i, fun i => mul_mem (hg i) (hh i), siteTensor_mul g h, ?_⟩
  unfold PreservesCode at *
  calc siteTensor g * siteTensor h * P = (siteTensor g * P) * siteTensor h * P := by
        rw [mul_assoc, hhP]; simp only [mul_assoc]
    _ = P * (siteTensor g * (P * siteTensor h * P)) := by rw [hgP]; simp only [mul_assoc]
    _ = P * (siteTensor g * siteTensor h) * P := by rw [← hhP]; simp only [mul_assoc]

/-- **The Eastin–Knill theorem.**  If a code of dimension at least two detects an arbitrary error on
any single site, then circuits built from its transversal logical gates are not universal. -/
theorem eastin_knill (P : Matrix (∀ i, X i) (∀ i, X i) ℂ) (hP : IsCode P)
    (hdet : DetectsSingleSiteErrors P) (hdim : 2 ≤ P.rank) :
    ¬ IsUniversalOn P (Submonoid.closure (transversalLogical P) : Set _) := by
  intro huniv
  have hcl : ∀ U ∈ Submonoid.closure (transversalLogical P), U ∈ transversalLogical P :=
    fun U hU => Submonoid.closure_induction (fun _ h => h) (one_mem_transversalLogical P hP)
      (fun _ _ _ _ => mul_mem_transversalLogical) hU
  obtain ⟨V, hV, hVP, ε, hε, hgap⟩ := eastin_knill_gap P hP hdet hdim
  obtain ⟨U, hU, z, hz⟩ := huniv V hV hVP ε hε
  obtain ⟨x, y, hxy⟩ := hgap U (hcl U hU) z
  exact absurd (hz x y) (not_lt.2 hxy)
end EK

/-! ## The hypotheses can be met: the `[[4,2,2]]` code -/

section Example422

/-- Even parity of a four-bit string. -/
def Even4 (x : Fin 4 → Fin 2) : Prop := ∑ i, x i = 0
instance : DecidablePred Even4 := fun x => inferInstanceAs (Decidable (∑ i, x i = 0))

/-- The projector of the `[[4,2,2]]` code: each even string `x` is paired with its complement `x + 1`. -/
noncomputable def code422 : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ := fun x y =>
  if Even4 x then ((if y = x then 1 else 0) + (if y = x + 1 then 1 else 0)) / 2 else 0

theorem even4_add_one : ∀ x, Even4 (x + 1) ↔ Even4 x := by decide
theorem add_one_add_one' : ∀ x : Fin 4 → Fin 2, x + 1 + 1 = x := by decide
theorem add_one_ne' : ∀ x : Fin 4 → Fin 2, x + 1 ≠ x := by decide
/-- Two even strings that agree off one site are equal; this is why the code detects errors. -/
theorem eq_of_agree_off : ∀ (i : Fin 4) (x y : Fin 4 → Fin 2), Even4 x → Even4 y →
    (∀ j, j ≠ i → x j = y j) → x = y := by decide

theorem eq_add_one_comm (x y : Fin 4 → Fin 2) : y = x + 1 ↔ x = y + 1 := by
  constructor <;> (rintro rfl; rw [add_one_add_one'])

theorem code422_symm (x y : Fin 4 → Fin 2) : code422 x y = code422 y x := by
  unfold code422
  by_cases h1 : y = x
  · subst h1; rfl
  · by_cases h2 : y = x + 1
    · subst h2
      simp only [even4_add_one, add_one_add_one', if_neg (add_one_ne' x),
        if_neg (add_one_ne' x).symm, if_true]
    · have h3 : ¬ x = y + 1 := fun h => h2 ((eq_add_one_comm x y).2 h)
      simp [h1, h2, h3, Ne.symm h1]

theorem code422_mul (M : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) (x y) :
    (code422 * M) x y = if Even4 x then (M x y + M (x + 1) y) / 2 else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : Even4 x
  · simp [code422, h, add_mul, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_add_distrib]
  · simp [code422, h]

theorem mul_code422 (M : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) (x y) :
    (M * code422) x y = if Even4 y then (M x y + M x (y + 1)) / 2 else 0 := by
  have h := code422_mul Mᵀ y x
  have hT : code422ᵀ = code422 := by ext a b; exact code422_symm b a
  rw [← hT, ← transpose_mul] at h
  simpa using h

/-- The matrix `code422` is an orthogonal projector. -/
theorem code422_isCode : IsCode code422 where
  idem := by
    ext x y
    rw [code422_mul]
    by_cases h : Even4 x
    · simp only [code422, h, even4_add_one, add_one_add_one', if_true]; ring
    · simp [code422, h]
  selfAdjoint := by
    ext x y
    rw [conjTranspose_apply, code422_symm]
    unfold code422
    split_ifs <;> simp

theorem onSite_even (i : Fin 4) (E : Matrix (Fin 2) (Fin 2) ℂ) {a b : Fin 4 → Fin 2}
    (ha : Even4 a) (hb : Even4 b) :
    onSite (X := fun _ : Fin 4 => Fin 2) i E a b = if a = b then E (a i) (a i) else 0 := by
  unfold onSite siteTensor
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [Function.update_of_ne hj]
    · simp
  · rw [if_neg hab]
    have : ∃ j, j ≠ i ∧ a j ≠ b j := by
      by_contra h; push_neg at h; exact hab (eq_of_agree_off i a b ha hb h)
    obtain ⟨j, hj, hne⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Function.update_of_ne hj, hne])

/-- The `[[4,2,2]]` code detects every error on a single qubit. -/
theorem code422_detects :
    DetectsSingleSiteErrors (X := fun _ : Fin 4 => Fin 2) code422 := by
  intro i E
  refine ⟨E.trace / 2, ?_⟩
  ext x y
  rw [mul_code422, code422_mul, code422_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hx : Even4 x
  swap
  · simp [code422, hx]
  have hx' : Even4 (x + 1) := (even4_add_one x).2 hx
  have htr : E (x i) (x i) + E (x i + 1) (x i + 1) = E.trace := by
    rw [trace_fin_two]
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (x i) with h | h <;> simp [h, add_comm]
  by_cases hy : Even4 y
  swap
  · have h1 : y ≠ x := fun h => hy (h ▸ hx)
    have h2 : y ≠ x + 1 := fun h => hy (h ▸ hx')
    simp [code422, hx, hy, h1, h2]
  have hy' : Even4 (y + 1) := (even4_add_one y).2 hy
  rw [if_pos hy, if_pos hx, if_pos hx, onSite_even i E hx hy, onSite_even i E hx' hy,
    onSite_even i E hx hy', onSite_even i E hx' hy']
  simp only [code422, if_pos hx]
  by_cases h1 : y = x
  · subst h1
    simp only [add_one_ne', (add_one_ne' y).symm, if_true, if_false, Pi.add_apply, Pi.one_apply]
    rw [← htr]; ring
  · by_cases h2 : y = x + 1
    · subst h2
      simp only [add_one_ne', (add_one_ne' x).symm, add_one_add_one',
        if_true, if_false, Pi.add_apply, Pi.one_apply]
      rw [← htr]; ring
    · have h3 : ¬ x = y + 1 := fun h => h2 ((eq_add_one_comm x y).2 h)
      have h4 : ¬ x + 1 = y + 1 := fun h => h1 (add_right_cancel h).symm
      simp [h1, h2, h3, h4, Ne.symm h1, Ne.symm h2]

/-- The `[[4,2,2]]` code has dimension at least two. -/
theorem code422_rank : 2 ≤ code422.rank := by
  let p : Fin 2 → (Fin 4 → Fin 2) := fun k => if k = 0 then 0 else ![1, 1, 0, 0]
  let A : Matrix (Fin 2) (Fin 4 → Fin 2) ℂ := fun k x => if x = p k then 2 else 0
  let B : Matrix (Fin 4 → Fin 2) (Fin 2) ℂ := fun x k => if x = p k then 1 else 0
  have h : A * code422 * B = 1 := by
    have he : ∀ k, Even4 (p k) := by decide
    have h1 : ∀ k l, p l = p k ↔ k = l := by decide
    have h2 : ∀ k l, p l ≠ p k + 1 := by decide
    ext k l
    have hkl : (A * code422 * B) k l = 2 * code422 (p k) (p l) := by
      simp only [Matrix.mul_apply, A, B, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hkl, Matrix.one_apply]
    simp only [code422, if_pos (he k), h1, if_neg (h2 k l)]
    split_ifs <;> norm_num
  calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := by simp
    _ = (A * code422 * B).rank := by rw [h]
    _ ≤ (A * code422).rank := rank_mul_le_left _ _
    _ ≤ code422.rank := rank_mul_le_right _ _
/-- Eastin–Knill applied to the `[[4,2,2]]` code, so its hypotheses can be met. -/
theorem code422_transversal_not_universal :
    ¬ IsUniversalOn code422
      (Submonoid.closure (transversalLogical (X := fun _ : Fin 4 => Fin 2) code422) : Set _) :=
  eastin_knill (X := fun _ : Fin 4 => Fin 2) code422 code422_isCode code422_detects code422_rank

end Example422

/-! # Part II.  Elementary lemmas used by other files -/

section FiniteSets

/-! ## 1.  Transversal gates and their group structure -/

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A **transversal gate** on a bipartite system indexed by `I × J`:
    a matrix that factorizes as a Kronecker (tensor) product `A ⊗ₖ B`
    of gates acting *independently* on the two blocks.  No entangling
    interaction crosses the block boundary — this is exactly the
    "single-physical-qubit gate per block" structure that makes a
    transversal gate fault-tolerant. -/
def IsTransversal (U : Matrix (I × J) (I × J) ℂ) : Prop :=
  ∃ (A : Matrix I I ℂ) (B : Matrix J J ℂ), U = A ⊗ₖ B

/-- The **identity** logical gate is transversal:  `1 = 1 ⊗ₖ 1`. -/
theorem transversal_one : IsTransversal (1 : Matrix (I × J) (I × J) ℂ) :=
  ⟨1, 1, (one_kronecker_one).symm⟩

/-- Any explicit Kronecker product of single-block gates is transversal. -/
theorem transversal_kronecker (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    IsTransversal (A ⊗ₖ B) :=
  ⟨A, B, rfl⟩

/-- **Closure under composition (group structure).**  The product of two
    transversal gates is transversal, because the Kronecker product
    obeys the *mixed-product property*
        `(A ⊗ₖ B) * (A' ⊗ₖ B') = (A * A') ⊗ₖ (B * B')`.
    Composing two block-local gates keeps the action block-local. -/
theorem transversal_mul {U V : Matrix (I × J) (I × J) ℂ}
    (hU : IsTransversal U) (hV : IsTransversal V) : IsTransversal (U * V) := by
  obtain ⟨A, B, rfl⟩ := hU
  obtain ⟨A', B', rfl⟩ := hV
  -- `mul_kronecker_mul A A' B B' : (A*A') ⊗ₖ (B*B') = A ⊗ₖ B * A' ⊗ₖ B'`
  exact ⟨A * A', B * B', (mul_kronecker_mul A A' B B').symm⟩

/-- The transversal gates form a multiplicative submonoid: identity is
    transversal and they are closed under multiplication.  (Inverses, when
    they exist within U(d), are likewise transversal: the inverse of a
    Kronecker product of invertible blocks is the Kronecker product of the
    inverses.  The monoid structure here is the unconditional core.) -/
def TransversalSubmonoid : Submonoid (Matrix (I × J) (I × J) ℂ) where
  carrier := {U | IsTransversal U}
  one_mem' := transversal_one
  mul_mem' := transversal_mul

@[simp] theorem mem_TransversalSubmonoid {U : Matrix (I × J) (I × J) ℂ} :
    U ∈ (TransversalSubmonoid (I := I) (J := J)) ↔ IsTransversal U := Iff.rfl

/-! ## 2.  An infinite family of phase gates

    The gates `phase θ = diag(1, e^{iθ})` are pairwise distinct for
    `θ ∈ [0, 2π)`, so they form an infinite set. -/

/-- The single-qubit **phase gate** `diag(1, e^{iθ})`, a `2×2` unitary. -/
noncomputable def phase (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then 1 else Complex.exp (θ * Complex.I))

/-- The phase family is **injective** in `θ` on the half-open interval
    `[0, 2π)`: distinct angles give distinct gates.  Hence the gate family
    `{phase θ}` is an honest *continuum* — an infinite set. -/
theorem phase_injective :
    Set.InjOn phase (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  -- Read off the (1,1) entry: it is `exp (θ * I)`.
  have hentry : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) := by
    have := congrFun (congrFun heq 1) 1
    simpa [phase, Matrix.diagonal] using this
  -- `exp` is `2π`-periodic and injective up to that period on `[0,2π)`.
  rcases h₁ with ⟨h₁lo, h₁hi⟩
  rcases h₂ with ⟨h₂lo, h₂hi⟩
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Use the characterization of equal complex exponentials.
  rw [Complex.exp_eq_exp_iff_exists_int] at hentry
  obtain ⟨k, hk⟩ := hentry
  -- hk : θ₁ * I = θ₂ * I + k * (2πI)
  have hI : (Complex.I) ≠ 0 := Complex.I_ne_zero
  -- Strip the common factor of I to get a real-coefficient relation.
  have hk' : (θ₁ : ℂ) = (θ₂ : ℂ) + (k : ℂ) * (2 * Real.pi) := by
    have hrw : (θ₁ : ℂ) * Complex.I
        = ((θ₂ : ℂ) + (k : ℂ) * (2 * Real.pi)) * Complex.I := by
      rw [hk]; ring
    exact mul_right_cancel₀ hI hrw
  -- Take real parts: θ₁ = θ₂ + k·2π as reals.
  have hreal : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.re hk'
    push_cast at this
    simpa using this
  -- With both angles in [0, 2π), the integer k must be 0.
  have hk0 : (k : ℝ) = 0 := by
    by_contra hkne
    have hkneZ : k ≠ 0 := by
      intro h; apply hkne; rw [h]; norm_num
    rcases lt_or_gt_of_ne hkneZ with hkneg | hkpos
    · -- k ≤ -1  ⟹  θ₁ = θ₂ + k·2π ≤ θ₂ - 2π < 0, contradicting θ₁ ≥ 0
      have hk_le : (k : ℝ) ≤ -1 := by
        have : k ≤ -1 := Int.le_sub_one_of_lt hkneg
        exact_mod_cast this
      have : θ₁ ≤ θ₂ - 2 * Real.pi := by
        rw [hreal]; nlinarith [hk_le, h2pi]
      linarith
    · -- k ≥ 1  ⟹  θ₁ = θ₂ + k·2π ≥ θ₂ + 2π ≥ 2π, contradicting θ₁ < 2π
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by
        have : 1 ≤ k := hkpos
        exact_mod_cast this
      have : θ₁ ≥ θ₂ + 2 * Real.pi := by
        rw [hreal]; nlinarith [hk_ge, h2pi]
      linarith
  rw [hreal, hk0]; ring

/-- The set `{phase θ | θ ∈ [0, 2π)}` is infinite. -/
theorem phase_image_infinite : (phase '' Set.Ico 0 (2 * Real.pi)).Infinite := by
  apply Set.infinite_image_iff phase_injective |>.mpr
  exact Set.Ico_infinite (by positivity)

/-! ## 3.  A finite set does not contain every phase gate

    "Not universal" in the names below means only "does not contain every phase
    gate".  Approximation is treated in Part I. -/

/-- A finite set `G` of `2 × 2` matrices does not contain every phase gate: some
    `θ ∈ [0, 2π)` has `phase θ ∉ G`. -/
theorem finite_not_universal
    (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) (hG : G.Finite) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), phase θ ∉ G := by
  by_contra h
  push_neg at h
  -- If every phase gate were in `G`, the infinite phase image ⊆ finite `G`.
  have hsub : phase '' Set.Ico 0 (2 * Real.pi) ⊆ G := by
    rintro M ⟨θ, hθ, rfl⟩
    exact h θ hθ
  exact phase_image_infinite (hG.subset hsub)

/-- `finite_not_universal` for a `Finset`. -/
theorem finset_not_universal (G : Finset (Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), phase θ ∉ (G : Set _) :=
  finite_not_universal (G : Set _) G.finite_toSet

/-! ## 4.  A 24-element index type

    The single-qubit Clifford group modulo phases has 24 elements.  That fact is
    *not* proved here: `SingleQubitClifford` is just `Fin 24`. -/

/-- The type `Fin 24`, standing in for the single-qubit Clifford group modulo phases.
    It has no group structure and no matrices attached. -/
abbrev SingleQubitClifford : Type := Fin 24

/-- `Fin 24` has 24 elements. -/
theorem clifford_finite : Fintype.card SingleQubitClifford = 24 := by
  simp [SingleQubitClifford]

/-- Any 24 matrices, for example representatives of the Clifford group, do not
    include every phase gate. -/
theorem clifford_not_universal
    (cliffordGates : Finset (Matrix (Fin 2) (Fin 2) ℂ))
    (hcard : cliffordGates.card = 24) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), phase θ ∉ (cliffordGates : Set _) :=
  finset_not_universal cliffordGates

/-! ## 5.  Finite-set statements used by other files

    These keep their original names because other files import them.  The
    Eastin–Knill theorem itself is `eastin_knill` in Part I. -/

/-- A finite set of `2 × 2` matrices misses some phase gate.  This is only the
    cardinality step; for the theorem about codes see `eastin_knill`. -/
def EastinKnill_Target
    (T : Set (Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  T.Finite → ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), phase θ ∉ T

/-- `EastinKnill_Target` holds for every `T`: it is `finite_not_universal`. -/
theorem eastinKnill_target_holds (T : Set (Matrix (Fin 2) (Fin 2) ℂ)) :
    EastinKnill_Target T :=
  fun hT => finite_not_universal T hT

/-- If `Tgate = phase (π/4)` and `transversalSet` is finite, then the set misses some
    phase gate, and `Tgate` is a phase gate.  This does *not* state that adding a
    magic state restores universality; that is not proved here. -/
def MagicState_Circumvents_Target
    (transversalSet : Set (Matrix (Fin 2) (Fin 2) ℂ))
    (Tgate : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Tgate = phase (Real.pi / 4) →
    transversalSet.Finite →
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      phase θ ∉ transversalSet ∧ (∃ θ', Tgate = phase θ')

/-- `MagicState_Circumvents_Target` holds, by `finite_not_universal`. -/
theorem magicState_circumvents_holds
    (transversalSet : Set (Matrix (Fin 2) (Fin 2) ℂ))
    (Tgate : Matrix (Fin 2) (Fin 2) ℂ) :
    MagicState_Circumvents_Target transversalSet Tgate := by
  intro hTgate hfin
  obtain ⟨θ, hθmem, hθnot⟩ := finite_not_universal transversalSet hfin
  exact ⟨θ, hθmem, hθnot, ⟨Real.pi / 4, hTgate⟩⟩

/-! ## 6.  Bundle of the Part II facts -/

/-- The Part II facts in one statement: bipartite Kronecker products are closed
    under composition, a finite set of `2 × 2` gates misses some phase gate, and the
    24-element index type `SingleQubitClifford` has 24 elements.  Despite the name,
    this is not the Eastin–Knill theorem; that is `eastin_knill`. -/
theorem eastin_knill_master :
    -- (1) group structure
    (IsTransversal (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∧
      ∀ U V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        IsTransversal U → IsTransversal V → IsTransversal (U * V)) ∧
    -- (2) a finite set misses some phase gate
    (∀ G : Set (Matrix (Fin 2) (Fin 2) ℂ), G.Finite →
      ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), phase θ ∉ G) ∧
    -- (3) `Fin 24` has 24 elements
    (Fintype.card SingleQubitClifford = 24) := by
  refine ⟨⟨transversal_one, fun U V hU hV => transversal_mul hU hV⟩, ?_, ?_⟩
  · exact fun G hG => finite_not_universal G hG
  · exact clifford_finite

#print axioms eastin_knill
#print axioms eastin_knill_gap
#print axioms transversalLogical_finite_mod_phase
#print axioms code422_transversal_not_universal
#print axioms eastin_knill_master
#print axioms phase_injective
#print axioms magicState_circumvents_holds
#print axioms eastinKnill_target_holds

end FiniteSets

end UnifiedTheory.LayerC.EastinKnill
