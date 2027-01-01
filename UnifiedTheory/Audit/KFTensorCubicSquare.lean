import Mathlib.Tactic

/-! From the cubic strain and Christoffel definitions in the companion Einstein-spin draft.
The finite sums are over the three spatial indices. These statements concern the polynomial
bulk density and its square completion. The integrated TT identity uses separate Fourier interpolation. -/

namespace TensorCubicSquare
noncomputable section
open scoped BigOperators
set_option maxRecDepth 60000

abbrev Sym3 := Fin 3 → Fin 3 → ℝ
abbrev Jet3 := Fin 3 → Sym3

def IsSym (h : Sym3) : Prop := ∀ i j : Fin 3, h i j = h j i
def IsSymJet (dh : Jet3) : Prop := ∀ m i j : Fin 3, dh m i j = dh m j i

def tr3 (h : Sym3) : ℝ := h 0 0 + h 1 1 + h 2 2
def div3 (dh : Jet3) (b : Fin 3) : ℝ := dh 0 0 b + dh 1 1 b + dh 2 2 b

/-- First-order Christoffel symbol `G_1^k_{ij} = C(h)^k_{ij}` (`REDUCED_TENSOR_HAMILTONIAN.md` Eq. 9). -/
def christoffel1 (dh : Jet3) (k i j : Fin 3) : ℝ :=
  (dh i k j + dh j k i - dh k i j) / 2

/-- Product-rule derivative `∂_m (h²)_{ab} = ∑_c (∂_m h_{ac} h_{cb} + h_{ac} ∂_m h_{cb})`. -/
def dhSq (h : Sym3) (dh : Jet3) (m a b : Fin 3) : ℝ :=
  ∑ c : Fin 3, (dh m a c * h c b + h a c * dh m c b)

/-- Second-order logarithmic Christoffel coefficient `G_2 = (1/2) C(h²) - h G_1` (Eq. 9). -/
def christoffel2 (h : Sym3) (dh : Jet3) (k i j : Fin 3) : ℝ :=
  (1 / 2) * christoffel1 (dhSq h dh) k i j - ∑ m : Fin 3, h k m * christoffel1 dh m i j

/-- Contraction `B_a(X, Y) = a^{ij} X^k_{il} Y^l_{jk}` (`REDUCED_TENSOR_HAMILTONIAN.md` Eq. 10). -/
def B_form (a : Sym3) (X Y : Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, a i j * X k i l * Y l j k

def delta3 : Sym3 := fun i j => if i = j then 1 else 0

/-- Einstein's bulk cubic curvature integrand `R_3 = 2 B_I(G_1, G_2) - B_h(G_1, G_1)` (Eq. 10). -/
def einsteinBulkR3 (h : Sym3) (dh : Jet3) : ℝ :=
  2 * B_form delta3 (christoffel1 dh) (christoffel2 h dh) -
    B_form h (christoffel1 dh) (christoffel1 dh)

def gradNormSq (dh : Jet3) : ℝ :=
  ∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, (dh m a b) ^ 2

def invI2 (h : Sym3) (dh : Jet3) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, h a b * dh a d e * dh b d e

def invI3 (h : Sym3) (dh : Jet3) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, ∑ f : Fin 3, h a b * dh a d f * dh f b d

/-- Shared-cone covariantized strain gradient `(D_m h)_{ab}`:
    uses `(δ_{mi} - (ε/2) h_{mi}) ∂_i h_{ab}` (the linearization of the inverse frame)
    plus the symmetric spin-frame connection `(ε/2)(h_{ia} ∂_i h_{mb} + h_{ib} ∂_i h_{ma})`. -/
def cubicStrainCorrection (h : Sym3) (dh : Jet3) (m a b : Fin 3) : ℝ :=
  -(1 / 2) * (∑ i : Fin 3, h m i * dh i a b) +
   (1 / 2) * (∑ i : Fin 3, (h i a * dh i m b + h i b * dh i m a))

def covariantSharedConeGrad (ε : ℝ) (h : Sym3) (dh : Jet3) (m a b : Fin 3) : ℝ :=
  dh m a b + ε * cubicStrainCorrection h dh m a b

/-- Manifestly nonnegative sum-of-squares gravitational gradient energy. -/
def sosEinsteinEnergy (ε : ℝ) (h : Sym3) (dh : Jet3) : ℝ :=
  (1 / 4) * ∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, (covariantSharedConeGrad ε h dh m a b) ^ 2

def sosQuarticRemainder (h : Sym3) (dh : Jet3) : ℝ :=
  (1 / 4) * ∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, (cubicStrainCorrection h dh m a b) ^ 2

theorem sosEinsteinEnergy_nonneg (ε : ℝ) (h : Sym3) (dh : Jet3) :
    0 ≤ sosEinsteinEnergy ε h dh := by
  unfold sosEinsteinEnergy
  positivity

theorem sosQuarticRemainder_nonneg (h : Sym3) (dh : Jet3) :
    0 ≤ sosQuarticRemainder h dh := by
  unfold sosQuarticRemainder
  positivity

set_option maxHeartbeats 6000000 in
theorem pointwise_einstein_R3_identity (h : Sym3) (dh : Jet3) (hh : IsSym h) (hdh : IsSymJet dh) :
    -einsteinBulkR3 h dh = (1 / 2) * invI3 h dh - (1 / 4) * invI2 h dh := by
  simp only [einsteinBulkR3, B_form, delta3, christoffel2, christoffel1, dhSq, invI3, invI2, Fin.sum_univ_three, Fin.isValue]
  simp (config := { decide := true }) only [ite_true, ite_false, zero_mul, one_mul, add_zero, zero_add]
  simp only [hh 1 0, hh 2 0, hh 2 1, hdh 0 1 0, hdh 0 2 0, hdh 0 2 1, hdh 1 1 0, hdh 1 2 0, hdh 1 2 1, hdh 2 1 0, hdh 2 2 0, hdh 2 2 1]
  ring

set_option maxHeartbeats 4000000 in
/-- Exact expansion of the manifestly nonnegative sum-of-squares functional:
    its `O(ε⁰)` term is the quadratic wave gradient `(1/4) |∂h|²`,
    its `O(ε¹)` term is IDENTICALLY Einstein's bulk cubic curvature `-R_3(h, dh)`,
    and its `O(ε²)` term is manifestly nonnegative. -/
theorem sosEinsteinEnergy_jet_expansion (ε : ℝ) (h : Sym3) (dh : Jet3)
    (hh : IsSym h) (hdh : IsSymJet dh) :
    sosEinsteinEnergy ε h dh =
      (1 / 4) * gradNormSq dh + (-einsteinBulkR3 h dh) * ε + sosQuarticRemainder h dh * ε ^ 2 := by
  rw [pointwise_einstein_R3_identity h dh hh hdh]
  simp only [sosEinsteinEnergy, covariantSharedConeGrad, cubicStrainCorrection,
    gradNormSq, invI3, invI2, sosQuarticRemainder, Fin.sum_univ_three, Fin.isValue]
  simp only [hh 1 0, hh 2 0, hh 2 1, hdh 0 1 0, hdh 0 2 0, hdh 0 2 1,
    hdh 1 1 0, hdh 1 2 0, hdh 1 2 1, hdh 2 1 0, hdh 2 2 0, hdh 2 2 1]
  ring

def exampleStrain : Sym3
  | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0

def exampleJet : Jet3
  | 0, 1, 2 => 1 | 0, 2, 1 => 1 | _, _, _ => 0

theorem parityWitness :
    IsSym exampleStrain ∧ IsSymJet exampleJet ∧ tr3 exampleStrain = 0 ∧
    (∀ i, tr3 (exampleJet i) = 0) ∧ (∀ b, div3 exampleJet b = 0) ∧
    sosEinsteinEnergy 1 exampleStrain exampleJet = 3/8 ∧
    sosEinsteinEnergy 1 (fun i j => -exampleStrain i j)
      (fun m i j => -exampleJet m i j) = 11/8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro m i j; fin_cases m <;> fin_cases i <;> fin_cases j <;> rfl
  · norm_num [tr3, exampleStrain]
  · intro i; fin_cases i <;> norm_num [tr3, exampleJet]
  · intro b; fin_cases b <;> norm_num [div3, exampleJet]
  all_goals norm_num [sosEinsteinEnergy, covariantSharedConeGrad, cubicStrainCorrection,
    exampleStrain, exampleJet, Fin.sum_univ_three]

end
end TensorCubicSquare
#print axioms TensorCubicSquare.pointwise_einstein_R3_identity
#print axioms TensorCubicSquare.sosEinsteinEnergy_jet_expansion
#print axioms TensorCubicSquare.parityWitness
