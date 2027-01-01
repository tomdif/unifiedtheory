/-
Finite tests for a proposed colour sector from the Airy equality state.
See AIRY_COLOUR.md for the geometric construction and its hypotheses.

The real Lie span is proved below starting from seven specific matrices.
Deriving them from transport, and deriving that transport from microscopic
dynamics, are separate questions. The last section tests a matter assignment
against existing definitions. No continuum or particle identification is assumed
as a theorem here.
-/
import UnifiedTheory.LayerA.SMMinimalHiggsPhase
import UnifiedTheory.LayerC.AnomalyCancellation

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace UnifiedTheory.Audit.AiryColour
open Matrix
open scoped ComplexConjugate

/-- AB rows 00, 01, 10, 11. Columns are C = 0 then C = 1, with three
orthogonal D tags in each block. a and b combine the two spin components.
A common phase of the second component is included in b. -/
def amplitude (a b : ℂ) : Matrix (Fin 4) (Fin 6) ℂ :=
  !![0, 0, 0, 0, 0, a;
     0, a, 0, b, 0, 0;
     a, 0, 0, 0, b, 0;
     0, 0, b, 0, 0, 0]

def gram (a b : ℂ) := amplitude a b * (amplitude a b)ᴴ

theorem gram_formula (a b : ℂ) :
    gram a b = diagonal ![a * conj a, a * conj a + b * conj b,
      a * conj a + b * conj b, b * conj b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, amplitude, mul_apply, Fin.sum_univ_succ]

theorem singular_iff (a b : ℂ) (hab : a * conj a + b * conj b = 1) :
    (gram a b).det = 0 ↔ a = 0 ∨ b = 0 := by
  rw [gram_formula, hab, det_diagonal]
  simp [Fin.prod_univ_succ]

/-- The unconditioned spin trace has full rank. -/
theorem spin_trace_det : (gram 1 0 + gram 0 1).det = 4 := by
  rw [gram_formula, gram_formula, diagonal_add, det_diagonal]
  norm_num [Fin.prod_univ_succ]

/-- Endpoint overlap, in future-bra, past-ket order. -/
def overlap (u v : ℂ × ℂ) : ℂ := conj v.1 * u.1 + conj v.2 * u.2
def partner (u : ℂ × ℂ) : ℂ × ℂ := (-conj u.2, conj u.1)
def cycleWeight (f : ℂ × ℂ → ℂ × ℂ) (r : ℝ) (w : ℂ) : ℂ :=
  let a := f (1, 0)
  let b := f (r, r)
  let c := f (0, 1)
  let d := f (r, r*w)
  overlap a b * overlap b c * overlap c d * overlap d a

/-- For r = 1/√2 and |w| = 1 the four edges have modulus r.
Removing the positive modulus from each product leaves conjugate phases. -/
theorem diamond_weights (r : ℝ) (w : ℂ) :
    cycleWeight id r w = (r:ℂ)^4 * conj w ∧
    cycleWeight partner r w = (r:ℂ)^4 * w := by
  simp [cycleWeight, overlap, partner]
  constructor <;> ring

abbrev M := Matrix (Fin 3) (Fin 3) ℂ
def z (j : Fin 3) : M := single j j Complex.I
def x (i j : Fin 3) : M := single i j 1 - single j i 1
def y (i j : Fin 3) : M := single i j Complex.I + single j i Complex.I
def bracket (A B : M) := A * B - B * A

/-- The two commutators needed to connect the two overlapping planes. -/
theorem bracketXX : bracket (x 0 2) (x 1 2) = - x 0 1 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp [bracket, x, mul_sub, sub_mul, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12]
  abel

theorem bracketXY : bracket (x 0 2) (y 1 2) = y 0 1 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp [bracket, x, y, add_mul, mul_add, mul_sub, sub_mul, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12]

/-- Anti-Hermitian rank-one generators on the two planes, with the
equal-superposition projectors scaled by 2. -/
structure PhaseData (V : Submodule ℝ M) : Prop where
  diag : ∀ j, z j ∈ V
  realPair : ∀ j, j ≠ 2 → z j + z 2 + y j 2 ∈ V
  imagPair : ∀ j, j ≠ 2 → z j + z 2 + x j 2 ∈ V
  closed : ∀ A ∈ V, ∀ B ∈ V, bracket A B ∈ V

def pair (A : M) (i j : Fin 3) : M := (A i j).re • x i j + (A i j).im • y i j

def expand (A : M) : M :=
  (A 0 0).im • z 0 + (A 1 1).im • z 1 + (A 2 2).im • z 2 +
    pair A 0 1 + pair A 0 2 + pair A 1 2

theorem expand_eq (A : M) (ha : Aᴴ = -A) : expand A = A := by
  have h (i j : Fin 3) : conj (A i j) = -A j i := by
    simpa using congrArg (fun B : M => B j i) ha
  have hd (i : Fin 3) : (A i i).re = 0 := by
    have hd' := congrArg Complex.re (h i i)
    simp at hd'
    linarith
  have hl (i j : Fin 3) : A j i = -conj (A i j) := by rw [h, neg_neg]
  ext i j : 2
  have three : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;>
    apply Complex.ext <;>
    norm_num [expand, pair, z, x, y, Matrix.smul_apply, single_apply, Fin.ext_iff, Fin.val_ofNat, Complex.real_smul,
      hd, hl 0 1, hl 0 2, hl 1 2]

/-- The anti-Hermitian matrices are all in the real Lie span of PhaseData. -/
theorem all_skew {V : Submodule ℝ M} (d : PhaseData V) (A : M) (h : Aᴴ = -A) :
    A ∈ V := by
  have xp (j : Fin 3) (hj : j ≠ 2) : x j 2 ∈ V := by
    simpa using V.sub_mem (d.imagPair j hj) (V.add_mem (d.diag j) (d.diag 2))
  have yp (j : Fin 3) (hj : j ≠ 2) : y j 2 ∈ V := by
    simpa using V.sub_mem (d.realPair j hj) (V.add_mem (d.diag j) (d.diag 2))
  have x01 := d.closed _ (xp 0 (by decide)) _ (xp 1 (by decide))
  rw [bracketXX, neg_mem_iff] at x01
  have y01 := d.closed _ (xp 0 (by decide)) _ (yp 1 (by decide))
  rw [bracketXY] at y01
  have pp {i j} (hx : x i j ∈ V) (hy : y i j ∈ V) : pair A i j ∈ V :=
    V.add_mem (V.smul_mem _ hx) (V.smul_mem _ hy)
  rw [← expand_eq A h]
  exact V.add_mem (V.add_mem (V.add_mem
    (V.add_mem (V.add_mem (V.smul_mem _ (d.diag 0)) (V.smul_mem _ (d.diag 1)))
      (V.smul_mem _ (d.diag 2))) (pp x01 y01))
    (pp (xp 0 (by decide)) (yp 0 (by decide))))
    (pp (xp 1 (by decide)) (yp 1 (by decide)))


/-- Curvature from two tangent vectors of a moving product line.
Coordinates ordered as the two single flips, then the double flip. -/
def curvature (s t : Fin 3 → ℂ) : M :=
  fun i j => s i * conj (t j) - t i * conj (s j)

theorem local_blind_direction (s t : Fin 3 → ℂ) (hs : s 2 = 0) (ht : t 2 = 0) :
    ∀ i, curvature s t i 2 = 0 ∧ curvature s t 2 i = 0 := by
  simp [curvature, hs, ht]

/-- This is the last factor of the 9-by-9 minor computed independently in
scripts/airy_colour.py, written in the squared contrasts. -/
def minorFactor (a b c : ℝ) :=
  3*a^2 + 2*a*b - 2*a*c - 9*a - 9*b^2 + 6*b*c + 63*b + 3*c^2 - 45*c - 162

theorem minorFactor_bound (a b c : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) :
    minorFactor a b c ≤ -85 := by
  have small (u v : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      u*v ≤ 1 := by
    exact (mul_le_mul hu.2 hv.2 hv.1 zero_le_one).trans (by norm_num)
  unfold minorFactor
  nlinarith only [ha.1, hb.2, hc.1, small a a ha ha, small c c hc hc,
    small a b ha hb, small b c hb hc, mul_nonneg ha.1 hc.1, sq_nonneg b]

theorem minor_nonzero (u v w : ℝ)
    (hu : u^2 ∈ Set.Icc (0:ℝ) 1) (hv : v^2 ∈ Set.Icc (0:ℝ) 1)
    (hw : w^2 ∈ Set.Icc (0:ℝ) 1) (u0 : u ≠ 0) (v0 : v ≠ 0) (w0 : w ≠ 0) :
    1024*u^3*v^4*w^7*minorFactor (u^2) (v^2) (w^2) ≠ 0 := by
  have hf : minorFactor (u^2) (v^2) (w^2) < 0 :=
    lt_of_le_of_lt (minorFactor_bound _ _ _ hu hv hw) (by norm_num)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ u0)) (pow_ne_zero _ v0)) (pow_ne_zero _ w0)) hf.ne

open UnifiedTheory.LayerC.AnomalyCancellation

/-- A model input. The 4 is triplet plus inverse determinant. Two dual
singlet-of-weak blocks carry opposite determinant powers k and -k.
The entries store Y, not 6Y. -/
def multiplets (k : ℚ) : List WeylFermion :=
  [⟨1/6, 3, 2⟩, ⟨(-1-3*k)/6, 3, 1⟩, ⟨(-1+3*k)/6, 3, 1⟩, ⟨-3/6, 1, 2⟩,
   ⟨(3+3*k)/6, 1, 1⟩, ⟨(3-3*k)/6, 1, 1⟩]

/-- Even the continuous charge interpolation passes these tests.
Only integral exponents give the proposed U(3) characters. -/
theorem all_k_pass (k : ℚ) :
    su3sq_u1_anomaly (multiplets k) = 0 ∧ su2sq_u1_anomaly (multiplets k) = 0 ∧
    u1cubed_anomaly (multiplets k) = 0 ∧ grav_u1_anomaly (multiplets k) = 0 ∧
    numDoublets (multiplets k) = 4 := by
  norm_num [multiplets, su3sq_u1_anomaly, su2sq_u1_anomaly, u1cubed_anomaly,
    grav_u1_anomaly, numDoublets, WeylFermion.isColored, WeylFermion.isDoublet,
    WeylFermion.totalMult]
  constructor <;> first | ring1 | (constructor <;> ring1)

theorem neutral_singlet_iff (k : ℚ) :
    (3+3*k = 0 ∨ 3-3*k = 0) ↔ (k = -1 ∨ k = 1) := by
  constructor <;> rintro (h|h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

theorem matches_generation : multiplets 1 = smGenerationWithNu := by
  norm_num [multiplets, smGenerationWithNu, Q, uc, dc, L, ec, nc]

open UnifiedTheory.LayerA.SMMinimalHiggsPhase

theorem matches_minimal_five :
    ((multiplets 1).take 5).map (fun f => 6 * f.Y) =
      List.ofFn (fun i => (smOneGeneration i).y) := by
  norm_num [multiplets, List.ofFn_succ, smOneGeneration, oneGeneration]

end UnifiedTheory.Audit.AiryColour
