/-
Use the existing order-dual-even volume of the Boolean cube. The formal input
to the tangent calculation is stated in normalProduct. The physical choice
of this metric and these tangent vectors is NOT derived. See AIRY_COLOUR.md.
-/
import UnifiedTheory.Audit.AiryColour
import UnifiedTheory.Audit.KFCausalSetGeometricOrientationDynamics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

noncomputable section
namespace UnifiedTheory.Audit.AiryColour
open UnifiedTheory.Audit.KFCausalSetSequentialGrowth
open UnifiedTheory.Audit.KFCausalSetGeometricOrientationDynamics
open Matrix

/-- ABC are the bits 4, 2, 1. The order is subset inclusion. -/
def cube : CardinalCausalOrder 8 where
  rel i j := decide (i.val &&& j.val = i.val)
  refl := by decide
  antisymm := by decide
  trans := by decide

def shape (p : Fin 8) : ℚ := 18 * causalVolumeShapeDensityQ cube p

theorem shape_table : shape = ![3,2,2,2,2,2,2,3] := by
  funext p
  fin_cases p <;> decide +kernel

def atom : Fin 3 → Fin 8 := ![4,2,1]

/-- Flipping bit i on the kth single-flip column lands in weight zero or two. -/
def hit (i k : Fin 3) : Fin 8 := atom i ^^^ atom k

/-- Weighted inner product of two real displacement columns before signs.
These columns are normal to the band at the reference point. -/
def normalProduct (i j k l : Fin 3) : ℚ :=
  if hit i k = hit j l then shape (hit i k) / shape (atom k) else 0

def ySign (i k : Fin 3) : ℚ := if i = k then 1 else -1

/-- Twice F(iX_i,iX_j), real coefficient. -/
def xxEntry (i j k l : Fin 3) : ℚ :=
  2 * (normalProduct i j k l - normalProduct j i k l)

/-- Twice F(iX_i,iY_j), coefficient of i. -/
def xyEntry (i j k l : Fin 3) : ℚ :=
  -2 * (ySign j l * normalProduct i j k l + ySign j k * normalProduct j i k l)

def entry (i j k l : Fin 3) : ℚ := if i = k ∧ j = l then 1 else 0

theorem entries :
    (∀ i j k l, xxEntry i j k l = entry i j k l - entry j i k l) ∧
    (∀ i j k l, xyEntry i j k l =
       if i = j then (if k = l then 4 else 0) - 10 * entry i i k l
       else -(entry i j k l + entry j i k l)) := by
  unfold xxEntry xyEntry normalProduct
  rw [shape_table]
  decide +kernel

def Fxx (i j : Fin 3) : M := fun k l => (xxEntry i j k l : ℂ)
def Fxy (i j : Fin 3) : M := fun k l => (xyEntry i j k l : ℂ) * Complex.I
def traceAxis : M := z 0 + z 1 + z 2

theorem xx_eq (i j : Fin 3) : Fxx i j = x i j := by
  ext k l : 2
  simp [Fxx, entries.1, entry, x, single_apply, eq_comm]
  split_ifs <;> norm_num

theorem xy_eq {i j : Fin 3} (h : i ≠ j) : Fxy i j = - y i j := by
  ext k l : 2
  simp [Fxy, entries.2, h, entry, y, single_apply, eq_comm, add_mul]
  split_ifs <;> norm_num

theorem xy_diag (i : Fin 3) :
    Fxy i i = (4:ℝ) • traceAxis - (10:ℝ) • z i := by
  ext k l : 2
  fin_cases i <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fxy, entries.2, entry, traceAxis, z, Matrix.smul_apply, single_apply,
      Fin.ext_iff, Fin.val_ofNat, Complex.real_smul] <;> ring

/-- No brackets or preassigned colour matrices needed. Any real subspace
containing these weighted tangent contractions contains all of u(3). -/
theorem shape_spans (V : Submodule ℝ M)
    (hxx : ∀ i j, Fxx i j ∈ V) (hxy : ∀ i j, Fxy i j ∈ V)
    (A : M) (h : Aᴴ = -A) : A ∈ V := by
  have ht : traceAxis ∈ V := by
    have e : (1/2:ℝ) • (Fxy 0 0 + Fxy 1 1 + Fxy 2 2) = traceAxis := by
      rw [xy_diag, xy_diag, xy_diag]
      unfold traceAxis
      module
    exact e ▸ V.smul_mem (1/2:ℝ) (V.add_mem (V.add_mem (hxy 0 0) (hxy 1 1)) (hxy 2 2))
  have hz (i : Fin 3) : z i ∈ V := by
    have e : (1/10:ℝ) • ((4:ℝ) • traceAxis - Fxy i i) = z i := by
      rw [xy_diag]
      module
    rw [← e]
    exact V.smul_mem _ (V.sub_mem (V.smul_mem _ ht) (hxy i i))
  have hp (i j : Fin 3) (hne : i ≠ j) : pair A i j ∈ V := by
    have hx := hxx i j
    have hy := hxy i j
    rw [xx_eq] at hx
    rw [xy_eq hne, neg_mem_iff] at hy
    exact V.add_mem (V.smul_mem _ hx) (V.smul_mem _ hy)
  rw [← expand_eq A h]
  exact V.add_mem (V.add_mem (V.add_mem
    (V.add_mem (V.add_mem (V.smul_mem _ (hz 0)) (V.smul_mem _ (hz 1)))
      (V.smul_mem _ (hz 2))) (hp 0 1 (by decide))) (hp 0 2 (by decide)))
    (hp 1 2 (by decide))
end UnifiedTheory.Audit.AiryColour
