/-
Finite comparison and projection-sweep arithmetic for WILSON_PATCH_GAP.md.
The projection identities, the local operator gap and the Wilson
neighborhood geometry are hypotheses of the corresponding estimates.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonPatchGap

def adjacent (D O : ℝ) : ℝ := (D + O) / 2

def correction (D O : ℝ) : ℝ := (D - O) / (2 * O)

def gamma (lam B D O J : ℝ) : ℝ :=
  (lam * B - (1 + correction D O) * (D - O + 2 * J)) / adjacent D O

/-- Cost of translating a real weight vector. -/
theorem overlap_loss {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {D O : ℝ}
    (hx : ∑ i ∈ s, x i ^ 2 = D) (hy : ∑ i ∈ s, y i ^ 2 = D)
    (ho : ∑ i ∈ s, x i * y i = O) :
    (∑ i ∈ s, (x i - y i) ^ 2) = 2 * (D - O) := by
  calc
    _ = (∑ i ∈ s, x i ^ 2) + (∑ i ∈ s, y i ^ 2) - 2 * (∑ i ∈ s, x i * y i) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hx, hy, ho]; ring

theorem midpoint_overlap {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {D O : ℝ}
    (hx : ∑ i ∈ s, x i ^ 2 = D) (hy : ∑ i ∈ s, y i ^ 2 = D)
    (ho : ∑ i ∈ s, x i * y i = O) :
    (∑ i ∈ s, ((x i + y i) / 2) ^ 2) = adjacent D O := by
  calc
    _ = (1 / 4 : ℝ) * ((∑ i ∈ s, x i ^ 2) + (∑ i ∈ s, y i ^ 2) +
        2 * (∑ i ∈ s, x i * y i)) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hx, hy, ho]; unfold adjacent; ring

/-- A family of local lower bounds with equal total weight at every edge. -/
theorem sum_patch_lower {ι κ : Type*} (patches : Finset ι) (edges : Finset κ)
    (w : ι → κ → ℝ) (energy : κ → ℝ) (square : ι → ℝ) {B lam : ℝ}
    (hcover : ∀ e ∈ edges, ∑ p ∈ patches, w p e = B)
    (hlocal : ∀ p ∈ patches, lam * (∑ e ∈ edges, w p e * energy e) ≤ square p) :
    lam * B * (∑ e ∈ edges, energy e) ≤ ∑ p ∈ patches, square p := by
  refine le_of_eq_of_le ?_ (sum_le_sum hlocal)
  rw [← mul_sum, sum_comm, mul_assoc]
  refine congrArg (lam * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [← sum_mul, hcover e he]

section Comparison

variable {D O J lam B h z R : ℝ}

theorem adjacent_pos (hD : O < D) (hO : 0 < O) : 0 < adjacent D O := by
  unfold adjacent
  linarith

theorem correction_pos (hD : O < D) (hO : 0 < O) : 0 < correction D O :=
  div_pos (sub_pos.mpr hD) (by positivity)

theorem matched_overlap (D : ℝ) (hO : 0 < O) :
    (1 + correction D O) * O = adjacent D O := by
  unfold correction adjacent
  field_simp
  ring

theorem comparison_cost (hD : O < D) (hO : 0 < O) (hJ : 0 ≤ J) :
    0 < (1 + correction D O) * (D - O + 2 * J) := by
  exact mul_pos (by linarith [correction_pos hD hO]) (by linarith)

/-- The aggregate coefficient of the opposite terms can be matched
without any sign assumption on those terms. -/
theorem collect_coefficients (D J h u v : ℝ) (hO : 0 < O) :
    (1 + correction D O) * ((D + 2 * J) * h + O * u) + adjacent D O * v =
      adjacent D O * (h + u + v) + (1 + correction D O) * (D - O + 2 * J) * h := by
  rw [← matched_overlap D hO]
  ring

theorem patch_gap (hD : O < D) (hO : 0 < O)
    (hlo : lam * B * h ≤ R)
    (hhi : R ≤ adjacent D O * z + (1 + correction D O) * (D - O + 2 * J) * h) :
    gamma lam B D O J * h ≤ z := by
  unfold gamma
  rw [div_mul_eq_mul_div, div_le_iff₀ (adjacent_pos hD hO)]
  linarith only [hlo, hhi]

theorem gamma_formula (lam B J : ℝ) (hD : O < D) (hO : 0 < O) :
    gamma lam B D O J = lam * B / adjacent D O - (D - O + 2 * J) / O := by
  have hA := adjacent_pos hD hO
  unfold gamma
  field_simp
  rw [← matched_overlap D hO]
  ring

theorem gamma_pos_iff (hD : O < D) (hO : 0 < O) :
    0 < gamma lam B D O J ↔ (D + O) * (D - O + 2 * J) < 2 * O * lam * B := by
  rw [gamma_formula lam B J hD hO, sub_pos, div_lt_div_iff₀ hO (adjacent_pos hD hO)]
  unfold adjacent
  constructor <;> intro he <;> linarith only [he]

end Comparison

section Sweep

variable {ι κ : Type*}

/-- Cauchy-Schwarz along one row, including the empty row. -/
theorem row_square (s : Finset κ) (b : κ → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hb : r ≤ ∑ j ∈ s, b j) :
    r ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, b j ^ 2 := by
  have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) b
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  exact (pow_le_pow_left₀ hr hb 2).trans hc

/-- Each squared loss appears with the multiplicity of its column. -/
theorem count_columns [DecidableEq κ] (I : Finset ι) (S : Finset κ)
    (N : ι → Finset κ) (b : κ → ℝ) (hsub : ∀ i ∈ I, N i ⊆ S) :
    (∑ i ∈ I, ∑ j ∈ N i, b j ^ 2) =
      ∑ j ∈ S, ((I.filter fun i => j ∈ N i).card : ℝ) * b j ^ 2 := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ S, if j ∈ N i then b j ^ 2 else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub i hi)]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- Rectangular incidence bound with independent row and column limits. -/
theorem sweep_bound [DecidableEq κ] (I : Finset ι) (S : Finset κ)
    (N : ι → Finset κ) (r : ι → ℝ) (b : κ → ℝ) {d e : ℕ}
    (hsub : ∀ i ∈ I, N i ⊆ S)
    (hrow : ∀ i ∈ I, (N i).card ≤ d)
    (hcol : ∀ j ∈ S, (I.filter fun i => j ∈ N i).card ≤ e)
    (hr : ∀ i ∈ I, 0 ≤ r i) (hb : ∀ i ∈ I, r i ≤ ∑ j ∈ N i, b j) :
    (∑ i ∈ I, r i ^ 2) ≤ (d : ℝ) * e * (∑ j ∈ S, b j ^ 2) := by
  calc
    _ ≤ ∑ i ∈ I, (d : ℝ) * ∑ j ∈ N i, b j ^ 2 := by
      refine sum_le_sum fun i hi => (row_square _ b (hr i hi) (hb i hi)).trans ?_
      have hd : ((N i).card : ℝ) ≤ d := by exact_mod_cast hrow i hi
      exact mul_le_mul_of_nonneg_right hd (sum_nonneg fun j _ => sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, count_columns I S N b hsub, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have he : ((I.filter fun i => j ∈ N i).card : ℝ) ≤ e := by exact_mod_cast hcol j hj
      exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

theorem sweep_18 [DecidableEq κ] (I : Finset ι) (S : Finset κ)
    (N : ι → Finset κ) (r : ι → ℝ) (b : κ → ℝ)
    (hsub : ∀ i ∈ I, N i ⊆ S)
    (hrow : ∀ i ∈ I, (N i).card ≤ 18)
    (hcol : ∀ j ∈ S, (I.filter fun i => j ∈ N i).card ≤ 18)
    (hr : ∀ i ∈ I, 0 ≤ r i) (hb : ∀ i ∈ I, r i ≤ ∑ j ∈ N i, b j) :
    (∑ i ∈ I, r i ^ 2) ≤ 324 * (∑ j ∈ S, b j ^ 2) := by
  have h := sweep_bound I S N r b hsub hrow hcol hr hb
  norm_num at h
  exact h

theorem contraction {x y Γ E : ℝ} (hg : 0 < Γ) (hlo : Γ * y ≤ E)
    (hhi : E ≤ 324 * (x - y)) : y ≤ 324 / (324 + Γ) * x := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 324 + Γ)]
  linarith only [hlo, hhi]

theorem contraction_factor {Γ : ℝ} (hg : 0 < Γ) :
    0 < 324 / (324 + Γ) ∧ 324 / (324 + Γ) < 1 := by
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Direct combination using the total squared loss along the sweep. -/
theorem sweep_contraction [DecidableEq κ] (I : Finset ι) (S : Finset κ)
    (N : ι → Finset κ) (r : ι → ℝ) (b : κ → ℝ) {x y Γ : ℝ}
    (hsub : ∀ i ∈ I, N i ⊆ S)
    (hrow : ∀ i ∈ I, (N i).card ≤ 18)
    (hcol : ∀ j ∈ S, (I.filter fun i => j ∈ N i).card ≤ 18)
    (hr : ∀ i ∈ I, 0 ≤ r i) (hb : ∀ i ∈ I, r i ≤ ∑ j ∈ N i, b j)
    (hg : 0 < Γ) (hgap : Γ * y ≤ ∑ i ∈ I, r i ^ 2)
    (hloss : (∑ j ∈ S, b j ^ 2) ≤ x - y) :
    y ≤ 324 / (324 + Γ) * x := by
  exact contraction hg hgap ((sweep_18 I S N r b hsub hrow hcol hr hb).trans
    (mul_le_mul_of_nonneg_left hloss (by norm_num)))

end Sweep
end UnifiedTheory.Audit.WilsonPatchGap
