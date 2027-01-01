/-
Scalar audit of WILSON_PATCH_DISCRETIZATION.md. The derivative comparison
is proved for real functions. Its operator hypotheses and the norm control
on the discretized compression are separate inputs.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset Set
namespace UnifiedTheory.Audit.WilsonPatchDiscretization

def mesh (p : ℕ) : ℝ := 1 / (2 : ℝ) ^ p

theorem mesh_pos (p : ℕ) : 0 < mesh p := by
  unfold mesh
  positivity

theorem mesh_small {p : ℕ} (hp : 8 ≤ p) : mesh p ≤ 1 / 256 := by
  unfold mesh
  refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
  exact (show (256 : ℝ) ≤ 2 ^ 8 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) hp)

theorem mesh_precision {p : ℕ} {L : ℝ} (hp : 262144 * L ^ 6 ≤ (2 : ℝ) ^ p) :
    mesh p * L ^ 6 ≤ 1 / 262144 := by
  unfold mesh
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hp]

section Resolvent

variable {q w z : ℝ}

/-- Monotonicity first, so taking reciprocals requires no positivity
assumption at the left endpoint. -/
theorem reciprocal_slope {k v : ℝ → ℝ} {x : ℝ} (hw : 0 < w) (hx : x < z)
    (hc : ContinuousOn k (Icc x z))
    (hd : ∀ t ∈ Ioo x z, HasDerivAt k (v t) t)
    (hv : ∀ t ∈ Ioo x z, (k t) ^ 2 / w ≤ v t)
    (hk : 0 < k x) :
    0 < k z ∧ (k z)⁻¹ - (k x)⁻¹ ≤ (-1 / w) * (z - x) := by
  have hm : MonotoneOn k (Icc x z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x z) hc
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hd t ht).deriv]
      exact (div_nonneg (sq_nonneg _) hw.le).trans (hv t ht)
  have hpos : ∀ t ∈ Icc x z, 0 < k t :=
    fun t ht => hk.trans_le (hm (left_mem_Icc.mpr hx.le) ht ht.1)
  refine ⟨hpos z (right_mem_Icc.mpr hx.le), ?_⟩
  have hinv : ContinuousOn (fun t => (k t)⁻¹) (Icc x z) :=
    hc.inv₀ (fun t ht => (hpos t ht).ne')
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope (fun t => (k t)⁻¹)
    (fun t => -v t / (k t) ^ 2) hx hinv
    (fun t ht => (hd t ht).inv (hpos t (Ioo_subset_Icc_self ht)).ne')
  have hkt := hpos t (Ioo_subset_Icc_self ht)
  have hbound : -v t / (k t) ^ 2 ≤ -1 / w := by
    rw [div_le_div_iff₀ (by positivity) hw]
    linarith only [(div_le_iff₀ hw).mp (hv t ht)]
  rw [heq] at hbound
  exact (div_le_iff₀ (sub_pos.mpr hx)).mp hbound

theorem resolvent_shift {k v : ℝ → ℝ} (hw : 0 < w) (hq : 0 < q)
    (hc : ContinuousOn k (Icc (z - 256 * w * q) z))
    (hd : ∀ t ∈ Ioo (z - 256 * w * q) z, HasDerivAt k (v t) t)
    (hv : ∀ t ∈ Ioo (z - 256 * w * q) z, (k t) ^ 2 / w ≤ v t)
    (hz : k z ≤ 1) : k (z - 256 * w * q) ≤ 1 / (1 + 256 * q) := by
  by_cases h : 0 < k (z - 256 * w * q)
  · obtain ⟨hzp, hs⟩ := reciprocal_slope hw (sub_lt_self z (by positivity)) hc hd hv h
    rw [show -1 / w * (z - (z - 256 * w * q)) = -256 * q by field_simp; ring] at hs
    have hz1 : 1 ≤ (k z)⁻¹ := by
      rw [← one_div, le_div_iff₀ hzp, one_mul]
      exact hz
    have hfinal : 1 + 256 * q ≤ 1 / k (z - 256 * w * q) := by
      rw [one_div]
      linarith
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (le_div_iff₀ h).mp hfinal
  · exact (not_lt.mp h).trans (by positivity)

theorem denominator_error (hq : 0 ≤ q) (hs : q ≤ 1 / 256) :
    14 * q + 3 * (4 * q) * (2 + 4 * q) ≤ 64 * q := by
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hs)]

theorem margin (hq : 0 ≤ q) (hs : q ≤ 1 / 256) :
    1 / (1 + 256 * q) + 64 * q ≤ 1 := by
  rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hs)]

theorem perturbed_compression {k v : ℝ → ℝ} {r : ℝ}
    (hw : 0 < w) (hq : 0 < q) (hs : q ≤ 1 / 256)
    (hc : ContinuousOn k (Icc (z - 256 * w * q) z))
    (hd : ∀ t ∈ Ioo (z - 256 * w * q) z, HasDerivAt k (v t) t)
    (hv : ∀ t ∈ Ioo (z - 256 * w * q) z, (k t) ^ 2 / w ≤ v t)
    (hz : k z ≤ 1)
    (herr : r ≤ k (z - 256 * w * q) + 64 * q) :
    r ≤ 1 :=
  herr.trans ((add_le_add (resolvent_shift hw hq hc hd hv hz)
    (le_refl _)).trans (margin hq.le hs))

end Resolvent

section Accumulation

variable {q L w : ℝ}

theorem initial_threshold (hL : 1000 ≤ L) (hw : 1 / (2 * L) ≤ w) :
    (202 / 100 : ℝ) / L ^ 2 ≤ w / 2 := by
  have hp : 0 < L := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_right hw (by norm_num : (0 : ℝ) ≤ 2))
  field_simp
  linarith

theorem sum_loss {ι : Type*} (s : Finset ι) (weights : ι → ℝ)
    (hL : 0 < L) (hq : 0 ≤ q)
    (hw : ∀ e ∈ s, weights e ≤ 2) (hn : (s.card : ℝ) ≤ 4 * L ^ 4)
    (hp : q * L ^ 6 ≤ 1 / 262144) :
    (∑ e ∈ s, 256 * weights e * q) ≤ 1 / (128 * L ^ 2) := by
  calc
    _ ≤ ∑ _e ∈ s, 512 * q := by
      refine sum_le_sum fun e he => mul_le_mul_of_nonneg_right ?_ hq
      linarith only [hw e he]
    _ = (s.card : ℝ) * (512 * q) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 4 * L ^ 4 * (512 * q) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hp]

theorem final_margin : (2 : ℝ) < (202 / 100 - 1 / 128) * (199 / 200) := by
  norm_num

theorem corrected_gap {u : ℝ} (hL : 0 < L)
    (hu : (202 / 100 : ℝ) / L ^ 2 - 1 / (128 * L ^ 2) ≤ u) :
    2 / L ^ 2 < u * (199 / 200) := by
  calc
    _ < (202 / 100 - 1 / 128) * (199 / 200) / L ^ 2 :=
      div_lt_div_of_pos_right final_margin (by positivity)
    _ = (202 / 100 / L ^ 2 - 1 / (128 * L ^ 2)) * (199 / 200) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (by norm_num)

/-- A scalar budget carried through every edge in the replacement order. -/
theorem accumulated_gap (N : ℕ) (weights a : ℕ → ℝ) (hL : 0 < L) (hq : 0 ≤ q)
    (hw : ∀ i < N, weights i ≤ 2) (hn : (N : ℝ) ≤ 4 * L ^ 4)
    (hp : q * L ^ 6 ≤ 1 / 262144)
    (hstart : (202 / 100 : ℝ) / L ^ 2 ≤ a 0)
    (hstep : ∀ i < N, a i - 256 * weights i * q ≤ a (i + 1)) :
    2 / L ^ 2 < a N * (199 / 200) := by
  have hloss := sum_loss (range N) weights hL hq
    (fun i hi => hw i (mem_range.mp hi)) (by simpa using hn) hp
  have htel : (∑ i ∈ range N, (a (i + 1) - a i)) ≥
      ∑ i ∈ range N, -(256 * weights i * q) := by
    exact sum_le_sum fun i hi => by linarith only [hstep i (mem_range.mp hi)]
  rw [sum_range_sub, sum_neg_distrib] at htel
  exact corrected_gap hL (by linarith only [hloss, htel, hstart])

/-- Every unspent threshold lies in the admissible resolvent interval. -/
theorem prefix_admissible {ι : Type*} (s : Finset ι) (weights : ι → ℝ)
    (hL : 1000 ≤ L) (hq : 0 ≤ q)
    (hw : ∀ e ∈ s, 0 ≤ weights e ∧ weights e ≤ 2) (hn : (s.card : ℝ) ≤ 4 * L ^ 4)
    (hp : q * L ^ 6 ≤ 1 / 262144) (hnext : 1 / (2 * L) ≤ w) :
    (202 / 100 / L ^ 2 - ∑ e ∈ s, 256 * weights e * q) ∈ Ioc (0 : ℝ) (w / 2) := by
  have hpos : 0 < L := by linarith
  have hloss := sum_loss s weights hpos hq (fun e he => (hw e he).2) hn hp
  constructor
  · apply sub_pos.mpr
    apply hloss.trans_lt
    field_simp
    norm_num
  · refine (sub_le_self _ (sum_nonneg fun e he => ?_)).trans (initial_threshold hL hnext)
    exact mul_nonneg (mul_nonneg (by norm_num) (hw e he).1) hq

end Accumulation
end UnifiedTheory.Audit.WilsonPatchDiscretization
