import Mathlib

/-! A finite spectral bound for a marked Wilson quarter. The entries of
`w` are nonnegative squared source amplitudes restricted to an upward
energy window. Both marginal norm budgets come from the same quarter.
The temperature increment `s` can be a single fine tick. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonShortThermalCurvature

open scoped BigOperators

/-- Three cover partitions form one Gibbs variance. Taking
`q i = exp(-P E_i)` and `x i = exp(-s E_i)` gives periods P, P+s, P+2s. -/
theorem partition_tilt_variance {ι : Type*} [Fintype ι] (q x : ι → ℝ)
    (hZ : (∑ i, q i) ≠ 0) (hW : (∑ i, q i * x i) ≠ 0) :
    let Z := ∑ i, q i
    let W := ∑ i, q i * x i
    (∑ i, (q i / Z) * (1 - Z / W * x i) ^ 2) =
      Z * (∑ i, q i * x i ^ 2) / W ^ 2 - 1 := by
  intro Z W
  have hz : Z ≠ 0 := hZ
  have hw : W ≠ 0 := hW
  have hterm (i : ι) : q i / Z * (1 - Z / W * x i) ^ 2 =
      Z⁻¹ * q i - (2 / W) * (q i * x i) + (Z / W ^ 2) * (q i * x i ^ 2) := by
    field_simp
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change Z⁻¹ * Z - (2 / W) * W + (Z / W ^ 2) * _ = _
  field_simp
  ring

theorem relative_weight_separation {r u v d : ℝ}
    (hd : 0 ≤ d) (hdr : d ≤ r) (hr : r ≤ 1) (hu : u = d * v) :
    1 - r ≤ |1 - u| + |1 - v| := by
  have h : 1 - d = (1 - u) + d * (v - 1) := by rw [hu]; ring
  calc
    1 - r ≤ 1 - d := by linarith
    _ = (1 - u) + d * (v - 1) := h
    _ ≤ |1 - u| + d * |v - 1| := add_le_add (le_abs_self _)
      (mul_le_mul_of_nonneg_left (le_abs_self _) hd)
    _ ≤ |1 - u| + |1 - v| := by
      rw [abs_sub_comm v 1]
      exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) (hdr.trans hr)) _

/-- The explicit curvature of one oscillator with geometric Boltzmann weights.
At spacing omega one takes x=exp(-P omega), h=exp(-s omega). -/
theorem oscillator_curvature (x h : ℝ) (hx : 1 - x ≠ 0)
    (hxh : 1 - x * h ^ 2 ≠ 0) :
    (1 - x * h) ^ 2 / ((1 - x) * (1 - x * h ^ 2)) - 1 =
      x * (1 - h) ^ 2 / ((1 - x) * (1 - x * h ^ 2)) := by
  field_simp
  ring

/-- At Gibbs time P choose root weight exp(-P E/2)/sqrt(Z(P)) and
tilt exp(-s E)/(Z(P+s)/Z(P)). The last square root is then sqrt(V_s).
The statement allows arbitrary positive normalizers to expose the algebra. -/
theorem marked_window_le_tilt_fluctuation {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (w : ι → ι → ℝ) (P s α b k z M : ℝ)
    (hP : 0 ≤ P) (hs : 0 ≤ s) (hα : 0 ≤ α) (hz : 0 < z)
    (hw : ∀ j i, 0 ≤ w j i)
    (hband : ∀ j i, w j i ≠ 0 → α ≤ E i - E j ∧ E i - E j ≤ b)
    (hrow : Real.sqrt (∑ j, (∑ i, w j i) ^ 2) ≤ M)
    (hcol : Real.sqrt (∑ i, (∑ j, w j i) ^ 2) ≤ M) :
    let root := fun i => Real.exp (-P * E i / 2) / z
    let tilt := fun i => Real.exp (-s * E i) / k
    (1 - Real.exp (-s * α)) * (∑ j, ∑ i, root j * w j i) ≤
      (1 + Real.exp (P * b / 2)) * M *
        Real.sqrt (∑ i, (root i * (1 - tilt i)) ^ 2) := by
  classical
  intro root tilt
  let L := Real.exp (P * b / 2)
  let A := fun i => root i * |1 - tilt i|
  have hL : 0 ≤ L := (Real.exp_pos _).le
  have hpair (j i : ι) : (1 - Real.exp (-s * α)) * (root j * w j i) ≤
      A j * w j i + L * (A i * w j i) := by
    by_cases hh : w j i = 0
    · simp [hh]
    obtain ⟨hlo, hhi⟩ := hband j i hh
    let d := Real.exp (-s * (E i - E j))
    have hid : tilt i = d * tilt j := by
      dsimp [tilt, d]
      rw [← mul_div_assoc, ← Real.exp_add]
      congr 2
      ring
    have hsep := relative_weight_separation (Real.exp_pos _).le
      (r := Real.exp (-s * α)) (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_le_one_iff.mpr (by nlinarith)) hid
    have hroot : root j ≤ L * root i := by
      dsimp [root, L]
      rw [← mul_div_assoc, ← Real.exp_add]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hz.le
    have hr : 0 ≤ root j := div_nonneg (Real.exp_pos _).le hz.le
    calc
      _ ≤ (|1 - tilt i| + |1 - tilt j|) * (root j * w j i) :=
        mul_le_mul_of_nonneg_right hsep (mul_nonneg hr (hw j i))
      _ = A j * w j i + root j * (|1 - tilt i| * w j i) := by dsimp [A]; ring
      _ ≤ A j * w j i + (L * root i) * (|1 - tilt i| * w j i) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hroot
          (mul_nonneg (abs_nonneg _) (hw j i))) _
      _ = _ := by dsimp [A]; ring
  have hcs (v : ι → ℝ) (hv : Real.sqrt (∑ i, v i ^ 2) ≤ M) :
      (∑ i, A i * v i) ≤ Real.sqrt (∑ i, A i ^ 2) * M :=
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ A v).trans
      (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun j _ => Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => hpair j i))
  have hcolsum : (∑ j, ∑ i, L * (A i * w j i)) = L * ∑ i, A i * (∑ j, w j i) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hasq (i : ι) : A i ^ 2 = (root i * (1 - tilt i)) ^ 2 := by
    simp [A, mul_pow, sq_abs]
  calc
    _ ≤ (∑ j, A j * (∑ i, w j i)) + L * ∑ i, A i * (∑ j, w j i) := by
      rw [← hcolsum]
      simpa only [Finset.sum_add_distrib, Finset.mul_sum] using hsum
    _ ≤ Real.sqrt (∑ i, A i ^ 2) * M + L * (Real.sqrt (∑ i, A i ^ 2) * M) :=
      add_le_add (hcs _ hrow) (mul_le_mul_of_nonneg_left (hcs _ hcol) hL)
    _ = _ := by simp only [hasq, L]; ring

end UnifiedTheory.Clay.YangMills.WilsonShortThermalCurvature
