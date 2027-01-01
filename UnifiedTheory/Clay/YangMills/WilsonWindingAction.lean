/-
The exact scalar strip inequality used in section 1 of
external/yang_mills/WilsonWindingBridgesAndPinnedPhysicalTransfer.txt.
This proves the action estimate for principal angles; it does not assert a
uniform estimate for the integrated physical Wilson transfer.
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonWindingAction

noncomputable section

open scoped BigOperators

/-- Two nonnegative angles of total at most pi lower their Wilson price when averaged. -/
theorem pair_averaging (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≤ Real.pi) :
    2 * (1 - Real.cos ((x + y) / 2)) ≤
      (1 - Real.cos x) + (1 - Real.cos y) := by
  have hc : 0 ≤ Real.cos ((x + y) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hd := Real.cos_le_one ((x - y) / 2)
  have he := Real.cos_add_cos x y
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hd)]

private def averagePair {ι : Type*} [DecidableEq ι]
    (a : ι → ℝ) (i j k : ι) : ℝ :=
  if k = i then (a i + a j) / 2 else
    if k = j then (a i + a j) / 2 else a k

private theorem sum_averagePair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (i j : ι) (hij : i ≠ j) (f : ℝ → ℝ) :
    (∑ k, f (averagePair a i j k)) =
      (∑ k, f (a k)) + 2 * f ((a i + a j) / 2) - f (a i) - f (a j) := by
  have hp (k : ι) : f (averagePair a i j k) = f (a k) +
      (if k = i then f ((a i + a j) / 2) - f (a i) else 0) +
      (if k = j then f ((a i + a j) / 2) - f (a j) else 0) := by
    by_cases hki : k = i
    · subst k
      simp [averagePair, hij]
    · by_cases hkj : k = j
      · subst k
        simp [averagePair, hij.symm]
      · simp [averagePair, hki, hkj]
  calc
    _ = ∑ k, (f (a k) +
        (if k = i then f ((a i + a j) / 2) - f (a i) else 0) +
        (if k = j then f ((a i + a j) / 2) - f (a j) else 0)) :=
      Finset.sum_congr rfl (fun k _ => hp k)
    _ = _ := by simp only [Finset.sum_add_distrib]; simp; ring

private theorem two_le_total {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : ∀ k, 0 ≤ a k) (i j : ι) (hij : i ≠ j) :
    a i + a j ≤ ∑ k, a k := by
  calc
    _ = ∑ k ∈ ({i, j} : Finset ι), a k := by simp [hij]
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg ha

/-- Ordinary cosine Jensen on the interval where cosine is concave. -/
theorem sum_cos_le_on_half_pi {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ Real.pi / 2) :
    (∑ i, Real.cos (a i)) ≤ (N : ℝ) * Real.cos ((∑ i, a i) / N) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hn0 : (N : ℝ) ≠ 0 := ne_of_gt hn
  have hw : (∑ _i : Fin N, (N : ℝ)⁻¹) = 1 := by simp [hn0]
  have hc := strictConcaveOn_cos_Icc.concaveOn.le_map_sum
    (t := Finset.univ) (w := fun _ : Fin N => (N : ℝ)⁻¹) (p := a)
    (fun _ _ => inv_nonneg.mpr hn.le) hw
    (fun i _ => show a i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [(ha i).1, Real.pi_pos], (ha i).2⟩)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hc
  calc
    (∑ i, Real.cos (a i)) =
        (N : ℝ) * ((N : ℝ)⁻¹ * ∑ i, Real.cos (a i)) := by field_simp
    _ ≤ (N : ℝ) * Real.cos ((N : ℝ)⁻¹ * ∑ i, a i) :=
      mul_le_mul_of_nonneg_left hc hn.le
    _ = _ := by congr 2; ring

/-- For total angle at most pi, at most one angle leaves the concavity interval.
A single pair average moves it back, so the full equal-angle bound still holds. -/
theorem sum_cos_le_of_total_le_pi {N : ℕ} (hN : 2 ≤ N) (a : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : (∑ i, a i) ≤ Real.pi) :
    (∑ i, Real.cos (a i)) ≤ (N : ℝ) * Real.cos ((∑ i, a i) / N) := by
  classical
  by_cases hhalf : ∀ i, a i ≤ Real.pi / 2
  · exact sum_cos_le_on_half_pi (by omega) a (fun i => ⟨ha i, hhalf i⟩)
  · push_neg at hhalf
    obtain ⟨i, hi⟩ := hhalf
    have hcard : 1 < Fintype.card (Fin N) := by simpa using (show 1 < N by omega)
    letI : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨j, hji⟩ := exists_ne i
    have hij : i ≠ j := hji.symm
    have hp := (two_le_total a ha i j hij).trans hs
    let b := averagePair a i j
    have hb (k : Fin N) : 0 ≤ b k ∧ b k ≤ Real.pi / 2 := by
      by_cases hki : k = i
      · subst k
        simpa [b, averagePair, hij] using
          (show 0 ≤ (a i + a j) / 2 ∧ (a i + a j) / 2 ≤ Real.pi / 2 from
            ⟨by linarith [ha i, ha j], by linarith⟩)
      · by_cases hkj : k = j
        · subst k
          simpa [b, averagePair, hji] using
            (show 0 ≤ (a i + a j) / 2 ∧ (a i + a j) / 2 ≤ Real.pi / 2 from
              ⟨by linarith [ha i, ha j], by linarith⟩)
        · simp only [b, averagePair, if_neg hki, if_neg hkj]
          have hk := (two_le_total a ha i k (Ne.symm hki)).trans hs
          exact ⟨ha k, by linarith⟩
    have hsum : (∑ k, b k) = ∑ k, a k := by
      dsimp only [b]
      rw [sum_averagePair a i j hij (fun x => x)]
      ring
    have hcos : (∑ k, Real.cos (a k)) ≤ ∑ k, Real.cos (b k) := by
      dsimp only [b]
      rw [sum_averagePair a i j hij Real.cos]
      have h := pair_averaging (a i) (a j) (ha i) (ha j) hp
      linarith
    have hjensen := sum_cos_le_on_half_pi (by omega : 0 < N) b hb
    rw [hsum] at hjensen
    exact hcos.trans hjensen

/-- Exact Wilson strip price for any principal angles whose total is at least d.
This includes N=2 and d=0 or pi; no small-angle assumption is used. -/
theorem strip_action_lower_bound {N : ℕ} (hN : 2 ≤ N)
    (a : Fin N → ℝ) (d : ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ Real.pi)
    (hd : 0 ≤ d ∧ d ≤ Real.pi) (hs : d ≤ ∑ i, a i) :
    (N : ℝ) * (1 - Real.cos (d / N)) ≤ ∑ i, (1 - Real.cos (a i)) := by
  classical
  by_cases hd0 : d = 0
  · subst d
    simp only [zero_div, Real.cos_zero, sub_self, mul_zero]
    exact Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (Real.cos_le_one (a i)))
  · have hdp : 0 < d := lt_of_le_of_ne hd.1 (Ne.symm hd0)
    have hsp : 0 < ∑ i, a i := hdp.trans_le hs
    have hs0 : (∑ i, a i) ≠ 0 := ne_of_gt hsp
    let b : Fin N → ℝ := fun i => (d / ∑ j, a j) * a i
    have hratio : 0 ≤ d / ∑ j, a j := div_nonneg hd.1 hsp.le
    have hratio1 : d / (∑ j, a j) ≤ 1 := (div_le_one hsp).mpr hs
    have hb0 (i : Fin N) : 0 ≤ b i := mul_nonneg hratio (ha i).1
    have hba (i : Fin N) : b i ≤ a i := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio1 (ha i).1
    have hsum : (∑ i, b i) = d := by
      simp only [b, ← Finset.mul_sum]
      field_simp
    have hc := sum_cos_le_of_total_le_pi hN b hb0 (by rw [hsum]; exact hd.2)
    rw [hsum] at hc
    have hcmp : (∑ i, Real.cos (a i)) ≤ ∑ i, Real.cos (b i) :=
      Finset.sum_le_sum (fun i _ =>
        Real.cos_le_cos_of_nonneg_of_le_pi (hb0 i) (ha i).2 (hba i))
    have hbound := hcmp.trans hc
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    nlinarith

end

end UnifiedTheory.Clay.YangMills.WilsonWindingAction
