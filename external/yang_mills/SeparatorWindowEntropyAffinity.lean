import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! Conditional entropy and Hellinger affinity for finite separator records. -/

namespace SeparatorWindowEntropyAffinity

open Finset Real

private theorem weightedLog {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1) (hx : ∀ i, 0 < x i) :
    ∑ i, w i * log (x i) ≤ log (∑ i, w i * x i) := by
  simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := w) (p := x) (fun i _ => hw i) hprob (fun i _ => hx i)

/-- For the probability `q i * a i`, Jensen applied to `1 / sqrt (a i)`
controls its relative entropy to the original law by its affinity. -/
theorem relativeEntropy_affinity {ι : Type*} [Fintype ι] (q a : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (ha : ∀ i, 0 < a i) (hunit : ∑ i, q i * a i = 1) :
    -(∑ i, q i * a i * log (a i)) ≤ 2 * log (∑ i, q i * sqrt (a i)) := by
  have h := weightedLog (fun i => q i * a i) (fun i => (sqrt (a i))⁻¹)
    (fun i => mul_nonneg (hq i) (ha i).le) hunit (fun i => inv_pos.mpr (sqrt_pos.2 (ha i)))
  have hprod (i : ι) : q i * a i * (sqrt (a i))⁻¹ = q i * sqrt (a i) := by
    have hs := sqrt_pos.2 (ha i)
    field_simp
    rw [sq_sqrt (ha i).le]
  simp only [hprod, log_inv, log_sqrt (le_of_lt (ha _))] at h
  have hsum : ∑ i, q i * a i * -(log (a i) / 2) = -(∑ i, q i * a i * log (a i)) / 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply sum_congr rfl
    intro i _
    ring
  rw [hsum] at h
  linarith

/-- Two applications of weighted logarithmic Jensen for a family of conditional
likelihood ratios `a z i` and tilted output probabilities `w z`. -/
theorem conditionalEntropy_affinity {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (w : κ → ℝ) (q a : κ → ι → ℝ) (hw : ∀ z, 0 ≤ w z) (hwunit : ∑ z, w z = 1)
    (hq : ∀ z i, 0 < q z i) (ha : ∀ z i, 0 < a z i)
    (hunit : ∀ z, ∑ i, q z i * a z i = 1) :
    exp (-(∑ z, w z * ∑ i, q z i * a z i * log (a z i))) ≤
      ∑ z, w z * (∑ i, q z i * sqrt (a z i)) ^ 2 := by
  let aff z := ∑ i, q z i * sqrt (a z i)
  have hpos z : 0 < aff z := by
    exact sum_pos (fun i _ => mul_pos (hq z i) (sqrt_pos.2 (ha z i))) univ_nonempty
  have hrow z : -(∑ i, q z i * a z i * log (a z i)) ≤ log (aff z ^ 2) := by
    rw [log_pow]
    simpa [aff] using relativeEntropy_affinity (q z) (a z) (fun i => (hq z i).le) (ha z) (hunit z)
  have hav := Finset.sum_le_sum (s := Finset.univ)
    (fun z _ => mul_le_mul_of_nonneg_left (hrow z) (hw z))
  simp only [mul_neg, Finset.sum_neg_distrib] at hav
  have hlog := weightedLog w (fun z => aff z ^ 2) hw hwunit (fun z => sq_pos_of_pos (hpos z))
  have htotal : 0 < ∑ z, w z * aff z ^ 2 := by
    by_contra! h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun z (_ : z ∈ Finset.univ) =>
      mul_nonneg (hw z) (sq_nonneg (aff z)))).mp (le_antisymm h (sum_nonneg (fun z _ =>
        mul_nonneg (hw z) (sq_nonneg (aff z)))))
    have hz z : w z = 0 := (mul_eq_zero.mp (hall z (mem_univ z))).resolve_right
      (pow_ne_zero _ (hpos z).ne')
    simp [hz] at hwunit
  exact (exp_le_exp.mpr (hav.trans hlog)).trans_eq (exp_log htotal)

/-- For a finite backward kernel `q`, the entropy loss upon replacing `u` by
its row mean bounds the squared norm of the row means of `sqrt u`.
The result uses only positivity and normalization of the tilted joint mass.
Taking `v` stationary and `q` Markov recovers the entropy loss between input
and output in the separator-window calculation. -/
theorem entropyLoss_rowAffinity {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (v : κ → ℝ) (q : κ → ι → ℝ) (u : ι → ℝ)
    (hv : ∀ z, 0 ≤ v z) (hq : ∀ z i, 0 < q z i) (hu : ∀ i, 0 < u i)
    (hmass : ∑ z, v z * (∑ i, q z i * u i) = 1) :
    exp ((∑ z, v z * (∑ i, q z i * u i) * log (∑ i, q z i * u i)) -
      ∑ z, v z * ∑ i, q z i * u i * log (u i)) ≤
      ∑ z, v z * (∑ i, q z i * sqrt (u i)) ^ 2 := by
  let s z := ∑ i, q z i * u i
  have hs z : 0 < s z := sum_pos (fun i _ => mul_pos (hq z i) (hu i)) univ_nonempty
  have htilt z : ∑ i, q z i * (u i / s z) = 1 := by
    calc
      _ = (∑ i, q z i * u i) / s z := by simp only [Finset.sum_div, mul_div_assoc]
      _ = 1 := div_self (hs z).ne'
  have entropy z : s z * (∑ i, q z i * (u i / s z) * log (u i / s z)) =
      (∑ i, q z i * u i * log (u i)) - s z * log (s z) := by
    calc
      _ = ∑ i, (q z i * u i * log (u i) - q z i * u i * log (s z)) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        rw [log_div (hu i).ne' (hs z).ne']
        field_simp [(hs z).ne']
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have entropyRow z : v z * s z * (∑ i, q z i * (u i / s z) * log (u i / s z)) =
      v z * (∑ i, q z i * u i * log (u i)) - v z * s z * log (s z) := by
    rw [mul_assoc, entropy]
    ring
  have aff z : (∑ i, q z i * sqrt (u i / s z)) =
      (∑ i, q z i * sqrt (u i)) / sqrt (s z) := by
    simp only [sqrt_div (hu _).le, Finset.sum_div, mul_div_assoc]
  have affRow z : v z * s z * (∑ i, q z i * sqrt (u i / s z)) ^ 2 =
      v z * (∑ i, q z i * sqrt (u i)) ^ 2 := by
    rw [aff, div_pow, sq_sqrt (hs z).le]
    field_simp [(hs z).ne']
  have h := conditionalEntropy_affinity (fun z => v z * s z) q (fun z i => u i / s z)
    (fun z => mul_nonneg (hv z) (hs z).le) hmass hq (fun z i => div_pos (hu i) (hs z)) htilt
  simp only [affRow, entropyRow, Finset.sum_sub_distrib, neg_sub] at h
  exact h

/-- Input-output form with marginal `μ i = ∑ z, v z * q z i`.
Specialize input and output to the stationary product of the two cut spaces
and take the tensor-square backward transition as `q`. -/
theorem entropyLoss_inputOutput {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (μ : ι → ℝ) (v : κ → ℝ) (q : κ → ι → ℝ) (u : ι → ℝ)
    (hv : ∀ z, 0 ≤ v z) (hq : ∀ z i, 0 < q z i) (hu : ∀ i, 0 < u i)
    (hmarg : ∀ i, ∑ z, v z * q z i = μ i) (hmass : ∑ i, μ i * u i = 1) :
    exp ((∑ z, v z * (∑ i, q z i * u i) * log (∑ i, q z i * u i)) -
      ∑ i, μ i * u i * log (u i)) ≤ ∑ z, v z * (∑ i, q z i * sqrt (u i)) ^ 2 := by
  have transport (f : ι → ℝ) : (∑ z, v z * ∑ i, q z i * f i) = ∑ i, μ i * f i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    simpa only [Finset.sum_mul, mul_assoc] using congrArg (fun r : ℝ => r * f i) (hmarg i)
  have h := entropyLoss_rowAffinity v q u hv hq hu ((transport u).trans hmass)
  have hent : (∑ z, v z * ∑ i, q z i * u i * log (u i)) = ∑ i, μ i * u i * log (u i) := by
    simpa only [mul_assoc] using transport (fun i => u i * log (u i))
  rwa [hent] at h

#print axioms relativeEntropy_affinity
#print axioms conditionalEntropy_affinity
#print axioms entropyLoss_rowAffinity
#print axioms entropyLoss_inputOutput

end SeparatorWindowEntropyAffinity
