import Mathlib

/-! Finite spectral weight comparison for a spatial translation on two
different time covers. All eigenvalue multiplicities are retained as separate
indices. No infinite-volume or continuum decay estimate is assumed here. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.ShortCoverMomentumWeights

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def partition (E : ι → ℝ) (t : ℝ) : ℝ := ∑ i, Real.exp (-t * E i)

theorem partition_pos (E : ι → ℝ) (t : ℝ) : 0 < partition E t :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

def prob (E : ι → ℝ) (t : ℝ) (i : ι) : ℝ := Real.exp (-t * E i) / partition E t

theorem sum_prob (E : ι → ℝ) (t : ℝ) : ∑ i, prob E t i = 1 := by
  simp only [prob, ← Finset.sum_div]
  exact div_self (partition_pos E t).ne'

/-- The positive fourth root of the normalized level weight. -/
def quarterWeight (E : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  Real.exp ((-t * E i - Real.log (partition E t)) / 4)

theorem quarterWeight_fourth (E : ι → ℝ) (t : ℝ) (i : ι) :
    quarterWeight E t i ^ 4 = prob E t i := by
  rw [quarterWeight, prob, ← Real.exp_nat_mul]
  push_cast
  rw [show (4 : ℝ) * ((-t * E i - Real.log (partition E t)) / 4) =
      -t * E i - Real.log (partition E t) by ring, Real.exp_sub,
      Real.exp_log (partition_pos E t)]

theorem sqrt_prob_eq (E : ι → ℝ) (t : ℝ) (i : ι) :
    Real.sqrt (prob E t i) = quarterWeight E t i ^ 2 := by
  rw [← quarterWeight_fourth]
  convert Real.sqrt_sq (sq_nonneg (quarterWeight E t i)) using 2
  ring

/-- Fourth root of the ratio of the short and complementary partition
functions to the square of the original partition function. -/
def coverCost (E : ι → ℝ) (P s : ℝ) : ℝ :=
  Real.exp ((Real.log (partition E s) + Real.log (partition E (2 * P - s)) -
    2 * Real.log (partition E P)) / 4)

theorem coverCost_fourth (E : ι → ℝ) (P s : ℝ) :
    coverCost E P s ^ 4 = partition E s * partition E (2 * P - s) / partition E P ^ 2 := by
  rw [coverCost, ← Real.exp_nat_mul]
  push_cast
  rw [show (4 : ℝ) * ((Real.log (partition E s) + Real.log (partition E (2 * P - s)) -
        2 * Real.log (partition E P)) / 4) =
      Real.log (partition E s) + Real.log (partition E (2 * P - s)) -
        2 * Real.log (partition E P) by ring]
  rw [Real.exp_sub, Real.exp_add, Real.exp_log (partition_pos E s),
      Real.exp_log (partition_pos E (2 * P - s)), two_mul (Real.log (partition E P)), Real.exp_add,
      Real.exp_log (partition_pos E P), pow_two]

theorem shortCover_weight_identity (E : ι → ℝ) (P s : ℝ) (j i : ι) :
    Real.sqrt (prob E P j) =
      coverCost E P s * Real.exp (s * (E i - E j) / 4) *
        (quarterWeight E (2 * P - s) j * quarterWeight E s i) := by
  rw [sqrt_prob_eq]
  simp only [quarterWeight, coverCost, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

theorem shortCover_weight_le (E : ι → ℝ) (P s Λ : ℝ) (hs : 0 ≤ s) (j i : ι)
    (hgap : E i - E j ≤ Λ) :
    Real.sqrt (prob E P j) ≤
      (coverCost E P s * Real.exp (s * Λ / 4)) *
        (quarterWeight E (2 * P - s) j * quarterWeight E s i) := by
  rw [shortCover_weight_identity E P s j i]
  have he : Real.exp (s * (E i - E j) / 4) ≤ Real.exp (s * Λ / 4) :=
    Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hgap hs])
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

omit [Nonempty ι] in
private theorem pair_cauchy (a : ι × ι → ℝ) (ha : ∀ p, 0 ≤ a p)
    (r v : ι → ℝ) :
    (∑ p : ι × ι, a p * r p.1 * v p.2) ≤
      Real.sqrt (∑ j, (∑ i, a (j,i)) * r j ^ 2) *
      Real.sqrt (∑ i, (∑ j, a (j,i)) * v i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι × ι))
    (fun p => Real.sqrt (a p) * r p.1) (fun p => Real.sqrt (a p) * v p.2)
  have hprod (p : ι × ι) :
      (Real.sqrt (a p) * r p.1) * (Real.sqrt (a p) * v p.2) = a p * r p.1 * v p.2 := by
    nlinarith only [Real.sq_sqrt (ha p), congrArg (fun z : ℝ => z * r p.1 * v p.2)
      (Real.sq_sqrt (ha p))]
  have hrow : (∑ p : ι × ι, a p * r p.1 ^ 2) = ∑ j, (∑ i, a (j,i)) * r j ^ 2 := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul]
  have hcol : (∑ p : ι × ι, a p * v p.2 ^ 2) = ∑ i, (∑ j, a (j,i)) * v i ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_mul]
  simpa only [hprod, mul_pow, Real.sq_sqrt (ha _), hrow, hcol] using h

/-- Finite weighted short-cover bound for the near endpoint. The entries of
`a` are normalized squared moduli of source matrix elements, masked to the
energy window. The hypotheses are the two row and column norm budgets. -/
theorem shortCover_near_score (E : ι → ℝ) (P s Λ M : ℝ) (hs : 0 ≤ s) (hM : 0 ≤ M)
    (a : ι × ι → ℝ) (v : ι → ℝ) (ha : ∀ p, 0 ≤ a p) (hv : ∀ i, 0 ≤ v i)
    (hw : ∀ p, a p ≠ 0 → E p.2 - E p.1 ≤ Λ)
    (hrow : Real.sqrt (∑ j, (∑ i, a (j,i)) ^ 2) ≤ M)
    (hcol : Real.sqrt (∑ i, (∑ j, a (j,i)) ^ 2) ≤ M) :
    (∑ p : ι × ι, Real.sqrt (prob E P p.1) * (a p * v p.2)) ≤
      (coverCost E P s * Real.exp (s * Λ / 4)) *
        (M * Real.sqrt (Real.sqrt (∑ i, prob E s i * v i ^ 4))) := by
  let C := coverCost E P s * Real.exp (s * Λ / 4)
  let r := quarterWeight E (2 * P - s)
  let u := quarterWeight E s
  have hC : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hstep (p : ι × ι) : Real.sqrt (prob E P p.1) * (a p * v p.2) ≤
      C * (a p * r p.1 * (u p.2 * v p.2)) := by
    by_cases hzero : a p = 0
    · simp [hzero]
    · calc
        _ ≤ (C * (r p.1 * u p.2)) * (a p * v p.2) :=
          mul_le_mul_of_nonneg_right (shortCover_weight_le E P s Λ hs _ _ (hw p hzero))
            (mul_nonneg (ha p) (hv _))
        _ = _ := by ring
  have hr : (∑ j, (∑ i, a (j,i)) * r j ^ 2) ≤ M := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun j => ∑ i, a (j,i)) (fun j => r j ^ 2)
    have hnorm : (∑ j, (r j ^ 2) ^ 2) = 1 := by
      simpa only [r, ← pow_mul, show 2 * 2 = 4 by decide, quarterWeight_fourth]
        using sum_prob E (2 * P - s)
    simpa only [hnorm, Real.sqrt_one, mul_one] using h.trans
      (mul_le_mul_of_nonneg_right hrow (Real.sqrt_nonneg _))
  let B := ∑ i, prob E s i * v i ^ 4
  have hu : (∑ i, (∑ j, a (j,i)) * (u i * v i) ^ 2) ≤ M * Real.sqrt B := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i => ∑ j, a (j,i)) (fun i => (u i * v i) ^ 2)
    have hnorm : (∑ i, ((u i * v i) ^ 2) ^ 2) = B := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← pow_mul, show 2 * 2 = 4 by decide, mul_pow, quarterWeight_fourth]
    simpa only [hnorm] using h.trans
      (mul_le_mul_of_nonneg_right hcol (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ p : ι × ι, C * (a p * r p.1 * (u p.2 * v p.2)) :=
      Finset.sum_le_sum (fun p _ => hstep p)
    _ = C * ∑ p : ι × ι, a p * r p.1 * (u p.2 * v p.2) := (Finset.mul_sum ..).symm
    _ ≤ C * (Real.sqrt M * Real.sqrt (M * Real.sqrt B)) :=
      mul_le_mul_of_nonneg_left ((pair_cauchy a ha r (fun i => u i * v i)).trans
        (mul_le_mul (Real.sqrt_le_sqrt hr) (Real.sqrt_le_sqrt hu)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hC
    _ = _ := by rw [Real.sqrt_mul hM]; nlinarith only
          [congrArg (fun z : ℝ => C * (z * Real.sqrt (Real.sqrt B))) (Real.sq_sqrt hM)]

/-- The remote endpoint is controlled at the original temperature. -/
theorem originalCover_remote_score (E : ι → ℝ) (P M : ℝ)
    (a : ι × ι → ℝ) (v : ι → ℝ)
    (hrow : Real.sqrt (∑ j, (∑ i, a (j,i)) ^ 2) ≤ M) :
    (∑ p : ι × ι, Real.sqrt (prob E P p.1) * (a p * v p.1)) ≤
      M * Real.sqrt (∑ j, prob E P j * v j ^ 2) := by
  have hp (j : ι) : 0 ≤ prob E P j :=
    div_nonneg (Real.exp_pos _).le (partition_pos ..).le
  have hsum : (∑ p : ι × ι, Real.sqrt (prob E P p.1) * (a p * v p.1)) =
      ∑ j, (∑ i, a (j,i)) * (Real.sqrt (prob E P j) * v j) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun j => ∑ i, a (j,i)) (fun j => Real.sqrt (prob E P j) * v j)
  simpa only [mul_pow, Real.sq_sqrt (hp _)] using h.trans
    (mul_le_mul_of_nonneg_right hrow (Real.sqrt_nonneg _))

/-- The interpolation of a nonnegative thermal observable between the two
complementary periods. For a real part of a twist use `v = 1 - Re z`. -/
theorem positive_score_interpolation (E : ι → ℝ) (P s : ℝ)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∑ i, prob E P i * v i) ≤ coverCost E P s ^ 2 *
      (Real.sqrt (∑ i, prob E (2 * P - s) i * v i) *
       Real.sqrt (∑ i, prob E s i * v i)) := by
  have hp (t : ℝ) (i : ι) : 0 ≤ prob E t i :=
    div_nonneg (Real.exp_pos _).le (partition_pos ..).le
  have heq (i : ι) : prob E P i * v i = coverCost E P s ^ 2 *
      (Real.sqrt (prob E (2 * P - s) i * v i) * Real.sqrt (prob E s i * v i)) := by
    have h := congrArg (fun y : ℝ => y ^ 2) (shortCover_weight_identity E P s i i)
    simp only [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one, mul_pow,
      Real.sq_sqrt (hp P i)] at h
    rw [h, Real.sqrt_mul (hp _ _), Real.sqrt_mul (hp _ _), sqrt_prob_eq, sqrt_prob_eq]
    calc
      _ = coverCost E P s ^ 2 * (quarterWeight E (2 * P - s) i ^ 2 *
          quarterWeight E s i ^ 2) * Real.sqrt (v i) ^ 2 := by rw [Real.sq_sqrt (hv i)]
      _ = _ := by ring
  simp_rw [heq]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Real.sum_sqrt_mul_sqrt_le Finset.univ
      (fun i => mul_nonneg (hp _ i) (hv i)) (fun i => mul_nonneg (hp _ i) (hv i)))
    (sq_nonneg _)

def phaseCost (z : ι → ℂ) (i : ι) : ℝ := ‖z i - 1‖ ^ 2

/-- The combined squared-translation score uses only a remote marginal at
the original period and a near marginal at the short period. The inequality
also holds for general complex values; the unit-phase hypothesis is needed
only to replace these moments by a normalized partition deficit. -/
theorem shiftedSource_shortCover (E : ι → ℝ) (P s Λ M : ℝ) (hs : 0 ≤ s) (hM : 0 ≤ M)
    (a : ι × ι → ℝ) (z : ι → ℂ) (ha : ∀ p, 0 ≤ a p)
    (hw : ∀ p, a p ≠ 0 → E p.2 - E p.1 ≤ Λ)
    (hrow : Real.sqrt (∑ j, (∑ i, a (j,i)) ^ 2) ≤ M)
    (hcol : Real.sqrt (∑ i, (∑ j, a (j,i)) ^ 2) ≤ M) :
    (∑ p : ι × ι, Real.sqrt (prob E P p.1) * (a p * ‖z p.2 - z p.1‖ ^ 2)) ≤
      2 * (M * Real.sqrt (∑ j, prob E P j * phaseCost z j ^ 2) +
        (coverCost E P s * Real.exp (s * Λ / 4)) *
          (M * Real.sqrt (Real.sqrt (∑ i, prob E s i * phaseCost z i ^ 4)))) := by
  let v := phaseCost z
  have hv (i : ι) : 0 ≤ v i := sq_nonneg _
  have hdiff (p : ι × ι) : ‖z p.2 - z p.1‖ ^ 2 ≤ 2 * (v p.1 + v p.2) := by
    have ht : ‖z p.2 - z p.1‖ ≤ ‖z p.2 - 1‖ + ‖z p.1 - 1‖ := by
      simpa only [dist_eq_norm, norm_sub_rev (1 : ℂ) (z p.1)] using
        dist_triangle (z p.2) 1 (z p.1)
    change _ ≤ 2 * (‖z p.1 - 1‖ ^ 2 + ‖z p.2 - 1‖ ^ 2)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,
      sq_nonneg (‖z p.1 - 1‖ - ‖z p.2 - 1‖)]
  calc
    _ ≤ ∑ p : ι × ι, 2 * (Real.sqrt (prob E P p.1) * (a p * v p.1) +
          Real.sqrt (prob E P p.1) * (a p * v p.2)) := by
          apply Finset.sum_le_sum
          intro p _
          have ht := mul_le_mul_of_nonneg_left (hdiff p)
            (mul_nonneg (Real.sqrt_nonneg (prob E P p.1)) (ha p))
          linarith only [ht]
    _ = 2 * ((∑ p : ι × ι, Real.sqrt (prob E P p.1) * (a p * v p.1)) +
          ∑ p : ι × ι, Real.sqrt (prob E P p.1) * (a p * v p.2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (originalCover_remote_score E P M a v hrow)
        (shortCover_near_score E P s Λ M hs hM a v ha hv hw hrow hcol)) (by norm_num)

/-- The scalar partition deficit on the short cover, with its complementary
unmarked cover factor. For a unitary spatial translation the mean of the
squared phase chord equals twice the normalized real trace deficit. -/
def shortDeficit (E : ι → ℝ) (P s : ℝ) (z : ι → ℂ) : ℝ :=
  coverCost E P s ^ 4 * (∑ i, prob E s i * phaseCost z i) / 2

def realShiftedPartition (E : ι → ℝ) (t : ℝ) (z : ι → ℂ) : ℝ :=
  ∑ i, Real.exp (-t * E i) * (z i).re

theorem mean_phaseCost (E : ι → ℝ) (t : ℝ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (∑ i, prob E t i * phaseCost z i) =
      2 * (1 - realShiftedPartition E t z / partition E t) := by
  have hphase (i : ι) : phaseCost z i = 2 * (1 - (z i).re) := by
    rw [phaseCost, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq (z i), hz i]
    simp
    ring
  have hmean : (∑ i, prob E t i * (z i).re) = realShiftedPartition E t z / partition E t := by
    rw [realShiftedPartition, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold prob
    ring
  calc
    _ = ∑ i, 2 * (prob E t i - prob E t i * (z i).re) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hphase]
      ring
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_prob, hmean]

theorem shortDeficit_eq_partitions (E : ι → ℝ) (P s : ℝ) (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) :
    shortDeficit E P s z =
      (partition E s - realShiftedPartition E s z) * partition E (2 * P - s) /
        partition E P ^ 2 := by
  rw [shortDeficit, coverCost_fourth, mean_phaseCost E s z hz]
  field_simp [(partition_pos E s).ne', (partition_pos E P).ne']

/-- Explicit finite scalar bound. The last hypothesis is nonnegativity of
the real shifted partition function on the complementary cover. -/
theorem shiftedSource_deficit (E : ι → ℝ) (P s Λ M : ℝ) (hs : 0 ≤ s) (hM : 0 ≤ M)
    (a : ι × ι → ℝ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (ha : ∀ p, 0 ≤ a p)
    (hw : ∀ p, a p ≠ 0 → E p.2 - E p.1 ≤ Λ)
    (hrow : Real.sqrt (∑ j, (∑ i, a (j,i)) ^ 2) ≤ M)
    (hcol : Real.sqrt (∑ i, (∑ j, a (j,i)) ^ 2) ≤ M)
    (hshift : 0 ≤ realShiftedPartition E (2 * P - s) z) :
    (∑ p : ι × ι, Real.sqrt (prob E P p.1) * (a p * ‖z p.2 - z p.1‖ ^ 2)) ≤
      2 * M * (Real.sqrt (8 * Real.sqrt (shortDeficit E P s z)) +
        Real.exp (s * Λ / 4) * Real.sqrt (Real.sqrt (128 * shortDeficit E P s z))) := by
  let C := coverCost E P s
  let v := phaseCost z
  let μ := fun t : ℝ => ∑ i, prob E t i * v i
  let X := shortDeficit E P s z
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hp (t : ℝ) (i : ι) : 0 ≤ prob E t i :=
    div_nonneg (Real.exp_pos _).le (partition_pos ..).le
  have hv (i : ι) : 0 ≤ v i := sq_nonneg _
  have hμ (t : ℝ) : 0 ≤ μ t := Finset.sum_nonneg fun i _ => mul_nonneg (hp t i) (hv i)
  have hX : 0 ≤ X := div_nonneg (mul_nonneg (pow_nonneg hC _) (hμ s)) (by norm_num)
  have hx : X = C ^ 4 * μ s / 2 := rfl
  have hlong : μ (2 * P - s) ≤ 2 := by
    change (∑ i, prob E (2 * P - s) i * phaseCost z i) ≤ 2
    rw [mean_phaseCost E (2 * P - s) z hz]
    linarith [div_nonneg hshift (partition_pos E (2 * P - s)).le]
  have hv4 (i : ι) : v i ≤ 4 := by
    have hd := norm_sub_le (z i) (1 : ℂ)
    rw [hz i, norm_one] at hd
    exact (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans (by norm_num)
  have horig : μ P ≤ 2 * Real.sqrt X := by
    calc
      μ P ≤ C ^ 2 * (Real.sqrt (μ (2 * P - s)) * Real.sqrt (μ s)) :=
        positive_score_interpolation E P s v hv
      _ ≤ C ^ 2 * (Real.sqrt 2 * Real.sqrt (μ s)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlong) (Real.sqrt_nonneg _)) (sq_nonneg _)
      _ = _ := by
        apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
        simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt (hμ s), Real.sq_sqrt hX]
        rw [hx]
        ring
  have hremote : (∑ i, prob E P i * v i ^ 2) ≤ 8 * Real.sqrt X := by
    calc
      _ ≤ ∑ i, 4 * (prob E P i * v i) := Finset.sum_le_sum fun i _ => by
        have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv4 i) (hv i)) (hp P i)
        linarith only [h]
      _ = 4 * μ P := (Finset.mul_sum ..).symm
      _ ≤ _ := by linarith only [horig]
  let B := ∑ i, prob E s i * v i ^ 4
  have hB : C ^ 4 * B ≤ 128 * X := by
    have hfour (i : ι) : v i ^ 4 ≤ 64 * v i := by
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hv i) (hv4 i) 3) (hv i)
      linarith only [h]
    have hsum : B ≤ 64 * μ s := by
      rw [show 64 * μ s = ∑ i, 64 * (prob E s i * v i) from Finset.mul_sum ..]
      exact Finset.sum_le_sum fun i _ => by
        linarith only [mul_le_mul_of_nonneg_left (hfour i) (hp s i)]
    rw [hx]
    linarith only [mul_le_mul_of_nonneg_left hsum (pow_nonneg hC 4)]
  have hnear : C * Real.sqrt (Real.sqrt B) ≤ Real.sqrt (Real.sqrt (128 * X)) := by
    have he : Real.sqrt (Real.sqrt (C ^ 4 * B)) = C * Real.sqrt (Real.sqrt B) := by
      rw [show C ^ 4 = (C ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (sq_nonneg C), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]
    rw [← he]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hB)
  calc
    _ ≤ 2 * (M * Real.sqrt (∑ i, prob E P i * v i ^ 2) +
        (C * Real.exp (s * Λ / 4)) * (M * Real.sqrt (Real.sqrt B))) :=
      shiftedSource_shortCover E P s Λ M hs hM a z ha hw hrow hcol
    _ = 2 * M * (Real.sqrt (∑ i, prob E P i * v i ^ 2) +
        Real.exp (s * Λ / 4) * (C * Real.sqrt (Real.sqrt B))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hremote)
      (mul_le_mul_of_nonneg_left hnear (Real.exp_pos _).le)) (by positivity)


end

#print axioms shiftedSource_deficit
#print axioms shortDeficit_eq_partitions
#print axioms shortCover_weight_identity
#print axioms coverCost_fourth
#print axioms shortCover_weight_le
#print axioms shortCover_near_score
#print axioms originalCover_remote_score
#print axioms positive_score_interpolation
#print axioms shiftedSource_shortCover

end UnifiedTheory.Clay.YangMills.ShortCoverMomentumWeights
