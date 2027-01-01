import Mathlib

/-! A finite probability-space form of the two-cover comparison in
SparseWilsonWallCyclesAndPhysicalSewingPurity.txt. The path-integral
identification of the kernels and the lattice estimates are analytic. -/

namespace WilsonWallTwoCoverComparison

private theorem large_diagonal {h H u v : ℝ} (hh : 0 ≤ h) (hH : 0 ≤ H)
    (hH' : H ≤ 1) (hu : 2 < u) (hv : 0 ≤ v) (hbound : h^2 ≤ u*v) :
    (h-H)^2 ≤ 2*|u-1| *(1+v) := by
  rw [abs_of_nonneg (by linarith : 0 ≤ u-1)]
  nlinarith [mul_nonneg hh hH, mul_nonneg (sub_nonneg.mpr hu.le) hv,
    mul_nonneg hH (sub_nonneg.mpr hH')]

/-- An estimate at a single measured label and a single pair of endpoints.
The two final terms pay for atypically large endpoint diagonals. -/
theorem kernel_comparison {h H u v t : ℝ}
    (hh : 0 ≤ h) (hH : 0 ≤ H) (hH' : H ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hbound : h^2 ≤ u*v) (ht : 0 < t) :
    (h-H)^2 ≤ (if H < t then 2*h+H else 0) + (2/t)*H*|h-H|
      + 2*|u-1| *(1+v) + 2*|v-1| *(1+u) := by
  have hsmall : 0 ≤ (if H < t then 2*h+H else 0) := by
    split <;> positivity
  have hlarge : 0 ≤ (2/t)*H*|h-H| := by positivity
  have heu : 0 ≤ 2*|u-1| *(1+v) := by positivity
  have hev : 0 ≤ 2*|v-1| *(1+u) := by positivity
  by_cases hub : 2 < u
  · linarith [large_diagonal hh hH hH' hub hv hbound]
  by_cases hvb : 2 < v
  · have hs : h^2 ≤ v*u := by simpa [mul_comm] using hbound
    linarith [large_diagonal hh hH hH' hvb hu hs]
  have h2 : h ≤ 2 := by
    have := mul_le_mul (le_of_not_gt hub) (le_of_not_gt hvb) hv
      (by norm_num : (0:ℝ) ≤ 2)
    nlinarith
  by_cases hcut : H < t
  · rw [if_pos hcut]
    nlinarith [mul_nonneg hh (sub_nonneg.mpr h2), mul_nonneg hh hH,
      mul_nonneg hH (sub_nonneg.mpr hH')]
  · rw [if_neg hcut]
    have habs : |h-H| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hcoeff : 2 ≤ (2/t)*H := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht]
      linarith [le_of_not_gt hcut]
    have := mul_le_mul_of_nonneg_right (habs.trans hcoeff) (abs_nonneg (h-H))
    rw [← sq, sq_abs] at this
    linarith

private def avg {ι : Type*} [Fintype ι] (p f : ι → ℝ) : ℝ :=
  ∑ i, p i * f i

private theorem avg_add {ι : Type*} [Fintype ι] (p f g : ι → ℝ) :
    avg p (fun i => f i + g i) = avg p f + avg p g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

private theorem avg_scale {ι : Type*} [Fintype ι] (p f : ι → ℝ) (c : ℝ) :
    avg p (fun i => c*f i) = c*avg p f := by
  simp [avg, Finset.mul_sum, mul_left_comm]

private theorem avg_const {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∑ i, p i = 1)
    (c : ℝ) : avg p (fun _ => c) = c := by
  simp [avg, ← Finset.sum_mul, hp]

private theorem avg_le {ι : Type*} [Fintype ι] {p f g : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, f i ≤ g i) : avg p f ≤ avg p g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

/-- Average over the observed label, with the two endpoints fixed. This
removes the small-overlap term by the exact conditional-mean identity. -/
theorem conditional_comparison {ι : Type*} [Fintype ι]
    (p h u v : ι → ℝ) (H t : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hh : ∀ i, 0 ≤ h i)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hH : 0 ≤ H) (hH' : H ≤ 1) (ht : 0 < t)
    (hbound : ∀ i, (h i)^2 ≤ u i*v i)
    (hmean : ∑ i, p i*h i = H) :
    (∑ i, p i*(h i-H)^2) ≤ 3*t
      + (2/t)*H*(∑ i, p i*|h i-H|)
      + (∑ i, p i*(2*|u i-1| *(1+v i)))
      + (∑ i, p i*(2*|v i-1| *(1+u i))) := by
  have hs : avg p (fun i => if H < t then 2*h i+H else 0) ≤ 3*t := by
    by_cases hc : H < t
    · simp only [if_pos hc, avg_add, avg_scale, avg_const hp1]
      change 2*(∑ i, p i*h i)+H ≤ 3*t
      linarith
    · simp only [if_neg hc, avg_const hp1]
      positivity
  have hsum := avg_le hp (fun i => kernel_comparison (hh i) hH hH'
    (hu i) (hv i) (hbound i) ht)
  simp only [avg_add, avg_scale] at hsum
  change avg p (fun i => (h i-H)^2) ≤ 3*t
    + (2/t)*H*avg p (fun i => |h i-H|)
    + avg p (fun i => 2*|u i-1| *(1+v i))
    + avg p (fun i => 2*|v i-1| *(1+u i))
  linarith

private theorem avg_swap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (m : κ → ℝ) (f : ι → κ → ℝ) :
    avg p (fun i => avg m (f i)) = avg m (fun z => avg p (fun i => f i z)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

private theorem diagonal_budget {κ : Type*} [Fintype κ]
    (m g : κ → ℝ) (hm : ∑ z, m z = 1) (hg : avg m g = 1) :
    avg m (fun z => avg m (fun z' => 2*|g z-1| * (1+g z'))) =
      4*avg m (fun z => |g z-1|) := by
  simp_rw [avg_scale, avg_add, avg_const hm, hg]
  have h (z : κ) : 2*|g z-1| * (1+1) = 4*|g z-1| := by ring
  simp_rw [h, avg_scale]

/-- Full finite two-cover estimate, with the threshold left free.
The measures p and m are respectively the mark and endpoint laws.
The hypotheses on h and g follow from positivity and the diagonals
of conditional density operators in the Wilson experiment. -/
theorem two_cover_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (m : κ → ℝ) (H : κ → κ → ℝ)
    (h : ι → κ → κ → ℝ) (g : ι → κ → ℝ) (t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∀ z, 0 ≤ m z)
    (hp1 : ∑ i, p i = 1) (hm1 : ∑ z, m z = 1)
    (hh : ∀ i z z', 0 ≤ h i z z') (hg : ∀ i z, 0 ≤ g i z)
    (hH : ∀ z z', 0 ≤ H z z') (hH' : ∀ z z', H z z' ≤ 1)
    (hbound : ∀ i z z', (h i z z')^2 ≤ g i z*g i z')
    (hmean : ∀ z z', ∑ i, p i*h i z z' = H z z')
    (hdiag : ∀ i, ∑ z, m z*g i z = 1) (ht : 0 < t) :
    (∑ z, m z*(∑ z', m z'*(∑ i, p i*(h i z z'-H z z')^2))) ≤
      3*t + (2/t)*(∑ z, m z*(∑ z', m z'*(H z z'*
        (∑ i, p i*|h i z z'-H z z'|)))) +
      8*(∑ i, p i*(∑ z, m z*|g i z-1|)) := by
  let D (z v : κ) := avg p (fun i => 2*|g i z-1| * (1+g i v))
  let L (z v : κ) := H z v*avg p (fun i => |h i z v-H z v|)
  let e := avg p (fun i => avg m (fun z => |g i z-1|))
  have hD : avg m (fun z => avg m (D z)) = 4*e := by
    have hs (z : κ) : avg m (D z) =
        avg p (fun i => avg m (fun v => 2*|g i z-1| * (1+g i v))) :=
      (avg_swap p m (fun i v => 2*|g i z-1| * (1+g i v))).symm
    simp_rw [hs]
    rw [← avg_swap]
    simp_rw [diagonal_budget m _ hm1 (hdiag _), avg_scale]
    rfl
  have hD' : avg m (fun z => avg m (fun v => D v z)) = 4*e :=
    (avg_swap m m D).symm.trans hD
  have hpoint (z v : κ) : avg p (fun i => (h i z v-H z v)^2) ≤
      3*t + (2/t)*L z v + D z v + D v z := by
    simpa only [avg, L, D, mul_assoc] using conditional_comparison p
      (fun i => h i z v) (fun i => g i z) (fun i => g i v) (H z v) t
      hp hp1 (fun i => hh i z v) (fun i => hg i z) (fun i => hg i v)
      (hH z v) (hH' z v) ht (fun i => hbound i z v) (hmean z v)
  have htogether := avg_le hm (fun z => avg_le hm (hpoint z))
  simp only [avg_add, avg_scale, avg_const hm1, hD, hD'] at htogether
  change avg m (fun z => avg m (fun v => avg p (fun i => (h i z v-H z v)^2))) ≤
    3*t + (2/t)*avg m (fun z => avg m (L z)) + 8*e
  linarith

#print axioms kernel_comparison
#print axioms conditional_comparison
#print axioms two_cover_bound

end WilsonWallTwoCoverComparison
