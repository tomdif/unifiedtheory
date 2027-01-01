import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! State-independent finite-cutoff bounds for two adjacent clock windows.
The operator, squeezing and large-mode identifications with a physical clock
are explicit hypotheses. The Hilbert space may include spectator modes. -/

namespace UnifiedTheory.Audit.AdjacentClockMoments

open scoped InnerProductSpace ComplexConjugate BigOperators
open Filter

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The sum of the two excitation probabilities is at least one minus the
cosine of the ground-subspace angle, on every normalized state. -/
theorem projection_probability_floor (K L : Submodule ℂ E)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (ψ : E) (hψ : ‖ψ‖ = 1)
    (r : ℝ) (hr : 0 ≤ r)
    (angle : ∀ x ∈ K, ∀ y ∈ L, (⟪x,y⟫_ℂ).re ≤ r * ‖x‖ * ‖y‖) :
    1-r ≤ (1-‖K.starProjection ψ‖^2) + (1-‖L.starProjection ψ‖^2) := by
  let x := K.starProjection ψ
  let y := L.starProjection ψ
  have hx : (⟪x,ψ⟫_ℂ).re = ‖x‖^2 := K.re_inner_starProjection_eq_normSq ψ
  have hy : (⟪y,ψ⟫_ℂ).re = ‖y‖^2 := L.re_inner_starProjection_eq_normSq ψ
  have ha := angle x (K.starProjection_apply_mem ψ) y (L.starProjection_apply_mem ψ)
  have hc := re_inner_le_norm (𝕜 := ℂ) (x+y) ψ
  change (⟪x+y,ψ⟫_ℂ).re ≤ ‖x+y‖ * ‖ψ‖ at hc
  simp only [inner_add_left, Complex.add_re, hx, hy, hψ, mul_one] at hc
  have hsum : 0 ≤ ‖x‖^2+‖y‖^2 := by positivity
  have hsq := pow_le_pow_left₀ hsum hc 2
  rw [norm_add_sq (𝕜 := ℂ)] at hsq
  change (‖x‖^2 + ‖y‖^2)^2 ≤ ‖x‖^2 + 2*(⟪x,y⟫_ℂ).re + ‖y‖^2 at hsq
  have hupper : (‖x‖^2+‖y‖^2)^2 ≤ (1+r)*(‖x‖^2+‖y‖^2) := by
    nlinarith only [hsq, ha, mul_nonneg hr (sq_nonneg (‖x‖-‖y‖))]
  change 1-r ≤ (1-‖x‖^2) + (1-‖y‖^2)
  by_contra! h
  have hp : 0 < (‖x‖^2+‖y‖^2)-(1+r) := by linarith
  have hs : 0 < ‖x‖^2+‖y‖^2 := by linarith
  nlinarith only [hupper, mul_pos hs hp]

/-- Operator norm form applicable to a two-mode ground line tensored with
an arbitrary environment. The subspaces need not have finite dimension. -/
theorem projection_product_probability_floor (K L : Submodule ℂ E)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (ψ : E) (hψ : ‖ψ‖ = 1)
    (r : ℝ) (h : ‖K.starProjection.comp L.starProjection‖ ≤ r) :
    1-r ≤ (1-‖K.starProjection ψ‖^2) + (1-‖L.starProjection ψ‖^2) := by
  apply projection_probability_floor K L ψ hψ r ((norm_nonneg _).trans h)
  intro x hx y hy
  have hfix : ⟪x,y⟫_ℂ = ⟪x,K.starProjection (L.starProjection y)⟫_ℂ := by
    rw [Submodule.starProjection_eq_self_iff.mpr hy, ← K.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hx]
  rw [hfix]
  have hi := re_inner_le_norm (𝕜 := ℂ) x (K.starProjection (L.starProjection y))
  have hm := (K.starProjection.comp L.starProjection).le_opNorm y
  change ‖K.starProjection (L.starProjection y)‖ ≤ _ at hm
  calc
    _ ≤ ‖x‖*‖K.starProjection (L.starProjection y)‖ := hi
    _ ≤ ‖x‖*(r*‖y‖) := mul_le_mul_of_nonneg_left (hm.trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

end Hilbert

/-- Pseudohyperbolic distance identity for the two complex squeeze parameters. -/
theorem disk_identity (z w : ℂ) :
    ‖1-conj z*w‖^2 - (1-‖z‖^2)*(1-‖w‖^2) = ‖z-w‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- `r` is the modulus of the two-mode vacuum overlap. The hypothesis is
the geometric-series formula multiplied through by its denominator. -/
theorem squeeze_overlap_loss (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : r^2 * ‖1-conj z*w‖^2 = (1-‖z‖^2)*(1-‖w‖^2)) :
    ‖z-w‖^2/8 ≤ 1-r := by
  have hb : ‖1-conj z*w‖ ≤ 2 := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖conj z*w‖ := norm_sub_le _ _
      _ = 1+‖z‖*‖w‖ := by simp
      _ ≤ 2 := by nlinarith only [mul_le_mul hz hw (norm_nonneg _) (by norm_num)]
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hp := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1-r^2 by nlinarith only [hr, hr', mul_nonneg (sub_nonneg.mpr hr') (by linarith : 0 ≤ 1+r)])
  have h0 := disk_identity z w
  nlinarith only [hp, h0, h, sq_nonneg (1-r)]

/-- A weighted partial cubic moment is at least the sum of the individually
weighted excitation indicators. The occupation numbers have been reduced
to binary indicators; this is a pointwise inequality in each window's
own occupation basis, with no commutation assumption between windows. -/
theorem cube_dominates_occupied_gaps {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ a i) : ∑ i ∈ s, (a i)^3 ≤ (∑ i ∈ s, a i)^3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hx0 := h x (Finset.mem_insert_self _ _)
    have h₀ : ∀ i ∈ s, 0 ≤ a i := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hs0 := Finset.sum_nonneg h₀
    have h₁ := ih h₀
    nlinarith only [h₁, mul_nonneg (sq_nonneg (a x)) hs0,
      mul_nonneg hx0 (sq_nonneg (∑ i ∈ s, a i))]

/-- An explicit finite-cutoff expectation inequality in the occupation
basis of one clock. It holds for every collection of nonnegative spectral
weights, including the diagonal weights of an entangled state. -/
theorem cubic_expectation_floor {ι κ : Type*} (modes : Finset ι) (states : Finset κ)
    (gap : ι → ℝ) (weight : κ → ℝ) (occ : κ → ι → ℕ)
    (hg : ∀ i ∈ modes, 0 ≤ gap i) (hw : ∀ k ∈ states, 0 ≤ weight k) :
    (∑ i ∈ modes, gap i ^ 3 * ∑ k ∈ states, if occ k i = 0 then 0 else weight k) ≤
      ∑ k ∈ states, weight k * (∑ i ∈ modes, gap i * (occ k i : ℝ)) ^ 3 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k hk
  calc
    _ ≤ ∑ i ∈ modes, weight k * (gap i * (occ k i : ℝ))^3 := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hki : occ k i = 0
      · simp [hki]
      · simp only [if_neg hki]
        have hn : (1:ℝ) ≤ (occ k i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hki
        have he : gap i ≤ gap i * (occ k i : ℝ) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (hg i hi)
        rw [mul_comm (gap i^3)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg i hi) he 3) (hw k hk)
    _ = weight k * (∑ i ∈ modes, (gap i * (occ k i : ℝ))^3) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (cube_dominates_occupied_gaps modes _
      (fun i hi => mul_nonneg (hg i hi) (Nat.cast_nonneg _))) (hw k hk)

/-- The actual cubic-gap power and inverse fourth-power overlap loss imply
harmonic comparison. `n` is a positive mode label. -/
theorem cubic_harmonic_term (n e d r c b : ℝ) (hn : 0 < n) (hc : 0 < c) (hb : 0 < b)
    (he : c*n ≤ e) (hd : b/n^2 ≤ d) (hgap : d^2/8 ≤ 1-r) :
    c^3*b^2/8 / n ≤ e^3*(1-r) := by
  have he₀ : 0 ≤ c*n := (mul_pos hc hn).le
  have he' : 0 ≤ e := he₀.trans he
  have hpow := pow_le_pow_left₀ he₀ he 3
  have hpow' := pow_le_pow_left₀ (show 0 ≤ b/n^2 by positivity) hd 2
  have h1 : (b/n^2)^2/8 ≤ 1-r := by linarith
  calc
    _ = (c*n)^3 * ((b/n^2)^2/8) := by field_simp
    _ ≤ _ := mul_le_mul hpow h1 (by positivity) (by positivity)

/-- No finite uniform bound on the actual summed cubic moments exists when
their nonnegative per-mode contributions dominate a positive harmonic tail.
Both the spectral moment inequality and its physical applicability are
represented by the hypothesis in the conclusion. -/
theorem no_uniform_cubic_budget (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (c : ℝ) (hc : 0 < c) (h : ∀ᶠ n : ℕ in atTop, c / (n:ℝ) ≤ u n) :
    ¬∃ budget : ℝ, ∀ cutoff : ℕ, (∑ n ∈ Finset.range cutoff, u n) ≤ budget := by
  rintro ⟨budget, hb⟩
  have hs : Summable u := summable_of_sum_range_le hu hb
  have hscaled : Summable (fun n : ℕ => c/(n:ℝ)) := by
    apply hs.of_norm_bounded_eventually_nat
    filter_upwards [h] with n nh
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ c/(n:ℝ) by positivity)] using nh
  apply Real.not_summable_one_div_natCast
  convert hscaled.mul_left c⁻¹ using 1
  funext n
  field_simp

/-- End-to-end infrared-independent obstruction at moment order three.
The given lower bound on the two squeeze parameters is only eventual.
The ground projectors act on the entire physical Hilbert space. The
identification of their product norm with the two-mode overlap (or its
upper bound) is an explicit physical input. -/
theorem no_common_cubic_budget {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K L : ℕ → Submodule ℂ E)
    [∀ n, (K n).HasOrthogonalProjection] [∀ n, (L n).HasOrthogonalProjection]
    (ψ : E) (hψ : ‖ψ‖=1) (e r : ℕ → ℝ) (z w : ℕ → ℂ)
    (he : ∀ n, 0 ≤ e n) (hr : ∀ n, 0 ≤ r n ∧ r n ≤ 1)
    (hzw : ∀ n, ‖z n‖ ≤ 1 ∧ ‖w n‖ ≤ 1)
    (hprob : ∀ n, ‖(K n).starProjection.comp (L n).starProjection‖ ≤ r n)
    (hsq : ∀ n, (r n)^2 * ‖1-conj (z n)*w n‖^2 = (1-‖z n‖^2)*(1-‖w n‖^2))
    (c b : ℝ) (hc : 0 < c) (hb : 0 < b)
    (ht : ∀ᶠ n : ℕ in atTop, c*(n:ℝ) ≤ e n ∧ b/(n:ℝ)^2 ≤ ‖z n-w n‖) :
    ¬∃ budget : ℝ, ∀ cutoff : ℕ,
      (∑ n ∈ Finset.range cutoff, (e n)^3 *
        ((1-‖(K n).starProjection ψ‖^2) + (1-‖(L n).starProjection ψ‖^2))) ≤ budget := by
  have hp (n : ℕ) := projection_product_probability_floor (K n) (L n) ψ hψ (r n) (hprob n)
  refine no_uniform_cubic_budget _ ?_ (c^3*b^2/8) (by positivity) ?_
  · intro n
    exact mul_nonneg (pow_nonneg (he n) _) ((sub_nonneg.mpr (hr n).2).trans (hp n))
  · filter_upwards [ht, eventually_ge_atTop 1] with n ht' hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hd := squeeze_overlap_loss (z n) (w n) (hzw n).1 (hzw n).2 (r n)
      (hr n).1 (hr n).2 (hsq n)
    exact (cubic_harmonic_term n (e n) ‖z n-w n‖ (r n) c b hn' hc hb
      ht'.1 ht'.2 hd).trans (mul_le_mul_of_nonneg_left (hp n) (pow_nonneg (he n) _))

end UnifiedTheory.Audit.AdjacentClockMoments
