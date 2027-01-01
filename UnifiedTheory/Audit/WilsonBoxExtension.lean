/-
Finite shell and cost estimates used in WILSON_BOX_EXTENSION.md and
WILSON_SCATTERED_LINKS.md. The geometric extension and the conditional
density estimates are analytic inputs, not axioms of this file.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonBoxExtension

/-- Select a shell, with no positive lower bound on its energy. -/
theorem harmonic_choice {ι : Type*} (s : Finset ι) (r e : ι → ℝ)
    (hs : s.Nonempty) (hr : ∀ i ∈ s, 0 < r i) {a : ℝ}
    (h : ∑ i ∈ s, e i ≤ a * ∑ i ∈ s, 1 / r i) :
    ∃ i ∈ s, r i * e i ≤ a := by
  by_contra! he
  apply (not_lt_of_ge h)
  rw [mul_sum]
  apply sum_lt_sum_of_nonempty hs
  intro i hi
  rw [← mul_div_assoc, mul_one, div_lt_iff₀ (hr i hi), mul_comm]
  exact he i hi

/-- Pick one usable round and a radius per incoming cube in that round. -/
theorem choose_round {ι κ ν : Type*} (s : Finset ι) (c : ι → Finset κ)
    (t : ι → κ → Finset ν) (r e : ι → κ → ν → ℝ)
    (hs : s.Nonempty)
    (ht : ∀ i ∈ s, ∀ j ∈ c i, (t i j).Nonempty)
    (hr : ∀ i ∈ s, ∀ j ∈ c i, ∀ l ∈ t i j, 0 < r i j l)
    (he : ∀ i ∈ s, ∀ j ∈ c i, ∀ l ∈ t i j, 0 ≤ e i j l)
    (hw : ∀ i ∈ s, ∀ j ∈ c i, 1 / 3 ≤ ∑ l ∈ t i j, 1 / r i j l)
    {H : ℝ} (h : (∑ i ∈ s, ∑ j ∈ c i, ∑ l ∈ t i j, e i j l) ≤ 2 * H) :
    ∃ i ∈ s, ∃ p : (j : κ) → j ∈ c i → ν,
      (∀ j (hj : j ∈ c i), p j hj ∈ t i j) ∧
      (∑ j ∈ (c i).attach, r i j.val (p j.val j.property) * e i j.val (p j.val j.property))
        ≤ 6 * H / s.card := by
  classical
  let cost := fun i j => ∑ l ∈ t i j, e i j l
  have hc : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have hn : ∃ i ∈ s, (∑ j ∈ c i, cost i j) ≤ 2 * H / s.card := by
    by_contra! hn
    apply (not_lt_of_ge h)
    calc
      2 * H = ∑ _i ∈ s, 2 * H / (s.card : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
      _ < _ := sum_lt_sum_of_nonempty hs hn
  obtain ⟨i, hi, hi'⟩ := hn
  have hchoice : ∀ j, j ∈ c i → ∃ l ∈ t i j, r i j l * e i j l ≤ 3 * cost i j := by
    intro j hj
    refine harmonic_choice _ _ _ (ht i hi j hj) (hr i hi j hj) ?_
    have h0 : 0 ≤ cost i j := sum_nonneg (he i hi j hj)
    change cost i j ≤ _
    linarith [mul_le_mul_of_nonneg_left (hw i hi j hj) h0]
  choose p hp hp' using hchoice
  refine ⟨i, hi, p, hp, ?_⟩
  calc
    _ ≤ ∑ j ∈ (c i).attach, 3 * cost i j.val :=
      sum_le_sum fun j _ => hp' _ j.property
    _ = 3 * ∑ j ∈ c i, cost i j := by
      rw [← mul_sum, Finset.sum_attach (c i) (cost i)]
    _ ≤ 6 * H / s.card := by
      rw [show 6 * H = 3 * (2 * H) by ring, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hi' (by norm_num)

/-- Splitting costs only a small fraction when each selected shell is small. -/
theorem small_shell_split {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {A B H C δ : ℝ} (hC : 0 ≤ C) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (h : A + B ≤ H + C * ∑ i ∈ s, (x i + x i ^ 2))
    (hδ : 2 * C * ∑ i ∈ s, x i ≤ δ * H) :
    A + B ≤ (1 + δ) * H := by
  have he : (∑ i ∈ s, (x i + x i ^ 2)) ≤ 2 * ∑ i ∈ s, x i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    nlinarith [(hx i hi).1, (hx i hi).2]
  linarith [mul_le_mul_of_nonneg_left he hC]

theorem large_cost_split {A B H r δ : ℝ}
    (ha : A ≤ 12 * r) (hb : B ≤ H) (hh : 12 * r ≤ δ * H) :
    A + B ≤ (1 + δ) * H := by
  linarith

/-- Directional taper difference on an edge that can still be active.
Multiplying by the neighboring height avoids differentiating a maximum. -/
theorem cutoff_one_side {d d' u v : ℝ} (hd : 0 ≤ d) (hu : 0 < u) (hv : 0 < v) :
    max (1 - d / u) 0 - max (1 - d' / v) 0 ≤
      (|d - d'| + |u - v|) / min u v := by
  have hmin := lt_min hu hv
  have hn : 0 ≤ |d - d'| + |u - v| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine le_trans ?_ (div_le_div_of_nonneg_left hn hmin (min_le_right u v))
  by_cases h : 1 - d / u ≤ 0
  · rw [max_eq_right h]
    exact le_trans (sub_nonpos.mpr (le_max_right _ _)) (div_nonneg hn hv.le)
  rw [max_eq_left (le_of_not_ge h), le_div_iff₀ hv]
  have ht : d / u ≤ 1 := by linarith
  have hp : 0 ≤ d / u := div_nonneg hd hu.le
  have hh : (d / u) * (u - v) ≤ |u - v| :=
    (mul_le_mul_of_nonneg_left (le_abs_self (u - v)) hp).trans
      (mul_le_of_le_one_left (abs_nonneg _) ht)
  have hsub := mul_le_mul_of_nonneg_right (le_max_left (1 - d' / v) 0) hv.le
  linarith [div_mul_cancel₀ d hu.ne', div_mul_cancel₀ d' hv.ne', neg_le_abs (d - d')]

theorem cutoff_variation {d d' u v : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (hu : 0 < u) (hv : 0 < v) :
    |max (1 - d / u) 0 - max (1 - d' / v) 0| ≤
      (|d - d'| + |u - v|) / min u v := by
  apply abs_sub_le_iff.mpr
  refine ⟨cutoff_one_side hd hu hv, ?_⟩
  rw [abs_sub_comm d d', abs_sub_comm u v, min_comm]
  exact cutoff_one_side hd' hv hu

/-- Error allowance for the root rotations, after a first approximation. -/
theorem root_slack {τ : ℝ} (ht : 0 < τ) (hu : τ < 1 / 4) :
    (1 + τ / 4) ^ 2 + τ / 4 < 1 + τ := by
  nlinarith

theorem split_exponents {τ : ℝ} (ht : 0 < τ) :
    1 - τ ≤ (1 - τ / 4) / (1 + τ / 4) ∧
    1 + τ / 4 - (1 - τ / 4) / (1 + τ / 4) ≤ τ := by
  have hd : 0 < 1 + τ / 4 := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    nlinarith
  · rw [sub_le_comm, le_div_iff₀ hd]
    nlinarith

theorem integrable_exponents {α τ : ℝ} (ha : α < 1) (ht : 0 < τ)
    (hb : τ < (1 - α) / (3 - α)) :
    0 < (2 - α) * (1 - τ) - (1 + τ) ∧
    (2 - α) / (1 - α) * τ < 1 := by
  have h := (lt_div_iff₀ (by linarith : 0 < 3 - α)).mp hb
  constructor
  · linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 1 - α)]
    linarith

/-- Total variance for conditionally independent readings. The residual
outer variance is nonnegative. Only the diagonal losses enter the bound. -/
theorem additive_variance {ι : Type*} (s : Finset ι) (δ v loss : ι → ℝ)
    {V : ℝ} (hloss : ∀ i ∈ s, loss i ≤ δ i * v i)
    (hV : (∑ i ∈ s, (v i - loss i)) ≤ V) :
    (∑ i ∈ s, (1 - δ i) * v i) ≤ V := by
  refine le_trans (sum_le_sum ?_) hV
  intro i hi
  linarith [hloss i hi]

/-- Combine individual spectral seminorm bounds with the variance
lower bound for separated boxes, as in WILSON_DENSE_BOXES §7. -/
theorem additive_band {ι : Type*} (s : Finset ι) (δ v a : ι → ℝ)
    {M V t : ℝ} (hd : ∀ i ∈ s, 0 ≤ δ i ∧ δ i < 1)
    (hv : ∀ i ∈ s, 0 ≤ v i)
    (ha : ∀ i ∈ s, a i ^ 2 = δ i * v i)
    (hV : (∑ i ∈ s, (1 - δ i) * v i) ≤ V)
    (hm : M ≤ Real.exp t * (∑ i ∈ s, a i) ^ 2) :
    M ≤ Real.exp t * ((∑ i ∈ s, δ i / (1 - δ i)) * V) := by
  have hpos : ∀ i ∈ s, 0 < 1 - δ i := fun i hi => sub_pos.mpr (hd i hi).2
  have hq : ∀ i ∈ s, 0 ≤ δ i / (1 - δ i) :=
    fun i hi => div_nonneg (hd i hi).1 (hpos i hi).le
  have hg : ∀ i ∈ s, 0 ≤ (1 - δ i) * v i :=
    fun i hi => mul_nonneg (hpos i hi).le (hv i hi)
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hV (sum_nonneg hq))
  refine sum_sq_le_sum_mul_sum_of_sq_eq_mul s hq hg ?_
  intro i hi
  rw [← mul_assoc, div_mul_cancel₀ _ (hpos i hi).ne', ha i hi]

/-- Low signed energies are charged at least their cutoff weight, including
negative energies. The finite sum is a check of the spectral step. -/
theorem signed_weight {ι : Type*} (s : Finset ι) (E w : ι → ℝ) (θ t : ℝ)
    (ht : 0 ≤ t) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s with E i ≤ θ, w i) ≤
      Real.exp (t * θ) * ∑ i ∈ s, Real.exp (-(t * E i)) * w i := by
  rw [sum_filter, mul_sum]
  refine sum_le_sum fun i hi => ?_
  split
  next h =>
    rw [← mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_left (hw i hi) (Real.one_le_exp (by
      linarith [mul_le_mul_of_nonneg_left h ht]))
  next => exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hw i hi))

end UnifiedTheory.Audit.WilsonBoxExtension
