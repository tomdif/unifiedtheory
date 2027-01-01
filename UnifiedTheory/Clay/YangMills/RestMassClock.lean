import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import UnifiedTheory.Clay.YangMills.RestMassAddition

/-! # The heat and spatial-displacement clock at unit trial mass

On a mass shell with rest mass between one half and one, the possible
decrease in the heat penalty after a boost is paid by the three spatial
displacements through energy two. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.RestMassClock

open scoped BigOperators

private theorem heat_penalty_drop {μ E : ℝ}
    (hμlo : 1 / 2 ≤ μ) (hμhi : μ ≤ 1) (hμE : μ ≤ E) :
    (Real.exp (-μ / 2) - Real.exp (-(1 : ℝ) / 2)) ^ 2 -
      (Real.exp (-E / 2) - Real.exp (-(1 : ℝ) / 2)) ^ 2 ≤ (E - μ) / 6 := by
  let A := Real.exp (-μ / 2)
  let B := Real.exp (-E / 2)
  let c := Real.exp (-(1 : ℝ) / 2)
  change (A - c) ^ 2 - (B - c) ^ 2 ≤ (E - μ) / 6
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hBA : B ≤ A := Real.exp_le_exp.mpr (by linarith)
  have hca : c ≤ A := Real.exp_le_exp.mpr (by linarith)
  have hB : A * Real.exp (-(E - μ) / 2) = B := by
    dsimp [A, B]
    rw [← Real.exp_add]
    congr 1
    ring
  have hc : A * Real.exp ((μ - 1) / 2) = c := by
    dsimp [A, c]
    rw [← Real.exp_add]
    congr 1
    ring
  have hAB : A - B ≤ A * ((E - μ) / 2) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(E - μ) / 2)) hA
    rw [hB] at h
    linarith
  have hsmall : 2 * (A - c) ≤ A / 2 := by
    have hq : 3 / 4 ≤ Real.exp ((μ - 1) / 2) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have h := mul_le_mul_of_nonneg_left hq hA
    rw [hc] at h
    linarith
  have hAprod : A ^ 2 * Real.exp μ = 1 := by
    dsimp [A]
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  have hAsq : A ^ 2 ≤ 2 / 3 := by
    have h := mul_le_mul_of_nonneg_left (show 3 / 2 ≤ Real.exp μ from
      le_trans (by linarith) (Real.add_one_le_exp _)) (sq_nonneg A)
    rw [hAprod] at h
    linarith
  calc
    (A - c) ^ 2 - (B - c) ^ 2 = (A - B) * (A + B - 2 * c) := by ring
    _ ≤ (A - B) * (2 * (A - c)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hBA)
    _ ≤ (A * ((E - μ) / 2)) * (2 * (A - c)) :=
      mul_le_mul_of_nonneg_right hAB (by linarith)
    _ ≤ (A * ((E - μ) / 2)) * (A / 2) :=
      mul_le_mul_of_nonneg_left hsmall (mul_nonneg hA (by linarith))
    _ = A ^ 2 * ((E - μ) / 4) := by ring
    _ ≤ (2 / 3) * ((E - μ) / 4) :=
      mul_le_mul_of_nonneg_right hAsq (by linarith)
    _ = (E - μ) / 6 := by ring

private theorem spatial_chord {x : ℝ} (hx : |x| ≤ 2) :
    x ^ 2 / 2 ≤ 1 - Real.cos (Real.pi * x / 2) := by
  have habs : |Real.pi * x / 2| ≤ Real.pi := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have h := Real.cos_le_one_sub_mul_cos_sq habs
  have hscale : 2 / Real.pi ^ 2 * (Real.pi * x / 2) ^ 2 = x ^ 2 / 2 := by
    field_simp [Real.pi_ne_zero]
  rw [hscale] at h
  linarith

/-- Heat-clock compensation on the timelike unit-trial-mass calibration.
The spatial coordinates have the same units as the energy and rest mass. -/
theorem pointwise_compensation {μ E : ℝ} (p : Fin 3 → ℝ)
    (hμlo : 1 / 2 ≤ μ) (hμhi : μ ≤ 1) (hμE : μ ≤ E) (hEhi : E ≤ 2)
    (hshell : E ^ 2 = μ ^ 2 + ∑ j, p j ^ 2) :
    (Real.exp (-μ / 2) - Real.exp (-(1 : ℝ) / 2)) ^ 2 ≤
      (Real.exp (-E / 2) - Real.exp (-(1 : ℝ) / 2)) ^ 2 +
        (1 / 3) * ∑ j, (1 - Real.cos (Real.pi * p j / 2)) := by
  have hdrop := heat_penalty_drop hμlo hμhi hμE
  have hdiff : E - μ ≤ ∑ j, p j ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hμE) (show 0 ≤ E + μ - 1 by linarith)]
  have hEsq : E ^ 2 ≤ 4 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hEhi) (show 0 ≤ 2 + E by linarith)
    nlinarith
  have hcomp (j : Fin 3) : p j ^ 2 ≤ 2 * (1 - Real.cos (Real.pi * p j / 2)) := by
    have hterm : p j ^ 2 ≤ ∑ i, p i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ j)
    have hbound : |p j| ≤ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg μ, sq_nonneg (p j + 2), sq_nonneg (p j - 2)]
    linarith [spatial_chord hbound]
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcomp j)
  rw [← Finset.mul_sum] at hall
  linarith

/-- Rest-frame heat penalty at trial mass one and time one half. -/
noncomputable def restPenalty (E : ℝ) : ℝ :=
  (Real.exp (-E / 2) - Real.exp (-(1 : ℝ) / 2)) ^ 2

/-- Three fixed spatial translations prevent a boost from hiding the rest mass. -/
noncomputable def displacementPenalty (p : Fin 3 → ℝ) : ℝ :=
  (1 / 3) * ∑ j, (1 - Real.cos (Real.pi * p j / 2))

private theorem displacement_nonneg (p : Fin 3 → ℝ) : 0 ≤ displacementPenalty p := by
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (Real.cos_le_one _))

/-- All uniform lower bounds of the two-square clock are exactly the lower
bounds of the heat penalty on the supported rest masses. The hypotheses are the
rest continuum above twice the mass edge and the rest frame of each excitation.
The vacuum is included. Energies and momenta are in units of the trial mass. -/
theorem rest_floor_iff_clock_floor {S : Set (ℝ × (Fin 3 → ℝ))} {m b : ℝ}
    (hcontinuum : ∀ r : ℝ, 2 * m ≤ r → (r, 0) ∈ S)
    (hshell : ∀ E p, (E, p) ∈ S → (E, p) = (0, 0) ∨
      ∃ μ : ℝ, m ≤ μ ∧ μ ≤ E ∧ (μ, 0) ∈ S ∧ E ^ 2 = μ ^ 2 + ∑ j, p j ^ 2) :
    (∀ r : ℝ, (r, 0) ∈ S → b ≤ restPenalty r) ↔
    (∀ E p, (E, p) ∈ S → b ≤ restPenalty E + displacementPenalty p) := by
  constructor
  · intro hfloor E p hp
    have lift (h : b ≤ restPenalty E) : b ≤ restPenalty E + displacementPenalty p :=
      h.trans (le_add_of_nonneg_right (displacement_nonneg p))
    by_cases htrial : ((1 : ℝ), (0 : Fin 3 → ℝ)) ∈ S
    · have hb : b ≤ 0 := by simpa [restPenalty] using hfloor 1 htrial
      exact lift (hb.trans (sq_nonneg _))
    have hm : 1 < 2 * m := by
      by_contra! h
      exact htrial (hcontinuum _ h)
    rcases hshell E p hp with horigin | ⟨μ, hμ, hμE, hrest, hmass⟩
    · have hpz : p = 0 := congrArg Prod.snd horigin
      exact lift (hfloor E (hpz ▸ hp))
    by_cases hhigh : 2 * m ≤ E
    · exact lift (hfloor E (hcontinuum E hhigh))
    by_cases hμhigh : 1 ≤ μ
    · have h₁ : Real.exp (-E / 2) ≤ Real.exp (-μ / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h₂ : Real.exp (-μ / 2) ≤ Real.exp (-(1 : ℝ) / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      apply lift
      apply (hfloor μ hrest).trans
      unfold restPenalty
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁)
        (show 0 ≤ 2 * Real.exp (-(1 : ℝ) / 2) - Real.exp (-μ / 2) - Real.exp (-E / 2) by linarith)]
    exact (hfloor μ hrest).trans (pointwise_compensation p
      (by linarith) (by linarith) hμE (by linarith) hmass)
  · intro hfloor r hr
    simpa [displacementPenalty] using hfloor r 0 hr

/-- A positive floor for the clock on the whole joint spectrum would give
this mass bound. A spatial rest hole may lie above the first excitation. -/
theorem calibrated_clock_mass_lower {S : Set (ℝ × (Fin 3 → ℝ))}
    {axis : Fin 3 → ℝ} {m ε : ℝ} (hε : 0 < ε) (hclosed : IsClosed S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hedge : ∀ δ : ℝ, 0 < δ → ∃ μ, 0 ≤ μ ∧ μ < m + δ ∧
      RestMassAddition.ContainsShell S axis μ)
    (hfloor : ∀ E p, (E, p) ∈ S → ε ≤ restPenalty E + displacementPenalty p) :
    1 / 2 < m ∧ -Real.log (Real.exp (-(1 : ℝ) / 2) - Real.sqrt ε) ≤ m := by
  have hrest (r : ℝ) (hr : 2 * m ≤ r) : (r, 0) ∈ S :=
    RestMassAddition.rest_above_twice_edge hclosed hadd hedge hr
  have hgap := RestMassAddition.mass_lower_from_rest_clock (M := 1) (t := 1 / 2)
    (by norm_num) hε hrest (fun r hr => by
      have h : ε ≤ restPenalty r := by simpa [displacementPenalty] using hfloor r 0 hr
      unfold restPenalty at h
      convert h using 1
      ring_nf)
  convert hgap using 1
  norm_num

end UnifiedTheory.Clay.YangMills.RestMassClock
