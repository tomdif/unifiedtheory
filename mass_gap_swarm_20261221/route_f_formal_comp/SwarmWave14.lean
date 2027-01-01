/-
Formal Lean 4.28.0 certification of ALL 5 Red-Team-Cleared Wave 14 Analytic & Combinatorial
Cores from Route A (`route_a_pressure/WAVE14_INFO_CYCLES_AND_CLAY_OS04.md` §§1, 4, 6;
5/5 FULL PASS in `route_e_redteam/AUDIT_WAVE14_A_C15_AND_F14.md`), strictly inside
`route_f_formal_comp/`:

  1. `routeA_w14_jeffreys_hellinger_sharp` (Lemma 14.1):
     - Pointwise 6-line sharp tangent inequality for ALL `t > 0, s₀ > 0`:
       `(t² - 1) log(t²) ≥ 4 s₀ sinh s₀ · t + (2 + 2 s₀ coth s₀)(1 + t² - 2 t cosh s₀)`.
     - Finite-distribution Jeffreys–Hellinger inequality:
       `J(p, q) ≥ 4 √(1 - ρ²) log((1 + √(1 - ρ²))/ρ) ≥ 8(1 - ρ)`!
     - Opposite-cut monotonicity bound: `ρ ≤ (1 + u)^(-1/2) ⟹ J ≥ 4 √(u/(1+u)) log(√(1+u) + √u)`.
  2. `routeA_w14_hellinger_half_vs_renyi_twothirds` (Lemma 14.2):
     - Strict opposite-cut advantage over Rényi-`2/3`: `1 - (1+u)^(-1/3) < 1 - (1+u)^(-1/2)` (`u > 0`).
     - Finite-distribution symmetric Hellinger-`1/2` bounds: `0 ≤ H* ≤ 1`,
       midpoint representation `H* = ∑ ((p+q)/2)(1 - √(1 - s²))`, and `H* ≤ 1 - exp(-I/2) ≤ I/2`!
  3. `routeA_w14_two_state_z2_log2_wall` (Obstruction 14.1):
     - Exact binary mutual information bracket `0 < ((1+c)/2) log(1+c) + ((1-c)/2) log(1-c) < log 2`
       for all `c ∈ (0, 1)`.
     - Exact 2-state `ℤ₂` transfer kernel `c = (λ^w + λ^(T-w))/(1 + λ^T) ∈ (0, 1)` certifying the
       universal `I₀ < log 2` wall for all `0 < w < T`, `λ ∈ (0, 1)`.
  4. `routeA_w14_lattice_riemann_cell_bound` (Lemma 14.3 Steps 2–3):
     - Uniform cell bound for `a ∈ (0, 1]` and `‖z - y‖₂ ≤ a`:
       `1 + ‖z‖₂² ≤ 3(1 + ‖y‖₂²)` and `1/(1 + ‖y‖₂²)³ ≤ 27/(1 + ‖z‖₂²)³`.
     - 4D `ℓ¹ ≤ 2 ℓ²` inequality, `C_lat = 27π²/2 < 133.24`, and weight bound
       `∏ (1 + rᵢ)³ ≤ (1 + ∑ rᵢ)^(3n)`.
  5. `routeA_w14_geometric_mean_diagonal_cancel` (Lemma 14.3 Step 1):
     - Exact `k`-th root geometric-mean diagonal cancellation:
       `(∀ i ∈ S, |G| ≤ Aᵢ dᵢ^(|S| d₀)) ⟹ (∏_{i∈S} dᵢ^d₀)⁻¹ |G| ≤ sup'_S A`.
     - Full `2^n` subset expansion Eq. (14.7):
       `(∏ᵢ (1 + (dᵢ^d₀)⁻¹)) |G| ≤ 2^(n(d₀ + 1)) M`.

Standalone audit file. Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace SwarmWave14

open Finset BigOperators Real

/-! ============================================================================
    THEOREM 1 — LEMMA 14.1: UNIVERSALLY SHARP JEFFREYS–HELLINGER INEQUALITY
    ============================================================================ -/

private lemma cosh_gt_one_of_pos {u : ℝ} (hu : 0 < u) : 1 < Real.cosh u := by
  rw [Real.cosh_eq]
  have he : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have hinv : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
  rw [hinv]
  have hmul : 2 < Real.exp u + (Real.exp u)⁻¹ := by
    have hsq : 0 < (Real.exp u - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hdiv : 0 < (Real.exp u - 1) ^ 2 / Real.exp u := div_pos hsq hpos
    have hid : (Real.exp u - 1) ^ 2 / Real.exp u = Real.exp u + (Real.exp u)⁻¹ - 2 := by
      field_simp [hpos.ne']; ring
    linarith
  linarith

private lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma hasDerivAt_sinh_local (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h1 : HasDerivAt (fun t => (Real.exp t - Real.exp (-t)) / 2)
      ((Real.exp x - Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have hfun : (fun t => (Real.exp t - Real.exp (-t)) / 2) = Real.sinh := by
    ext t; exact (Real.sinh_eq t).symm
  rw [hfun] at h1
  convert h1 using 1
  rw [Real.cosh_eq]; ring

private lemma hasDerivAt_cosh_local (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h1 : HasDerivAt (fun t => (Real.exp t + Real.exp (-t)) / 2)
      ((Real.exp x + Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have hfun : (fun t => (Real.exp t + Real.exp (-t)) / 2) = Real.cosh := by
    ext t; exact (Real.cosh_eq t).symm
  rw [hfun] at h1
  convert h1 using 1
  rw [Real.sinh_eq]; ring

private lemma two_mul_lt_sinh_two_mul {s : ℝ} (hs : 0 < s) : 2 * s < Real.sinh (2 * s) := by
  let f : ℝ → ℝ := fun u => Real.sinh u - u
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < deriv f u := by
    intro u hu
    have hd : HasDerivAt f (Real.cosh u - 1) u := (hasDerivAt_sinh_local u).sub (hasDerivAt_id u)
    rw [hd.deriv]
    linarith [cosh_gt_one_of_pos hu]
  have hcont : ContinuousOn f (Set.Ici 0) :=
    (Real.continuous_sinh.sub continuous_id).continuousOn
  have hstrict : StrictMonoOn f (Set.Ici (0 : ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont
    intro u hu
    rw [interior_Ici] at hu
    exact hderiv u hu
  have h0 : f 0 = 0 := by simp [f]
  have hgt : f 0 < f (2 * s) := hstrict Set.self_mem_Ici (by show (0 : ℝ) ≤ 2 * s; linarith) (by linarith)
  dsimp [f] at hgt
  linarith

private lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  let f : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv f t := by
    intro t ht
    have hd : HasDerivAt f (t * Real.sinh t) t := by
      have h1 : HasDerivAt (fun x => x * Real.cosh x) (1 * Real.cosh t + t * Real.sinh t) t :=
        (hasDerivAt_id t).mul (hasDerivAt_cosh_local t)
      convert h1.sub (hasDerivAt_sinh_local t) using 1
      ring
    rw [hd.deriv]
    exact mul_nonneg ht.le (sinh_pos_of_pos ht).le
  have hcont : ContinuousOn f (Set.Ici 0) :=
    ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    · intro t _
      exact (((hasDerivAt_id t).mul (hasDerivAt_cosh_local t)).sub
        (hasDerivAt_sinh_local t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact hderiv t ht
  have h0 : f 0 = 0 := by simp [f]
  have hle : f 0 ≤ f u := hmono Set.self_mem_Ici hu hu
  dsimp [f] at hle
  linarith

private lemma s_coth_strictMonoOn :
    StrictMonoOn (fun s : ℝ => s * (Real.cosh s / Real.sinh s)) (Set.Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun s => s * (Real.cosh s / Real.sinh s)
  have hhd : ∀ s : ℝ, 0 < s →
      HasDerivAt g ((Real.sinh (2 * s) - 2 * s) / (2 * (Real.sinh s) ^ 2)) s := by
    intro s hs
    have hsh : Real.sinh s ≠ 0 := (sinh_pos_of_pos hs).ne'
    have hq : HasDerivAt (fun x => Real.cosh x / Real.sinh x)
        ((Real.sinh s * Real.sinh s - Real.cosh s * Real.cosh s) / (Real.sinh s) ^ 2) s :=
      (hasDerivAt_cosh_local s).div (hasDerivAt_sinh_local s) hsh
    have hm := (hasDerivAt_id s).mul hq
    convert hm using 1
    have hcs : (Real.cosh s) ^ 2 - (Real.sinh s) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
    have h2 : Real.sinh (2 * s) = 2 * Real.sinh s * Real.cosh s := Real.sinh_two_mul s
    rw [h2]
    change (2 * Real.sinh s * Real.cosh s - 2 * s) / (2 * (Real.sinh s) ^ 2) =
      1 * (Real.cosh s / Real.sinh s) + s * ((Real.sinh s * Real.sinh s - Real.cosh s * Real.cosh s) / (Real.sinh s) ^ 2)
    field_simp [hsh]
    nlinarith [hcs]
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro s hs
    exact (hhd s hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    rw [(hhd s hs).deriv]
    have hnum : 0 < Real.sinh (2 * s) - 2 * s := by linarith [two_mul_lt_sinh_two_mul hs]
    have hden : 0 < 2 * (Real.sinh s) ^ 2 := by
      have := sinh_pos_of_pos hs
      positivity
    exact div_pos hnum hden

private lemma jeffreys_tangent_s (s0 s : ℝ) (hs0 : 0 < s0) :
    4 * s0 * Real.sinh s0 +
      (2 + 2 * s0 * (Real.cosh s0 / Real.sinh s0)) * (2 * Real.cosh s - 2 * Real.cosh s0) ≤
    4 * s * Real.sinh s := by
  let K : ℝ := s0 * (Real.cosh s0 / Real.sinh s0)
  let h : ℝ → ℝ := fun x =>
    4 * x * Real.sinh x - 4 * s0 * Real.sinh s0 - (2 + 2 * K) * (2 * Real.cosh x - 2 * Real.cosh s0)
  have hhd : ∀ x : ℝ, HasDerivAt h (4 * (x * Real.cosh x - K * Real.sinh x)) x := by
    intro x
    have h1 : HasDerivAt (fun t => 4 * t * Real.sinh t) (4 * Real.sinh x + 4 * x * Real.cosh x) x := by
      have := ((hasDerivAt_id x).const_mul 4).mul (hasDerivAt_sinh_local x)
      convert this using 1; dsimp [id]; ring
    have h2 : HasDerivAt (fun t => (2 + 2 * K) * (2 * Real.cosh t - 2 * Real.cosh s0))
        ((2 + 2 * K) * (2 * Real.sinh x)) x := by
      have := ((hasDerivAt_cosh_local x).const_mul 2).sub (hasDerivAt_const x (2 * Real.cosh s0))
      convert this.const_mul (2 + 2 * K) using 1; ring
    convert (h1.sub (hasDerivAt_const x (4 * s0 * Real.sinh s0))).sub h2 using 1
    ring
  have hnonneg_pos : ∀ x : ℝ, 0 ≤ x → 0 ≤ h x := by
    intro x hx
    have h0_eq : h s0 = 0 := by dsimp [h]; ring
    by_cases hle : x ≤ s0
    · have hanti : AntitoneOn h (Set.Icc 0 s0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s0)
        · exact (fun t _ => (hhd t).continuousAt.continuousWithinAt)
        · exact (fun t _ => (hhd t).differentiableAt.differentiableWithinAt)
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hhd t).deriv]
          have hsh : 0 < Real.sinh t := sinh_pos_of_pos ht.1
          have hlt : t * (Real.cosh t / Real.sinh t) < K := s_coth_strictMonoOn ht.1 hs0 ht.2
          have hrew : t * Real.cosh t - K * Real.sinh t =
              Real.sinh t * (t * (Real.cosh t / Real.sinh t) - K) := by
            field_simp [hsh.ne']
          rw [hrew]
          nlinarith
      have := hanti ⟨hx, hle⟩ ⟨hs0.le, le_rfl⟩ hle
      linarith
    · push_neg at hle
      have hmono : MonotoneOn h (Set.Ici s0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici s0)
        · exact (fun t _ => (hhd t).continuousAt.continuousWithinAt)
        · exact (fun t _ => (hhd t).differentiableAt.differentiableWithinAt)
        · intro t ht
          rw [interior_Ici] at ht
          rw [(hhd t).deriv]
          have ht_pos : 0 < t := hs0.trans ht
          have hsh : 0 < Real.sinh t := sinh_pos_of_pos ht_pos
          have hgt : K < t * (Real.cosh t / Real.sinh t) := s_coth_strictMonoOn hs0 ht_pos ht
          have hrew : t * Real.cosh t - K * Real.sinh t =
              Real.sinh t * (t * (Real.cosh t / Real.sinh t) - K) := by
            field_simp [hsh.ne']
          rw [hrew]
          nlinarith
      have := hmono Set.self_mem_Ici hle.le hle.le
      linarith
  have heven : h (-s) = h s := by
    dsimp [h]
    rw [Real.sinh_neg, Real.cosh_neg]
    ring
  have hmain : 0 ≤ h s := by
    rcases le_total 0 s with hs | hs
    · exact hnonneg_pos s hs
    · rw [← heven]; exact hnonneg_pos (-s) (by linarith)
  dsimp [h, K] at hmain
  linarith

private lemma jeffreys_s_tanh_strictMonoOn :
    StrictMonoOn (fun s : ℝ => 4 * s * Real.sinh s / Real.cosh s) (Set.Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun s => 4 * s * Real.sinh s / Real.cosh s
  have hhd : ∀ s : ℝ, 0 < s →
      HasDerivAt g (4 * (Real.sinh s * Real.cosh s + s) / (Real.cosh s) ^ 2) s := by
    intro s hs
    have hch : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
    have hnum : HasDerivAt (fun x => 4 * x * Real.sinh x) (4 * Real.sinh s + 4 * s * Real.cosh s) s := by
      have := ((hasDerivAt_id s).const_mul 4).mul (hasDerivAt_sinh_local s)
      convert this using 1; dsimp [id]; ring
    convert hnum.div (hasDerivAt_cosh_local s) hch using 1
    have hcs : (Real.cosh s) ^ 2 - (Real.sinh s) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
    field_simp [hch]
    nlinarith [hcs]
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro s hs; exact (hhd s hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    rw [(hhd s hs).deriv]
    have hs_pos : 0 < s := hs
    have hsh : 0 < Real.sinh s := sinh_pos_of_pos hs_pos
    have hch : 0 < Real.cosh s := Real.cosh_pos s
    have hnum : 0 < 4 * (Real.sinh s * Real.cosh s + s) := by nlinarith
    exact div_pos hnum (sq_pos_of_pos hch)

/-- **Theorem 1 (`jeffreys_hellinger_sharp`, Route A Wave 14 Lemma 14.1):**
    1. Pointwise sharp tangent inequality for ALL `t > 0, s₀ > 0`:
       `(t² - 1) log(t²) ≥ 4 s₀ sinh s₀ · t + (2 + 2 s₀ coth s₀)(1 + t² - 2 t cosh s₀)`.
    2. Finite-distribution Jeffreys–Hellinger inequality: for all positive probability vectors
       `p, q : Fin N → ℝ` with `ρ = ∑ √(pᵢ qᵢ) < 1`,
       `J(p, q) ≥ 4 √(1 - ρ²) log((1 + √(1 - ρ²))/ρ) ≥ 8(1 - ρ)`.
    3. Opposite-cut monotonicity bound: if `u > 0` and `0 < ρ ≤ (1 + u)^(-1/2)`, then
       `4 √(u/(1+u)) log(√(1+u) + √u) ≤ 4 √(1 - ρ²) log((1 + √(1 - ρ²))/ρ)`! -/
theorem routeA_w14_jeffreys_hellinger_sharp :
    (∀ t s0 : ℝ, 0 < t → 0 < s0 →
      4 * s0 * Real.sinh s0 * t +
        (2 + 2 * s0 * (Real.cosh s0 / Real.sinh s0)) * (1 + t ^ 2 - 2 * t * Real.cosh s0) ≤
      (t ^ 2 - 1) * Real.log (t ^ 2)) ∧
    (∀ {N : ℕ} (p q : Fin N → ℝ),
      (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∑ i, p i = 1) → (∑ i, q i = 1) →
      let ρ := ∑ i, Real.sqrt (p i * q i)
      ρ < 1 →
      8 * (1 - ρ) ≤ 4 * Real.sqrt (1 - ρ ^ 2) * Real.log ((1 + Real.sqrt (1 - ρ ^ 2)) / ρ) ∧
      4 * Real.sqrt (1 - ρ ^ 2) * Real.log ((1 + Real.sqrt (1 - ρ ^ 2)) / ρ) ≤
        ∑ i, (p i - q i) * Real.log (p i / q i)) ∧
    (∀ u ρ : ℝ, 0 < u → 0 < ρ → ρ ≤ 1 / Real.sqrt (1 + u) →
      4 * Real.sqrt (u / (1 + u)) * Real.log (Real.sqrt (1 + u) + Real.sqrt u) ≤
      4 * Real.sqrt (1 - ρ ^ 2) * Real.log ((1 + Real.sqrt (1 - ρ ^ 2)) / ρ)) := by
  have hpoint : ∀ t s0 : ℝ, 0 < t → 0 < s0 →
      4 * s0 * Real.sinh s0 * t +
        (2 + 2 * s0 * (Real.cosh s0 / Real.sinh s0)) * (1 + t ^ 2 - 2 * t * Real.cosh s0) ≤
      (t ^ 2 - 1) * Real.log (t ^ 2) := by
    intro t s0 ht hs0
    have htan := jeffreys_tangent_s s0 (Real.log t) hs0
    have hmul := mul_le_mul_of_nonneg_left htan ht.le
    have hexp : Real.exp (Real.log t) = t := Real.exp_log ht
    have hexp_neg : Real.exp (-(Real.log t)) = t⁻¹ := by rw [Real.exp_neg, hexp]
    have hsh : t * (2 * Real.sinh (Real.log t)) = t ^ 2 - 1 := by
      rw [Real.sinh_eq, hexp, hexp_neg]; field_simp [ht.ne']
    have hch : t * (2 * Real.cosh (Real.log t)) = 1 + t ^ 2 := by
      rw [Real.cosh_eq, hexp, hexp_neg]; field_simp [ht.ne']; ring
    have hlog2 : Real.log (t ^ 2) = 2 * Real.log t := by
      rw [Real.log_pow]; norm_num
    have hL : t * (4 * s0 * Real.sinh s0 +
        (2 + 2 * s0 * (Real.cosh s0 / Real.sinh s0)) * (2 * Real.cosh (Real.log t) - 2 * Real.cosh s0)) =
        4 * s0 * Real.sinh s0 * t +
        (2 + 2 * s0 * (Real.cosh s0 / Real.sinh s0)) * (1 + t ^ 2 - 2 * t * Real.cosh s0) := by
      calc t * (4 * s0 * Real.sinh s0 +
            (2 + 2 * s0 * (Real.cosh s0 / Real.sinh s0)) * (2 * Real.cosh (Real.log t) - 2 * Real.cosh s0))
          = 4 * s0 * Real.sinh s0 * t +
            (2 + 2 * s0 * (Real.cosh s0 / Real.sinh s0)) * (t * (2 * Real.cosh (Real.log t)) - 2 * t * Real.cosh s0) := by ring
        _ = 4 * s0 * Real.sinh s0 * t +
            (2 + 2 * s0 * (Real.cosh s0 / Real.sinh s0)) * (1 + t ^ 2 - 2 * t * Real.cosh s0) := by rw [hch]
    have hR : t * (4 * Real.log t * Real.sinh (Real.log t)) = (t ^ 2 - 1) * Real.log (t ^ 2) := by
      calc t * (4 * Real.log t * Real.sinh (Real.log t))
          = (t * (2 * Real.sinh (Real.log t))) * (2 * Real.log t) := by ring
        _ = (t ^ 2 - 1) * Real.log (t ^ 2) := by rw [hsh, hlog2]
    linarith
  -- Helper: given `ρ ∈ (0, 1)`, let `s0 = log((1 + √(1 - ρ²))/ρ) > 0`; then `cosh s0 = 1/ρ`, `sinh s0 = √(1-ρ²)/ρ`.
  have hparam : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      let r := Real.sqrt (1 - ρ ^ 2)
      let s0 := Real.log ((1 + r) / ρ)
      0 < s0 ∧ Real.cosh s0 = 1 / ρ ∧ Real.sinh s0 = r / ρ := by
    intro ρ hρ0 hρ1 r s0
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
    have hr2 : r ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
    have hgt1 : 1 < (1 + r) / ρ := by
      rw [one_lt_div hρ0]; linarith
    have hs0_pos : 0 < s0 := Real.log_pos hgt1
    have he : Real.exp s0 = (1 + r) / ρ := Real.exp_log (by linarith)
    have hinv : Real.exp (-s0) = (1 - r) / ρ := by
      rw [Real.exp_neg, he, inv_div]
      have h1r : 1 + r ≠ 0 := by linarith
      rw [div_eq_div_iff h1r hρ0.ne']
      nlinarith [hr2]
    refine ⟨hs0_pos, ?_, ?_⟩
    · rw [Real.cosh_eq, he, hinv]; ring
    · rw [Real.sinh_eq, he, hinv]; ring
  refine ⟨hpoint, ?_, ?_⟩
  · intro N p q hp hq hp1 hq1 ρ hρ1
    have hρ0 : 0 < ρ := by
      have hne : Nonempty (Fin N) := by
        by_contra h
        rw [not_nonempty_iff] at h
        have : ∑ i : Fin N, p i = 0 := Finset.sum_eq_zero (fun i _ => (IsEmpty.false i).elim)
        linarith
      obtain ⟨i0⟩ := hne
      calc 0 < Real.sqrt (p i0 * q i0) := Real.sqrt_pos.mpr (mul_pos (hp i0) (hq i0))
        _ ≤ ∑ i : Fin N, Real.sqrt (p i * q i) :=
          Finset.single_le_sum (f := fun i => Real.sqrt (p i * q i))
            (fun i _ => Real.sqrt_nonneg _) (Finset.mem_univ i0)
    set r : ℝ := Real.sqrt (1 - ρ ^ 2)
    set s0 : ℝ := Real.log ((1 + r) / ρ)
    obtain ⟨hs0_pos, hch0, hsh0⟩ := hparam ρ hρ0 hρ1
    have h8 : 8 * (1 - ρ) ≤ 4 * r * s0 := by
      have hhalf := sinh_le_mul_cosh (u := s0 / 2) (by linarith)
      have hsh2 : Real.sinh s0 = 2 * Real.sinh (s0 / 2) * Real.cosh (s0 / 2) := by
        simpa [show 2 * (s0 / 2) = s0 by ring] using Real.sinh_two_mul (s0 / 2)
      have hch2 : Real.cosh s0 = 2 * (Real.sinh (s0 / 2)) ^ 2 + 1 := by
        have h1 := Real.cosh_two_mul (s0 / 2)
        have h2 := Real.cosh_sq_sub_sinh_sq (s0 / 2)
        have : 2 * (s0 / 2) = s0 := by ring
        rw [this] at h1
        nlinarith
      have hsh_half_pos : 0 < Real.sinh (s0 / 2) := sinh_pos_of_pos (by linarith)
      have hineq_s : 2 * (Real.cosh s0 - 1) ≤ s0 * Real.sinh s0 := by
        rw [hch2, hsh2]
        nlinarith [hhalf, hsh_half_pos]
      rw [hch0, hsh0] at hineq_s
      have hmul := mul_le_mul_of_nonneg_left hineq_s (show 0 ≤ 4 * ρ by linarith)
      have hL : 4 * ρ * (2 * (1 / ρ - 1)) = 8 * (1 - ρ) := by field_simp [hρ0.ne']; ring
      have hR : 4 * ρ * (s0 * (r / ρ)) = 4 * r * s0 := by field_simp [hρ0.ne']
      linarith
    refine ⟨h8, ?_⟩
    have hterm : ∀ i : Fin N,
        4 * s0 * Real.sinh s0 * Real.sqrt (p i * q i) +
          (2 + 2 * s0 * (Real.cosh s0 / Real.sinh s0)) *
            (q i + p i - 2 * Real.sqrt (p i * q i) * Real.cosh s0) ≤
        (p i - q i) * Real.log (p i / q i) := by
      intro i
      set t : ℝ := Real.sqrt (p i / q i)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos (hp i) (hq i))
      have ht2 : t ^ 2 = p i / q i := Real.sq_sqrt (div_nonneg (hp i).le (hq i).le)
      have hqt : q i * t = Real.sqrt (p i * q i) := by
        have hqnn : 0 ≤ q i := (hq i).le
        have h1 : q i * t = Real.sqrt ((q i) ^ 2 * (p i / q i)) := by
          rw [Real.sqrt_mul (sq_nonneg (q i)), Real.sqrt_sq hqnn]
        rw [h1]
        congr 1
        field_simp [(hq i).ne']
      have hp_i := hpoint t s0 ht_pos hs0_pos
      have hmul := mul_le_mul_of_nonneg_left hp_i (hq i).le
      have hL : q i * (4 * s0 * Real.sinh s0 * t +
          (2 + 2 * s0 * (Real.cosh s0 / Real.sinh s0)) * (1 + t ^ 2 - 2 * t * Real.cosh s0)) =
          4 * s0 * Real.sinh s0 * Real.sqrt (p i * q i) +
          (2 + 2 * s0 * (Real.cosh s0 / Real.sinh s0)) *
            (q i + p i - 2 * Real.sqrt (p i * q i) * Real.cosh s0) := by
        have hqt2 : q i * t ^ 2 = p i := by rw [ht2]; field_simp [(hq i).ne']
        calc q i * (4 * s0 * Real.sinh s0 * t +
              (2 + 2 * s0 * (Real.cosh s0 / Real.sinh s0)) * (1 + t ^ 2 - 2 * t * Real.cosh s0))
            = 4 * s0 * Real.sinh s0 * (q i * t) +
              (2 + 2 * s0 * (Real.cosh s0 / Real.sinh s0)) *
                (q i + q i * t ^ 2 - 2 * (q i * t) * Real.cosh s0) := by ring
          _ = 4 * s0 * Real.sinh s0 * Real.sqrt (p i * q i) +
              (2 + 2 * s0 * (Real.cosh s0 / Real.sinh s0)) *
                (q i + p i - 2 * Real.sqrt (p i * q i) * Real.cosh s0) := by rw [hqt, hqt2]
      have hR : q i * ((t ^ 2 - 1) * Real.log (t ^ 2)) = (p i - q i) * Real.log (p i / q i) := by
        rw [ht2]
        field_simp [(hq i).ne']
      linarith
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hzero : ∑ i : Fin N, (q i + p i - 2 * Real.sqrt (p i * q i) * Real.cosh s0) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hq1, hp1]
      have hmulc : ∑ i : Fin N, 2 * Real.sqrt (p i * q i) * Real.cosh s0 =
          2 * (∑ i : Fin N, Real.sqrt (p i * q i)) * Real.cosh s0 := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hmulc]
      change 1 + 1 - 2 * ρ * Real.cosh s0 = 0
      rw [hch0]
      field_simp [hρ0.ne']
      norm_num
    rw [hzero, mul_zero, add_zero] at hsum
    have hlhs : 4 * s0 * Real.sinh s0 * ρ = 4 * r * s0 := by
      rw [hsh0]; dsimp [r]; field_simp [hρ0.ne']
    exact (le_of_eq hlhs.symm).trans hsum
  · intro u ρ hu hρ0 hρle
    set ρ0 : ℝ := 1 / Real.sqrt (1 + u)
    have h1u : 1 < 1 + u := by linarith
    have hsq1u : 1 < Real.sqrt (1 + u) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + u) := Real.sqrt_lt_sqrt (by norm_num) h1u
    have hρ0_pos : 0 < ρ0 := by dsimp [ρ0]; positivity
    have hρ0_lt1 : ρ0 < 1 := by dsimp [ρ0]; rw [div_lt_one (by linarith)]; exact hsq1u
    have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρle hρ0_lt1
    obtain ⟨hs0_pos, hch0, hsh0⟩ := hparam ρ0 hρ0_pos hρ0_lt1
    obtain ⟨hs_pos, hch, hsh⟩ := hparam ρ hρ0 hρ_lt1
    set s0 := Real.log ((1 + Real.sqrt (1 - ρ0 ^ 2)) / ρ0)
    set s := Real.log ((1 + Real.sqrt (1 - ρ ^ 2)) / ρ)
    -- `ρ ≤ ρ0 ⟹ 1/ρ0 ≤ 1/ρ ⟹ cosh s0 ≤ cosh s ⟹ s0 ≤ s`!
    have hs_ge : s0 ≤ s := by
      have hnum : Real.sqrt (1 - ρ0 ^ 2) ≤ Real.sqrt (1 - ρ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have harg_pos : 0 < (1 + Real.sqrt (1 - ρ0 ^ 2)) / ρ0 := by positivity
      have harg_le : (1 + Real.sqrt (1 - ρ0 ^ 2)) / ρ0 ≤ (1 + Real.sqrt (1 - ρ ^ 2)) / ρ := by
        rw [div_le_div_iff₀ hρ0_pos hρ0]
        nlinarith [Real.sqrt_nonneg (1 - ρ ^ 2)]
      exact Real.log_le_log harg_pos harg_le
    have hmono : 4 * s0 * Real.sinh s0 / Real.cosh s0 ≤ 4 * s * Real.sinh s / Real.cosh s := by
      rcases eq_or_lt_of_le hs_ge with heq | hlt
      · rw [heq]
      · exact (jeffreys_s_tanh_strictMonoOn hs0_pos hs_pos hlt).le
    have hL_eq : 4 * s0 * Real.sinh s0 / Real.cosh s0 =
        4 * Real.sqrt (u / (1 + u)) * Real.log (Real.sqrt (1 + u) + Real.sqrt u) := by
      rw [hsh0, hch0]
      have hsq_eq : Real.sqrt (1 - ρ0 ^ 2) = Real.sqrt (u / (1 + u)) := by
        congr 1; dsimp [ρ0]
        rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
        field_simp [show (1 + u) ≠ 0 by linarith]; ring
      have harg_eq : (1 + Real.sqrt (1 - ρ0 ^ 2)) / ρ0 = Real.sqrt (1 + u) + Real.sqrt u := by
        rw [hsq_eq, Real.sqrt_div hu.le]
        dsimp [ρ0]
        field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 1 + u)).ne']
      rw [show s0 = Real.log (Real.sqrt (1 + u) + Real.sqrt u) by dsimp [s0]; rw [harg_eq], hsq_eq]
      field_simp [hρ0_pos.ne']
    have hR_eq : 4 * s * Real.sinh s / Real.cosh s =
        4 * Real.sqrt (1 - ρ ^ 2) * Real.log ((1 + Real.sqrt (1 - ρ ^ 2)) / ρ) := by
      rw [hsh, hch]; dsimp [s]
      field_simp [hρ0.ne']
    linarith

/-! ============================================================================
    THEOREM 2 — LEMMA 14.2: SYMMETRIC HELLINGER-1/2 AFFINITY VS RÉNYI-2/3
    ============================================================================ -/

/-- **Theorem 2 (`hellinger_half_vs_renyi_twothirds`, Route A Wave 14 Lemma 14.2):**
    1. Strict opposite-cut advantage over Rényi-`2/3`:
       `1 - (1 + u)^(-1/3) < 1 - (1 + u)^(-1/2)` for ALL `u > 0`.
    2. Finite-distribution symmetric Hellinger-`1/2` bounds (`H* := 1 - ∑ √(pᵢ qᵢ)`,
       `I := ∑ pᵢ log(pᵢ / qᵢ)`):
       - `0 ≤ H* ∧ H* ≤ 1`;
       - Exact midpoint score representation `H* = ∑ ((pᵢ+qᵢ)/2)(1 - √(1 - ((pᵢ-qᵢ)/(pᵢ+qᵢ))²))`;
       - `H* ≤ 1 - exp(-I/2) ≤ I/2`! -/
theorem routeA_w14_hellinger_half_vs_renyi_twothirds :
    (∀ u : ℝ, 0 < u → 1 - (1 + u) ^ (-(1 / 3 : ℝ)) < 1 - (1 + u) ^ (-(1 / 2 : ℝ))) ∧
    (∀ {N : ℕ} (p q : Fin N → ℝ),
      (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∑ i, p i = 1) → (∑ i, q i = 1) →
      let H := 1 - ∑ i, Real.sqrt (p i * q i)
      let I := ∑ i, p i * Real.log (p i / q i)
      (0 ≤ H ∧ H ≤ 1) ∧
      (H = ∑ i, ((p i + q i) / 2) * (1 - Real.sqrt (1 - ((p i - q i) / (p i + q i)) ^ 2))) ∧
      (H ≤ 1 - Real.exp (-I / 2)) ∧
      (1 - Real.exp (-I / 2) ≤ I / 2)) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    have hlt : (1 + u) ^ (-(1 / 2 : ℝ)) < (1 + u) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    linarith
  · intro N p q hp hq hp1 hq1 H I
    set ρ : ℝ := ∑ i, Real.sqrt (p i * q i)
    have hρ_le1 : ρ ≤ 1 := by
      have hterm : ∀ i : Fin N, Real.sqrt (p i * q i) ≤ (p i + q i) / 2 := by
        intro i
        have hsq : (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 ≥ 0 := sq_nonneg _
        rw [Real.sqrt_mul (hp i).le]
        have hp_sq := Real.sq_sqrt (hp i).le
        have hq_sq := Real.sq_sqrt (hq i).le
        nlinarith
      calc ρ ≤ ∑ i, (p i + q i) / 2 := Finset.sum_le_sum (fun i _ => hterm i)
        _ = (∑ i, p i + ∑ i, q i) / 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ = 1 := by rw [hp1, hq1]; norm_num
    have hρ_pos : 0 < ρ := by
      have hne : Nonempty (Fin N) := by
        by_contra h
        rw [not_nonempty_iff] at h
        have : ∑ i : Fin N, p i = 0 := Finset.sum_eq_zero (fun i _ => (IsEmpty.false i).elim)
        linarith
      obtain ⟨i0⟩ := hne
      calc 0 < Real.sqrt (p i0 * q i0) := Real.sqrt_pos.mpr (mul_pos (hp i0) (hq i0))
        _ ≤ ρ := Finset.single_le_sum (f := fun i => Real.sqrt (p i * q i))
          (fun i _ => Real.sqrt_nonneg _) (Finset.mem_univ i0)
    have hmid : H = ∑ i, ((p i + q i) / 2) * (1 - Real.sqrt (1 - ((p i - q i) / (p i + q i)) ^ 2)) := by
      have hsum1 : ∑ i : Fin N, (p i + q i) / 2 = 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hp1, hq1]; norm_num
      have hterm : ∀ i : Fin N,
          ((p i + q i) / 2) * Real.sqrt (1 - ((p i - q i) / (p i + q i)) ^ 2) = Real.sqrt (p i * q i) := by
        intro i
        have hpq_pos : 0 < p i + q i := add_pos (hp i) (hq i)
        have h1 : 1 - ((p i - q i) / (p i + q i)) ^ 2 = (4 * (p i * q i)) / (p i + q i) ^ 2 := by
          field_simp [hpq_pos.ne']; ring
        have h4pq : 0 ≤ 4 * (p i * q i) := by nlinarith [hp i, hq i]
        rw [h1, Real.sqrt_div h4pq, Real.sqrt_sq hpq_pos.le,
            show (4 : ℝ) * (p i * q i) = 2 ^ 2 * (p i * q i) by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        field_simp [hpq_pos.ne']
      calc H = (∑ i : Fin N, (p i + q i) / 2) - ∑ i : Fin N, Real.sqrt (p i * q i) := by
            dsimp [H]; rw [hsum1]
        _ = ∑ i : Fin N, ((p i + q i) / 2 - Real.sqrt (p i * q i)) := by rw [← Finset.sum_sub_distrib]
        _ = ∑ i : Fin N, ((p i + q i) / 2) * (1 - Real.sqrt (1 - ((p i - q i) / (p i + q i)) ^ 2)) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [mul_sub, mul_one, hterm i]
    have hexp_le : Real.exp (-I / 2) ≤ ρ := by
      -- Prove `-I / 2 ≤ log ρ` via `log(√(q_i / p_i) / ρ) ≤ √(q_i / p_i) / ρ - 1`!
      have hjens : -I / 2 ≤ Real.log ρ := by
        have hterm : ∀ i : Fin N,
            p i * Real.log (Real.sqrt (q i / p i) / ρ) ≤ p i * (Real.sqrt (q i / p i) / ρ - 1) := by
          intro i
          have harg_pos : 0 < Real.sqrt (q i / p i) / ρ :=
            div_pos (Real.sqrt_pos.mpr (div_pos (hq i) (hp i))) hρ_pos
          exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos harg_pos) (hp i).le
        have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
        have hR : ∑ i : Fin N, p i * (Real.sqrt (q i / p i) / ρ - 1) = 0 := by
          have hrew : ∀ i : Fin N,
              p i * (Real.sqrt (q i / p i) / ρ - 1) = Real.sqrt (p i * q i) / ρ - p i := by
            intro i
            have hp_sq : p i * Real.sqrt (q i / p i) = Real.sqrt (p i * q i) := by
              rw [show p i * Real.sqrt (q i / p i) = Real.sqrt ((p i) ^ 2 * (q i / p i)) by
                rw [Real.sqrt_mul (sq_nonneg (p i)), Real.sqrt_sq (hp i).le]]
              congr 1; field_simp [(hp i).ne']
            calc p i * (Real.sqrt (q i / p i) / ρ - 1)
                = (p i * Real.sqrt (q i / p i)) / ρ - p i := by ring
              _ = Real.sqrt (p i * q i) / ρ - p i := by rw [hp_sq]
          simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_div, hp1]
          change ρ / ρ - 1 = 0
          rw [div_self hρ_pos.ne', sub_self]
        have hL : ∑ i : Fin N, p i * Real.log (Real.sqrt (q i / p i) / ρ) = -I / 2 - Real.log ρ := by
          have hrew : ∀ i : Fin N,
              p i * Real.log (Real.sqrt (q i / p i) / ρ) =
              -(1 / 2 : ℝ) * (p i * Real.log (p i / q i)) - p i * Real.log ρ := by
            intro i
            have hsq_pos : 0 < Real.sqrt (q i / p i) := Real.sqrt_pos.mpr (div_pos (hq i) (hp i))
            rw [Real.log_div hsq_pos.ne' hρ_pos.ne', Real.log_sqrt (div_nonneg (hq i).le (hp i).le),
                Real.log_div (hq i).ne' (hp i).ne', Real.log_div (hp i).ne' (hq i).ne']
            ring
          simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul]
          dsimp [I]; ring
        linarith
      calc Real.exp (-I / 2) ≤ Real.exp (Real.log ρ) := Real.exp_le_exp.mpr hjens
        _ = ρ := Real.exp_log hρ_pos
    have hlin : 1 - Real.exp (-I / 2) ≤ I / 2 := by
      have h := Real.add_one_le_exp (-I / 2)
      linarith
    refine ⟨⟨by dsimp [H]; linarith, by dsimp [H]; linarith⟩, hmid, by dsimp [H]; linarith, hlin⟩

/-! ============================================================================
    THEOREM 3 — OBSTRUCTION 14.1: EXACT TWO-STATE `ℤ₂` `log 2` WALL
    ============================================================================ -/

/-- **Theorem 3 (`two_state_z2_log2_wall`, Route A Wave 14 Obstruction 14.1):**
    1. Exact binary symmetric mutual information bracket for ALL `c ∈ (0, 1)`:
       `0 < ((1 + c)/2) log(1 + c) + ((1 - c)/2) log(1 - c) < log 2`.
    2. For ANY 2-state `ℤ₂` transfer kernel `K^t = 1 + λ^t σσ'` (`λ ∈ (0, 1)`, `0 < w < T`),
       `c = (λ^w + λ^(T - w)) / (1 + λ^T)` satisfies `0 < c < 1`, certifying `0 < I₀ < log 2`! -/
theorem routeA_w14_two_state_z2_log2_wall :
    (∀ c : ℝ, 0 < c → c < 1 →
      0 < ((1 + c) / 2) * Real.log (1 + c) + ((1 - c) / 2) * Real.log (1 - c) ∧
      ((1 + c) / 2) * Real.log (1 + c) + ((1 - c) / 2) * Real.log (1 - c) < Real.log 2) ∧
    (∀ lam w T : ℝ, 0 < lam → lam < 1 → 0 < w → w < T →
      let c := (lam ^ w + lam ^ (T - w)) / (1 + lam ^ T)
      0 < c ∧ c < 1 ∧
      ((1 + c) / 2) * Real.log (1 + c) + ((1 - c) / 2) * Real.log (1 - c) < Real.log 2) := by
  have hbin : ∀ c : ℝ, 0 < c → c < 1 →
      0 < ((1 + c) / 2) * Real.log (1 + c) + ((1 - c) / 2) * Real.log (1 - c) ∧
      ((1 + c) / 2) * Real.log (1 + c) + ((1 - c) / 2) * Real.log (1 - c) < Real.log 2 := by
    intro c hc0 hc1
    constructor
    · -- Lower bound via strict monotonicity of `g(x) = ((1+x)/2) log(1+x) + ((1-x)/2) log(1-x)` on `[0, 1)`
      let g : ℝ → ℝ := fun x => ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x)
      have hhd : ∀ x : ℝ, -1 < x → x < 1 → HasDerivAt g ((1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))) x := by
        intro x hxm hx1
        have hp : 1 + x ≠ 0 := by linarith
        have hm : 1 - x ≠ 0 := by linarith
        have h1 : HasDerivAt (fun t => ((1 + t) / 2) * Real.log (1 + t))
            ((1 / 2 : ℝ) * Real.log (1 + x) + ((1 + x) / 2) * (1 / (1 + x))) x := by
          have ha : HasDerivAt (fun t => (1 + t) / 2) (1 / 2 : ℝ) x := by
            simpa using ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).div_const 2
          have hb : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log hp
            simpa using this
          exact ha.mul hb
        have h2 : HasDerivAt (fun t => ((1 - t) / 2) * Real.log (1 - t))
            (-(1 / 2 : ℝ) * Real.log (1 - x) + ((1 - x) / 2) * ((-1) / (1 - x))) x := by
          have ha : HasDerivAt (fun t => (1 - t) / 2) (-(1 / 2 : ℝ)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).div_const 2
            convert this using 1; norm_num
          have hb : HasDerivAt (fun t => Real.log (1 - t)) ((-1) / (1 - x)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log hm
            simpa using this
          exact ha.mul hb
        convert h1.add h2 using 1
        rw [Real.log_div hp hm]
        field_simp [hp, hm]; ring
      have hstrict : StrictMonoOn g (Set.Ico (0 : ℝ) 1) := by
        apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
        · intro x hx; exact (hhd x (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Ico] at hx
          rw [(hhd x (by linarith [hx.1]) hx.2).deriv]
          have hgt1 : 1 < (1 + x) / (1 - x) := by
            rw [one_lt_div (by linarith [hx.2])]; linarith [hx.1]
          have hlp : 0 < Real.log ((1 + x) / (1 - x)) := Real.log_pos hgt1
          linarith
      have h0 : g 0 = 0 := by simp [g]
      have hgt : g 0 < g c := hstrict ⟨le_rfl, by norm_num⟩ ⟨hc0.le, hc1⟩ hc0
      rw [h0] at hgt
      exact hgt
    · -- Upper bound (`< log 2`): 1-line monotonicity of `log`!
      have h1 : Real.log (1 + c) < Real.log 2 := Real.log_lt_log (by linarith) (by linarith)
      have h2 : Real.log (1 - c) < Real.log 2 := Real.log_lt_log (by linarith) (by linarith)
      have h3 : ((1 + c) / 2) * Real.log (1 + c) < ((1 + c) / 2) * Real.log 2 :=
        mul_lt_mul_of_pos_left h1 (by linarith)
      have h4 : ((1 - c) / 2) * Real.log (1 - c) < ((1 - c) / 2) * Real.log 2 :=
        mul_lt_mul_of_pos_left h2 (by linarith)
      linarith
  refine ⟨hbin, ?_⟩
  intro lam w T hlam0 hlam1 hw0 hwT c
  have hlw_pos : 0 < lam ^ w := Real.rpow_pos_of_pos hlam0 w
  have hlTw_pos : 0 < lam ^ (T - w) := Real.rpow_pos_of_pos hlam0 (T - w)
  have hlT_pos : 0 < lam ^ T := Real.rpow_pos_of_pos hlam0 T
  have hlw_lt1 : lam ^ w < 1 := Real.rpow_lt_one hlam0.le hlam1 hw0
  have hlTw_lt1 : lam ^ (T - w) < 1 := Real.rpow_lt_one hlam0.le hlam1 (by linarith)
  have hprod : lam ^ w * lam ^ (T - w) = lam ^ T := by
    rw [← Real.rpow_add hlam0]; congr 1; ring
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hc1 : c < 1 := by
    dsimp [c]
    rw [div_lt_one (by linarith)]
    nlinarith [hprod]
  exact ⟨hc0, hc1, (hbin c hc0 hc1).2⟩

/-! ============================================================================
    THEOREM 4 — LEMMA 14.3 STEPS 2–3: UNIFORM LATTICE RIEMANN CELL & WEIGHT BOUND
    ============================================================================ -/

/-- **Theorem 4 (`lattice_riemann_cell_bound`, Route A Wave 14 Lemma 14.3 Steps 2–3):**
    1. Uniform lattice cell bound: for `a ∈ (0, 1]` and `y, z ∈ ℝ⁴` with `‖z - y‖₂² ≤ a²`,
       `1 + ‖z‖₂² ≤ 3(1 + ‖y‖₂²)` and `1 / (1 + ‖y‖₂²)³ ≤ 27 / (1 + ‖z‖₂²)³`.
    2. 4D `ℓ¹ ≤ 2 ℓ²` inequality: `(∑ μ : Fin 4, |v μ|)² ≤ 4 ∑ μ : Fin 4, (v μ)²`.
    3. Exact uniform constant `C_lat = 27 π² / 2 < 133.24`.
    4. Product weight bound: `∏ i : Fin n, (1 + r i)³ ≤ (1 + ∑ i : Fin n, r i)^(3n)` for `r i ≥ 0`! -/
theorem routeA_w14_lattice_riemann_cell_bound :
    (∀ (a : ℝ) (y z : Fin 4 → ℝ), 0 < a → a ≤ 1 →
      (∑ μ : Fin 4, (z μ - y μ) ^ 2 ≤ a ^ 2) →
      1 + ∑ μ : Fin 4, (z μ) ^ 2 ≤ 3 * (1 + ∑ μ : Fin 4, (y μ) ^ 2) ∧
      1 / (1 + ∑ μ : Fin 4, (y μ) ^ 2) ^ 3 ≤ 27 / (1 + ∑ μ : Fin 4, (z μ) ^ 2) ^ 3) ∧
    (∀ v : Fin 4 → ℝ, (∑ μ : Fin 4, |v μ|) ^ 2 ≤ 4 * ∑ μ : Fin 4, (v μ) ^ 2) ∧
    (27 * Real.pi ^ 2 / 2 < 13324 / 100) ∧
    (∀ {n : ℕ} (r : Fin n → ℝ), (∀ i, 0 ≤ r i) →
      ∏ i : Fin n, (1 + r i) ^ 3 ≤ (1 + ∑ i : Fin n, r i) ^ (3 * n)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a y z ha0 ha1 hdist
    have hpt : ∀ μ : Fin 4, (z μ) ^ 2 ≤ 2 * (z μ - y μ) ^ 2 + 2 * (y μ) ^ 2 := by
      intro μ; nlinarith [sq_nonneg (z μ - 2 * y μ)]
    have hsum_z : ∑ μ : Fin 4, (z μ) ^ 2 ≤ 2 * (∑ μ : Fin 4, (z μ - y μ) ^ 2) + 2 * ∑ μ : Fin 4, (y μ) ^ 2 := by
      calc ∑ μ : Fin 4, (z μ) ^ 2
          ≤ ∑ μ : Fin 4, (2 * (z μ - y μ) ^ 2 + 2 * (y μ) ^ 2) := Finset.sum_le_sum (fun μ _ => hpt μ)
        _ = 2 * (∑ μ : Fin 4, (z μ - y μ) ^ 2) + 2 * ∑ μ : Fin 4, (y μ) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have ha2 : a ^ 2 ≤ 1 := by nlinarith
    have hnn_y : 0 ≤ ∑ μ : Fin 4, (y μ) ^ 2 := Finset.sum_nonneg (fun μ _ => sq_nonneg _)
    have hnn_z : 0 ≤ ∑ μ : Fin 4, (z μ) ^ 2 := Finset.sum_nonneg (fun μ _ => sq_nonneg _)
    have h1 : 1 + ∑ μ : Fin 4, (z μ) ^ 2 ≤ 3 * (1 + ∑ μ : Fin 4, (y μ) ^ 2) := by linarith
    refine ⟨h1, ?_⟩
    have hcube : (1 + ∑ μ : Fin 4, (z μ) ^ 2) ^ 3 ≤ 27 * (1 + ∑ μ : Fin 4, (y μ) ^ 2) ^ 3 := by
      have hc := pow_le_pow_left₀ (by linarith) h1 3
      calc (1 + ∑ μ : Fin 4, (z μ) ^ 2) ^ 3
          ≤ (3 * (1 + ∑ μ : Fin 4, (y μ) ^ 2)) ^ 3 := hc
        _ = 27 * (1 + ∑ μ : Fin 4, (y μ) ^ 2) ^ 3 := by ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · intro v
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin 4)))
      (f := fun _ => (1 : ℝ)) (g := fun μ => |v μ|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
               nsmul_eq_mul, mul_one, sq_abs] at hcs
    norm_num at hcs
    exact hcs
  · have hpi := Real.pi_lt_d6
    have hpi0 : 0 < Real.pi := Real.pi_pos
    nlinarith
  · intro n r hr
    have hfactor : ∀ i : Fin n, (1 + r i) ^ 3 ≤ (1 + ∑ j : Fin n, r j) ^ 3 := by
      intro i
      have hle : r i ≤ ∑ j : Fin n, r j := Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)
      exact pow_le_pow_left₀ (by linarith [hr i]) (by linarith) 3
    calc ∏ i : Fin n, (1 + r i) ^ 3
        ≤ ∏ _i : Fin n, (1 + ∑ j : Fin n, r j) ^ 3 :=
          Finset.prod_le_prod (fun i _ => by positivity [hr i]) (fun i _ => hfactor i)
      _ = ((1 + ∑ j : Fin n, r j) ^ 3) ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (1 + ∑ j : Fin n, r j) ^ (3 * n) := by rw [← pow_mul]

/-! ============================================================================
    THEOREM 5 — LEMMA 14.3 STEP 1: GEOMETRIC-MEAN DIAGONAL CANCELLATION
    ============================================================================ -/

/-- **Theorem 5 (`geometric_mean_diagonal_cancel`, Route A Wave 14 Lemma 14.3 Step 1):**
    1. Exact `k`-th root geometric-mean cancellation (ZERO real `rpow` overhead!):
       for any nonempty `S : Finset ι` (`k = S.card ≥ 1`), positive `d`, nonnegative `A`,
       if `∀ i ∈ S, |G| ≤ A i * (d i)^(k * d₀)`, then
       `|G|^k ≤ (∏ i ∈ S, A i) * (∏ i ∈ S, d i ^ d₀)^k` AND
       `(∏ i ∈ S, (d i)^d₀)⁻¹ * |G| ≤ S.sup' hS A`!
    2. Full `2^n` subset expansion Eq. (14.7):
       if every subset `S ⊆ Fin n` obeys `(∏ i ∈ S, (d i)^d₀)⁻¹ * |G| ≤ 2^(|S| d₀) M`, then
       `(∏ i : Fin n, (1 + ((d i)^d₀)⁻¹)) * |G| ≤ 2^(n (d₀ + 1)) M`! -/
theorem routeA_w14_geometric_mean_diagonal_cancel :
    (∀ {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (d A : ι → ℝ) (d0 : ℕ) (G : ℝ),
      (∀ i ∈ S, 0 < d i) → (∀ i ∈ S, 0 ≤ A i) →
      (∀ i ∈ S, |G| ≤ A i * (d i) ^ (S.card * d0)) →
      |G| ^ S.card ≤ (∏ i ∈ S, A i) * (∏ i ∈ S, (d i) ^ d0) ^ S.card ∧
      (∏ i ∈ S, (d i) ^ d0)⁻¹ * |G| ≤ S.sup' hS A) ∧
    (∀ {n : ℕ} (d : Fin n → ℝ) (d0 : ℕ) (G M : ℝ),
      (∀ i, 0 < d i) → 0 ≤ M →
      (∀ S : Finset (Fin n), (∏ i ∈ S, (d i) ^ d0)⁻¹ * |G| ≤ (2 : ℝ) ^ (S.card * d0) * M) →
      (∏ i : Fin n, (1 + ((d i) ^ d0)⁻¹)) * |G| ≤ (2 : ℝ) ^ (n * (d0 + 1)) * M) := by
  refine ⟨?_, ?_⟩
  · intro ι S hS d A d0 G hd hA hG
    have hk_ne : S.card ≠ 0 := (Finset.card_pos.mpr hS).ne'
    have hprod_pow : |G| ^ S.card ≤ (∏ i ∈ S, A i) * (∏ i ∈ S, (d i) ^ d0) ^ S.card := by
      calc |G| ^ S.card
          = ∏ _i ∈ S, |G| := (Finset.prod_const |G|).symm
        _ ≤ ∏ i ∈ S, (A i * (d i) ^ (S.card * d0)) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg G) hG
        _ = (∏ i ∈ S, A i) * ∏ i ∈ S, (d i) ^ (S.card * d0) := Finset.prod_mul_distrib
        _ = (∏ i ∈ S, A i) * (∏ i ∈ S, (d i) ^ d0) ^ S.card := by
            congr 1
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl (fun i _ => ?_)
            rw [← pow_mul, mul_comm]
    refine ⟨hprod_pow, ?_⟩
    set M := S.sup' hS A
    have hM_nn : 0 ≤ M := by
      obtain ⟨i0, hi0⟩ := hS
      exact (hA i0 hi0).trans (Finset.le_sup' A hi0)
    have hprodA : ∏ i ∈ S, A i ≤ M ^ S.card := by
      calc ∏ i ∈ S, A i
          ≤ ∏ _i ∈ S, M := Finset.prod_le_prod hA (fun i hi => Finset.le_sup' A hi)
        _ = M ^ S.card := Finset.prod_const M
    have hD_pos : 0 < ∏ i ∈ S, (d i) ^ d0 :=
      Finset.prod_pos (fun i hi => pow_pos (hd i hi) d0)
    have hpow_le : |G| ^ S.card ≤ (M * ∏ i ∈ S, (d i) ^ d0) ^ S.card := by
      rw [mul_pow]
      exact hprod_pow.trans (mul_le_mul_of_nonneg_right hprodA (pow_nonneg hD_pos.le _))
    have hlin : |G| ≤ M * ∏ i ∈ S, (d i) ^ d0 :=
      le_of_pow_le_pow_left₀ hk_ne (mul_nonneg hM_nn hD_pos.le) hpow_le
    rw [inv_mul_eq_div, div_le_iff₀ hD_pos]
    exact hlin
  · intro n d d0 G M hd hM hsub
    have hexp : ∏ i : Fin n, (1 + ((d i) ^ d0)⁻¹) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, (∏ i ∈ S, (d i) ^ d0)⁻¹ := by
      have h1 := Finset.prod_one_add (s := (Finset.univ : Finset (Fin n))) (f := fun i => ((d i) ^ d0)⁻¹)
      rw [h1]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [Finset.prod_inv_distrib]
    rw [hexp, Finset.sum_mul]
    calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, (∏ i ∈ S, (d i) ^ d0)⁻¹ * |G|
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, (2 : ℝ) ^ (S.card * d0) * M :=
          Finset.sum_le_sum (fun S _ => hsub S)
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powerset, (2 : ℝ) ^ (n * d0) * M := by
          refine Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_right ?_ hM)
          have hcard : S.card ≤ n := by
            calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
              _ = n := Fintype.card_fin n
          exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right d0 hcard)
      _ = (((Finset.univ : Finset (Fin n)).powerset).card : ℝ) * ((2 : ℝ) ^ (n * d0) * M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ (n * d0) * M) := by
          rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
          push_cast; rfl
      _ = (2 : ℝ) ^ (n * (d0 + 1)) * M := by
          rw [← mul_assoc, ← pow_add]
          congr 2; ring

end SwarmWave14

/-! ============================================================================
    COMPLETE AXIOM AUDIT (ALL 5 WAVE 14 THEOREMS)
    ============================================================================ -/
#print axioms SwarmWave14.routeA_w14_jeffreys_hellinger_sharp
#print axioms SwarmWave14.routeA_w14_hellinger_half_vs_renyi_twothirds
#print axioms SwarmWave14.routeA_w14_two_state_z2_log2_wall
#print axioms SwarmWave14.routeA_w14_lattice_riemann_cell_bound
#print axioms SwarmWave14.routeA_w14_geometric_mean_diagonal_cancel
