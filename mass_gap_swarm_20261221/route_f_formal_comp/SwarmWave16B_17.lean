/-
  SwarmWave16B_17.lean

  Wave 17 Formal Certification (Part 1 of 2 — 17 / 17 Red-Team Green-Lit Theorems):
  Formalizes all 17 algebraic, analytic, spectral, combinatorial, and matrix cores
  cleared with `18 / 18 FULL PASS` in `route_e_redteam/AUDIT_WAVE14B_15D_17A_AND_OPENAI_GRID.md`:

  - Part I — Route B Wave 14 (7 Theorems, `WAVE14_BEYOND_04612_AND_WILSON_AVERAGED_W2.md`):
      1. `routeB_w14_sturm_barta_l1_identity`
      2. `routeB_w14_sturm_barta_l0_susy_identity`
      3. `routeB_w14_barta_general_l_ge_l_l_plus_2`
      4. `routeB_w14_s3_singularity_free_f1_minus_f2`
      5. `routeB_w14_k2222_exact_pseudoinverse`
      6. `routeB_w14_b8star_gaussian_odd_vertex_y_minus_one_seventh`
      7. `routeB_w14_coupling_invariant_peierls_cs`

  - Part II — Route D Wave 15 (5 Theorems, `WAVE15_POLYMER_REBLOCKING_B1_AND_COVARIANT_B2.md`):
      8. `routeD_w15_checkerboard_large_polymer_drop`       (`D15-1`)
      9. `routeD_w15_perm24_triangle_and_selfloop_area`     (`D15-2`)
     10. `routeD_w15_unit_quat_cross_norm_domination`       (`D15-3`)
     11. `routeD_w15_inv_sort_avg_local_area`               (`D15-4`)
     12. `routeD_w15_young_alpha18_splitting_positivity`    (`D15-5`)

  - Part III — Route A Wave 17 (5 Theorems, `WAVE17_ALL_DEPTH_SJ_EXIT_AND_INTEGRAL_BRIDGE.md`):
     13. `routeA_w17_general_v_purity_gap_inversion`        (Lemma 17.1)
     14. `routeA_w17_aspect_v_volume_error_invariance`      (Theorem 17B)
     15. `routeA_w17_op_norm_six_by_six_bilinear_bound`     (Lemma 17.A2)
     16. `routeA_w17_discrete_cross_leibniz_product`        (Lemma 17.A3)
     17. `routeA_w17_holley_stroock_chord_variance_lift`    (Lemma 17.A1)

  Lean 4.28.0 + Mathlib. ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO custom `axiom`. Audited via `#print axioms` strictly on
  `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib

open scoped BigOperators
open Real Finset

namespace SwarmWave16B_17

/-! ============================================================================
    PART I — ROUTE B WAVE 14 (7 THEOREMS)
    ============================================================================ -/

/-- Helper: exact positive-root existence for the Sturm–Barta quadratic
`5 c = α (1 - c²)` (`α ≥ 0`), yielding `c ∈ [0, 1)`. -/
private lemma sturm_barta_root_exists (α : ℝ) (hα : 0 ≤ α) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ 5 * c = α * (1 - c ^ 2) := by
  by_cases h0 : α = 0
  · refine ⟨0, le_rfl, zero_lt_one, by simp [h0]⟩
  · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm h0)
    have hD : 0 ≤ 25 + 4 * α ^ 2 := by positivity
    set s := Real.sqrt (25 + 4 * α ^ 2)
    have hs_sq : s ^ 2 = 25 + 4 * α ^ 2 := Real.sq_sqrt hD
    have hs_gt5 : 5 < s := by
      have : (5 : ℝ) ^ 2 < 25 + 4 * α ^ 2 := by nlinarith
      calc (5 : ℝ) = Real.sqrt ((5 : ℝ) ^ 2) := by norm_num
        _ < Real.sqrt (25 + 4 * α ^ 2) := Real.sqrt_lt_sqrt (by norm_num) this
    have hs_lt : s < 5 + 2 * α := by
      have hsq : 25 + 4 * α ^ 2 < (5 + 2 * α) ^ 2 := by nlinarith
      calc s = Real.sqrt (25 + 4 * α ^ 2) := rfl
        _ < Real.sqrt ((5 + 2 * α) ^ 2) := Real.sqrt_lt_sqrt hD hsq
        _ = 5 + 2 * α := Real.sqrt_sq (by linarith)
    refine ⟨(s - 5) / (2 * α), ?_, ?_, ?_⟩
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]
      linarith
    · have h2α : (2 * α : ℝ) ≠ 0 := by linarith
      field_simp [h2α]
      nlinarith [hs_sq]

/-- Helper: exact first and second derivatives of `Φ(θ) = sin θ * (cos θ - c) * exp(a cos θ)`. -/
private lemma hasDerivAt_sturm_barta_phi (a c θ : ℝ) :
    let Φ : ℝ → ℝ := fun t => Real.sin t * (Real.cos t - c) * Real.exp (a * Real.cos t)
    let Φ' : ℝ → ℝ := fun t =>
      (Real.cos t * (Real.cos t - c) - Real.sin t ^ 2
        - a * Real.sin t ^ 2 * (Real.cos t - c)) * Real.exp (a * Real.cos t)
    let Φ'' : ℝ → ℝ := fun t =>
      ((-4 * Real.cos t * Real.sin t + c * Real.sin t
        - 2 * a * Real.sin t * Real.cos t * (Real.cos t - c) + a * Real.sin t ^ 3)
        - a * Real.sin t * (Real.cos t * (Real.cos t - c) - Real.sin t ^ 2
          - a * Real.sin t ^ 2 * (Real.cos t - c))) * Real.exp (a * Real.cos t)
    HasDerivAt Φ (Φ' θ) θ ∧ HasDerivAt Φ' (Φ'' θ) θ := by
  intro Φ Φ' Φ''
  have h1 : ∀ t, HasDerivAt Φ (Φ' t) t := by
    intro t
    have hs : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have hc : HasDerivAt (fun x => Real.cos x - c) (-Real.sin t) t :=
      (Real.hasDerivAt_cos t).sub_const c
    have he : HasDerivAt (fun x => Real.exp (a * Real.cos x))
        (Real.exp (a * Real.cos t) * (a * -Real.sin t)) t := by
      simpa using ((Real.hasDerivAt_cos t).const_mul a).exp
    have hprod := (hs.mul hc).mul he
    convert hprod using 1
    simp only [Φ', Pi.mul_apply]
    ring
  have h2 : HasDerivAt Φ' (Φ'' θ) θ := by
    have hs : HasDerivAt Real.sin (Real.cos θ) θ := Real.hasDerivAt_sin θ
    have hc : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
    have hcc : HasDerivAt (fun x => Real.cos x - c) (-Real.sin θ) θ := hc.sub_const c
    have hs2 : HasDerivAt (fun x => Real.sin x ^ 2) (2 * Real.sin θ ^ 1 * Real.cos θ) θ := by
      simpa using hs.pow 2
    have hA : HasDerivAt (fun x => Real.cos x * (Real.cos x - c) - Real.sin x ^ 2
        - a * Real.sin x ^ 2 * (Real.cos x - c))
        ((-Real.sin θ) * (Real.cos θ - c) + Real.cos θ * (-Real.sin θ)
          - (2 * Real.sin θ ^ 1 * Real.cos θ)
          - ((a * (2 * Real.sin θ ^ 1 * Real.cos θ)) * (Real.cos θ - c)
            + (a * Real.sin θ ^ 2) * (-Real.sin θ))) θ :=
      ((hc.mul hcc).sub hs2).sub ((hs2.const_mul a).mul hcc)
    have he : HasDerivAt (fun x => Real.exp (a * Real.cos x))
        (Real.exp (a * Real.cos θ) * (a * -Real.sin θ)) θ := by
      simpa using (hc.const_mul a).exp
    convert hA.mul he using 1
    simp only [Φ'']
    ring
  exact ⟨h1 θ, h2⟩

/-- Theorem 1 (`routeB_w14_sturm_barta_l1_identity`, Route B Wave 14 Thm W14-1A, `ℓ = 1`):
Exact Sturm–Barta differential operator identity on `S³` for `Φ₁(θ) = sin θ (cos θ - c₁) exp(a cos θ)`
at `a = -2r/7` and `5 c₁ = (3r/7)(1 - c₁²)`:
1. Unique root `c₁ ∈ [0, 1)` exists for every `r ≥ 0`.
2. Exact operator identity `-(Φ₁'' + (2 cot θ - r sin θ) Φ₁' - (2/sin²θ) Φ₁) = (8 + (3/7) r c₁ + (10/49) r² sin²θ) Φ₁`
   at every `θ` with `sin θ ≠ 0`.
3. Uniform spectral lower bound `8 + (3/7) r c₁ + (10/49) r² sin²θ ≥ 8` for all `r ≥ 0, c₁ ≥ 0, θ ∈ ℝ`. -/
theorem routeB_w14_sturm_barta_l1_identity :
    (∀ r : ℝ, 0 ≤ r → ∃ c₁ : ℝ, 0 ≤ c₁ ∧ c₁ < 1 ∧ 5 * c₁ = (3 * r / 7) * (1 - c₁ ^ 2)) ∧
    (∀ r c₁ θ : ℝ, 5 * c₁ = (3 * r / 7) * (1 - c₁ ^ 2) → Real.sin θ ≠ 0 →
      let a := -(2 * r / 7)
      let Φ : ℝ → ℝ := fun t => Real.sin t * (Real.cos t - c₁) * Real.exp (a * Real.cos t)
      let Φ' : ℝ → ℝ := fun t =>
        (Real.cos t * (Real.cos t - c₁) - Real.sin t ^ 2
          - a * Real.sin t ^ 2 * (Real.cos t - c₁)) * Real.exp (a * Real.cos t)
      ∃ Φ'' : ℝ, HasDerivAt Φ (Φ' θ) θ ∧ HasDerivAt Φ' Φ'' θ ∧
        -(Φ'' + (2 * Real.cos θ / Real.sin θ - r * Real.sin θ) * Φ' θ
          - (2 / Real.sin θ ^ 2) * Φ θ) =
        (8 + 3 / 7 * r * c₁ + 10 / 49 * r ^ 2 * Real.sin θ ^ 2) * Φ θ) ∧
    (∀ r c₁ θ : ℝ, 0 ≤ r → 0 ≤ c₁ →
      8 ≤ 8 + 3 / 7 * r * c₁ + 10 / 49 * r ^ 2 * Real.sin θ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    exact sturm_barta_root_exists (3 * r / 7) (by positivity)
  · intro r c₁ θ hc₁ hsin
    set a := -(2 * r / 7)
    have hd := hasDerivAt_sturm_barta_phi a c₁ θ
    refine ⟨_, hd.1, hd.2, ?_⟩
    have hpyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hsin2 : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hsin
    have hpoly : 35 * c₁ = 3 * r * (1 - c₁ ^ 2) := by linarith
    have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
    have hs3 : Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) := by
      calc Real.sin θ ^ 3 = Real.sin θ * Real.sin θ ^ 2 := by ring
        _ = Real.sin θ * (1 - Real.cos θ ^ 2) := by rw [hs2]
    have hkey :
        -((((-(4 * Real.cos θ * Real.sin θ) + c₁ * Real.sin θ
          - 2 * a * Real.sin θ * Real.cos θ * (Real.cos θ - c₁) + a * Real.sin θ ^ 3)
          - a * Real.sin θ * (Real.cos θ * (Real.cos θ - c₁) - Real.sin θ ^ 2
            - a * Real.sin θ ^ 2 * (Real.cos θ - c₁))) * Real.sin θ ^ 2
          + (2 * Real.cos θ - r * Real.sin θ ^ 2) *
            (Real.cos θ * (Real.cos θ - c₁) - Real.sin θ ^ 2
              - a * Real.sin θ ^ 2 * (Real.cos θ - c₁)) * Real.sin θ
          - 2 * (Real.sin θ * (Real.cos θ - c₁))))
        = (8 + 3 / 7 * r * c₁ + 10 / 49 * r ^ 2 * Real.sin θ ^ 2) *
          (Real.sin θ * (Real.cos θ - c₁)) * Real.sin θ ^ 2 := by
      dsimp only [a]
      rw [hs3, hs2]
      linear_combination -(1 / 7 : ℝ) * Real.sin θ * (Real.cos θ ^ 2 - 1) * hpoly
    apply mul_right_cancel₀ hsin2
    have hterm1 : (2 * Real.cos θ / Real.sin θ - r * Real.sin θ) *
        ((Real.cos θ * (Real.cos θ - c₁) - Real.sin θ ^ 2
          - a * Real.sin θ ^ 2 * (Real.cos θ - c₁)) * Real.exp (a * Real.cos θ)) * Real.sin θ ^ 2 =
        (2 * Real.cos θ - r * Real.sin θ ^ 2) *
        (Real.cos θ * (Real.cos θ - c₁) - Real.sin θ ^ 2
          - a * Real.sin θ ^ 2 * (Real.cos θ - c₁)) * Real.sin θ * Real.exp (a * Real.cos θ) := by
      field_simp [hsin]
    have hterm2 : (2 / Real.sin θ ^ 2) *
        (Real.sin θ * (Real.cos θ - c₁) * Real.exp (a * Real.cos θ)) * Real.sin θ ^ 2 =
        2 * (Real.sin θ * (Real.cos θ - c₁)) * Real.exp (a * Real.cos θ) := by
      field_simp [hsin2]
    dsimp only
    calc
      -((((-4 * Real.cos θ * Real.sin θ + c₁ * Real.sin θ
          - 2 * a * Real.sin θ * Real.cos θ * (Real.cos θ - c₁) + a * Real.sin θ ^ 3)
          - a * Real.sin θ * (Real.cos θ * (Real.cos θ - c₁) - Real.sin θ ^ 2
            - a * Real.sin θ ^ 2 * (Real.cos θ - c₁))) * Real.exp (a * Real.cos θ))
        + (2 * Real.cos θ / Real.sin θ - r * Real.sin θ) *
          ((Real.cos θ * (Real.cos θ - c₁) - Real.sin θ ^ 2
            - a * Real.sin θ ^ 2 * (Real.cos θ - c₁)) * Real.exp (a * Real.cos θ))
        - 2 / Real.sin θ ^ 2 * (Real.sin θ * (Real.cos θ - c₁) * Real.exp (a * Real.cos θ)))
        * Real.sin θ ^ 2
        = -((((-(4 * Real.cos θ * Real.sin θ) + c₁ * Real.sin θ
            - 2 * a * Real.sin θ * Real.cos θ * (Real.cos θ - c₁) + a * Real.sin θ ^ 3)
            - a * Real.sin θ * (Real.cos θ * (Real.cos θ - c₁) - Real.sin θ ^ 2
              - a * Real.sin θ ^ 2 * (Real.cos θ - c₁))) * Real.exp (a * Real.cos θ) * Real.sin θ ^ 2)
          + (2 * Real.cos θ / Real.sin θ - r * Real.sin θ) *
            ((Real.cos θ * (Real.cos θ - c₁) - Real.sin θ ^ 2
              - a * Real.sin θ ^ 2 * (Real.cos θ - c₁)) * Real.exp (a * Real.cos θ)) * Real.sin θ ^ 2
          - 2 / Real.sin θ ^ 2 * (Real.sin θ * (Real.cos θ - c₁) * Real.exp (a * Real.cos θ)) * Real.sin θ ^ 2) := by
            ring
      _ = -((((-(4 * Real.cos θ * Real.sin θ) + c₁ * Real.sin θ
            - 2 * a * Real.sin θ * Real.cos θ * (Real.cos θ - c₁) + a * Real.sin θ ^ 3)
            - a * Real.sin θ * (Real.cos θ * (Real.cos θ - c₁) - Real.sin θ ^ 2
              - a * Real.sin θ ^ 2 * (Real.cos θ - c₁))) * Real.sin θ ^ 2
          + (2 * Real.cos θ - r * Real.sin θ ^ 2) *
            (Real.cos θ * (Real.cos θ - c₁) - Real.sin θ ^ 2
              - a * Real.sin θ ^ 2 * (Real.cos θ - c₁)) * Real.sin θ
          - 2 * (Real.sin θ * (Real.cos θ - c₁)))) * Real.exp (a * Real.cos θ) := by
            rw [hterm1, hterm2]; ring
      _ = ((8 + 3 / 7 * r * c₁ + 10 / 49 * r ^ 2 * Real.sin θ ^ 2) *
          (Real.sin θ * (Real.cos θ - c₁)) * Real.sin θ ^ 2) * Real.exp (a * Real.cos θ) := by
            rw [hkey]
      _ = (8 + 3 / 7 * r * c₁ + 10 / 49 * r ^ 2 * Real.sin θ ^ 2) *
          (Real.sin θ * (Real.cos θ - c₁) * Real.exp (a * Real.cos θ)) * Real.sin θ ^ 2 := by ring
  · intro r c₁ θ hr hc₁
    nlinarith [sq_nonneg (r * Real.sin θ)]

/-- Theorem 2 (`routeB_w14_sturm_barta_l0_susy_identity`, Route B Wave 14 Thm W14-1A, `ℓ = 0` SUSY):
Exact Sturm–Barta SUSY differential operator identity for `Φ₀(θ) = sin θ (cos θ - c₀) exp(a cos θ)`
at `a = -3r/7` and `5 c₀ = (r/7)(1 - c₀²)`:
1. Unique root `c₀ ∈ [0, 1)` exists for every `r ≥ 0`.
2. Exact operator identity `-(Φ₀'' + (2 cot θ - r sin θ) Φ₀' - (2/sin²θ) Φ₀) + r cos θ Φ₀
   = (8 + (1/7) r c₀ + (12/49) r² sin²θ) Φ₀`.
3. Uniform spectral lower bound `8 + (1/7) r c₀ + (12/49) r² sin²θ ≥ 8` for all `r ≥ 0, c₀ ≥ 0, θ ∈ ℝ`. -/
theorem routeB_w14_sturm_barta_l0_susy_identity :
    (∀ r : ℝ, 0 ≤ r → ∃ c₀ : ℝ, 0 ≤ c₀ ∧ c₀ < 1 ∧ 5 * c₀ = (r / 7) * (1 - c₀ ^ 2)) ∧
    (∀ r c₀ θ : ℝ, 5 * c₀ = (r / 7) * (1 - c₀ ^ 2) → Real.sin θ ≠ 0 →
      let a := -(3 * r / 7)
      let Φ : ℝ → ℝ := fun t => Real.sin t * (Real.cos t - c₀) * Real.exp (a * Real.cos t)
      let Φ' : ℝ → ℝ := fun t =>
        (Real.cos t * (Real.cos t - c₀) - Real.sin t ^ 2
          - a * Real.sin t ^ 2 * (Real.cos t - c₀)) * Real.exp (a * Real.cos t)
      ∃ Φ'' : ℝ, HasDerivAt Φ (Φ' θ) θ ∧ HasDerivAt Φ' Φ'' θ ∧
        -(Φ'' + (2 * Real.cos θ / Real.sin θ - r * Real.sin θ) * Φ' θ
          - (2 / Real.sin θ ^ 2) * Φ θ) + r * Real.cos θ * Φ θ =
        (8 + 1 / 7 * r * c₀ + 12 / 49 * r ^ 2 * Real.sin θ ^ 2) * Φ θ) ∧
    (∀ r c₀ θ : ℝ, 0 ≤ r → 0 ≤ c₀ →
      8 ≤ 8 + 1 / 7 * r * c₀ + 12 / 49 * r ^ 2 * Real.sin θ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    exact sturm_barta_root_exists (r / 7) (by positivity)
  · intro r c₀ θ hc₀ hsin
    set a := -(3 * r / 7)
    have hd := hasDerivAt_sturm_barta_phi a c₀ θ
    refine ⟨_, hd.1, hd.2, ?_⟩
    have hpyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hsin2 : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hsin
    have hpoly : 35 * c₀ = r * (1 - c₀ ^ 2) := by linarith
    have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
    have hs3 : Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) := by
      calc Real.sin θ ^ 3 = Real.sin θ * Real.sin θ ^ 2 := by ring
        _ = Real.sin θ * (1 - Real.cos θ ^ 2) := by rw [hs2]
    have hkey :
        -((((-(4 * Real.cos θ * Real.sin θ) + c₀ * Real.sin θ
          - 2 * a * Real.sin θ * Real.cos θ * (Real.cos θ - c₀) + a * Real.sin θ ^ 3)
          - a * Real.sin θ * (Real.cos θ * (Real.cos θ - c₀) - Real.sin θ ^ 2
            - a * Real.sin θ ^ 2 * (Real.cos θ - c₀))) * Real.sin θ ^ 2
          + (2 * Real.cos θ - r * Real.sin θ ^ 2) *
            (Real.cos θ * (Real.cos θ - c₀) - Real.sin θ ^ 2
              - a * Real.sin θ ^ 2 * (Real.cos θ - c₀)) * Real.sin θ
          - 2 * (Real.sin θ * (Real.cos θ - c₀))))
        + r * Real.cos θ * (Real.sin θ * (Real.cos θ - c₀)) * Real.sin θ ^ 2
        = (8 + 1 / 7 * r * c₀ + 12 / 49 * r ^ 2 * Real.sin θ ^ 2) *
          (Real.sin θ * (Real.cos θ - c₀)) * Real.sin θ ^ 2 := by
      dsimp only [a]
      rw [hs3, hs2]
      linear_combination -(1 / 7 : ℝ) * Real.sin θ * (Real.cos θ ^ 2 - 1) * hpoly
    apply mul_right_cancel₀ hsin2
    have hterm1 : (2 * Real.cos θ / Real.sin θ - r * Real.sin θ) *
        ((Real.cos θ * (Real.cos θ - c₀) - Real.sin θ ^ 2
          - a * Real.sin θ ^ 2 * (Real.cos θ - c₀)) * Real.exp (a * Real.cos θ)) * Real.sin θ ^ 2 =
        (2 * Real.cos θ - r * Real.sin θ ^ 2) *
        (Real.cos θ * (Real.cos θ - c₀) - Real.sin θ ^ 2
          - a * Real.sin θ ^ 2 * (Real.cos θ - c₀)) * Real.sin θ * Real.exp (a * Real.cos θ) := by
      field_simp [hsin]
    have hterm2 : (2 / Real.sin θ ^ 2) *
        (Real.sin θ * (Real.cos θ - c₀) * Real.exp (a * Real.cos θ)) * Real.sin θ ^ 2 =
        2 * (Real.sin θ * (Real.cos θ - c₀)) * Real.exp (a * Real.cos θ) := by
      field_simp [hsin2]
    dsimp only
    calc
      (-((((-4 * Real.cos θ * Real.sin θ + c₀ * Real.sin θ
          - 2 * a * Real.sin θ * Real.cos θ * (Real.cos θ - c₀) + a * Real.sin θ ^ 3)
          - a * Real.sin θ * (Real.cos θ * (Real.cos θ - c₀) - Real.sin θ ^ 2
            - a * Real.sin θ ^ 2 * (Real.cos θ - c₀))) * Real.exp (a * Real.cos θ))
        + (2 * Real.cos θ / Real.sin θ - r * Real.sin θ) *
          ((Real.cos θ * (Real.cos θ - c₀) - Real.sin θ ^ 2
            - a * Real.sin θ ^ 2 * (Real.cos θ - c₀)) * Real.exp (a * Real.cos θ))
        - 2 / Real.sin θ ^ 2 * (Real.sin θ * (Real.cos θ - c₀) * Real.exp (a * Real.cos θ)))
        + r * Real.cos θ * (Real.sin θ * (Real.cos θ - c₀) * Real.exp (a * Real.cos θ)))
        * Real.sin θ ^ 2
        = -((((-(4 * Real.cos θ * Real.sin θ) + c₀ * Real.sin θ
            - 2 * a * Real.sin θ * Real.cos θ * (Real.cos θ - c₀) + a * Real.sin θ ^ 3)
            - a * Real.sin θ * (Real.cos θ * (Real.cos θ - c₀) - Real.sin θ ^ 2
              - a * Real.sin θ ^ 2 * (Real.cos θ - c₀))) * Real.exp (a * Real.cos θ) * Real.sin θ ^ 2)
          + (2 * Real.cos θ / Real.sin θ - r * Real.sin θ) *
            ((Real.cos θ * (Real.cos θ - c₀) - Real.sin θ ^ 2
              - a * Real.sin θ ^ 2 * (Real.cos θ - c₀)) * Real.exp (a * Real.cos θ)) * Real.sin θ ^ 2
          - 2 / Real.sin θ ^ 2 * (Real.sin θ * (Real.cos θ - c₀) * Real.exp (a * Real.cos θ)) * Real.sin θ ^ 2)
          + r * Real.cos θ * (Real.sin θ * (Real.cos θ - c₀) * Real.exp (a * Real.cos θ)) * Real.sin θ ^ 2 := by
            ring
      _ = (-((((-(4 * Real.cos θ * Real.sin θ) + c₀ * Real.sin θ
            - 2 * a * Real.sin θ * Real.cos θ * (Real.cos θ - c₀) + a * Real.sin θ ^ 3)
            - a * Real.sin θ * (Real.cos θ * (Real.cos θ - c₀) - Real.sin θ ^ 2
              - a * Real.sin θ ^ 2 * (Real.cos θ - c₀))) * Real.sin θ ^ 2
          + (2 * Real.cos θ - r * Real.sin θ ^ 2) *
            (Real.cos θ * (Real.cos θ - c₀) - Real.sin θ ^ 2
              - a * Real.sin θ ^ 2 * (Real.cos θ - c₀)) * Real.sin θ
          - 2 * (Real.sin θ * (Real.cos θ - c₀))))
          + r * Real.cos θ * (Real.sin θ * (Real.cos θ - c₀)) * Real.sin θ ^ 2)
            * Real.exp (a * Real.cos θ) := by
            rw [hterm1, hterm2]; ring
      _ = ((8 + 1 / 7 * r * c₀ + 12 / 49 * r ^ 2 * Real.sin θ ^ 2) *
          (Real.sin θ * (Real.cos θ - c₀)) * Real.sin θ ^ 2) * Real.exp (a * Real.cos θ) := by
            rw [hkey]
      _ = (8 + 1 / 7 * r * c₀ + 12 / 49 * r ^ 2 * Real.sin θ ^ 2) *
          (Real.sin θ * (Real.cos θ - c₀) * Real.exp (a * Real.cos θ)) * Real.sin θ ^ 2 := by ring
  · intro r c₀ θ hr hc₀
    nlinarith [sq_nonneg (r * Real.sin θ)]

/-- Theorem 3 (`routeB_w14_barta_general_l_ge_l_l_plus_2`, Route B Wave 14 Thm W14-1A, `ℓ ≥ 2`):
For ALL `ℓ : ℕ` with `2 ≤ ℓ`, all `r ≥ 0`, and all `θ` with `sin θ ≠ 0`, setting
`a = -(ℓ r) / (2ℓ + 3)` and `φ_ℓ(θ) = sin^ℓ θ * exp(a cos θ)`:
1. Exact `HasDerivAt` Barta differential identity:
   `-(φ_ℓ'' + (2 cot θ - r sin θ) φ_ℓ' - (ℓ(ℓ+1)/sin²θ) φ_ℓ)
     = (ℓ(ℓ+2) + ℓ(ℓ+3) r² / (2ℓ+3)² * sin²θ) φ_ℓ`.
2. Uniform lower bound `ℓ(ℓ+2) + ℓ(ℓ+3) r² / (2ℓ+3)² * sin²θ ≥ ℓ(ℓ+2) ≥ 8`. -/
theorem routeB_w14_barta_general_l_ge_l_l_plus_2 (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (r θ : ℝ) :
    let L : ℝ := (ℓ : ℝ)
    let a : ℝ := -(L * r) / (2 * L + 3)
    (Real.sin θ ≠ 0 →
      let φ : ℝ → ℝ := fun t => Real.sin t ^ ℓ * Real.exp (a * Real.cos t)
      let φ' : ℝ → ℝ := fun t =>
        (L * Real.sin t ^ (ℓ - 1) * Real.cos t - a * Real.sin t ^ (ℓ + 1)) * Real.exp (a * Real.cos t)
      ∃ φ'' : ℝ, HasDerivAt φ (φ' θ) θ ∧ HasDerivAt φ' φ'' θ ∧
        -(φ'' + (2 * Real.cos θ / Real.sin θ - r * Real.sin θ) * φ' θ
          - (L * (L + 1) / Real.sin θ ^ 2) * φ θ) =
        (L * (L + 2) + L * (L + 3) * r ^ 2 / (2 * L + 3) ^ 2 * Real.sin θ ^ 2) * φ θ) ∧
    (8 ≤ L * (L + 2) ∧
      L * (L + 2) ≤ L * (L + 2) + L * (L + 3) * r ^ 2 / (2 * L + 3) ^ 2 * Real.sin θ ^ 2) := by
  intro L a
  have hL2 : (2 : ℝ) ≤ L := by dsimp only [L]; exact_mod_cast hℓ
  have h2L3 : (2 * L + 3 : ℝ) ≠ 0 := by linarith
  have hℓ_pos : 1 ≤ ℓ := by omega
  have hℓ_sub : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ_pos
  have hℓ_sub2 : ℓ - 2 + 2 = ℓ := Nat.sub_add_cancel hℓ
  constructor
  · intro hsin
    set φ : ℝ → ℝ := fun t => Real.sin t ^ ℓ * Real.exp (a * Real.cos t)
    set φ' : ℝ → ℝ := fun t =>
      (L * Real.sin t ^ (ℓ - 1) * Real.cos t - a * Real.sin t ^ (ℓ + 1)) * Real.exp (a * Real.cos t)
    have hderiv1 : ∀ t, HasDerivAt φ (φ' t) t := by
      intro t
      have hs : HasDerivAt (fun x => Real.sin x ^ ℓ) (L * Real.sin t ^ (ℓ - 1) * Real.cos t) t := by
        simpa [L] using (Real.hasDerivAt_sin t).pow ℓ
      have he : HasDerivAt (fun x => Real.exp (a * Real.cos x))
          (Real.exp (a * Real.cos t) * (a * -Real.sin t)) t := by
        simpa using ((Real.hasDerivAt_cos t).const_mul a).exp
      convert hs.mul he using 1
      simp only [φ', pow_succ]
      ring
    set D : ℝ :=
      (L * (((ℓ - 1 : ℕ) : ℝ) * Real.sin θ ^ (ℓ - 2) * Real.cos θ ^ 2 - Real.sin θ ^ ℓ)
        - a * (((ℓ + 1 : ℕ) : ℝ) * Real.sin θ ^ ℓ * Real.cos θ))
      - a * Real.sin θ * (L * Real.sin θ ^ (ℓ - 1) * Real.cos θ
          - a * Real.sin θ ^ (ℓ + 1))
    have hderiv2 : HasDerivAt φ' (D * Real.exp (a * Real.cos θ)) θ := by
      have hs1 : HasDerivAt (fun x => Real.sin x ^ (ℓ - 1))
          (((ℓ - 1 : ℕ) : ℝ) * Real.sin θ ^ (ℓ - 2) * Real.cos θ) θ := by
        have h := (Real.hasDerivAt_sin θ).pow (ℓ - 1)
        have hsub : ℓ - 1 - 1 = ℓ - 2 := by omega
        simpa [hsub] using h
      have hc : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
      have hs_p1 : HasDerivAt (fun x => Real.sin x ^ (ℓ + 1))
          (((ℓ + 1 : ℕ) : ℝ) * Real.sin θ ^ ℓ * Real.cos θ) θ := by
        simpa using (Real.hasDerivAt_sin θ).pow (ℓ + 1)
      have hterm1 : HasDerivAt (fun x => L * Real.sin x ^ (ℓ - 1) * Real.cos x)
          (L * (((ℓ - 1 : ℕ) : ℝ) * Real.sin θ ^ (ℓ - 2) * Real.cos θ ^ 2 - Real.sin θ ^ ℓ)) θ := by
        convert (hs1.const_mul L).mul hc using 1
        have hpow : Real.sin θ ^ (ℓ - 1) * Real.sin θ = Real.sin θ ^ ℓ := by
          rw [← pow_succ, hℓ_sub]
        linear_combination L * hpow
      have hpre : HasDerivAt (fun x => L * Real.sin x ^ (ℓ - 1) * Real.cos x - a * Real.sin x ^ (ℓ + 1))
          (L * (((ℓ - 1 : ℕ) : ℝ) * Real.sin θ ^ (ℓ - 2) * Real.cos θ ^ 2 - Real.sin θ ^ ℓ)
            - a * (((ℓ + 1 : ℕ) : ℝ) * Real.sin θ ^ ℓ * Real.cos θ)) θ :=
        hterm1.sub (hs_p1.const_mul a)
      have he : HasDerivAt (fun x => Real.exp (a * Real.cos x))
          (Real.exp (a * Real.cos θ) * (a * -Real.sin θ)) θ := by
        simpa using (hc.const_mul a).exp
      convert hpre.mul he using 1
      simp only [D]
      ring
    refine ⟨D * Real.exp (a * Real.cos θ), hderiv1 θ, hderiv2, ?_⟩
    have hpyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hsin2 : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hsin
    have hcast1 : ((ℓ - 1 : ℕ) : ℝ) = L - 1 := by
      have : ((ℓ - 1 : ℕ) : ℝ) + 1 = L := by dsimp only [L]; exact_mod_cast hℓ_sub
      linarith
    have hcast2 : ((ℓ + 1 : ℕ) : ℝ) = L + 1 := by push_cast; rfl
    have hpow0 : Real.sin θ ^ (ℓ - 2) * Real.sin θ ^ 2 = Real.sin θ ^ ℓ := by
      rw [← pow_add, hℓ_sub2]
    have hpow1 : Real.sin θ ^ (ℓ - 1) * Real.sin θ = Real.sin θ ^ ℓ := by
      rw [← pow_succ, hℓ_sub]
    have hpow_p1 : Real.sin θ ^ (ℓ + 1) = Real.sin θ ^ ℓ * Real.sin θ := by rw [pow_succ]
    -- Factor out φ θ = sin^ℓ θ * exp(a cos θ)
    have hD_simp : D * Real.sin θ ^ 2 =
        (L * (L - 1) * Real.cos θ ^ 2 - L * Real.sin θ ^ 2
          - (2 * L + 1) * a * Real.sin θ ^ 2 * Real.cos θ
          + a ^ 2 * Real.sin θ ^ 4) * Real.sin θ ^ ℓ := by
      simp only [D]
      rw [hcast1, hcast2, hpow_p1]
      linear_combination (L * (L - 1) * Real.cos θ ^ 2) * hpow0
        - (a * L * Real.cos θ * Real.sin θ ^ 2) * hpow1
    have hphi'_simp : φ' θ * Real.sin θ =
        (L * Real.cos θ - a * Real.sin θ ^ 2) * φ θ := by
      simp only [φ', φ]
      rw [hpow_p1]
      linear_combination (L * Real.cos θ * Real.exp (a * Real.cos θ)) * hpow1
    have hLHS :
        -(D * Real.exp (a * Real.cos θ) + (2 * Real.cos θ / Real.sin θ - r * Real.sin θ) * φ' θ
          - (L * (L + 1) / Real.sin θ ^ 2) * φ θ) * Real.sin θ ^ 2
        = (L * (L + 2) + (L * r + (2 * L + 3) * a) * Real.cos θ
            - a * (a + r) * Real.sin θ ^ 2) * φ θ * Real.sin θ ^ 2 := by
      have h1 : (2 * Real.cos θ / Real.sin θ - r * Real.sin θ) * φ' θ * Real.sin θ ^ 2 =
          (2 * Real.cos θ - r * Real.sin θ ^ 2) * (φ' θ * Real.sin θ) := by
        field_simp [hsin]
      have h2 : (L * (L + 1) / Real.sin θ ^ 2) * φ θ * Real.sin θ ^ 2 = L * (L + 1) * φ θ := by
        field_simp [hsin2]
      calc
        -(D * Real.exp (a * Real.cos θ) + (2 * Real.cos θ / Real.sin θ - r * Real.sin θ) * φ' θ
          - (L * (L + 1) / Real.sin θ ^ 2) * φ θ) * Real.sin θ ^ 2
          = -(D * Real.sin θ ^ 2 * Real.exp (a * Real.cos θ)
            + (2 * Real.cos θ / Real.sin θ - r * Real.sin θ) * φ' θ * Real.sin θ ^ 2
            - (L * (L + 1) / Real.sin θ ^ 2) * φ θ * Real.sin θ ^ 2) := by ring
        _ = -((L * (L - 1) * Real.cos θ ^ 2 - L * Real.sin θ ^ 2
              - (2 * L + 1) * a * Real.sin θ ^ 2 * Real.cos θ
              + a ^ 2 * Real.sin θ ^ 4) * φ θ
            + (2 * Real.cos θ - r * Real.sin θ ^ 2) * (L * Real.cos θ - a * Real.sin θ ^ 2) * φ θ
            - L * (L + 1) * φ θ) := by
              rw [hD_simp, h1, hphi'_simp, h2]
              simp only [φ]
              ring
        _ = (L * (L + 2) + (L * r + (2 * L + 3) * a) * Real.cos θ
            - a * (a + r) * Real.sin θ ^ 2) * φ θ * Real.sin θ ^ 2 := by
              have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
              linear_combination -(L * (L + 1) * φ θ) * hcos2
    have hcoeff :
        L * (L + 2) + (L * r + (2 * L + 3) * a) * Real.cos θ - a * (a + r) * Real.sin θ ^ 2 =
        L * (L + 2) + L * (L + 3) * r ^ 2 / (2 * L + 3) ^ 2 * Real.sin θ ^ 2 := by
      dsimp only [a]
      field_simp [h2L3]
      ring
    rw [hcoeff] at hLHS
    exact mul_right_cancel₀ hsin2 hLHS
  · constructor
    · nlinarith
    · have : 0 ≤ L * (L + 3) * r ^ 2 / (2 * L + 3) ^ 2 * Real.sin θ ^ 2 := by positivity
      linarith

/-- Normalized `S³` Bessel power-series coefficient `j! / (m! (m+j)!) * x^m`. -/
noncomputable def besselTerm (j : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  ((Nat.factorial j : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (m + j) : ℝ))) * x ^ m

/-- Normalized `S³` Bessel function `f_j(x) = j! ∑_{m ≥ 0} x^m / (m! (m+j)!)` (`f_j(0) = 1`). -/
noncomputable def besselF (j : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, besselTerm j x m

private lemma besselTerm_summable (j : ℕ) (x : ℝ) : Summable (besselTerm j x) := by
  have hnorm : Summable (fun m : ℕ => ((Nat.factorial j : ℝ) * (|x| ^ m / (Nat.factorial m : ℝ)))) :=
    (Real.summable_pow_div_factorial |x|).mul_left (Nat.factorial j : ℝ)
  refine Summable.of_norm_bounded hnorm (fun m => ?_)
  simp only [besselTerm, Real.norm_eq_abs, abs_mul, abs_div, abs_pow]
  have hfj : (0 : ℝ) ≤ Nat.factorial j := Nat.cast_nonneg _
  have hfm : (0 : ℝ) < Nat.factorial m := by positivity
  have hfmj : (1 : ℝ) ≤ Nat.factorial (m + j) := by exact_mod_cast Nat.factorial_pos (m + j)
  rw [abs_of_nonneg hfj, abs_of_pos hfm, abs_of_pos (by linarith : (0 : ℝ) < Nat.factorial (m + j))]
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hfj
  rw [div_le_div_iff₀ (mul_pos hfm (by linarith)) hfm]
  have hxm : 0 ≤ |x| ^ m * (Nat.factorial m : ℝ) := by positivity
  nlinarith

/-- Theorem 4 (`routeB_w14_s3_singularity_free_f1_minus_f2`, Route B Wave 14 Thm W14-1B):
Exact singularity-free `S³` Bessel series identities:
1. Exact termwise cancellation: `besselTerm 1 x (m + 1) - besselTerm 2 x (m + 1) = (x / 6) * besselTerm 3 x m`.
2. Exact convergent series identity for ALL `x ∈ ℝ`: `f₁(x) - f₂(x) = (x / 6) * f₃(x)`.
3. Exact normalization at `x = 0`: `f₁(0) = 1`, `f₂(0) = 1`, `f₃(0) = 1`, hence `q₂(0) = f₃(0)/(24 f₁(0)) = 1/24`.
4. For all `r ≠ 0` with `f₁(r²/4) ≠ 0`, setting `p(r) = f₂(r²/4) / (4 f₁(r²/4))`:
   `(1 - 4 p(r)) / r² = f₃(r²/4) / (24 f₁(r²/4))`. -/
theorem routeB_w14_s3_singularity_free_f1_minus_f2 :
    (∀ x : ℝ, ∀ m : ℕ,
      besselTerm 1 x (m + 1) - besselTerm 2 x (m + 1) = (x / 6) * besselTerm 3 x m) ∧
    (∀ x : ℝ, besselF 1 x - besselF 2 x = (x / 6) * besselF 3 x) ∧
    (besselF 1 0 = 1 ∧ besselF 2 0 = 1 ∧ besselF 3 0 = 1 ∧
      besselF 3 0 / (24 * besselF 1 0) = 1 / 24) ∧
    (∀ r : ℝ, r ≠ 0 → besselF 1 (r ^ 2 / 4) ≠ 0 →
      (1 - 4 * (besselF 2 (r ^ 2 / 4) / (4 * besselF 1 (r ^ 2 / 4)))) / r ^ 2 =
        besselF 3 (r ^ 2 / 4) / (24 * besselF 1 (r ^ 2 / 4))) := by
  have hterm : ∀ x : ℝ, ∀ m : ℕ,
      besselTerm 1 x (m + 1) - besselTerm 2 x (m + 1) = (x / 6) * besselTerm 3 x m := by
    intro x m
    simp only [besselTerm]
    have hf1 : (Nat.factorial 1 : ℝ) = 1 := by norm_num
    have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    have hm1 : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hm2 : (Nat.factorial (m + 1 + 1) : ℝ) = ((m : ℝ) + 2) * (Nat.factorial (m + 1) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hm3 : (Nat.factorial (m + 1 + 2) : ℝ) = ((m : ℝ) + 3) * (Nat.factorial (m + 1 + 1) : ℝ) := by
      have h : m + 1 + 2 = (m + 1 + 1) + 1 := by omega
      rw [h, Nat.factorial_succ]; push_cast; ring
    have hmeq : m + 3 = m + 1 + 2 := by omega
    rw [hf1, hf2, hf3, hmeq, hm3, hm2, hm1]
    have hfm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (m : ℝ) + 3 ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hfm, h1, h2, h3]
    ring
  have htsum : ∀ x : ℝ, besselF 1 x - besselF 2 x = (x / 6) * besselF 3 x := by
    intro x
    unfold besselF
    have hs1 := besselTerm_summable 1 x
    have hs2 := besselTerm_summable 2 x
    have hs3 := besselTerm_summable 3 x
    rw [hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add]
    have h0 : besselTerm 1 x 0 = 1 ∧ besselTerm 2 x 0 = 1 := by
      simp [besselTerm]
    rw [h0.1, h0.2]
    have hsub : (1 + ∑' m, besselTerm 1 x (m + 1)) - (1 + ∑' m, besselTerm 2 x (m + 1)) =
        (∑' m, besselTerm 1 x (m + 1)) - (∑' m, besselTerm 2 x (m + 1)) := by ring
    rw [hsub]
    have hs1' : Summable (fun m => besselTerm 1 x (m + 1)) := (summable_nat_add_iff 1).2 hs1
    have hs2' : Summable (fun m => besselTerm 2 x (m + 1)) := (summable_nat_add_iff 1).2 hs2
    rw [← hs1'.tsum_sub hs2']
    simp_rw [hterm x]
    rw [tsum_mul_left]
  have hzero : ∀ j : ℕ, besselF j 0 = 1 := by
    intro j
    unfold besselF
    rw [(besselTerm_summable j 0).tsum_eq_zero_add]
    have h0 : besselTerm j 0 0 = 1 := by
      simp only [besselTerm, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, pow_zero, mul_one]
      have hfj : (Nat.factorial j : ℝ) ≠ 0 := by positivity
      exact div_self hfj
    have hrest : (fun m : ℕ => besselTerm j 0 (m + 1)) = fun _ => 0 := by
      funext m; simp [besselTerm]
    rw [h0, hrest, tsum_zero, add_zero]
  refine ⟨hterm, htsum, ⟨hzero 1, hzero 2, hzero 3, by rw [hzero 3, hzero 1]; norm_num⟩, ?_⟩
  intro r hr hf1
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hdiff := htsum (r ^ 2 / 4)
  field_simp [hr2, hf1]
  linarith

/-- `8 × 8` opposite-pair block matrix `B₄ = diag(J₂, J₂, J₂, J₂)`. -/
def matB4 : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun i j => if i.val / 2 = j.val / 2 then 1 else 0

/-- `8 × 8` all-ones matrix `J₈`. -/
def matJ8 : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun _ _ => 1

/-- `8 × 8` Laplacian of `K_{2,2,2,2}`: `L = 6 I₈ + B₄ - J₈`. -/
def matLK2222 : Matrix (Fin 8) (Fin 8) ℚ :=
  (6 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) + matB4 - matJ8

/-- Exact Moore–Penrose pseudoinverse `L⁺ = (1/6) I₈ - (1/48) B₄ - (1/64) J₈` (so on `1^⊥`, `L⁺ = (1/6) I₈ - (1/48) B₄`). -/
def matLK2222Pinv : Matrix (Fin 8) (Fin 8) ℚ :=
  (1 / 6 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) - (1 / 48 : ℚ) • matB4 - (1 / 64 : ℚ) • matJ8

/-- Theorem 5 (`routeB_w14_k2222_exact_pseudoinverse`, Route B Wave 14 Thm W14-1B/1C):
1. Exact Moore–Penrose identities `L * L⁺ = L⁺ * L = I₈ - (1/8) J₈` and `L⁺ * L * L⁺ = L⁺`.
2. Exact opposite-pair Dirichlet decomposition for every `g : Fin 8 → ℝ` with `∑ i, g i = 0`:
   `∑ i j, g i * ((1/6) I₈ - (1/48) B₄)_{ij} * g j
     = ∑ k : Fin 4, ((7/48) * (g(2k)² + g(2k+1)²) - (1/24) * g(2k) * g(2k+1))`.
3. Certified non-abelian boost & odd-seam arithmetic: `19.99/48 > 3/8` and `9 * 4020.402 < 65536`. -/
theorem routeB_w14_k2222_exact_pseudoinverse :
    (matLK2222 * matLK2222Pinv = 1 - (1 / 8 : ℚ) • matJ8) ∧
    (matLK2222Pinv * matLK2222 = 1 - (1 / 8 : ℚ) • matJ8) ∧
    (matLK2222Pinv * matLK2222 * matLK2222Pinv = matLK2222Pinv) ∧
    (∀ g : Fin 8 → ℝ, ∑ i : Fin 8, g i = 0 →
      ∑ i : Fin 8, ∑ j : Fin 8,
        g i * ((if i = j then (1 / 6 : ℝ) else 0)
          - (if i.val / 2 = j.val / 2 then (1 / 48 : ℝ) else 0)
          - (1 / 64 : ℝ)) * g j
      = (7 / 48 : ℝ) * (g 0 ^ 2 + g 1 ^ 2) - (1 / 24 : ℝ) * (g 0 * g 1)
      + (7 / 48 : ℝ) * (g 2 ^ 2 + g 3 ^ 2) - (1 / 24 : ℝ) * (g 2 * g 3)
      + (7 / 48 : ℝ) * (g 4 ^ 2 + g 5 ^ 2) - (1 / 24 : ℝ) * (g 4 * g 5)
      + (7 / 48 : ℝ) * (g 6 ^ 2 + g 7 ^ 2) - (1 / 24 : ℝ) * (g 6 * g 7)) ∧
    ((3 / 8 : ℝ) < 1999 / 4800 ∧ (9 : ℝ) * (4020402 / 1000) < 65536) := by
  have hB2 : matB4 * matB4 = (2 : ℚ) • matB4 := by
    ext i j
    simp only [matB4, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_eight]
    fin_cases i <;> fin_cases j <;> norm_num
  have hBJ : matB4 * matJ8 = (2 : ℚ) • matJ8 := by
    ext i j
    simp only [matB4, matJ8, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_eight]
    fin_cases i <;> fin_cases j <;> norm_num
  have hJB : matJ8 * matB4 = (2 : ℚ) • matJ8 := by
    ext i j
    simp only [matB4, matJ8, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_eight]
    fin_cases i <;> fin_cases j <;> norm_num
  have hJ2 : matJ8 * matJ8 = (8 : ℚ) • matJ8 := by
    ext i j
    simp [matJ8, Matrix.mul_apply]
  have hLLp : matLK2222 * matLK2222Pinv = 1 - (1 / 8 : ℚ) • matJ8 := by
    unfold matLK2222 matLK2222Pinv
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hB2, hBJ, hJB, hJ2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have hLpL : matLK2222Pinv * matLK2222 = 1 - (1 / 8 : ℚ) • matJ8 := by
    unfold matLK2222 matLK2222Pinv
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hB2, hBJ, hJB, hJ2, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have hMP : matLK2222Pinv * matLK2222 * matLK2222Pinv = matLK2222Pinv := by
    rw [hLpL]
    unfold matLK2222Pinv
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hJB, hJ2, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  refine ⟨hLLp, hLpL, hMP, ?_, by norm_num⟩
  intro g hsum
  simp only [Fin.sum_univ_eight] at hsum ⊢
  norm_num [Fin.ext_iff]
  linear_combination -(1 / 64 : ℝ) * (g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7) * hsum

/-- Theorem 6 (`routeB_w14_b8star_gaussian_odd_vertex_y_minus_one_seventh`, Route B Wave 14 Thm W14-2B):
Exact `KT-7` weak-coupling Gaussian blowup of multi-star overlapping `Theorem E2` on `FLAT`:
1. Exact completion of the square `12 + 8 y + 28 y² = 80/7 + 28 (y + 1/7)² ≥ 80/7` (equality at `y = -1/7`).
2. Exact ratio `1 + 16 / (80/7) = 12/5` and `B_8STAR` weak-coupling limit `(√3/2) √(12/5) = 3/√5 > 1`.
3. Exact `B_4STAR` limit `√(7/8) * (4/3) = √14 / 3 > 1` and `B_2STAR` limit `√(23/17) > 1`. -/
theorem routeB_w14_b8star_gaussian_odd_vertex_y_minus_one_seventh :
    (∀ y : ℝ, 12 + 8 * y + 28 * y ^ 2 = 80 / 7 + 28 * (y + 1 / 7) ^ 2) ∧
    (∀ y : ℝ, 80 / 7 ≤ 12 + 8 * y + 28 * y ^ 2) ∧
    (1 + 16 / (80 / 7 : ℝ) = 12 / 5) ∧
    ((Real.sqrt 3 / 2) * Real.sqrt (12 / 5) = 3 / Real.sqrt 5 ∧ 1 < 3 / Real.sqrt 5) ∧
    (Real.sqrt (7 / 8) * (4 / 3) = Real.sqrt 14 / 3 ∧ 1 < Real.sqrt 14 / 3) ∧
    (1 < Real.sqrt (23 / 17)) := by
  refine ⟨fun y => by ring, fun y => by nlinarith [sq_nonneg (y + 1 / 7)], by norm_num, ?_, ?_, ?_⟩
  · constructor
    · have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
      rw [eq_div_iff h5.ne']
      calc (Real.sqrt 3 / 2) * Real.sqrt (12 / 5) * Real.sqrt 5
          = (Real.sqrt 3 * (Real.sqrt (12 / 5) * Real.sqrt 5)) / 2 := by ring
        _ = (Real.sqrt 3 * Real.sqrt (12 / 5 * 5)) / 2 := by
            rw [← Real.sqrt_mul (by norm_num)]
        _ = (Real.sqrt 3 * Real.sqrt 12) / 2 := by norm_num
        _ = Real.sqrt (3 * 12) / 2 := by rw [← Real.sqrt_mul (by norm_num)]
        _ = 3 := by
            have h36 : Real.sqrt (3 * 12) = 6 := by
              rw [show (3 * 12 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h36]; norm_num
    · rw [one_lt_div (Real.sqrt_pos.2 (by norm_num))]
      have : Real.sqrt 5 < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      simpa using this
  · constructor
    · calc Real.sqrt (7 / 8) * (4 / 3)
          = (Real.sqrt (7 / 8) * Real.sqrt 16) / 3 := by
              have : Real.sqrt 16 = 4 := by
                rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              rw [this]; ring
        _ = Real.sqrt (7 / 8 * 16) / 3 := by rw [← Real.sqrt_mul (by norm_num)]
        _ = Real.sqrt 14 / 3 := by norm_num
    · rw [one_lt_div (by norm_num : (0 : ℝ) < 3)]
      have : Real.sqrt (3 ^ 2) < Real.sqrt 14 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      simpa using this
  · have : Real.sqrt 1 < Real.sqrt (23 / 17) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using this

/-- Theorem 7 (`routeB_w14_coupling_invariant_peierls_cs`, Route B Wave 14 Thm W14-2A):
Coupling-invariant Cauchy–Schwarz annealed Peierls bound: for ANY finite probability measure `w`
on `Fin N`, finite block set `S`, and two families of `{0,1}`-valued bad-block indicators `A, B`
whose individual marginals satisfy `∑ ω, w ω * ∏ s ∈ T, A s ω ≤ ε ^ T.card` and
`∑ ω, w ω * ∏ s ∈ T, B s ω ≤ ε ^ T.card` for all `T ⊆ S` (`ε ≥ 0`), the joint coupling obeys
`∑ ω, w ω * ∏ s ∈ S, (A s ω + B s ω) ≤ (2 * √ε) ^ S.card`. -/
theorem routeB_w14_coupling_invariant_peierls_cs {ι : Type*} [DecidableEq ι] {N : ℕ}
    (w : Fin N → ℝ) (hw : ∀ ω, 0 ≤ w ω) (S : Finset ι)
    (A B : ι → Fin N → ℝ)
    (hA01 : ∀ s ∈ S, ∀ ω, A s ω = 0 ∨ A s ω = 1)
    (hB01 : ∀ s ∈ S, ∀ ω, B s ω = 0 ∨ B s ω = 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hmA : ∀ T ⊆ S, ∑ ω : Fin N, w ω * ∏ s ∈ T, A s ω ≤ ε ^ T.card)
    (hmB : ∀ T ⊆ S, ∑ ω : Fin N, w ω * ∏ s ∈ T, B s ω ≤ ε ^ T.card) :
    ∑ ω : Fin N, w ω * ∏ s ∈ S, (A s ω + B s ω) ≤ (2 * Real.sqrt ε) ^ S.card := by
  have hsq_id : ∀ (F : ι → Fin N → ℝ), (∀ s ∈ S, ∀ ω, F s ω = 0 ∨ F s ω = 1) →
      ∀ T ⊆ S, ∀ ω, (∏ s ∈ T, F s ω) ^ 2 = ∏ s ∈ T, F s ω := by
    intro F hF T hTS ω
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun s hs => ?_
    rcases hF s (hTS hs) ω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hprod_nonneg : ∀ (F : ι → Fin N → ℝ), (∀ s ∈ S, ∀ ω, F s ω = 0 ∨ F s ω = 1) →
      ∀ T ⊆ S, ∀ ω, 0 ≤ ∏ s ∈ T, F s ω := by
    intro F hF T hTS ω
    refine Finset.prod_nonneg fun s hs => ?_
    rcases hF s (hTS hs) ω with h0 | h1 <;> linarith
  -- Expand ∏_{s ∈ S} (A s ω + B s ω) = ∑_{T ∈ powerset S} (∏_{s ∈ T} A s ω) (∏_{s ∈ S \ T} B s ω)
  have hexp : ∀ ω, w ω * ∏ s ∈ S, (A s ω + B s ω) =
      ∑ T ∈ S.powerset, w ω * ((∏ s ∈ T, A s ω) * (∏ s ∈ S \ T, B s ω)) := by
    intro ω
    rw [Finset.prod_add, Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  -- Bound each subset term by √ε ^ S.card via Cauchy–Schwarz
  have hterm : ∀ T ∈ S.powerset,
      ∑ ω : Fin N, w ω * ((∏ s ∈ T, A s ω) * (∏ s ∈ S \ T, B s ω)) ≤ (Real.sqrt ε) ^ S.card := by
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.1 hT
    have hST : S \ T ⊆ S := Finset.sdiff_subset
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun ω => Real.sqrt (w ω) * ∏ s ∈ T, A s ω)
      (fun ω => Real.sqrt (w ω) * ∏ s ∈ S \ T, B s ω)
    have hL : ∑ ω : Fin N, (Real.sqrt (w ω) * ∏ s ∈ T, A s ω) *
          (Real.sqrt (w ω) * ∏ s ∈ S \ T, B s ω) =
        ∑ ω : Fin N, w ω * ((∏ s ∈ T, A s ω) * (∏ s ∈ S \ T, B s ω)) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hsq : Real.sqrt (w ω) * Real.sqrt (w ω) = w ω := Real.mul_self_sqrt (hw ω)
      calc (Real.sqrt (w ω) * ∏ s ∈ T, A s ω) * (Real.sqrt (w ω) * ∏ s ∈ S \ T, B s ω)
          = (Real.sqrt (w ω) * Real.sqrt (w ω)) * ((∏ s ∈ T, A s ω) * (∏ s ∈ S \ T, B s ω)) := by ring
        _ = w ω * ((∏ s ∈ T, A s ω) * (∏ s ∈ S \ T, B s ω)) := by rw [hsq]
    have hRA : ∑ ω : Fin N, (Real.sqrt (w ω) * ∏ s ∈ T, A s ω) ^ 2 =
        ∑ ω : Fin N, w ω * ∏ s ∈ T, A s ω := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw ω), hsq_id A hA01 T hTS ω]
    have hRB : ∑ ω : Fin N, (Real.sqrt (w ω) * ∏ s ∈ S \ T, B s ω) ^ 2 =
        ∑ ω : Fin N, w ω * ∏ s ∈ S \ T, B s ω := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw ω), hsq_id B hB01 (S \ T) hST ω]
    rw [hL, hRA, hRB] at hcs
    have hnonnegA : 0 ≤ ∑ ω : Fin N, w ω * ∏ s ∈ T, A s ω :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (hprod_nonneg A hA01 T hTS ω)
    have hnonnegB : 0 ≤ ∑ ω : Fin N, w ω * ∏ s ∈ S \ T, B s ω :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (hprod_nonneg B hB01 (S \ T) hST ω)
    have hprod_le : (∑ ω : Fin N, w ω * ∏ s ∈ T, A s ω) *
          (∑ ω : Fin N, w ω * ∏ s ∈ S \ T, B s ω) ≤ ε ^ S.card := by
      calc (∑ ω : Fin N, w ω * ∏ s ∈ T, A s ω) * (∑ ω : Fin N, w ω * ∏ s ∈ S \ T, B s ω)
          ≤ ε ^ T.card * ε ^ (S \ T).card :=
            mul_le_mul (hmA T hTS) (hmB (S \ T) hST) hnonnegB (pow_nonneg hε _)
        _ = ε ^ (T.card + (S \ T).card) := (pow_add ε _ _).symm
        _ = ε ^ S.card := by rw [Finset.card_sdiff_add_card_eq_card hTS |>.symm]; congr 1; omega
    have hsq_le : (∑ ω : Fin N, w ω * ((∏ s ∈ T, A s ω) * (∏ s ∈ S \ T, B s ω))) ^ 2 ≤
        ((Real.sqrt ε) ^ S.card) ^ 2 := by
      calc _ ≤ ε ^ S.card := le_trans hcs hprod_le
        _ = (Real.sqrt ε ^ 2) ^ S.card := by rw [Real.sq_sqrt hε]
        _ = ((Real.sqrt ε) ^ S.card) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hLHS_nn : 0 ≤ ∑ ω : Fin N, w ω * ((∏ s ∈ T, A s ω) * (∏ s ∈ S \ T, B s ω)) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω)
        (mul_nonneg (hprod_nonneg A hA01 T hTS ω) (hprod_nonneg B hB01 (S \ T) hST ω))
    have hRHS_nn : 0 ≤ (Real.sqrt ε) ^ S.card := pow_nonneg (Real.sqrt_nonneg ε) _
    nlinarith
  calc ∑ T ∈ S.powerset, ∑ ω : Fin N, w ω * ((∏ s ∈ T, A s ω) * (∏ s ∈ S \ T, B s ω))
      ≤ ∑ _T ∈ S.powerset, (Real.sqrt ε) ^ S.card := Finset.sum_le_sum hterm
    _ = (S.powerset.card : ℝ) * (Real.sqrt ε) ^ S.card := by simp
    _ = ((2 : ℕ) ^ S.card : ℝ) * (Real.sqrt ε) ^ S.card := by rw [Finset.card_powerset]; push_cast; rfl
    _ = (2 * Real.sqrt ε) ^ S.card := by rw [mul_pow]; push_cast; rfl

/-! ============================================================================
    PART II — ROUTE D WAVE 15 (5 THEOREMS: `D15-1 .. D15-5`)
    ============================================================================ -/

/-- Theorem 8 (`routeD_w15_checkerboard_large_polymer_drop`, Route D Wave 15 `D15-1`):
1. Exact 4D checkerboard large-polymer size contraction: for even `L ≥ 32` (`n₀ = L/2 + 1`),
   if `(|Γ| ≤ 16 ∧ |γ| ≥ n₀)` OR `(|Γ| ≥ 17 ∧ 16 |γ| ≥ n₀ |Γ|)`, then
   `16 |γ| ≥ n₀ |Γ|` AND `|γ| ≥ |Γ| + (L/2 - 15)`.
2. Exact operator-norm threshold equivalence for `L = 2^r` (`r ≥ 5`, `L ≥ 32`, `κ > 0`):
   `L^4 * exp(-κ * (L/2 - 15)) < 1/2 ↔ (4*r + 1) * log 2 / (L/2 - 15) < κ`.
3. Certified `L = 64` (`r = 6`) numerical threshold `κ_*(64) = 25 log 2 / 17 < 1.02` (using `log 2 < 0.69315`). -/
theorem routeD_w15_checkerboard_large_polymer_drop :
    (∀ (L g G : ℕ), 32 ≤ L → Even L →
      let n₀ := L / 2 + 1
      ((G ≤ 16 ∧ n₀ ≤ g) ∨ (17 ≤ G ∧ n₀ * G ≤ 16 * g)) →
      n₀ * G ≤ 16 * g ∧ G + (L / 2 - 15) ≤ g) ∧
    (∀ (r : ℕ), 5 ≤ r → ∀ (κ : ℝ),
      let L : ℝ := (2 : ℝ) ^ r
      let d : ℝ := L / 2 - 15
      (L ^ 4 * Real.exp (-κ * d) < 1 / 2 ↔ ((4 * (r : ℝ) + 1) * Real.log 2) / d < κ)) ∧
    ((25 * Real.log 2) / 17 < (102 / 100 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L g G hL hEven n₀ hcases
    obtain ⟨m, rfl⟩ := hEven
    have hm : 16 ≤ m := by omega
    have hL2 : (m + m) / 2 = m := by omega
    dsimp only [n₀] at hcases ⊢
    rw [hL2] at hcases ⊢
    rcases hcases with ⟨hG, hg⟩ | ⟨hG, hprod⟩
    · constructor
      · nlinarith
      · omega
    · constructor
      · exact hprod
      · -- (m + 1) * G ≤ 16 * g and G ≥ 17, m ≥ 16 ⇒ 16 * (G + (m - 15)) ≤ (m + 1) * G
        have h1 : 16 * (G + (m - 15)) ≤ (m + 1) * G := by
          have h16G : 16 ≤ G := by omega
          have : 16 * (m - 15) ≤ G * (m - 15) := Nat.mul_le_mul_right (m - 15) h16G
          have hsplit : (m + 1) * G = 16 * G + (m - 15) * G := by
            have hm15 : m + 1 = 16 + (m - 15) := by omega
            rw [hm15, add_mul]
          linarith
        omega
  · intro r hr κ L d
    have hL_ge : (32 : ℝ) ≤ L := by
      calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (2 : ℝ) ^ r := by exact pow_le_pow_right₀ (by norm_num) hr
    have hd_pos : 0 < d := by dsimp only [d]; linarith
    have hL_pos : 0 < L := by linarith
    have hL4 : L ^ 4 = (2 : ℝ) ^ (4 * r) := by
      dsimp only [L]; rw [← pow_mul, mul_comm]
    have hLHS_pos : 0 < L ^ 4 * Real.exp (-κ * d) := by positivity
    rw [← Real.log_lt_log_iff hLHS_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, hL4, Real.log_pow]
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [hlog_half, div_lt_iff₀ hd_pos]
    push_cast
    constructor <;> intro h <;> linarith
  · have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith

/-- Helper: exact `S₄` symmetry count — for any `a ≠ b` in `Fin 4`, exactly `12` of the `24`
permutations satisfy `σ a < σ b`. -/
private lemma card_perm_fin4_lt (a b : Fin 4) (hab : a ≠ b) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ a < σ b).card = 12 := by
  revert hab
  fin_cases a <;> fin_cases b <;> decide

private lemma card_perm_fin4_gt (a b : Fin 4) (hab : a ≠ b) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ b < σ a).card = 12 :=
  card_perm_fin4_lt b a hab.symm

private lemma card_perm_fin4_inv_gt (a b : Fin 4) (hab : a ≠ b) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ.symm b < σ.symm a).card = 12 := by
  have hbij : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ.symm b < σ.symm a).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ b < σ a).card := by
    refine Finset.card_bij (fun σ _ => σ.symm) ?_ ?_ ?_
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; exact hσ
    · intro σ₁ _ σ₂ _ h; exact Equiv.symm_bijective.injective h
    · intro τ hτ
      refine ⟨τ.symm, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      simpa using hτ
  rw [hbij]
  exact card_perm_fin4_gt a b hab

/-- Theorem 9 (`routeD_w15_perm24_triangle_and_selfloop_area`, Route D Wave 15 `D15-2`):
Exact 24-permutation `S₄` area identities for all `u, v : Fin 4 → ℝ`:
1. Triangle deformation area:
   `∑_{σ ∈ S₄} ∑_{a < b} v (σ a) * u (σ b) = 12 * ((∑ μ, u μ) * (∑ ν, v ν) - ∑ μ, u μ * v μ)`.
2. Self-loop inversion area:
   `∑_{σ ∈ S₄} ∑_{a < b, σ⁻¹(a) > σ⁻¹(b)} u a * u b = 12 * ∑_{a < b} u a * u b ≤ (9/2) * (∑ μ, u μ)²`. -/
theorem routeD_w15_perm24_triangle_and_selfloop_area (u v : Fin 4 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 4),
      ∑ a : Fin 4, ∑ b ∈ Finset.univ.filter (fun b : Fin 4 => a < b), v (σ a) * u (σ b)
      = 12 * ((∑ μ : Fin 4, u μ) * (∑ ν : Fin 4, v ν) - ∑ μ : Fin 4, u μ * v μ)) ∧
    (∑ σ : Equiv.Perm (Fin 4),
      ∑ a : Fin 4, ∑ b ∈ Finset.univ.filter (fun b : Fin 4 => a < b ∧ σ.symm b < σ.symm a),
        u a * u b
      = 12 * ∑ a : Fin 4, ∑ b ∈ Finset.univ.filter (fun b : Fin 4 => a < b), u a * u b) ∧
    (12 * ∑ a : Fin 4, ∑ b ∈ Finset.univ.filter (fun b : Fin 4 => a < b), u a * u b
      ≤ (9 / 2 : ℝ) * (∑ μ : Fin 4, u μ) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Rewrite inner sum via image coordinates (x, y) = (σ a, σ b) ↔ σ⁻¹ x < σ⁻¹ y
    have hrew : ∀ σ : Equiv.Perm (Fin 4),
        ∑ a : Fin 4, ∑ b ∈ Finset.univ.filter (fun b : Fin 4 => a < b), v (σ a) * u (σ b) =
        ∑ x : Fin 4, ∑ y : Fin 4, if σ.symm x < σ.symm y then v x * u y else 0 := by
      intro σ
      have h1 : ∀ a : Fin 4,
          ∑ b ∈ Finset.univ.filter (fun b : Fin 4 => a < b), v (σ a) * u (σ b) =
          ∑ b : Fin 4, if a < b then v (σ a) * u (σ b) else 0 := fun a => by
        rw [Finset.sum_filter]
      simp_rw [h1]
      rw [← Equiv.sum_comp σ.symm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp σ.symm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin 4,
        ∑ σ : Equiv.Perm (Fin 4), ∑ y : Fin 4, (if σ.symm x < σ.symm y then v x * u y else 0) =
        ∑ y : Fin 4, if x ≠ y then (12 : ℝ) * (v x * u y) else 0 := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero,
          add_zero, Finset.sum_const, nsmul_eq_mul]
        have hc := card_perm_fin4_inv_gt y x (Ne.symm hxy)
        rw [hc]; norm_num
    simp_rw [hinner]
    simp only [Fin.sum_univ_four]
    norm_num [Fin.ext_iff]
    ring
  · -- Self-loop area: swap σ-sum inside (a, b) sum
    have hrew : ∀ σ : Equiv.Perm (Fin 4),
        ∑ a : Fin 4, ∑ b ∈ Finset.univ.filter (fun b : Fin 4 => a < b ∧ σ.symm b < σ.symm a), u a * u b =
        ∑ a : Fin 4, ∑ b ∈ Finset.univ.filter (fun b : Fin 4 => a < b),
          if σ.symm b < σ.symm a then u a * u b else 0 := by
      intro σ
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h1 : a < b <;> by_cases h2 : σ.symm b < σ.symm a <;> simp [h1, h2]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := ne_of_lt (Finset.mem_filter.1 hb).2
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [card_perm_fin4_inv_gt a b hab]
    norm_num
  · -- 12 * ∑_{a<b} u_a u_b ≤ (9/2) * (∑ u)^2 ↔ (3/2) * ∑_{a<b} (u_a - u_b)^2 ≥ 0
    have h6 : ∑ a : Fin 4, ∑ b ∈ Finset.univ.filter (fun b : Fin 4 => a < b), u a * u b =
        u 0 * u 1 + u 0 * u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3 := by
      simp only [Finset.sum_filter, Fin.sum_univ_four]
      norm_num [Fin.lt_def]
      ring
    rw [h6]
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2), sq_nonneg (u 0 - u 3),
      sq_nonneg (u 1 - u 2), sq_nonneg (u 1 - u 3), sq_nonneg (u 2 - u 3)]

/-- Theorem 10 (`routeD_w15_unit_quat_cross_norm_domination`, Route D Wave 15 `D15-3`):
For ANY `c ∈ ℝ` and `s, v ∈ ℝ³` with `c² + |s|² = 1`:
1. Exact orthogonal Lagrange identity `|c v + s × v|² = |v|² - ⟨s, v⟩² ≤ |v|²`.
2. Direct `P_str`-frame domination corollary: if `w = c v + s × v`, then `|w|² ≤ |v|²`! -/
theorem routeD_w15_unit_quat_cross_norm_domination
    (c s₁ s₂ s₃ v₁ v₂ v₃ : ℝ) (hunit : c ^ 2 + (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) = 1) :
    ((c * v₁ + (s₂ * v₃ - s₃ * v₂)) ^ 2 +
     (c * v₂ + (s₃ * v₁ - s₁ * v₃)) ^ 2 +
     (c * v₃ + (s₁ * v₂ - s₂ * v₁)) ^ 2 =
     (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) - (s₁ * v₁ + s₂ * v₂ + s₃ * v₃) ^ 2) ∧
    ((c * v₁ + (s₂ * v₃ - s₃ * v₂)) ^ 2 +
     (c * v₂ + (s₃ * v₁ - s₁ * v₃)) ^ 2 +
     (c * v₃ + (s₁ * v₂ - s₂ * v₁)) ^ 2 ≤
     v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) := by
  have hid :
      (c * v₁ + (s₂ * v₃ - s₃ * v₂)) ^ 2 +
      (c * v₂ + (s₃ * v₁ - s₁ * v₃)) ^ 2 +
      (c * v₃ + (s₁ * v₂ - s₂ * v₁)) ^ 2 =
      (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) - (s₁ * v₁ + s₂ * v₂ + s₃ * v₃) ^ 2 := by
    linear_combination (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) * hunit
  exact ⟨hid, by nlinarith [sq_nonneg (s₁ * v₁ + s₂ * v₂ + s₃ * v₃)]⟩

/-- Theorem 11 (`routeD_w15_inv_sort_avg_local_area`, Route D Wave 15 `D15-4`):
For ANY `m : ℕ` and ANY sequence of lattice axes `a : Fin m → Fin 4`, the exact `S₄`-sum
(24 permutations) of `σ`-rank inversions equals `12` times the number of distinct-axis pairs
`(i, j)` with `i < j` and `a i ≠ a j` (so the `S₄`-average equals `(1/2) #{i < j : a_i ≠ a_j}`)! -/
theorem routeD_w15_inv_sort_avg_local_area (m : ℕ) (a : Fin m → Fin 4) :
    (∑ σ : Equiv.Perm (Fin 4),
      ((Finset.univ : Finset (Fin m × Fin m)).filter
        (fun p => p.1 < p.2 ∧ σ (a p.2) < σ (a p.1))).card)
    = 12 * ((Finset.univ : Finset (Fin m × Fin m)).filter
        (fun p => p.1 < p.2 ∧ a p.1 ≠ a p.2)).card := by
  have h1 : ∀ σ : Equiv.Perm (Fin 4),
      ((Finset.univ : Finset (Fin m × Fin m)).filter
        (fun p => p.1 < p.2 ∧ σ (a p.2) < σ (a p.1))).card =
      ∑ p : Fin m × Fin m, if p.1 < p.2 ∧ σ (a p.2) < σ (a p.1) then 1 else 0 := fun σ => by
    simp [Finset.sum_boole]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun p => p.1 < p.2 ∧ a p.1 ≠ a p.2)).card =
      ∑ p : Fin m × Fin m, if p.1 < p.2 ∧ a p.1 ≠ a p.2 then 1 else 0 := by
    simp [Finset.sum_boole]
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hlt : p.1 < p.2
  · by_cases hne : a p.1 ≠ a p.2
    · simp only [hlt, true_and, Finset.sum_boole, Nat.cast_id]
      rw [if_pos hne, mul_one]
      exact card_perm_fin4_gt (a p.1) (a p.2) hne
    · push_neg at hne
      simp [hlt, hne]
  · simp [hlt]

/-- Theorem 12 (`routeD_w15_young_alpha18_splitting_positivity`, Route D Wave 15 `D15-5`):
Exact Young splitting optimization for `α = 18`, `a_p^eff = 3`:
1. For ALL `α, a_p, c_V > 0` with `a_p < α c_V`, setting `η = 1 - a_p / (α c_V)`:
   `0 < η < 1`, `α c_V (1 - η) = a_p`, `α c_V (η⁻¹ - 1) = a_p α c_V / (α c_V - a_p)`, and
   for all `p, d ∈ ℝ`, `α c_V (p + d)² ≥ a_p p² - (a_p α c_V / (α c_V - a_p)) d²`.
2. Exact instantiation at `α = 18, a_p = 3, c_V = 1`: `η = 5/6` and penalty `= 18/5 = 3.60`.
3. Wave 15 `b_ind` milestone comparison: `740015 < 896677`. -/
theorem routeD_w15_young_alpha18_splitting_positivity :
    (∀ α a_p c_V : ℝ, 0 < α → 0 < a_p → 0 < c_V → a_p < α * c_V →
      let η := 1 - a_p / (α * c_V)
      (0 < η ∧ η < 1) ∧
      (α * c_V * (1 - η) = a_p) ∧
      (α * c_V * (η⁻¹ - 1) = (a_p * α * c_V) / (α * c_V - a_p)) ∧
      (∀ p d : ℝ, a_p * p ^ 2 - ((a_p * α * c_V) / (α * c_V - a_p)) * d ^ 2
        ≤ α * c_V * (p + d) ^ 2)) ∧
    ((1 - (3 : ℝ) / (18 * 1) = 5 / 6) ∧
      ((3 * 18 * 1 : ℝ) / (18 * 1 - 3) = 18 / 5) ∧
      ((740015 : ℕ) < 896677)) := by
  refine ⟨?_, by norm_num⟩
  intro α a_p c_V hα hap hcV hlt η
  have hαc : 0 < α * c_V := mul_pos hα hcV
  have hdiff : 0 < α * c_V - a_p := sub_pos.2 hlt
  have hη_pos : 0 < η := by
    dsimp only [η]; rw [sub_pos, div_lt_one hαc]; exact hlt
  have hη_lt1 : η < 1 := by
    dsimp only [η]; linarith [div_pos hap hαc]
  have h1 : α * c_V * (1 - η) = a_p := by
    dsimp only [η]; field_simp [hαc.ne']; ring
  have h2 : α * c_V * (η⁻¹ - 1) = (a_p * α * c_V) / (α * c_V - a_p) := by
    dsimp only [η]; field_simp [hαc.ne', hdiff.ne']; ring
  refine ⟨⟨hη_pos, hη_lt1⟩, h1, h2, fun p d => ?_⟩
  -- α c_V (p + d)² - a_p p² + (a_p α c_V / (α c_V - a_p)) d²
  -- = (α c_V - a_p) (p + (α c_V / (α c_V - a_p)) d)² ≥ 0!
  have hsq : 0 ≤ (α * c_V - a_p) * (p + (α * c_V / (α * c_V - a_p)) * d) ^ 2 := by positivity
  have hid :
      α * c_V * (p + d) ^ 2 - (a_p * p ^ 2 - ((a_p * α * c_V) / (α * c_V - a_p)) * d ^ 2)
      = (α * c_V - a_p) * (p + (α * c_V / (α * c_V - a_p)) * d) ^ 2 := by
    field_simp [hdiff.ne']; ring
  linarith

/-! ============================================================================
    PART III — ROUTE A WAVE 17 (5 THEOREMS: Lemma 17.1, Thm 17B, Lem 17.A1–A3)
    ============================================================================ -/

/-- Theorem 13 (`routeA_w17_general_v_purity_gap_inversion`, Route A Wave 17 Lemma 17.1):
Universal general-`v` (`v > 1`) purity-to-trace inversion:
1. For ALL `v > 1` and `u ∈ (0, 1)`, `v log(1 + u) - log(1 + u^v) < (v - 1) log 2`.
2. For ALL `v > 1`, `g_v(p) = p^v + (1 - p)^v` is strictly increasing on `[1/2, 1]`.
3. For any finite probability distribution `p : Fin (N + 1) → ℝ` (`p i ≥ 0`, `∑ p i = 1`,
   `p 0 ≥ p i` for all `i`, `p 0 = 1 / (1 + U)` with `U ≥ 0`), if
   `-log(∑ p i ^ v) ≤ v log(1 + u) - log(1 + u^v)`, then `1/2 < p 0` AND `U ≤ u`! -/
theorem routeA_w17_general_v_purity_gap_inversion :
    (∀ v u : ℝ, 1 < v → 0 < u → u < 1 →
      v * Real.log (1 + u) - Real.log (1 + u ^ v) < (v - 1) * Real.log 2) ∧
    (∀ v : ℝ, 1 < v →
      StrictMonoOn (fun p : ℝ => p ^ v + (1 - p) ^ v) (Set.Icc (1 / 2) 1)) ∧
    (∀ (N : ℕ) (p : Fin (N + 1) → ℝ) (v u U : ℝ),
      1 < v → 0 < u → u < 1 → 0 ≤ U →
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) → (∀ i, p i ≤ p 0) →
      p 0 = 1 / (1 + U) →
      -Real.log (∑ i, p i ^ v) ≤ v * Real.log (1 + u) - Real.log (1 + u ^ v) →
      (1 / 2 : ℝ) < p 0 ∧ U ≤ u) := by
  have hpart1 : ∀ v u : ℝ, 1 < v → 0 < u → u < 1 →
      v * Real.log (1 + u) - Real.log (1 + u ^ v) < (v - 1) * Real.log 2 := by
    intro v u hv hu hu1
    let f : ℝ → ℝ := fun t => (v - 1) * Real.log 2 - v * Real.log (1 + t) + Real.log (1 + t ^ v)
    have hcont : ContinuousOn f (Set.Icc u 1) := by
      refine ((continuousOn_const.sub ?_).add ?_)
      · refine continuousOn_const.mul (ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_)
        intro t ht; linarith [ht.1]
      · refine ContinuousOn.log (continuousOn_const.add (ContinuousOn.rpow_const continuousOn_id ?_)) ?_
        · intro t ht; left; linarith [ht.1]
        · intro t ht; have : 0 < t := by linarith [ht.1]
          linarith [Real.rpow_pos_of_pos this v]
    have hderiv : ∀ t ∈ Set.Ioo u 1,
        HasDerivAt f (v * (t ^ (v - 1) - 1) / ((1 + t) * (1 + t ^ v))) t := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hu ht.1
      have h1t : (1 + t : ℝ) ≠ 0 := by linarith
      have htv : 0 < t ^ v := Real.rpow_pos_of_pos ht_pos v
      have h1tv : (1 + t ^ v : ℝ) ≠ 0 := by linarith
      have hlog1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log h1t
      have hrp : HasDerivAt (fun x => x ^ v) (v * t ^ (v - 1)) t := by
        simpa using (hasDerivAt_id t).rpow_const (Or.inl ht_pos.ne')
      have hlog2 : HasDerivAt (fun x => Real.log (1 + x ^ v)) ((v * t ^ (v - 1)) / (1 + t ^ v)) t := by
        simpa using (hrp.const_add 1).log h1tv
      have hf : HasDerivAt f (0 - v * (1 / (1 + t)) + (v * t ^ (v - 1)) / (1 + t ^ v)) t :=
        ((hasDerivAt_const t ((v - 1) * Real.log 2)).sub (hlog1.const_mul v)).add hlog2
      convert hf using 1
      have hmul : t * t ^ (v - 1) = t ^ v := by
        rw [mul_comm, ← Real.rpow_add_one ht_pos.ne']; congr 1; ring
      field_simp [h1t, h1tv]
      linear_combination -v * hmul
    have hanti : StrictAntiOn f (Set.Icc u 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc u 1) hcont ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t ht).deriv]
      have ht_pos : 0 < t := lt_trans hu ht.1
      have hnum : t ^ (v - 1) < 1 := Real.rpow_lt_one ht_pos.le ht.2 (by linarith)
      have hden : 0 < (1 + t) * (1 + t ^ v) := mul_pos (by linarith) (by linarith [Real.rpow_pos_of_pos ht_pos v])
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hden
    have hlt := hanti (Set.left_mem_Icc.2 hu1.le) (Set.right_mem_Icc.2 hu1.le) hu1
    have hf1 : f 1 = 0 := by
      simp only [f, Real.one_rpow]
      have h2 : (1 + 1 : ℝ) = 2 := by norm_num
      rw [h2]; ring
    rw [hf1] at hlt
    dsimp only [f] at hlt
    linarith
  have hpart2 : ∀ v : ℝ, 1 < v →
      StrictMonoOn (fun p : ℝ => p ^ v + (1 - p) ^ v) (Set.Icc (1 / 2) 1) := by
    intro v hv
    let g : ℝ → ℝ := fun p => p ^ v + (1 - p) ^ v
    have hcont : ContinuousOn g (Set.Icc (1 / 2) 1) := by
      refine ContinuousOn.add (ContinuousOn.rpow_const continuousOn_id ?_)
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) ?_)
      · intro p hp; left; linarith [hp.1]
      · intro p _; right; linarith
    refine strictMonoOn_of_deriv_pos (convex_Icc (1 / 2) 1) hcont ?_
    intro p hp
    rw [interior_Icc] at hp
    have hp0 : 0 < p := by linarith [hp.1]
    have h1p : 0 < 1 - p := by linarith [hp.2]
    have hd1 : HasDerivAt (fun x => x ^ v) (v * p ^ (v - 1)) p := by
      simpa using (hasDerivAt_id p).rpow_const (Or.inl hp0.ne')
    have hd2 : HasDerivAt (fun x => (1 - x) ^ v) (v * (1 - p) ^ (v - 1) * (-1)) p := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
        simpa using (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
      simpa using hsub.rpow_const (Or.inl h1p.ne')
    have hdg : HasDerivAt g (v * (p ^ (v - 1) - (1 - p) ^ (v - 1))) p := by
      convert hd1.add hd2 using 1; ring
    rw [hdg.deriv]
    have hlt : (1 - p) ^ (v - 1) < p ^ (v - 1) :=
      Real.rpow_lt_rpow h1p.le (by linarith [hp.1]) (by linarith)
    exact mul_pos (by linarith) (by linarith)
  refine ⟨hpart1, hpart2, ?_⟩
  intro N p v u U hv hu hu1 hU hp hsum hmax hp0 hH
  have h1u_pos : 0 < 1 + u := by linarith
  have h1uv_pos : 0 < 1 + u ^ v := by linarith [Real.rpow_pos_of_pos hu v]
  have hp0_pos : 0 < p 0 := by rw [hp0]; positivity
  have hp0_le1 : p 0 ≤ 1 := by
    calc p 0 ≤ ∑ i, p i := Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ 0)
      _ = 1 := hsum
  have hS_pos : 0 < ∑ i, p i ^ v := by
    calc (0 : ℝ) < p 0 ^ v := Real.rpow_pos_of_pos hp0_pos v
      _ ≤ ∑ i, p i ^ v := Finset.single_le_sum
          (fun i _ => Real.rpow_nonneg (hp i) v) (Finset.mem_univ 0)
  -- Step 1: ∑ p_i^v ≤ p_0^(v-1)
  have hS_le_p0 : ∑ i, p i ^ v ≤ p 0 ^ (v - 1) := by
    calc ∑ i, p i ^ v
        = ∑ i, p i * p i ^ (v - 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h0 : p i = 0
          · rw [h0, zero_mul, Real.zero_rpow (by linarith)]
          · have hpi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm h0)
            rw [mul_comm, ← Real.rpow_add_one hpi.ne']; congr 1; ring
      _ ≤ ∑ i, p i * p 0 ^ (v - 1) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hp i) (hmax i) (by linarith)) (hp i)
      _ = (∑ i, p i) * p 0 ^ (v - 1) := (Finset.sum_mul ..).symm
      _ = p 0 ^ (v - 1) := by rw [hsum, one_mul]
  -- Step 2: ∑ p_i^v ≥ (1 + u^v) / (1 + u)^v > 2^(1-v) ⇒ p_0 > 1/2
  have hbound := hpart1 v u hv hu hu1
  have hlogS : -((v - 1) * Real.log 2) < Real.log (∑ i, p i ^ v) := by linarith
  have hp0_gt_half : (1 / 2 : ℝ) < p 0 := by
    have hlog_p0 : -((v - 1) * Real.log 2) < (v - 1) * Real.log (p 0) := by
      have h1 : Real.log (∑ i, p i ^ v) ≤ Real.log (p 0 ^ (v - 1)) :=
        Real.log_le_log hS_pos hS_le_p0
      rw [Real.log_rpow hp0_pos] at h1
      linarith
    have hlog_lt : Real.log (1 / 2 : ℝ) < Real.log (p 0) := by
      rw [one_div, Real.log_inv]
      nlinarith
    exact (Real.log_lt_log_iff (by norm_num) hp0_pos).1 hlog_lt
  -- Step 3: ∑_{i ≠ 0} p_i^v ≤ (1 - p_0)^v (since v > 1, ∑ a_i^v ≤ (∑ a_i)^v for a_i ≥ 0)
  have hrest_le : ∑ i ∈ Finset.univ.erase 0, p i ^ v ≤ (1 - p 0) ^ v := by
    set R := 1 - p 0
    have hR : ∑ i ∈ Finset.univ.erase 0, p i = R := by
      have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ 0)
      linarith
    have hR_nn : 0 ≤ R := by linarith
    by_cases hR0 : R = 0
    · have hzero : ∀ i ∈ Finset.univ.erase 0, p i = 0 := by
        intro i hi
        have hle := Finset.single_le_sum (fun j _ => hp j) hi
        linarith [hp i]
      have : ∑ i ∈ Finset.univ.erase 0, p i ^ v = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, Real.zero_rpow (by linarith)]
      rw [this, hR0, Real.zero_rpow (by linarith)]
    · have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      calc ∑ i ∈ Finset.univ.erase 0, p i ^ v
          = ∑ i ∈ Finset.univ.erase 0, p i * p i ^ (v - 1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h0 : p i = 0
            · rw [h0, zero_mul, Real.zero_rpow (by linarith)]
            · have hpi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm h0)
              rw [mul_comm, ← Real.rpow_add_one hpi.ne']; congr 1; ring
        _ ≤ ∑ i ∈ Finset.univ.erase 0, p i * R ^ (v - 1) := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i)
            have hle : p i ≤ R := by
              rw [← hR]; exact Finset.single_le_sum (fun j _ => hp j) hi
            exact Real.rpow_le_rpow (hp i) hle (by linarith)
        _ = R * R ^ (v - 1) := by rw [← Finset.sum_mul, hR]
        _ = R ^ v := by
            rw [mul_comm, ← Real.rpow_add_one hR_pos.ne']; congr 1; ring
  have hS_le_g : ∑ i, p i ^ v ≤ p 0 ^ v + (1 - p 0) ^ v := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => p i ^ v) (Finset.mem_univ 0)]
    linarith
  -- Step 4: g_v(1/(1+u)) = (1 + u^v)/(1+u)^v ≤ ∑ p_i^v ≤ g_v(p 0) ⇒ 1/(1+u) ≤ p 0 ⇒ U ≤ u
  have hgu_eq : (1 / (1 + u)) ^ v + (1 - 1 / (1 + u)) ^ v = (1 + u ^ v) / (1 + u) ^ v := by
    have h1 : 1 - 1 / (1 + u) = u / (1 + u) := by field_simp [h1u_pos.ne']; ring
    rw [h1, Real.div_rpow zero_le_one h1u_pos.le, Real.one_rpow, Real.div_rpow hu.le h1u_pos.le]
    ring
  have hgu_le_S : (1 + u ^ v) / (1 + u) ^ v ≤ ∑ i, p i ^ v := by
    have hrhs_pos : 0 < (1 + u ^ v) / (1 + u) ^ v := div_pos h1uv_pos (Real.rpow_pos_of_pos h1u_pos v)
    rw [← Real.log_le_log_iff hrhs_pos hS_pos]
    rw [Real.log_div h1uv_pos.ne' (Real.rpow_pos_of_pos h1u_pos v).ne', Real.log_rpow h1u_pos]
    linarith
  have hg_le : (1 / (1 + u)) ^ v + (1 - 1 / (1 + u)) ^ v ≤ p 0 ^ v + (1 - p 0) ^ v := by
    linarith
  have hmem_u : 1 / (1 + u) ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    constructor
    · rw [div_le_div_iff₀ (by norm_num) h1u_pos]; linarith
    · rw [div_le_one h1u_pos]; linarith
  have hmem_p0 : p 0 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hp0_gt_half.le, hp0_le1⟩
  have hinv_le : 1 / (1 + u) ≤ p 0 := by
    by_contra hlt
    push_neg at hlt
    have := hpart2 v hv hmem_p0 hmem_u hlt
    linarith
  have hUu : U ≤ u := by
    rw [hp0, div_le_div_iff₀ h1u_pos (by linarith : (0 : ℝ) < 1 + U)] at hinv_le
    linarith
  exact ⟨hp0_gt_half, hUu⟩

/-- Theorem 14 (`routeA_w17_aspect_v_volume_error_invariance`, Route A Wave 17 Theorem 17B):
Exact volume-error cancellation & `v`-invariance: for ANY aspect ratio `v = N / a > 0`,
bulk density `d`, and per-site error `ε ≥ 0`,
`|F₁ - d N³ a| ≤ ε N³ a ∧ |F₂ - d N³ N| ≤ ε N⁴ ⟹ |v F₁ - F₂| ≤ 2 ε N⁴` (independent of `v`!). -/
theorem routeA_w17_aspect_v_volume_error_invariance
    (v N a d F₁ F₂ ε : ℝ) (hv : 0 < v) (_hN : 0 ≤ N) (hva : v * a = N)
    (h1 : |F₁ - d * N ^ 3 * a| ≤ ε * N ^ 3 * a)
    (h2 : |F₂ - d * N ^ 3 * N| ≤ ε * N ^ 4) :
    |v * F₁ - F₂| ≤ 2 * ε * N ^ 4 := by
  have hsplit : v * F₁ - F₂ = v * (F₁ - d * N ^ 3 * a) - (F₂ - d * N ^ 3 * N) := by
    linear_combination d * N ^ 3 * hva
  rw [hsplit]
  have htri := abs_sub (v * (F₁ - d * N ^ 3 * a)) (F₂ - d * N ^ 3 * N)
  rw [abs_mul, abs_of_pos hv] at htri
  have hterm1 : v * |F₁ - d * N ^ 3 * a| ≤ ε * N ^ 4 := by
    calc v * |F₁ - d * N ^ 3 * a|
        ≤ v * (ε * N ^ 3 * a) := mul_le_mul_of_nonneg_left h1 hv.le
      _ = ε * N ^ 3 * (v * a) := by ring
      _ = ε * N ^ 4 := by rw [hva]; ring
  linarith

/-- Theorem 15 (`routeA_w17_op_norm_six_by_six_bilinear_bound`, Route A Wave 17 Lemma 17.A2):
Sharp `6 × 6` operator-norm bilinear bound (immune to `6√6` Hadamard loss!):
for ANY `6 × 6` real matrix `K` with `ℓ² → ℓ²` operator norm `≤ M` (`M ≥ 0`) and ANY vectors
`u, v : Fin 6 → Fin 3 → ℝ` with `‖u a‖₂² ≤ 1` and `‖v b‖₂² ≤ 1`,
`∑ a : Fin 6, |∑ b : Fin 6, K a b * ⟨u a, v b⟩| ≤ 6 * M`. -/
theorem routeA_w17_op_norm_six_by_six_bilinear_bound
    (K : Matrix (Fin 6) (Fin 6) ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hK : ∀ y : Fin 6 → ℝ, ∑ a : Fin 6, (∑ b : Fin 6, K a b * y b) ^ 2 ≤ M ^ 2 * ∑ b : Fin 6, y b ^ 2)
    (u v : Fin 6 → Fin 3 → ℝ)
    (hu : ∀ a : Fin 6, ∑ c : Fin 3, u a c ^ 2 ≤ 1)
    (hv : ∀ b : Fin 6, ∑ c : Fin 3, v b c ^ 2 ≤ 1) :
    ∑ a : Fin 6, |∑ b : Fin 6, K a b * ∑ c : Fin 3, u a c * v b c| ≤ 6 * M := by
  let w : Fin 6 → Fin 3 → ℝ := fun a c => ∑ b : Fin 6, K a b * v b c
  have hrew : ∀ a : Fin 6,
      ∑ b : Fin 6, K a b * ∑ c : Fin 3, u a c * v b c = ∑ c : Fin 3, u a c * w a c := by
    intro a
    simp only [w, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hrew]
  -- Step 1: |∑_c u_{ac} w_{ac}| ≤ √(∑_c w_{ac}²) by Cauchy–Schwarz + ‖u_a‖² ≤ 1
  have h1 : ∀ a : Fin 6,
      |∑ c : Fin 3, u a c * w a c| ≤ Real.sqrt (∑ c : Fin 3, w a c ^ 2) := by
    intro a
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) (u a) (w a)
    have hw_nn : 0 ≤ ∑ c : Fin 3, w a c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
    have hsq : (∑ c : Fin 3, u a c * w a c) ^ 2 ≤ ∑ c : Fin 3, w a c ^ 2 := by
      calc (∑ c : Fin 3, u a c * w a c) ^ 2
          ≤ (∑ c : Fin 3, u a c ^ 2) * (∑ c : Fin 3, w a c ^ 2) := hcs
        _ ≤ 1 * (∑ c : Fin 3, w a c ^ 2) := mul_le_mul_of_nonneg_right (hu a) hw_nn
        _ = ∑ c : Fin 3, w a c ^ 2 := one_mul _
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  -- Step 2: (∑_a √(‖w_a‖²))² ≤ 6 * ∑_a ‖w_a‖² ≤ 6 * M² * ∑_b ‖v_b‖² ≤ 36 M²
  have hsum_w : ∑ a : Fin 6, ∑ c : Fin 3, w a c ^ 2 ≤ 6 * M ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ c : Fin 3, ∑ a : Fin 6, w a c ^ 2
        ≤ ∑ c : Fin 3, M ^ 2 * ∑ b : Fin 6, v b c ^ 2 :=
          Finset.sum_le_sum fun c _ => hK (fun b => v b c)
      _ = M ^ 2 * ∑ c : Fin 3, ∑ b : Fin 6, v b c ^ 2 := (Finset.mul_sum ..).symm
      _ = M ^ 2 * ∑ b : Fin 6, ∑ c : Fin 3, v b c ^ 2 := by rw [Finset.sum_comm]
      _ ≤ M ^ 2 * ∑ _b : Fin 6, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hv b) (sq_nonneg M)
      _ = 6 * M ^ 2 := by simp; ring
  have hcs6 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6))
    (fun _ => (1 : ℝ)) (fun a => Real.sqrt (∑ c : Fin 3, w a c ^ 2))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hcs6
  have hsq6 : (∑ a : Fin 6, Real.sqrt (∑ c : Fin 3, w a c ^ 2)) ^ 2 ≤ (6 * M) ^ 2 := by
    calc (∑ a : Fin 6, Real.sqrt (∑ c : Fin 3, w a c ^ 2)) ^ 2
        ≤ 6 * ∑ a : Fin 6, Real.sqrt (∑ c : Fin 3, w a c ^ 2) ^ 2 := by
          simpa using hcs6
      _ = 6 * ∑ a : Fin 6, ∑ c : Fin 3, w a c ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun a _ =>
            Real.sq_sqrt (Finset.sum_nonneg fun c _ => sq_nonneg _)
      _ ≤ 6 * (6 * M ^ 2) := mul_le_mul_of_nonneg_left hsum_w (by norm_num)
      _ = (6 * M) ^ 2 := by ring
  have hstep : ∑ a : Fin 6, Real.sqrt (∑ c : Fin 3, w a c ^ 2) ≤ 6 * M := by
    have hL_nn : 0 ≤ ∑ a : Fin 6, Real.sqrt (∑ c : Fin 3, w a c ^ 2) :=
      Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _
    nlinarith
  exact le_trans (Finset.sum_le_sum fun a _ => h1 a) hstep

/-- Theorem 16 (`routeA_w17_discrete_cross_leibniz_product`, Route A Wave 17 Lemma 17.A3):
1. Exact 4-term noncommutative discrete cross-difference product identity in ANY associative ring `R`:
   `Δ_{X,Y}(PQ) = (Δ_{X,Y} P) Q₁₁ + (P₁₀ - P₀₀)(Q₁₁ - Q₁₀) + (P₀₁ - P₀₀)(Q₁₁ - Q₀₁) + P₀₀ (Δ_{X,Y} Q)`.
2. Exact factor-of-4 cross-Lipschitz norm bound for `Ad(W) v = (W v) W⁻¹` in any normed ring `R`
   (e.g. `Quaternion ℝ` / `SU(2)`): if `‖P₀₀‖ ≤ 1, ‖Q₁₁‖ ≤ 1`, first differences `≤ m_X d_X, m_Y d_Y`,
   and second differences `≤ m_X m_Y d_X d_Y`, then `‖Δ_{X,Y}(PQ)‖ ≤ 4 m_X m_Y d_X d_Y`! -/
theorem routeA_w17_discrete_cross_leibniz_product :
    (∀ {R : Type*} [Ring R] (P₀₀ P₀₁ P₁₀ P₁₁ Q₀₀ Q₀₁ Q₁₀ Q₁₁ : R),
      (P₁₁ * Q₁₁ - P₁₀ * Q₁₀ - P₀₁ * Q₀₁ + P₀₀ * Q₀₀)
      = (P₁₁ - P₁₀ - P₀₁ + P₀₀) * Q₁₁
        + (P₁₀ - P₀₀) * (Q₁₁ - Q₁₀)
        + (P₀₁ - P₀₀) * (Q₁₁ - Q₀₁)
        + P₀₀ * (Q₁₁ - Q₁₀ - Q₀₁ + Q₀₀)) ∧
    (∀ {R : Type*} [NormedRing R] (P₀₀ P₀₁ P₁₀ P₁₁ Q₀₀ Q₀₁ Q₁₀ Q₁₁ : R)
      (mX mY dX dY : ℝ), 0 ≤ mX → 0 ≤ mY → 0 ≤ dX → 0 ≤ dY →
      ‖P₀₀‖ ≤ 1 → ‖Q₁₁‖ ≤ 1 →
      ‖P₁₀ - P₀₀‖ ≤ mX * dX → ‖P₀₁ - P₀₀‖ ≤ mY * dY →
      ‖Q₁₁ - Q₀₁‖ ≤ mX * dX → ‖Q₁₁ - Q₁₀‖ ≤ mY * dY →
      ‖P₁₁ - P₁₀ - P₀₁ + P₀₀‖ ≤ mX * mY * dX * dY →
      ‖Q₁₁ - Q₁₀ - Q₀₁ + Q₀₀‖ ≤ mX * mY * dX * dY →
      ‖P₁₁ * Q₁₁ - P₁₀ * Q₁₀ - P₀₁ * Q₀₁ + P₀₀ * Q₀₀‖ ≤ 4 * mX * mY * dX * dY) := by
  constructor
  · intro R _ P₀₀ P₀₁ P₁₀ P₁₁ Q₀₀ Q₀₁ Q₁₀ Q₁₁
    noncomm_ring
  · intro R _ P₀₀ P₀₁ P₁₀ P₁₁ Q₀₀ Q₀₁ Q₁₀ Q₁₁ mX mY dX dY hmX hmY hdX hdY
      hP0 hQ1 hPX hPY hQX hQY hPXY hQXY
    have hid :
        (P₁₁ * Q₁₁ - P₁₀ * Q₁₀ - P₀₁ * Q₀₁ + P₀₀ * Q₀₀)
        = (P₁₁ - P₁₀ - P₀₁ + P₀₀) * Q₁₁
          + (P₁₀ - P₀₀) * (Q₁₁ - Q₁₀)
          + (P₀₁ - P₀₀) * (Q₁₁ - Q₀₁)
          + P₀₀ * (Q₁₁ - Q₁₀ - Q₀₁ + Q₀₀) := by noncomm_ring
    rw [hid]
    have h1 : ‖(P₁₁ - P₁₀ - P₀₁ + P₀₀) * Q₁₁‖ ≤ mX * mY * dX * dY :=
      le_trans (norm_mul_le _ _) (by
        calc ‖P₁₁ - P₁₀ - P₀₁ + P₀₀‖ * ‖Q₁₁‖
            ≤ (mX * mY * dX * dY) * 1 := mul_le_mul hPXY hQ1 (norm_nonneg _) (by positivity)
          _ = mX * mY * dX * dY := mul_one _)
    have h2 : ‖(P₁₀ - P₀₀) * (Q₁₁ - Q₁₀)‖ ≤ mX * mY * dX * dY :=
      le_trans (norm_mul_le _ _) (by
        calc ‖P₁₀ - P₀₀‖ * ‖Q₁₁ - Q₁₀‖
            ≤ (mX * dX) * (mY * dY) := mul_le_mul hPX hQY (norm_nonneg _) (by positivity)
          _ = mX * mY * dX * dY := by ring)
    have h3 : ‖(P₀₁ - P₀₀) * (Q₁₁ - Q₀₁)‖ ≤ mX * mY * dX * dY :=
      le_trans (norm_mul_le _ _) (by
        calc ‖P₀₁ - P₀₀‖ * ‖Q₁₁ - Q₀₁‖
            ≤ (mY * dY) * (mX * dX) := mul_le_mul hPY hQX (norm_nonneg _) (by positivity)
          _ = mX * mY * dX * dY := by ring)
    have h4 : ‖P₀₀ * (Q₁₁ - Q₁₀ - Q₀₁ + Q₀₀)‖ ≤ mX * mY * dX * dY :=
      le_trans (norm_mul_le _ _) (by
        calc ‖P₀₀‖ * ‖Q₁₁ - Q₁₀ - Q₀₁ + Q₀₀‖
            ≤ 1 * (mX * mY * dX * dY) := mul_le_mul hP0 hQXY (norm_nonneg _) zero_le_one
          _ = mX * mY * dX * dY := one_mul _)
    calc ‖(P₁₁ - P₁₀ - P₀₁ + P₀₀) * Q₁₁ + (P₁₀ - P₀₀) * (Q₁₁ - Q₁₀)
          + (P₀₁ - P₀₀) * (Q₁₁ - Q₀₁) + P₀₀ * (Q₁₁ - Q₁₀ - Q₀₁ + Q₀₀)‖
        ≤ ‖(P₁₁ - P₁₀ - P₀₁ + P₀₀) * Q₁₁ + (P₁₀ - P₀₀) * (Q₁₁ - Q₁₀)
            + (P₀₁ - P₀₀) * (Q₁₁ - Q₀₁)‖ + ‖P₀₀ * (Q₁₁ - Q₁₀ - Q₀₁ + Q₀₀)‖ := norm_add_le _ _
      _ ≤ (‖(P₁₁ - P₁₀ - P₀₁ + P₀₀) * Q₁₁ + (P₁₀ - P₀₀) * (Q₁₁ - Q₁₀)‖
            + ‖(P₀₁ - P₀₀) * (Q₁₁ - Q₀₁)‖) + ‖P₀₀ * (Q₁₁ - Q₁₀ - Q₀₁ + Q₀₀)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ((‖(P₁₁ - P₁₀ - P₀₁ + P₀₀) * Q₁₁‖ + ‖(P₁₀ - P₀₀) * (Q₁₁ - Q₁₀)‖)
            + ‖(P₀₁ - P₀₀) * (Q₁₁ - Q₀₁)‖) + ‖P₀₀ * (Q₁₁ - Q₁₀ - Q₀₁ + Q₀₀)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ 4 * mX * mY * dX * dY := by linarith

/-- Theorem 17 (`routeA_w17_holley_stroock_chord_variance_lift`, Route A Wave 17 Lemma 17.A1):
Exact discrete Holley–Stroock variance perturbation bound: for any finite probability weights
`w : Fin N → ℝ` (`w i ≥ 0`, `∑ w i = 1`), any potential `v : Fin N → ℝ` with oscillation
`v i ∈ [v_min, v_min + Ω]` (`Ω ≥ 0`), any `b ≥ 0`, tilted probability law
`μ i = w i * exp(-b * v i) / Z` (`Z = ∑ w j * exp(-b * v j)`), and ANY observable `f : Fin N → ℝ`:
`Var_μ(f) ≤ exp(b * Ω) * Var_w(f)`. -/
theorem routeA_w17_holley_stroock_chord_variance_lift {N : ℕ}
    (w v f : Fin N → ℝ) (v_min Ω b : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (_hΩ : 0 ≤ Ω) (hb : 0 ≤ b)
    (hv : ∀ i, v_min ≤ v i ∧ v i ≤ v_min + Ω) :
    let Z := ∑ i, w i * Real.exp (-b * v i)
    let μ : Fin N → ℝ := fun i => w i * Real.exp (-b * v i) / Z
    let m_μ := ∑ i, μ i * f i
    let m_w := ∑ i, w i * f i
    ∑ i, μ i * (f i - m_μ) ^ 2 ≤ Real.exp (b * Ω) * ∑ i, w i * (f i - m_w) ^ 2 := by
  intro Z μ m_μ m_w
  -- Z ≥ exp(-b (v_min + Ω)) > 0
  have hZ_lb : Real.exp (-b * (v_min + Ω)) ≤ Z := by
    calc Real.exp (-b * (v_min + Ω))
        = (∑ i, w i) * Real.exp (-b * (v_min + Ω)) := by rw [hwsum, one_mul]
      _ = ∑ i, w i * Real.exp (-b * (v_min + Ω)) := Finset.sum_mul ..
      _ ≤ ∑ i, w i * Real.exp (-b * v i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (by nlinarith [(hv i).2])) (hw i)
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ_lb
  have hμ_sum : ∑ i, μ i = 1 := by
    simp only [μ, ← Finset.sum_div]
    exact div_self hZ_pos.ne'
  -- Step 1: Var_μ(f) ≤ E_μ[(f - m_w)²] (exact variational variance identity)
  have hvar_min : ∑ i, μ i * (f i - m_μ) ^ 2 ≤ ∑ i, μ i * (f i - m_w) ^ 2 := by
    have hdiff : ∑ i, μ i * (f i - m_w) ^ 2 - ∑ i, μ i * (f i - m_μ) ^ 2 = (m_μ - m_w) ^ 2 := by
      have h1 : ∀ i, μ i * (f i - m_w) ^ 2 - μ i * (f i - m_μ) ^ 2 =
          2 * (m_μ - m_w) * (μ i * f i) + (m_w ^ 2 - m_μ ^ 2) * μ i := fun i => by ring
      rw [← Finset.sum_sub_distrib]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hμ_sum]
      dsimp only [m_μ]
      ring
    nlinarith [sq_nonneg (m_μ - m_w)]
  -- Step 2: μ i ≤ exp(b Ω) * w i pointwise!
  have hratio : ∀ i, μ i ≤ Real.exp (b * Ω) * w i := by
    intro i
    dsimp only [μ]
    rw [div_le_iff₀ hZ_pos]
    have hnum : Real.exp (-b * v i) ≤ Real.exp (-b * v_min) :=
      Real.exp_le_exp.2 (by nlinarith [(hv i).1])
    have hexp : Real.exp (-b * v_min) = Real.exp (b * Ω) * Real.exp (-b * (v_min + Ω)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc w i * Real.exp (-b * v i)
        ≤ w i * Real.exp (-b * v_min) := mul_le_mul_of_nonneg_left hnum (hw i)
      _ = Real.exp (b * Ω) * w i * Real.exp (-b * (v_min + Ω)) := by rw [hexp]; ring
      _ ≤ Real.exp (b * Ω) * w i * Z :=
          mul_le_mul_of_nonneg_left hZ_lb (mul_nonneg (Real.exp_pos _).le (hw i))
  calc ∑ i, μ i * (f i - m_μ) ^ 2
      ≤ ∑ i, μ i * (f i - m_w) ^ 2 := hvar_min
    _ ≤ ∑ i, (Real.exp (b * Ω) * w i) * (f i - m_w) ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hratio i) (sq_nonneg _)
    _ = Real.exp (b * Ω) * ∑ i, w i * (f i - m_w) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

end SwarmWave16B_17

/-! ## Strict Axiom Audit (`17 / 17` Theorems) -/
#print axioms SwarmWave16B_17.routeB_w14_sturm_barta_l1_identity
#print axioms SwarmWave16B_17.routeB_w14_sturm_barta_l0_susy_identity
#print axioms SwarmWave16B_17.routeB_w14_barta_general_l_ge_l_l_plus_2
#print axioms SwarmWave16B_17.routeB_w14_s3_singularity_free_f1_minus_f2
#print axioms SwarmWave16B_17.routeB_w14_k2222_exact_pseudoinverse
#print axioms SwarmWave16B_17.routeB_w14_b8star_gaussian_odd_vertex_y_minus_one_seventh
#print axioms SwarmWave16B_17.routeB_w14_coupling_invariant_peierls_cs
#print axioms SwarmWave16B_17.routeD_w15_checkerboard_large_polymer_drop
#print axioms SwarmWave16B_17.routeD_w15_perm24_triangle_and_selfloop_area
#print axioms SwarmWave16B_17.routeD_w15_unit_quat_cross_norm_domination
#print axioms SwarmWave16B_17.routeD_w15_inv_sort_avg_local_area
#print axioms SwarmWave16B_17.routeD_w15_young_alpha18_splitting_positivity
#print axioms SwarmWave16B_17.routeA_w17_general_v_purity_gap_inversion
#print axioms SwarmWave16B_17.routeA_w17_aspect_v_volume_error_invariance
#print axioms SwarmWave16B_17.routeA_w17_op_norm_six_by_six_bilinear_bound
#print axioms SwarmWave16B_17.routeA_w17_discrete_cross_leibniz_product
#print axioms SwarmWave16B_17.routeA_w17_holley_stroock_chord_variance_lift
