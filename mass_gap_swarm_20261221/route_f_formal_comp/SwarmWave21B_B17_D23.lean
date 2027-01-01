import Mathlib

/-!
# Wave 21B Lean 4.28.0 Formal Certification (`SwarmWave21B_B17_D23.lean`)

Certifies all **10 / 10** Route-E-cleared algebraic, geometric, quaternion, integral, and
rational-certificate cores from `route_e_redteam/AUDIT_WAVE21A_17B_24C_23D.md`:

1. **Part I — Route B Wave 17 (`6 / 6`, `WAVE17_BREAKING_050_SINGLE_STAR_AND_SLICE_REVEAL_W2.md`):**
   - `routeB_w17_double_completed_square_La_ch` (`B17-1`, Eq. 17.3)
   - `routeB_w17_spherical_chordal_radius_diff` (`B17-2`, Lem W17-1A)
   - `routeB_w17_convex_secant_bivariate_monotone` (`B17-3`, Lem W17-1A)
   - `routeB_w17_sharp_adjoint_second_diff_const4` (`B17-4`, Thm W17-2A)
   - `routeB_w17_tg_1d_greens_and_zero_blowup` (`B17-5`, Thm W17-2B)
   - `routeB_w17_two_spin_weighted_projection` (`B17-6`, Obstruction W17-1C)
2. **Part II — Route D Wave 23 (`4 / 4`, `WAVE23_PILLAR4_STR2_STR4_ANALYTIC_PROOF_AND_CROSSOVER.md` + `Patch D23-1`):**
   - `routeD_w23_uw_reparam_and_odd_slice_gauge` (`D23-1`, Thm W23-1A)
   - `routeD_w23_3d_vs_4d_lift_and_score_ward_3geometries` (`D23-2`, Thm W23-1B + `Patch D23-1` §8 3-geometry certificate)
   - `routeD_w23_area4_nonabelian_suppression_16x` (`D23-3`, Eq. 1.3)
   - `routeD_w23_s3_w2_optimal_transport_velocity` (`D23-4`, Thm W23-1B)

Strictly zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms —
every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace SwarmWave21B_B17_D23

open scoped BigOperators

/-! ### Part I: Route B Wave 17 (`6 / 6`) -/

/-- **Theorem B17-1 (`routeB_w17_double_completed_square_La_ch`, Eq. 17.3).**
Exact double-completed-square polynomial factorization proving nonnegativity of the
chordal `L_a^{\rm ch}` discriminant for all `c₁, c₂, r₁` with `r₁² = 1 - c₁²` and `c₂² ≤ 1`. -/
theorem routeB_w17_double_completed_square_La_ch
    (Δbar τ s c₁ c₂ r₁ m 𝔰 : ℝ)
    (hr1 : r₁ ^ 2 = 1 - c₁ ^ 2) (hc2 : c₂ ^ 2 ≤ 1) :
    Δbar ^ 2 * s ^ 2 + 4 * τ ^ 2 * (s * c₁) ^ 2 * Δbar * 𝔰 +
      4 * τ ^ 2 * (s * c₁) ^ 2 * 𝔰 ^ 2 * (τ ^ 2 + m ^ 2 * s ^ 2 + 2 * τ * m * s * r₁ * c₂) =
    s ^ 2 * ((Δbar + 2 * τ ^ 2 * c₁ ^ 2 * 𝔰) ^ 2 +
      4 * τ ^ 2 * c₁ ^ 2 * 𝔰 ^ 2 *
        ((m * s + τ * r₁ * c₂) ^ 2 + τ ^ 2 * r₁ ^ 2 * (1 - c₂ ^ 2))) ∧
    0 ≤ Δbar ^ 2 * s ^ 2 + 4 * τ ^ 2 * (s * c₁) ^ 2 * Δbar * 𝔰 +
      4 * τ ^ 2 * (s * c₁) ^ 2 * 𝔰 ^ 2 * (τ ^ 2 + m ^ 2 * s ^ 2 + 2 * τ * m * s * r₁ * c₂) := by
  have hid :
      Δbar ^ 2 * s ^ 2 + 4 * τ ^ 2 * (s * c₁) ^ 2 * Δbar * 𝔰 +
        4 * τ ^ 2 * (s * c₁) ^ 2 * 𝔰 ^ 2 * (τ ^ 2 + m ^ 2 * s ^ 2 + 2 * τ * m * s * r₁ * c₂) =
      s ^ 2 * ((Δbar + 2 * τ ^ 2 * c₁ ^ 2 * 𝔰) ^ 2 +
        4 * τ ^ 2 * c₁ ^ 2 * 𝔰 ^ 2 *
          ((m * s + τ * r₁ * c₂) ^ 2 + τ ^ 2 * r₁ ^ 2 * (1 - c₂ ^ 2))) := by
    have hc1_sq : c₁ ^ 2 = 1 - r₁ ^ 2 := by linarith
    calc Δbar ^ 2 * s ^ 2 + 4 * τ ^ 2 * (s * c₁) ^ 2 * Δbar * 𝔰 +
            4 * τ ^ 2 * (s * c₁) ^ 2 * 𝔰 ^ 2 * (τ ^ 2 + m ^ 2 * s ^ 2 + 2 * τ * m * s * r₁ * c₂)
        = s ^ 2 * ((Δbar + 2 * τ ^ 2 * c₁ ^ 2 * 𝔰) ^ 2 +
            4 * τ ^ 2 * c₁ ^ 2 * 𝔰 ^ 2 *
              (τ ^ 2 * (1 - c₁ ^ 2) + m ^ 2 * s ^ 2 + 2 * τ * m * s * r₁ * c₂)) := by ring
      _ = s ^ 2 * ((Δbar + 2 * τ ^ 2 * c₁ ^ 2 * 𝔰) ^ 2 +
            4 * τ ^ 2 * c₁ ^ 2 * 𝔰 ^ 2 *
              (τ ^ 2 * r₁ ^ 2 + m ^ 2 * s ^ 2 + 2 * τ * m * s * r₁ * c₂)) := by rw [← hr1]
      _ = s ^ 2 * ((Δbar + 2 * τ ^ 2 * c₁ ^ 2 * 𝔰) ^ 2 +
            4 * τ ^ 2 * c₁ ^ 2 * 𝔰 ^ 2 *
              ((m * s + τ * r₁ * c₂) ^ 2 + τ ^ 2 * r₁ ^ 2 * (1 - c₂ ^ 2))) := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have h1mc2 : 0 ≤ 1 - c₂ ^ 2 := sub_nonneg.mpr hc2
  positivity

/-- **Theorem B17-2 (`routeB_w17_spherical_chordal_radius_diff`, Lem W17-1A).**
Spherical chordal radius-difference identities for the closed-ball secant enclosure:
given `x₀² + y_M² + y_⊥² = s²` and `ℓ² / 4 + m² = 1`, setting
`r₊² = (x₀ + τ ℓ / 2)² + (y_M + τ m)² + y_⊥²` and `r₋² = (x₀ - τ ℓ / 2)² + (y_M + τ m)² + y_⊥²`,
we have `r₊² - r₋² = 2 τ x₀ ℓ`, `r₊² = s² + τ² + τ ℓ x₀ + 2 τ m y_M`, and
`r₋² = s² + τ² - τ ℓ x₀ + 2 τ m y_M`. -/
theorem routeB_w17_spherical_chordal_radius_diff
    (x₀ y_M y_perp s τ ell m : ℝ)
    (hs : x₀ ^ 2 + y_M ^ 2 + y_perp ^ 2 = s ^ 2)
    (hm : ell ^ 2 / 4 + m ^ 2 = 1) :
    let rp2 : ℝ := (x₀ + τ * ell / 2) ^ 2 + (y_M + τ * m) ^ 2 + y_perp ^ 2
    let rm2 : ℝ := (x₀ - τ * ell / 2) ^ 2 + (y_M + τ * m) ^ 2 + y_perp ^ 2
    rp2 - rm2 = 2 * τ * x₀ * ell ∧
    rp2 = s ^ 2 + τ ^ 2 + τ * ell * x₀ + 2 * τ * m * y_M ∧
    rm2 = s ^ 2 + τ ^ 2 - τ * ell * x₀ + 2 * τ * m * y_M := by
  intro rp2 rm2
  refine ⟨by simp only [rp2, rm2]; ring, ?_, ?_⟩
  · simp only [rp2]
    nlinarith [hs, hm]
  · simp only [rm2]
    nlinarith [hs, hm]

/-- **Theorem B17-3 (`routeB_w17_convex_secant_bivariate_monotone`, Lem W17-1A).**
Bivariate secant monotonicity for any convex function `f` on `s : Set ℝ`:
for `u₁, u₂, v₁, v₂ ∈ s` with `u₁ ≤ u₂`, `v₁ ≤ v₂`, `u₁ < v₁`, and `u₂ < v₂`,
`(f v₁ - f u₁) / (v₁ - u₁) ≤ (f v₂ - f u₂) / (v₂ - u₂)`. -/
theorem routeB_w17_convex_secant_bivariate_monotone
    {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : u₁ ∈ s) (hu₂ : u₂ ∈ s) (hv₁ : v₁ ∈ s) (hv₂ : v₂ ∈ s)
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (h₁ : u₁ < v₁) (h₂ : u₂ < v₂) :
    (f v₁ - f u₁) / (v₁ - u₁) ≤ (f v₂ - f u₂) / (v₂ - u₂) := by
  by_cases hmid : u₂ < v₁
  · -- Case 1: u₁ ≤ u₂ < v₁ ≤ v₂; chain via intermediate secant (u₂, v₁)
    have hstep1 : (f v₁ - f u₁) / (v₁ - u₁) ≤ (f v₁ - f u₂) / (v₁ - u₂) := by
      rcases eq_or_lt_of_le hu with rfl | hlt
      · exact le_rfl
      · have h := hf.secant_mono hv₁ hu₁ hu₂ (ne_of_lt h₁) (ne_of_lt hmid) (le_of_lt hlt)
        have hEq1 : (f u₁ - f v₁) / (u₁ - v₁) = (f v₁ - f u₁) / (v₁ - u₁) := by
          have ha : u₁ - v₁ ≠ 0 := ne_of_lt (sub_neg.mpr h₁)
          have hb : v₁ - u₁ ≠ 0 := ne_of_gt (sub_pos.mpr h₁)
          field_simp [ha, hb]; ring
        have hEq2 : (f u₂ - f v₁) / (u₂ - v₁) = (f v₁ - f u₂) / (v₁ - u₂) := by
          have ha : u₂ - v₁ ≠ 0 := ne_of_lt (sub_neg.mpr hmid)
          have hb : v₁ - u₂ ≠ 0 := ne_of_gt (sub_pos.mpr hmid)
          field_simp [ha, hb]; ring
        linarith
    have hstep2 : (f v₁ - f u₂) / (v₁ - u₂) ≤ (f v₂ - f u₂) / (v₂ - u₂) :=
      hf.secant_mono hu₂ hv₁ hv₂ (ne_of_gt hmid) (ne_of_gt h₂) hv
    exact le_trans hstep1 hstep2
  · -- Case 2: u₁ < v₁ ≤ u₂ < v₂
    have hv₁u₂ : v₁ ≤ u₂ := not_lt.mp hmid
    have hstep1 : (f v₁ - f u₁) / (v₁ - u₁) ≤ (f v₂ - f v₁) / (v₂ - v₁) := by
      have hv₁v₂ : v₁ < v₂ := lt_of_le_of_lt hv₁u₂ h₂
      have h := hf.secant_mono hv₁ hu₁ hv₂ (ne_of_lt h₁) (ne_of_gt hv₁v₂) (le_of_lt (lt_trans h₁ hv₁v₂))
      have hEq1 : (f u₁ - f v₁) / (u₁ - v₁) = (f v₁ - f u₁) / (v₁ - u₁) := by
        have ha : u₁ - v₁ ≠ 0 := ne_of_lt (sub_neg.mpr h₁)
        have hb : v₁ - u₁ ≠ 0 := ne_of_gt (sub_pos.mpr h₁)
        field_simp [ha, hb]; ring
      linarith
    have hstep2 : (f v₂ - f v₁) / (v₂ - v₁) ≤ (f v₂ - f u₂) / (v₂ - u₂) := by
      have hv₁v₂ : v₁ < v₂ := lt_of_le_of_lt hv₁u₂ h₂
      have h := hf.secant_mono hv₂ hv₁ hu₂ (ne_of_lt hv₁v₂) (ne_of_lt h₂) hv₁u₂
      have hEq1 : (f v₁ - f v₂) / (v₁ - v₂) = (f v₂ - f v₁) / (v₂ - v₁) := by
        have ha : v₁ - v₂ ≠ 0 := ne_of_lt (sub_neg.mpr hv₁v₂)
        have hb : v₂ - v₁ ≠ 0 := ne_of_gt (sub_pos.mpr hv₁v₂)
        field_simp [ha, hb]; ring
      have hEq2 : (f u₂ - f v₂) / (u₂ - v₂) = (f v₂ - f u₂) / (v₂ - u₂) := by
        have ha : u₂ - v₂ ≠ 0 := ne_of_lt (sub_neg.mpr h₂)
        have hb : v₂ - u₂ ≠ 0 := ne_of_gt (sub_pos.mpr h₂)
        field_simp [ha, hb]; ring
      linarith
    exact le_trans hstep1 hstep2

/-- Quaternion operations on `ℝ × ℝ × ℝ × ℝ` (for `B17-4` exact `Ad(U₁ U₂)` second-difference bound). -/
private def qadd (p q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2.1 + q.2.2.1, p.2.2.2 + q.2.2.2)

private def qsub (p q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1 - q.1, p.2.1 - q.2.1, p.2.2.1 - q.2.2.1, p.2.2.2 - q.2.2.2)

private def qconj (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1, -p.2.1, -p.2.2.1, -p.2.2.2)

private def qmul (p q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1 * q.1 - p.2.1 * q.2.1 - p.2.2.1 * q.2.2.1 - p.2.2.2 * q.2.2.2,
   p.1 * q.2.1 + p.2.1 * q.1 + p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1,
   p.1 * q.2.2.1 - p.2.1 * q.2.2.2 + p.2.2.1 * q.1 + p.2.2.2 * q.2.1,
   p.1 * q.2.2.2 + p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1 + p.2.2.2 * q.1)

private def qnormSq (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2

private noncomputable def qnorm (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (qnormSq p)

private lemma qnormSq_nonneg (p : ℝ × ℝ × ℝ × ℝ) : 0 ≤ qnormSq p := by
  simp only [qnormSq]; positivity

private lemma qnormSq_conj (p : ℝ × ℝ × ℝ × ℝ) : qnormSq (qconj p) = qnormSq p := by
  simp only [qnormSq, qconj]; ring

private lemma qnormSq_mul (p q : ℝ × ℝ × ℝ × ℝ) :
    qnormSq (qmul p q) = qnormSq p * qnormSq q := by
  simp only [qnormSq, qmul]; ring

private lemma qnorm_mul (p q : ℝ × ℝ × ℝ × ℝ) :
    qnorm (qmul p q) = qnorm p * qnorm q := by
  simp only [qnorm, qnormSq_mul, Real.sqrt_mul (qnormSq_nonneg p)]

private lemma qnorm_conj (p : ℝ × ℝ × ℝ × ℝ) : qnorm (qconj p) = qnorm p := by
  simp only [qnorm, qnormSq_conj]

private lemma qnorm_add_le (p q : ℝ × ℝ × ℝ × ℝ) :
    qnorm (qadd p q) ≤ qnorm p + qnorm q := by
  have hdot : (p.1 * q.1 + p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2) ^ 2 ≤
      qnormSq p * qnormSq q := by
    simp only [qnormSq]
    nlinarith [sq_nonneg (p.1 * q.2.1 - p.2.1 * q.1),
      sq_nonneg (p.1 * q.2.2.1 - p.2.2.1 * q.1),
      sq_nonneg (p.1 * q.2.2.2 - p.2.2.2 * q.1),
      sq_nonneg (p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1),
      sq_nonneg (p.2.1 * q.2.2.2 - p.2.2.2 * q.2.1),
      sq_nonneg (p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1)]
  have hdot_le : p.1 * q.1 + p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2 ≤
      qnorm p * qnorm q := by
    have hnn : 0 ≤ qnorm p * qnorm q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq : (p.1 * q.1 + p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2) ^ 2 ≤
        (qnorm p * qnorm q) ^ 2 := by
      rw [mul_pow, qnorm, qnorm, Real.sq_sqrt (qnormSq_nonneg p), Real.sq_sqrt (qnormSq_nonneg q)]
      exact hdot
    nlinarith
  have hsq_le : qnormSq (qadd p q) ≤ (qnorm p + qnorm q) ^ 2 := by
    have hqp : qnorm p ^ 2 = qnormSq p := Real.sq_sqrt (qnormSq_nonneg p)
    have hqq : qnorm q ^ 2 = qnormSq q := Real.sq_sqrt (qnormSq_nonneg q)
    have hexp : qnormSq (qadd p q) =
        qnormSq p + qnormSq q + 2 * (p.1 * q.1 + p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2) := by
      simp only [qnormSq, qadd]; ring
    nlinarith
  have hsum_nn : 0 ≤ qnorm p + qnorm q :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc qnorm (qadd p q)
      = Real.sqrt (qnormSq (qadd p q)) := rfl
    _ ≤ Real.sqrt ((qnorm p + qnorm q) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = qnorm p + qnorm q := Real.sqrt_sq hsum_nn

private lemma qmul_assoc (a b c : ℝ × ℝ × ℝ × ℝ) :
    qmul (qmul a b) c = qmul a (qmul b c) := by
  simp only [qmul]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma qconj_mul (a b : ℝ × ℝ × ℝ × ℝ) :
    qconj (qmul a b) = qmul (qconj b) (qconj a) := by
  simp only [qconj, qmul]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma qbilin_diff (a' a w : ℝ × ℝ × ℝ × ℝ) :
    qsub (qmul (qmul a' w) (qconj a')) (qmul (qmul a w) (qconj a)) =
    qadd (qmul (qmul (qsub a' a) w) (qconj a')) (qmul (qmul a w) (qconj (qsub a' a))) := by
  simp only [qsub, qadd, qmul, qconj]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma qmul_add_mid (a w₁ w₂ b : ℝ × ℝ × ℝ × ℝ) :
    qmul (qmul a (qadd w₁ w₂)) b = qadd (qmul (qmul a w₁) b) (qmul (qmul a w₂) b) := by
  simp only [qadd, qmul]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma qsub_add_cancel_aux (a b c d : ℝ × ℝ × ℝ × ℝ) :
    qadd (qsub (qsub a b) c) d = qsub (qsub a b) (qsub c d) := by
  simp only [qadd, qsub]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma qmul_sub_mid (a w₁ w₂ b : ℝ × ℝ × ℝ × ℝ) :
    qsub (qmul (qmul a w₁) b) (qmul (qmul a w₂) b) = qmul (qmul a (qsub w₁ w₂)) b := by
  simp only [qsub, qmul]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

/-- **Theorem B17-4 (`routeB_w17_sharp_adjoint_second_diff_const4`, Thm W17-2A).**
For any unit quaternions `U₁, U₁', U₂, U₂', v ∈ S³ ⊂ ℝ⁴`, the mixed second difference
`Δ₁₂ = Ad(U₁' U₂')(v) - Ad(U₁' U₂)(v) - Ad(U₁ U₂')(v) + Ad(U₁ U₂)(v)` (where `Ad(U)(v) = U v U†`)
decomposes identically into four unit-isometry bilinear terms in `(δ₁, δ₂) = (U₁' - U₁, U₂' - U₂)`
and satisfies the sharp bound `‖Δ₁₂‖ ≤ 4 ‖U₁' - U₁‖ ‖U₂' - U₂‖`. -/
theorem routeB_w17_sharp_adjoint_second_diff_const4
    (U₁ U₁' U₂ U₂' v : ℝ × ℝ × ℝ × ℝ)
    (hU₁ : qnormSq U₁ = 1) (hU₁' : qnormSq U₁' = 1)
    (hU₂ : qnormSq U₂ = 1) (hU₂' : qnormSq U₂' = 1) (hv : qnormSq v = 1) :
    let Ad : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ) :=
      fun U w => qmul (qmul U w) (qconj U)
    let δ₁ : ℝ × ℝ × ℝ × ℝ := qsub U₁' U₁
    let δ₂ : ℝ × ℝ × ℝ × ℝ := qsub U₂' U₂
    let Δ₁₂ : ℝ × ℝ × ℝ × ℝ :=
      qadd (qsub (qsub (Ad (qmul U₁' U₂') v) (Ad (qmul U₁' U₂) v)) (Ad (qmul U₁ U₂') v))
           (Ad (qmul U₁ U₂) v)
    let T₁ := qmul (qmul (qmul (qmul δ₁ δ₂) v) (qconj U₂')) (qconj U₁')
    let T₂ := qmul (qmul (qmul (qmul δ₁ U₂) v) (qconj δ₂)) (qconj U₁')
    let T₃ := qmul (qmul (qmul (qmul U₁ δ₂) v) (qconj U₂')) (qconj δ₁)
    let T₄ := qmul (qmul (qmul (qmul U₁ U₂) v) (qconj δ₂)) (qconj δ₁)
    Δ₁₂ = qadd (qadd T₁ T₂) (qadd T₃ T₄) ∧
    qnorm Δ₁₂ ≤ 4 * qnorm δ₁ * qnorm δ₂ := by
  intro Ad δ₁ δ₂ Δ₁₂ T₁ T₂ T₃ T₄
  have hAd_comp : ∀ p q w : ℝ × ℝ × ℝ × ℝ, Ad (qmul p q) w = Ad p (Ad q w) := by
    intro p q w
    simp only [Ad, qconj_mul, qmul_assoc]
  have hdecomp : Δ₁₂ = qadd (qadd T₁ T₂) (qadd T₃ T₄) := by
    let W := qsub (Ad U₂' v) (Ad U₂ v)
    have hW : W = qadd (qmul (qmul δ₂ v) (qconj U₂')) (qmul (qmul U₂ v) (qconj δ₂)) := by
      simpa only [W, Ad, δ₂] using qbilin_diff U₂' U₂ v
    have h1 : Δ₁₂ = qsub (Ad U₁' W) (Ad U₁ W) := by
      simp only [Δ₁₂, hAd_comp, qsub_add_cancel_aux, Ad, qmul_sub_mid, W]
    have h2 : qsub (Ad U₁' W) (Ad U₁ W) =
        qadd (qmul (qmul δ₁ W) (qconj U₁')) (qmul (qmul U₁ W) (qconj δ₁)) := by
      simpa only [Ad, δ₁] using qbilin_diff U₁' U₁ W
    rw [h1, h2, hW, qmul_add_mid, qmul_add_mid]
    simp only [T₁, T₂, T₃, T₄, qmul_assoc]
  have hq1 : qnorm U₁ = 1 := by simp [qnorm, hU₁]
  have hq1' : qnorm U₁' = 1 := by simp [qnorm, hU₁']
  have hq2 : qnorm U₂ = 1 := by simp [qnorm, hU₂]
  have hq2' : qnorm U₂' = 1 := by simp [qnorm, hU₂']
  have hqv : qnorm v = 1 := by simp [qnorm, hv]
  have hT1 : qnorm T₁ = qnorm δ₁ * qnorm δ₂ := by
    simp only [T₁, qnorm_mul, qnorm_conj, hq1', hq2', hqv]; ring
  have hT2 : qnorm T₂ = qnorm δ₁ * qnorm δ₂ := by
    simp only [T₂, qnorm_mul, qnorm_conj, hq1', hq2, hqv]; ring
  have hT3 : qnorm T₃ = qnorm δ₁ * qnorm δ₂ := by
    simp only [T₃, qnorm_mul, qnorm_conj, hq1, hq2', hqv]; ring
  have hT4 : qnorm T₄ = qnorm δ₁ * qnorm δ₂ := by
    simp only [T₄, qnorm_mul, qnorm_conj, hq1, hq2, hqv]; ring
  refine ⟨hdecomp, ?_⟩
  rw [hdecomp]
  have hle1 := qnorm_add_le (qadd T₁ T₂) (qadd T₃ T₄)
  have hle2 := qnorm_add_le T₁ T₂
  have hle3 := qnorm_add_le T₃ T₄
  linarith

/-- **Theorem B17-5 (`routeB_w17_tg_1d_greens_and_zero_blowup`, Thm W17-2B).**
Exact 1D temporal-gauge Green's function recurrence, boundary source lower bound,
exact `b`-cancellation (`16 ρ^s`), and zero-blowup constant identities closing
`WILSON_SLICE_REVEAL` Eq. (6) through `b < 2/7`. -/
theorem routeB_w17_tg_1d_greens_and_zero_blowup
    (b ρ A : ℝ) (s τ : ℤ)
    (hb0 : 0 < b) (_hb_lt : b < 2 / 7)
    (hρ_pos : 0 < ρ) (hρ_eq : ρ + ρ⁻¹ = 4 / b - 12) (hA : 0 ≤ A) :
    let g : ℝ := b / 4
    let U : ℤ → ℝ := fun k => A * (ρ ^ (k - 1) + ρ ^ (2 * s - 1 - k))
    (1 - 12 * g) * U τ - g * (U (τ - 1) + U (τ + 1)) = 0 ∧
    (1 - 12 * g) * U 1 - g * U 2 = g * A * (ρ⁻¹ + ρ ^ (2 * s - 1)) ∧
    g * A * ρ⁻¹ ≤ (1 - 12 * g) * U 1 - g * U 2 ∧
    b * (12 * 4 * ρ ^ s + 2 * 2 * (ρ ^ (s - 1) + ρ ^ (s + 1))) = 16 * ρ ^ s ∧
    (32 / 3 : ℝ) * (4 - 11 * b) + 96 * b = 64 * (2 - b) / 3 ∧
    (64 * (2 - b) / 3) * ((3 * b + 5) / 4) = 16 * (2 - b) * (3 * b + 5) / 3 := by
  intro g U
  have hb_ne : b ≠ 0 := ne_of_gt hb0
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have hg_rel : 1 - 12 * g = g * (ρ + ρ⁻¹) := by
    simp only [g]
    rw [hρ_eq]
    field_simp [hb_ne]
  have hstep_pow : ∀ k : ℤ, ρ ^ (k - 1) + ρ ^ (k + 1) = (ρ + ρ⁻¹) * ρ ^ k := by
    intro k
    rw [zpow_sub_one₀ hρ_ne, zpow_add_one₀ hρ_ne]
    ring
  -- 1. Interior Green's recurrence = 0
  have hrec : (1 - 12 * g) * U τ - g * (U (τ - 1) + U (τ + 1)) = 0 := by
    have h1 : ρ ^ (τ - 1 - 1) + ρ ^ (τ + 1 - 1) = (ρ + ρ⁻¹) * ρ ^ (τ - 1) := by
      have ha : τ - 1 - 1 = (τ - 1) - 1 := by ring
      have hb : τ + 1 - 1 = (τ - 1) + 1 := by ring
      rw [ha, hb, hstep_pow (τ - 1)]
    have h2 : ρ ^ (2 * s - 1 - (τ - 1)) + ρ ^ (2 * s - 1 - (τ + 1)) =
        (ρ + ρ⁻¹) * ρ ^ (2 * s - 1 - τ) := by
      have ha : 2 * s - 1 - (τ - 1) = (2 * s - 1 - τ) + 1 := by ring
      have hb : 2 * s - 1 - (τ + 1) = (2 * s - 1 - τ) - 1 := by ring
      rw [ha, hb, add_comm, hstep_pow (2 * s - 1 - τ)]
    simp only [U]
    rw [hg_rel]
    linear_combination -g * A * (h1 + h2)
  -- 2. Boundary τ = 1 identity
  have hbdy : (1 - 12 * g) * U 1 - g * U 2 = g * A * (ρ⁻¹ + ρ ^ (2 * s - 1)) := by
    have hpow0 : ρ ^ ((1 : ℤ) - 1) = 1 := by simp
    have hpow1 : ρ ^ ((2 : ℤ) - 1) = ρ := by simp
    have he1 : 2 * s - 1 - 1 = 2 * s - 2 := by ring
    have he2 : 2 * s - 1 - 2 = 2 * s - 3 := by ring
    have hpow_hi : (ρ + ρ⁻¹) * ρ ^ (2 * s - 2) - ρ ^ (2 * s - 3) = ρ ^ (2 * s - 1) := by
      have hs := hstep_pow (2 * s - 2)
      have ha : 2 * s - 2 - 1 = 2 * s - 3 := by ring
      have hb : 2 * s - 2 + 1 = 2 * s - 1 := by ring
      rw [ha, hb] at hs
      linarith
    simp only [U, hpow0, hpow1, he1, he2]
    rw [hg_rel]
    linear_combination g * A * hpow_hi
  -- 3. Boundary lower bound
  have hbdy_le : g * A * ρ⁻¹ ≤ (1 - 12 * g) * U 1 - g * U 2 := by
    rw [hbdy]
    have hg_nn : 0 ≤ g := by simp only [g]; positivity
    have hpow_nn : 0 ≤ ρ ^ (2 * s - 1) := zpow_nonneg (le_of_lt hρ_pos) _
    nlinarith [mul_nonneg hg_nn hA]
  -- 4. Exact b-cancellation
  have hcancel : b * (12 * 4 * ρ ^ s + 2 * 2 * (ρ ^ (s - 1) + ρ ^ (s + 1))) = 16 * ρ ^ s := by
    rw [hstep_pow s, hρ_eq]
    field_simp [hb_ne]
    ring
  refine ⟨hrec, hbdy, hbdy_le, hcancel, by ring, by ring⟩

/-- **Theorem B17-6 (`routeB_w17_two_spin_weighted_projection`, Obstruction W17-1C).**
Exact 2-spin weighted projection quadratic form inequality and unique branch kink:
for `0 ≤ s ≤ g < 1`, `c ≥ 0`, and `α ≥ max (c - 1) (g + c * g²)`,
`-2*s*x*y + 2*z² - c*(s²*(x² + y²) + 2*z²) + α*(x² + y² + 2*z²) ≥ 0`,
and the two branches coincide iff `c = 1 / (1 - g)`. -/
theorem routeB_w17_two_spin_weighted_projection
    (x y z s g c α : ℝ)
    (hs0 : 0 ≤ s) (hsg : s ≤ g) (hg1 : g < 1) (hc0 : 0 ≤ c)
    (hα : max (c - 1) (g + c * g ^ 2) ≤ α) :
    0 ≤ -2 * s * x * y + 2 * z ^ 2 - c * (s ^ 2 * (x ^ 2 + y ^ 2) + 2 * z ^ 2) +
          α * (x ^ 2 + y ^ 2 + 2 * z ^ 2) ∧
    (c - 1 = g + c * g ^ 2 ↔ c = 1 / (1 - g)) := by
  have hα1 : c - 1 ≤ α := le_trans (le_max_left _ _) hα
  have hα2 : g + c * g ^ 2 ≤ α := le_trans (le_max_right _ _) hα
  have hquad :
      -2 * s * x * y + 2 * z ^ 2 - c * (s ^ 2 * (x ^ 2 + y ^ 2) + 2 * z ^ 2) +
        α * (x ^ 2 + y ^ 2 + 2 * z ^ 2) =
      s * (x - y) ^ 2 + (α - s - c * s ^ 2) * (x ^ 2 + y ^ 2) + 2 * (α - (c - 1)) * z ^ 2 := by
    ring
  have hs2 : s ^ 2 ≤ g ^ 2 := by nlinarith
  have hcoeff1 : 0 ≤ α - s - c * s ^ 2 := by nlinarith
  have hcoeff2 : 0 ≤ α - (c - 1) := by linarith
  have hnn : 0 ≤ -2 * s * x * y + 2 * z ^ 2 - c * (s ^ 2 * (x ^ 2 + y ^ 2) + 2 * z ^ 2) +
      α * (x ^ 2 + y ^ 2 + 2 * z ^ 2) := by
    rw [hquad]
    have hxy : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    nlinarith [sq_nonneg (x - y), sq_nonneg z]
  refine ⟨hnn, ?_⟩
  have h1mg : 1 - g ≠ 0 := by linarith
  have h1pg : 1 + g ≠ 0 := by linarith
  constructor
  · intro heq
    have hfac : c * (1 - g) * (1 + g) = 1 + g := by nlinarith
    have h1 : c * (1 - g) = 1 := mul_right_cancel₀ h1pg (by linarith)
    exact (eq_div_iff h1mg).mpr h1
  · intro hc
    have h1 : c * (1 - g) = 1 := (eq_div_iff h1mg).mp hc
    nlinarith

/-! ### Part II: Route D Wave 23 (`4 / 4`) -/

/-- **Theorem D23-1 (`routeD_w23_uw_reparam_and_odd_slice_gauge`, Thm W23-1A).**
Exact `(u, W)` group reparameterization and 1-axis odd-slice gauge elimination in any `[Group G]`:
1. `(u, v) ↦ (u, u * v)` and `(u, W) ↦ (u, u⁻¹ * W)` are exact mutual inverses;
2. Under odd-slice gauge transform `g = u`, `u * g⁻¹ = 1` and `g * (u⁻¹ * W) = W`;
3. For any odd-slice spatial link `U_odd`, temporal coarse links `V₀, V₀'`, and top spatial link
   `V_top`, the gauge-transformed upper temporal plaquette eliminates `(u, u')` identically:
   `(u * U_odd * u'⁻¹) * (u' * (u'⁻¹ * V₀')) * V_top⁻¹ * (u * (u⁻¹ * V₀))⁻¹`
   `= (u * U_odd * u'⁻¹) * V₀' * V_top⁻¹ * V₀⁻¹`. -/
theorem routeD_w23_uw_reparam_and_odd_slice_gauge
    {G : Type*} [Group G] (u u' v W U_odd V₀ V₀' V_top : G) :
    let fwd : G × G → G × G := fun p => (p.1, p.1 * p.2)
    let bwd : G × G → G × G := fun p => (p.1, p.1⁻¹ * p.2)
    bwd (fwd (u, v)) = (u, v) ∧
    fwd (bwd (u, W)) = (u, W) ∧
    u * u⁻¹ = 1 ∧
    u * (u⁻¹ * W) = W ∧
    (u * U_odd * u'⁻¹) * (u' * (u'⁻¹ * V₀')) * V_top⁻¹ * (u * (u⁻¹ * V₀))⁻¹ =
      (u * U_odd * u'⁻¹) * V₀' * V_top⁻¹ * V₀⁻¹ := by
  intro fwd bwd
  refine ⟨?_, ?_, mul_inv_cancel u, mul_inv_cancel_left u W, ?_⟩
  · simp only [fwd, bwd, inv_mul_cancel_left]
  · simp only [fwd, bwd, mul_inv_cancel_left]
  · simp only [mul_inv_cancel_left]

/-- **Theorem D23-2 (`routeD_w23_3d_vs_4d_lift_and_score_ward_3geometries`, Thm W23-1B + `Patch D23-1`).**
1. Exact `3/2` 3D-vs-4D plaquette-count Bochner–Poincaré lift:
   `12 * b < 3 ↔ b < 1/4`, `18 * b < 3 ↔ b < 1/6`, and `(1/4) / (1/6) = 3/2`.
2. Exact rational certification of ALL 3 geometry rows of `WILSON_SCORE_WARD` §8 (`Patch D23-1`!):
   - Loopless/parallel ($L_c = 2$): `(S, a, l, η) = (1.55, 1.55, 1.551, 0.269)`
   - Simple/triangles ($L_c = 3$): `(S, a, l, η) = (2.10, 1.05, 2.101, 0.330)`
   - Triangle-free ($L_c \ge 4$): `(S, a, l, η) = (2.37, 0.79, 2.371, 0.370)`
   with conservative `π_lo = 314 / 100`, proving `2 η a < 1`, Eq. (10) surplus `> 0`, and
   Eq. (12) margin `> 0` on every row. -/
theorem routeD_w23_3d_vs_4d_lift_and_score_ward_3geometries (b : ℝ) :
    let π_lo : ℝ := 314 / 100
    let okRow : ℝ → ℝ → ℝ → Prop := fun a l η =>
      let D := 8 - l
      let B := 3 * a / 2
      2 * η * a < 1 ∧
      0 < (3 / 2 : ℝ) + (D - B) / 4 - η * (D + B + a ^ 2 / 4) ∧
      0 < D ^ 2 - B ^ 2 - 5 * (D + 2 * a / π_lo - η * a ^ 2 * (π_lo ^ 2 / 48 + 1 / 8))
    (12 * b < 3 ↔ b < 1 / 4) ∧
    (18 * b < 3 ↔ b < 1 / 6) ∧
    ((1 / 4 : ℝ) / (1 / 6 : ℝ) = 3 / 2) ∧
    okRow (155 / 100) (1551 / 1000) (269 / 1000) ∧
    okRow (105 / 100) (2101 / 1000) (330 / 1000) ∧
    okRow (79 / 100) (2371 / 1000) (370 / 1000) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩,
          ⟨fun h => by linarith, fun h => by linarith⟩,
          by norm_num, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **Theorem D23-3 (`routeD_w23_area4_nonabelian_suppression_16x`, Eq. 1.3).**
Exact `2⁴ = 16×` non-abelian area-4 character suppression (`SU(2)` `u_{1/2} ~ b/4` vs `U(1)` `u_1 ~ b/2`)
and `8×` multiplicity-weighted ratio: for all `b ≠ 0`,
`(b / 4) ^ 4 / (b / 2) ^ 4 = 1 / 16` and `(4 * (b / 4) ^ 4) / (2 * (b / 2) ^ 4) = 1 / 8`. -/
theorem routeD_w23_area4_nonabelian_suppression_16x (b : ℝ) (hb : b ≠ 0) :
    (b / 4) ^ 4 / (b / 2) ^ 4 = 1 / 16 ∧
    (4 * (b / 4) ^ 4) / (2 * (b / 2) ^ 4) = 1 / 8 := by
  constructor <;> (field_simp [hb]; ring)

/-- **Theorem D23-4 (`routeD_w23_s3_w2_optimal_transport_velocity`, Thm W23-1B).**
Exact `S³` optimal-transport `W₂` velocity norm at `r = 0`:
1. `(2 / π) * ∫ θ in (0 : ℝ)..π, (sin θ)⁴ = 3 / 4`;
2. `(1 / 3) * √((2 / π) * ∫ θ in (0 : ℝ)..π, (sin θ)⁴) = 1 / (2 * √3)`;
3. `12 * (1 / (2 * √3)) * b < 1 ↔ b < √3 / 6`. -/
theorem routeD_w23_s3_w2_optimal_transport_velocity (b : ℝ) :
    (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 4) = 3 / 4 ∧
    (1 / 3 : ℝ) * Real.sqrt ((2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 4)) =
      1 / (2 * Real.sqrt 3) ∧
    (12 * (1 / (2 * Real.sqrt 3)) * b < 1 ↔ b < Real.sqrt 3 / 6) := by
  -- Antiderivative F(θ) = (3/8) θ - (1/4) sin(2θ) + (1/32) sin(4θ)
  let F : ℝ → ℝ := fun θ =>
    (3 / 8 : ℝ) * θ - (1 / 4 : ℝ) * Real.sin (2 * θ) + (1 / 32 : ℝ) * Real.sin (4 * θ)
  have hF_deriv : ∀ θ : ℝ, HasDerivAt F ((Real.sin θ) ^ 4) θ := by
    intro θ
    have h1 : HasDerivAt (fun x : ℝ => (3 / 8 : ℝ) * x) (3 / 8 : ℝ) θ := by
      simpa only [mul_one] using (hasDerivAt_id θ).const_mul (3 / 8 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) * Real.sin (2 * x))
        ((1 / 2 : ℝ) * Real.cos (2 * θ)) θ := by
      have ha : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 θ := by
        simpa only [mul_one] using (hasDerivAt_id θ).const_mul (2 : ℝ)
      have hb := (Real.hasDerivAt_sin (2 * θ)).comp θ ha
      convert hb.const_mul (1 / 4 : ℝ) using 1
      ring
    have h3 : HasDerivAt (fun x : ℝ => (1 / 32 : ℝ) * Real.sin (4 * x))
        ((1 / 8 : ℝ) * Real.cos (4 * θ)) θ := by
      have ha : HasDerivAt (fun x : ℝ => (4 : ℝ) * x) 4 θ := by
        simpa only [mul_one] using (hasDerivAt_id θ).const_mul (4 : ℝ)
      have hb := (Real.hasDerivAt_sin (4 * θ)).comp θ ha
      convert hb.const_mul (1 / 32 : ℝ) using 1
      ring
    have hcomb := (h1.sub h2).add h3
    convert hcomb using 1
    have hcos2 : Real.cos (2 * θ) = 1 - 2 * (Real.sin θ) ^ 2 := by
      rw [Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq θ]
    have hcos4 : Real.cos (4 * θ) = 2 * (Real.cos (2 * θ)) ^ 2 - 1 := by
      rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    rw [hcos4, hcos2]
    ring
  have hint_eq : ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 4 = (3 / 8 : ℝ) * Real.pi := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hF_deriv θ) ((Real.continuous_sin.pow 4).intervalIntegrable 0 Real.pi)]
    simp only [F]
    have hsin2 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
    have hsin4 : Real.sin (4 * Real.pi) = 0 := by
      rw [show (4 : ℝ) * Real.pi = (4 : ℕ) * Real.pi by norm_num]
      exact Real.sin_nat_mul_pi 4
    simp [hsin2, hsin4]
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hnorm : (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 4) = 3 / 4 := by
    rw [hint_eq]
    field_simp [hpi_ne]
    ring
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsqrt3_pos
  have hvel : (1 / 3 : ℝ) * Real.sqrt ((2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 4)) =
      1 / (2 * Real.sqrt 3) := by
    rw [hnorm, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsqrt3_ne]
    linarith
  refine ⟨hnorm, hvel, ?_⟩
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hmul_id : 12 * (1 / (2 * Real.sqrt 3)) * b = (6 / Real.sqrt 3) * b := by
    field_simp [hsqrt3_ne]; ring
  rw [hmul_id]
  constructor
  · intro h
    have h1 : 6 * b < Real.sqrt 3 := by
      have := (div_mul_eq_mul_div 6 (Real.sqrt 3) b) ▸ h
      rwa [div_lt_one hsqrt3_pos] at this
    linarith
  · intro h
    have h1 : 6 * b < Real.sqrt 3 := by linarith
    have : 6 * b / Real.sqrt 3 < 1 := (div_lt_one hsqrt3_pos).mpr h1
    linarith [div_mul_eq_mul_div (6 : ℝ) (Real.sqrt 3) b]

end SwarmWave21B_B17_D23

#print axioms SwarmWave21B_B17_D23.routeB_w17_double_completed_square_La_ch
#print axioms SwarmWave21B_B17_D23.routeB_w17_spherical_chordal_radius_diff
#print axioms SwarmWave21B_B17_D23.routeB_w17_convex_secant_bivariate_monotone
#print axioms SwarmWave21B_B17_D23.routeB_w17_sharp_adjoint_second_diff_const4
#print axioms SwarmWave21B_B17_D23.routeB_w17_tg_1d_greens_and_zero_blowup
#print axioms SwarmWave21B_B17_D23.routeB_w17_two_spin_weighted_projection
#print axioms SwarmWave21B_B17_D23.routeD_w23_uw_reparam_and_odd_slice_gauge
#print axioms SwarmWave21B_B17_D23.routeD_w23_3d_vs_4d_lift_and_score_ward_3geometries
#print axioms SwarmWave21B_B17_D23.routeD_w23_area4_nonabelian_suppression_16x
#print axioms SwarmWave21B_B17_D23.routeD_w23_s3_w2_optimal_transport_velocity
