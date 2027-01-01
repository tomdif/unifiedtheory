/-
  SwarmWave18_B15_D16.lean

  Wave 17 Formal Certification (Part 2 of 2 — 11 / 11 Red-Team Green-Lit Theorems):
  Formalizes all 11 algebraic, analytic, geometric, and homological cores cleared
  with `16 / 16 FULL PASS` in `route_e_redteam/AUDIT_WAVE15B_16D_19C_AND_OPENAI_PATH.md`:

  - Part I — Route B Wave 15 (6 Theorems, `WAVE15_S3_VARIANCE_CANCELLATION_AND_LW_GAP.md`):
      1. `routeB_w15_s3_diag_cancellation_ratio`
      2. `routeB_w15_four_ball_convex_secant_bound`
      3. `routeB_w15_four_ball_cone_iteration`
      4. `routeB_w15_slw_quaternion_chord_product_speed`
      5. `routeB_w15_slw_k8_perron_matrix_2x2`
      6. `routeB_w15_slw_zero_buffer_weight_ineq`

  - Part II — Route D Wave 16 (5 Theorems, `WAVE16_SOLVING_B1A_BIANCHI_COERCIVITY_AND_B1B_GLUING.md`):
      7. `routeD_w16_bianchi_schur_stabilization_bound`   (`D16-1`)
      8. `routeD_w16_nonabelian_telescoping_bianchi_bound` (`D16-2`)
      9. `routeD_w16_positive_square_mixture_nonneg`       (`D16-3`)
     10. `routeD_w16_balaban_peierls_beats_haar_norm`      (`D16-4`)
     11. `routeD_w16_hodge_2form_eigenvalue_split`         (`D16-5`)

  Lean 4.28.0 + Mathlib. ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO custom `axiom`. Audited via `#print axioms` strictly on
  `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib

open scoped BigOperators Matrix ComplexConjugate
open Real Finset

namespace SwarmWave18_B15_D16

/-! ============================================================================
    PART I — ROUTE B WAVE 15 (6 THEOREMS)
    ============================================================================ -/

/-- Theorem 1 (`routeB_w15_s3_diag_cancellation_ratio`, Route B Wave 15 Thm W15-1A):
3-line singularity-free `S³` law-of-total-variance diagonal cancellation:
1. Exact singularity-free identity: given `f₁, f₂ > 0`, `r ≠ 0`, `f₁ - f₂ = ((r²/4)/6) * f₃`,
   `p = f₂ / (4 f₁)`, and `q₂ = (1 - 4 p) / r²`, then `q₂ = f₃ / (24 f₁)` AND
   `(3/4 - 3 p) / (r² p²) = (1/2) * (f₁ * f₃) / f₂²`.
2. Linear endpoint domination on `t ∈ [0, r²]`: if `p ≤ 1/4` and `p + (q₂ - λ p²) r² ≤ 1/4`,
   then `p + (q₂ - λ p²) t ≤ 1/4` for every `t ∈ [0, r²]`.
3. Discrete law-of-total-variance corollary: for any finite probability distribution `w`,
   if `∑ w i Z i ^ 2 ≤ 1/4 + λ ∑ w i M i ^ 2` (`0 ≤ λ ≤ 1`) and `∑ w i M i = ∑ w i Z i`,
   then `Var_w(Z) ≤ 1/4 + λ Var_w(M)`. -/
theorem routeB_w15_s3_diag_cancellation_ratio :
    (∀ f₁ f₂ f₃ r : ℝ, f₁ ≠ 0 → f₂ ≠ 0 → r ≠ 0 →
      f₁ - f₂ = (r ^ 2 / 24) * f₃ →
      let p := f₂ / (4 * f₁)
      let q₂ := (1 - 4 * p) / r ^ 2
      q₂ = f₃ / (24 * f₁) ∧ (3 / 4 - 3 * p) / (r ^ 2 * p ^ 2) = (1 / 2) * (f₁ * f₃) / f₂ ^ 2) ∧
    (∀ p q₂ lam r t : ℝ, 0 ≤ t → t ≤ r ^ 2 →
      p ≤ 1 / 4 → p + (q₂ - lam * p ^ 2) * r ^ 2 ≤ 1 / 4 →
      p + (q₂ - lam * p ^ 2) * t ≤ 1 / 4) ∧
    (∀ (N : ℕ) (w Z M : Fin N → ℝ) (lam : ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → 0 ≤ lam → lam ≤ 1 →
      (∑ i, w i * M i = ∑ i, w i * Z i) →
      (∑ i, w i * Z i ^ 2 ≤ 1 / 4 + lam * ∑ i, w i * M i ^ 2) →
      let mZ := ∑ i, w i * Z i
      let mM := ∑ i, w i * M i
      ∑ i, w i * (Z i - mZ) ^ 2 ≤ 1 / 4 + lam * ∑ i, w i * (M i - mM) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f₁ f₂ f₃ r hf₁ hf₂ hr hrel p q₂
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have hp : p ≠ 0 := by dsimp only [p]; positivity
    have hq₂ : q₂ = f₃ / (24 * f₁) := by
      dsimp only [q₂, p]
      field_simp [hf₁, hr2]
      linarith
    refine ⟨hq₂, ?_⟩
    dsimp only [p]
    field_simp [hf₁, hf₂, hr2]
    linarith
  · intro p q₂ lam r t ht htr hp hend
    by_cases h0 : r ^ 2 = 0
    · have ht0 : t = 0 := le_antisymm (by linarith) ht
      rw [ht0, mul_zero, add_zero]; exact hp
    · have hr2_pos : 0 < r ^ 2 := lt_of_le_of_ne (sq_nonneg r) (Ne.symm h0)
      have hr_ne : r ≠ 0 := fun h => h0 (by simp [h])
      set s := t / r ^ 2
      have hs0 : 0 ≤ s := div_nonneg ht hr2_pos.le
      have hs1 : s ≤ 1 := (div_le_one hr2_pos).2 htr
      have hconv : p + (q₂ - lam * p ^ 2) * t =
          (1 - s) * p + s * (p + (q₂ - lam * p ^ 2) * r ^ 2) := by
        dsimp only [s]; field_simp [hr_ne]; ring
      rw [hconv]
      nlinarith
  · intro N w Z M lam hw hwsum hlam0 hlam1 hmean h2nd mZ mM
    have hvar : ∀ F : Fin N → ℝ,
        ∑ i, w i * (F i - ∑ j, w j * F j) ^ 2 = (∑ i, w i * F i ^ 2) - (∑ j, w j * F j) ^ 2 := by
      intro F
      set m := ∑ j, w j * F j
      have h1 : ∀ i, w i * (F i - m) ^ 2 = w i * F i ^ 2 - 2 * m * (w i * F i) + m ^ 2 * w i :=
        fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hwsum]
      dsimp only [m]
      ring
    rw [hvar Z, hvar M]
    have hmeq : mM = mZ := hmean
    dsimp only [mZ, mM] at hmeq ⊢
    rw [hmeq]
    nlinarith [sq_nonneg (∑ i, w i * Z i)]

/-- Theorem 2 (`routeB_w15_four_ball_convex_secant_bound`, Route B Wave 15 Thm W15-1B):
For ANY real exponent `α > 1` (`α = 2θ > 1`) and ANY `0 ≤ y ≤ y_max < 1` (`0 < y_max`):
`(1 - y)^α ≤ 1 - ((1 - (1 - y_max)^α) / y_max) * y`. -/
theorem routeB_w15_four_ball_convex_secant_bound (α y y_max : ℝ)
    (hα : 1 < α) (hy0 : 0 ≤ y) (hy : y ≤ y_max) (hym_pos : 0 < y_max) (hym1 : y_max < 1) :
    (1 - y) ^ α ≤ 1 - ((1 - (1 - y_max) ^ α) / y_max) * y := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ α) :=
    convexOn_rpow (le_of_lt hα)
  set s := y / y_max
  have hs0 : 0 ≤ s := div_nonneg hy0 hym_pos.le
  have hs1 : s ≤ 1 := (div_le_one hym_pos).2 hy
  have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs1
  have hmem1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  have hmem2 : (1 - y_max : ℝ) ∈ Set.Ici (0 : ℝ) := by simp; linarith
  have hsec := hconv.2 hmem1 hmem2 h1s hs0 (by ring : (1 - s) + s = 1)
  have harg : (1 - s) • (1 : ℝ) + s • (1 - y_max) = 1 - y := by
    simp only [smul_eq_mul, s]
    field_simp [hym_pos.ne']
    ring
  dsimp only at hsec
  rw [harg, smul_eq_mul, smul_eq_mul, Real.one_rpow] at hsec
  calc (1 - y) ^ α
      ≤ (1 - s) * 1 + s * (1 - y_max) ^ α := hsec
    _ = 1 - ((1 - (1 - y_max) ^ α) / y_max) * y := by
        dsimp only [s]; field_simp [hym_pos.ne']; ring

/-- Theorem 3 (`routeB_w15_four_ball_cone_iteration`, Route B Wave 15 Thm W15-1B):
Abstract 4-ball invariant-cone contraction & spectral-radius bound:
1. One-step cone contraction: if `b² * p_H^(2 - 2θ) * E_val ≤ ρ_cone²`, then
   `b² * p_H * (L² * p_H * E_val) ≤ (L * ρ_cone)² * (p_H^θ)²`.
2. Asymptotic spectral-radius extraction: if `K > 0, C ≥ 0, ρ₂ ≥ 0, ρ_cone ≥ 0` satisfy
   `∀ n : ℕ, K * (ρ₂ ^ 2) ^ n ≤ C * (ρ_cone ^ 2) ^ n`, then `ρ₂ ≤ ρ_cone`! -/
theorem routeB_w15_four_ball_cone_iteration :
    (∀ b L p_H θ E_val ρ_cone : ℝ,
      0 ≤ b → 0 ≤ L → 0 < p_H → 0 ≤ E_val → 0 ≤ ρ_cone →
      b ^ 2 * p_H ^ (2 - 2 * θ) * E_val ≤ ρ_cone ^ 2 →
      b ^ 2 * p_H * (L ^ 2 * p_H * E_val) ≤ (L * ρ_cone) ^ 2 * (p_H ^ θ) ^ 2) ∧
    (∀ K C ρ₂ ρ_cone : ℝ, 0 < K → 0 ≤ C → 0 ≤ ρ₂ → 0 ≤ ρ_cone →
      (∀ n : ℕ, K * (ρ₂ ^ 2) ^ n ≤ C * (ρ_cone ^ 2) ^ n) →
      ρ₂ ≤ ρ_cone) := by
  constructor
  · intro b L p_H θ E_val ρ_cone hb hL hpH hE hρ hcone
    have hp_id : p_H * p_H = p_H ^ (2 - 2 * θ) * (p_H ^ θ) ^ 2 := by
      have hsq : (p_H ^ θ) ^ 2 = p_H ^ (2 * θ) := by
        rw [← Real.rpow_natCast (p_H ^ θ) 2, ← Real.rpow_mul hpH.le]
        push_cast; congr 1; ring
      rw [hsq, ← Real.rpow_add hpH]
      have h2 : (2 - 2 * θ + 2 * θ : ℝ) = (2 : ℕ) := by push_cast; ring
      rw [h2, Real.rpow_natCast]
      ring
    calc b ^ 2 * p_H * (L ^ 2 * p_H * E_val)
        = L ^ 2 * (b ^ 2 * (p_H * p_H) * E_val) := by ring
      _ = L ^ 2 * (b ^ 2 * (p_H ^ (2 - 2 * θ) * (p_H ^ θ) ^ 2) * E_val) := by rw [hp_id]
      _ = L ^ 2 * (p_H ^ θ) ^ 2 * (b ^ 2 * p_H ^ (2 - 2 * θ) * E_val) := by ring
      _ ≤ L ^ 2 * (p_H ^ θ) ^ 2 * ρ_cone ^ 2 :=
          mul_le_mul_of_nonneg_left hcone (by positivity)
      _ = (L * ρ_cone) ^ 2 * (p_H ^ θ) ^ 2 := by ring
  · intro K C ρ₂ ρ_cone hK hC hρ₂ hρc hiter
    by_contra hgt
    push_neg at hgt
    by_cases h0 : ρ_cone = 0
    · have h1 := hiter 1
      rw [h0] at h1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_one, mul_zero] at h1
      have hpos : 0 < K * ρ₂ ^ 2 := mul_pos hK (sq_pos_of_pos (by linarith))
      linarith
    · have hρc_pos : 0 < ρ_cone := lt_of_le_of_ne hρc (Ne.symm h0)
      set r := (ρ₂ / ρ_cone) ^ 2
      have hr : 1 < r := by
        dsimp only [r]
        have h1 : 1 < ρ₂ / ρ_cone := (one_lt_div hρc_pos).2 hgt
        nlinarith
      -- Choose n so r^n > C / K via Bernoulli (1 + (r - 1))^n ≥ 1 + n (r - 1)
      obtain ⟨n, hn⟩ := exists_nat_gt ((C / K) / (r - 1))
      have hbern : 1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
        have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) n
        simpa [add_sub_cancel] using this
      have hbound : C / K < r ^ n := by
        have h1 : C / K < (n : ℝ) * (r - 1) := (div_lt_iff₀ (by linarith)).1 hn
        linarith
      have hstep := hiter n
      have hpow_pos : 0 < (ρ_cone ^ 2) ^ n := pow_pos (sq_pos_of_pos hρc_pos) n
      have hratio : r ^ n ≤ C / K := by
        have hrn : r ^ n = (ρ₂ ^ 2) ^ n / (ρ_cone ^ 2) ^ n := by
          dsimp only [r]; rw [div_pow, div_pow]
        rw [hrn, div_le_div_iff₀ hpow_pos hK]
        linarith
      linarith

/-- Explicit 4D real quaternion multiplication `(a₀, a₁, a₂, a₃) * (b₀, b₁, b₂, b₃)`. -/
def qmul (a b : Fin 4 → ℝ) : Fin 4 → ℝ := fun i =>
  match i.val with
  | 0 => a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3
  | 1 => a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2
  | 2 => a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1
  | _ => a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0

/-- Squared Euclidean 4-norm of a quaternion `q ∈ ℝ⁴`. -/
def qnormSq (a : Fin 4 → ℝ) : ℝ :=
  a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2

/-- Euclidean 4-norm of a quaternion `q ∈ ℝ⁴`. -/
noncomputable def qnorm (a : Fin 4 → ℝ) : ℝ := Real.sqrt (qnormSq a)

private lemma qnormSq_nonneg (a : Fin 4 → ℝ) : 0 ≤ qnormSq a := by
  unfold qnormSq; positivity

private lemma qnormSq_qmul (a b : Fin 4 → ℝ) : qnormSq (qmul a b) = qnormSq a * qnormSq b := by
  simp only [qnormSq, qmul]
  ring

private lemma qnorm_qmul (a b : Fin 4 → ℝ) : qnorm (qmul a b) = qnorm a * qnorm b := by
  unfold qnorm
  rw [qnormSq_qmul, Real.sqrt_mul (qnormSq_nonneg a)]

private lemma qnorm_add_le (a b : Fin 4 → ℝ) : qnorm (a + b) ≤ qnorm a + qnorm b := by
  unfold qnorm
  have ha := qnormSq_nonneg a
  have hb := qnormSq_nonneg b
  have hab := qnormSq_nonneg (a + b)
  have hcs : (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 ≤ qnormSq a * qnormSq b := by
    unfold qnormSq
    nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
      sq_nonneg (a 0 * b 3 - a 3 * b 0), sq_nonneg (a 1 * b 2 - a 2 * b 1),
      sq_nonneg (a 1 * b 3 - a 3 * b 1), sq_nonneg (a 2 * b 3 - a 3 * b 2)]
  have hdot : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 ≤ Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b) := by
    have hsq : (Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b)) ^ 2 = qnormSq a * qnormSq b := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hrhs : 0 ≤ Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b) := by positivity
    nlinarith
  have hexp : qnormSq (a + b) = qnormSq a + qnormSq b + 2 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) := by
    simp only [qnormSq, Pi.add_apply]; ring
  have hsq_le : qnormSq (a + b) ≤ (Real.sqrt (qnormSq a) + Real.sqrt (qnormSq b)) ^ 2 := by
    rw [hexp]
    have := Real.sq_sqrt ha
    have := Real.sq_sqrt hb
    nlinarith
  calc Real.sqrt (qnormSq (a + b))
      ≤ Real.sqrt ((Real.sqrt (qnormSq a) + Real.sqrt (qnormSq b)) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (qnormSq a) + Real.sqrt (qnormSq b) := Real.sqrt_sq (by positivity)

private lemma qnorm_smul (c : ℝ) (a : Fin 4 → ℝ) : qnorm (c • a) = |c| * qnorm a := by
  unfold qnorm
  have h : qnormSq (c • a) = c ^ 2 * qnormSq a := by
    simp only [qnormSq, Pi.smul_apply, smul_eq_mul]; ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Theorem 4 (`routeB_w15_slw_quaternion_chord_product_speed`, Route B Wave 15 Thm W15-2A):
Exact closed-4-ball quaternion chord transport (zero geodesic `π/2` loss!):
For any endpoints `A₁, B₁, A₂, B₂ ∈ B̄⁴` (`qnorm ≤ 1`) and straight chords
`W₁(t) = (1 - t) A₁ + t B₁`, `W₂(t) = (1 - t) A₂ + t B₂` (`t ∈ [0, 1]`):
1. `qnorm (W₁ t) ≤ 1`, `qnorm (W₂ t) ≤ 1`, and `qnorm (qmul (W₁ t) (W₂ t)) ≤ 1`.
2. Componentwise `HasDerivAt` of `t ↦ qmul (W₁ t) (W₂ t)` equals `qmul (B₁ - A₁) (W₂ t) + qmul (W₁ t) (B₂ - A₂)`.
3. Exact product chord speed bound:
   `qnorm (qmul (B₁ - A₁) (W₂ t) + qmul (W₁ t) (B₂ - A₂)) ≤ qnorm (B₁ - A₁) + qnorm (B₂ - A₂)`. -/
theorem routeB_w15_slw_quaternion_chord_product_speed
    (A₁ B₁ A₂ B₂ : Fin 4 → ℝ) (t : ℝ)
    (hA₁ : qnorm A₁ ≤ 1) (hB₁ : qnorm B₁ ≤ 1)
    (hA₂ : qnorm A₂ ≤ 1) (hB₂ : qnorm B₂ ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let W₁ : ℝ → Fin 4 → ℝ := fun s => (1 - s) • A₁ + s • B₁
    let W₂ : ℝ → Fin 4 → ℝ := fun s => (1 - s) • A₂ + s • B₂
    let dW : Fin 4 → ℝ := qmul (B₁ - A₁) (W₂ t) + qmul (W₁ t) (B₂ - A₂)
    (qnorm (W₁ t) ≤ 1 ∧ qnorm (W₂ t) ≤ 1 ∧ qnorm (qmul (W₁ t) (W₂ t)) ≤ 1) ∧
    (∀ k : Fin 4, HasDerivAt (fun s => qmul (W₁ s) (W₂ s) k) (dW k) t) ∧
    (qnorm dW ≤ qnorm (B₁ - A₁) + qnorm (B₂ - A₂)) := by
  intro W₁ W₂ dW
  have hW_le : ∀ (A B : Fin 4 → ℝ), qnorm A ≤ 1 → qnorm B ≤ 1 →
      qnorm ((1 - t) • A + t • B) ≤ 1 := by
    intro A B hA hB
    calc qnorm ((1 - t) • A + t • B)
        ≤ qnorm ((1 - t) • A) + qnorm (t • B) := qnorm_add_le _ _
      _ = |1 - t| * qnorm A + |t| * qnorm B := by rw [qnorm_smul, qnorm_smul]
      _ = (1 - t) * qnorm A + t * qnorm B := by rw [abs_of_nonneg (by linarith), abs_of_nonneg ht0]
      _ ≤ (1 - t) * 1 + t * 1 := by nlinarith
      _ = 1 := by ring
  have hW1 : qnorm (W₁ t) ≤ 1 := hW_le A₁ B₁ hA₁ hB₁
  have hW2 : qnorm (W₂ t) ≤ 1 := hW_le A₂ B₂ hA₂ hB₂
  have hprod : qnorm (qmul (W₁ t) (W₂ t)) ≤ 1 := by
    rw [qnorm_qmul]
    have h1 : 0 ≤ qnorm (W₁ t) := Real.sqrt_nonneg _
    have h2 : 0 ≤ qnorm (W₂ t) := Real.sqrt_nonneg _
    nlinarith
  have hd_coord : ∀ (A B : Fin 4 → ℝ) (i : Fin 4),
      HasDerivAt (fun s => ((1 - s) • A + s • B) i) ((B - A) i) t := by
    intro A B i
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) * A i + s * B i) ((-1) * A i + 1 * B i) t := by
      have ha : HasDerivAt (fun s : ℝ => (1 - s) * A i) ((-1) * A i) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (A i)
      have hb : HasDerivAt (fun s : ℝ => s * B i) (1 * B i) t := by
        simpa using (hasDerivAt_id t).mul_const (B i)
      exact ha.add hb
    convert h1 using 1
    simp [Pi.sub_apply]; ring
  have hderiv : ∀ k : Fin 4, HasDerivAt (fun s => qmul (W₁ s) (W₂ s) k) (dW k) t := by
    intro k
    have h0 := hd_coord A₁ B₁ 0; have h1 := hd_coord A₁ B₁ 1
    have h2 := hd_coord A₁ B₁ 2; have h3 := hd_coord A₁ B₁ 3
    have g0 := hd_coord A₂ B₂ 0; have g1 := hd_coord A₂ B₂ 1
    have g2 := hd_coord A₂ B₂ 2; have g3 := hd_coord A₂ B₂ 3
    fin_cases k
    · have hd := (((h0.mul g0).sub (h1.mul g1)).sub (h2.mul g2)).sub (h3.mul g3)
      convert hd using 1
      simp only [dW, qmul, W₁, W₂, Pi.add_apply]; ring
    · have hd := (((h0.mul g1).add (h1.mul g0)).add (h2.mul g3)).sub (h3.mul g2)
      convert hd using 1
      simp only [dW, qmul, W₁, W₂, Pi.add_apply]; ring
    · have hd := (((h0.mul g2).sub (h1.mul g3)).add (h2.mul g0)).add (h3.mul g1)
      convert hd using 1
      simp only [dW, qmul, W₁, W₂, Pi.add_apply]; ring
    · have hd := (((h0.mul g3).add (h1.mul g2)).sub (h2.mul g1)).add (h3.mul g0)
      convert hd using 1
      simp only [dW, qmul, W₁, W₂, Pi.add_apply]; ring
  have hspeed : qnorm dW ≤ qnorm (B₁ - A₁) + qnorm (B₂ - A₂) := by
    have h1 := mul_le_mul_of_nonneg_left hW2 (Real.sqrt_nonneg (qnormSq (B₁ - A₁)))
    have h2 := mul_le_mul_of_nonneg_right hW1 (Real.sqrt_nonneg (qnormSq (B₂ - A₂)))
    calc qnorm dW
        ≤ qnorm (qmul (B₁ - A₁) (W₂ t)) + qnorm (qmul (W₁ t) (B₂ - A₂)) := qnorm_add_le _ _
      _ = qnorm (B₁ - A₁) * qnorm (W₂ t) + qnorm (W₁ t) * qnorm (B₂ - A₂) := by
          rw [qnorm_qmul, qnorm_qmul]
      _ ≤ qnorm (B₁ - A₁) * 1 + 1 * qnorm (B₂ - A₂) := by exact add_le_add h1 h2
      _ = qnorm (B₁ - A₁) + qnorm (B₂ - A₂) := by ring
  exact ⟨⟨hW1, hW2, hprod⟩, hderiv, hspeed⟩

/-- Uniform `8 × 8` complete-graph `K₈` Laplacian `L_{K₈} = 8 I₈ - J₈`. -/
def matLK8 : Matrix (Fin 8) (Fin 8) ℚ :=
  (8 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) - Matrix.of (fun _ _ => 1)

/-- Exact Moore–Penrose pseudoinverse of `L_{K₈}`: `(1/8) I₈ - (1/64) J₈`. -/
def matLK8Pinv : Matrix (Fin 8) (Fin 8) ℚ :=
  (1 / 8 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) - (1 / 64 : ℚ) • Matrix.of (fun _ _ => 1)

private lemma rayleigh_2x2_top_eig (a b d x y : ℝ) :
    x ^ 2 * a + 2 * x * y * b + y ^ 2 * d ≤
      ((a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2) * (x ^ 2 + y ^ 2) := by
  set D := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have hDa : 0 ≤ D - (a - d) := by
    have : (a - d) ^ 2 ≤ D ^ 2 := by linarith [sq_nonneg b]
    nlinarith
  have hDd : 0 ≤ D + (a - d) := by
    have : (a - d) ^ 2 ≤ D ^ 2 := by linarith [sq_nonneg b]
    nlinarith
  have hquad : 0 ≤ (D - (a - d)) * x ^ 2 - 4 * b * x * y + (D + (a - d)) * y ^ 2 := by
    by_cases hD0 : D - (a - d) = 0
    · have hb0 : b = 0 := by nlinarith
      rw [hD0, hb0]; nlinarith [sq_nonneg y]
    · have hpos : 0 < D - (a - d) := lt_of_le_of_ne hDa (Ne.symm hD0)
      have hmul : (D - (a - d)) * ((D - (a - d)) * x ^ 2 - 4 * b * x * y + (D + (a - d)) * y ^ 2) =
          ((D - (a - d)) * x - 2 * b * y) ^ 2 := by
        linear_combination y ^ 2 * hD_sq
      nlinarith [sq_nonneg ((D - (a - d)) * x - 2 * b * y)]
  linarith

/-- Theorem 5 (`routeB_w15_slw_k8_perron_matrix_2x2`, Route B Wave 15 Thm W15-2A):
Exact `K₈` uniform Laplacian & `2 × 2` time-weighted `S_LW` Perron matrix `M₂(γ)`:
1. Exact `K₈` pseudoinverse `L_{K₈} * L_{K₈}⁺ = I₈ - (1/8) J₈` (giving `Γ_{K₈} = (1/8) ∑ |∇_i f|²`).
2. Exact external budget conservation under `θ_r = (1 - θ_p) / 2`: `θ_p + 2 θ_r = 1` and `12 * (1/12) = 1`.
3. Exact rank-1 + diagonal PSD decomposition of the `2 × 2` `B₄`-reduced Perron matrix `M₂(γ)`:
   `x_c² M₁₁ + 2 x_c x_o M₁₂ + x_o² M₂₂
     = C_c (4 b_r² e^(4γ)/(1 - θ_p) + 24 b_r² e^(2γ)) x_c²
       + (e^(2γ)/θ_p) (b_p √C_c x_c + 2√6 b_r √C_o x_o)² ≥ 0`,
   hence `M₂(γ) ⪰ 0` and exact top eigenvalue satisfies `x_c² M₁₁ + 2 x_c x_o M₁₂ + x_o² M₂₂ ≤ λ_max (x_c² + x_o²)`. -/
theorem routeB_w15_slw_k8_perron_matrix_2x2 :
    (matLK8 * matLK8Pinv = 1 - (1 / 8 : ℚ) • Matrix.of (fun _ _ => (1 : ℚ))) ∧
    (∀ θ_p : ℝ, θ_p + 2 * ((1 - θ_p) / 2) = 1) ∧
    (∀ C_c C_o b_p b_r γ θ_p x_c x_o : ℝ,
      0 ≤ C_c → 0 ≤ C_o → 0 < θ_p → θ_p < 1 →
      let M₁₁ := C_c * (b_p ^ 2 * Real.exp (2 * γ) / θ_p
        + 4 * b_r ^ 2 * Real.exp (4 * γ) / (1 - θ_p)
        + 24 * b_r ^ 2 * Real.exp (2 * γ))
      let M₁₂ := (2 * Real.sqrt 6 * b_p * b_r * Real.exp (2 * γ) / θ_p) * Real.sqrt (C_c * C_o)
      let M₂₂ := (24 * b_r ^ 2 * Real.exp (2 * γ) / θ_p) * C_o
      let lamMax := ((M₁₁ + M₂₂) + Real.sqrt ((M₁₁ - M₂₂) ^ 2 + 4 * M₁₂ ^ 2)) / 2
      (x_c ^ 2 * M₁₁ + 2 * x_c * x_o * M₁₂ + x_o ^ 2 * M₂₂ =
        C_c * (4 * b_r ^ 2 * Real.exp (4 * γ) / (1 - θ_p) + 24 * b_r ^ 2 * Real.exp (2 * γ)) * x_c ^ 2
        + (Real.exp (2 * γ) / θ_p) * (b_p * Real.sqrt C_c * x_c + 2 * Real.sqrt 6 * b_r * Real.sqrt C_o * x_o) ^ 2) ∧
      (0 ≤ x_c ^ 2 * M₁₁ + 2 * x_c * x_o * M₁₂ + x_o ^ 2 * M₂₂) ∧
      (x_c ^ 2 * M₁₁ + 2 * x_c * x_o * M₁₂ + x_o ^ 2 * M₂₂ ≤ lamMax * (x_c ^ 2 + x_o ^ 2))) := by
  have hJ2 : (Matrix.of (fun _ _ => (1 : ℚ)) : Matrix (Fin 8) (Fin 8) ℚ) *
      Matrix.of (fun _ _ => (1 : ℚ)) = (8 : ℚ) • Matrix.of (fun _ _ => (1 : ℚ)) := by
    ext i j; simp [Matrix.mul_apply]
  have hK8 : matLK8 * matLK8Pinv = 1 - (1 / 8 : ℚ) • Matrix.of (fun _ _ => (1 : ℚ)) := by
    unfold matLK8 matLK8Pinv
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hJ2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  refine ⟨hK8, fun θ_p => by ring, ?_⟩
  intro C_c C_o b_p b_r γ θ_p x_c x_o hCc hCo hθ0 hθ1 M₁₁ M₁₂ M₂₂ lamMax
  have h1θ : (1 - θ_p : ℝ) ≠ 0 := by linarith
  have hsqCc : Real.sqrt C_c ^ 2 = C_c := Real.sq_sqrt hCc
  have hsqCo : Real.sqrt C_o ^ 2 = C_o := Real.sq_sqrt hCo
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsqProd : Real.sqrt (C_c * C_o) = Real.sqrt C_c * Real.sqrt C_o := Real.sqrt_mul hCc C_o
  have hdecomp :
      x_c ^ 2 * M₁₁ + 2 * x_c * x_o * M₁₂ + x_o ^ 2 * M₂₂ =
      C_c * (4 * b_r ^ 2 * Real.exp (4 * γ) / (1 - θ_p) + 24 * b_r ^ 2 * Real.exp (2 * γ)) * x_c ^ 2
      + (Real.exp (2 * γ) / θ_p) * (b_p * Real.sqrt C_c * x_c + 2 * Real.sqrt 6 * b_r * Real.sqrt C_o * x_o) ^ 2 := by
    dsimp only [M₁₁, M₁₂, M₂₂]
    rw [hsqProd]
    have hexp : (b_p * Real.sqrt C_c * x_c + 2 * Real.sqrt 6 * b_r * Real.sqrt C_o * x_o) ^ 2 =
        b_p ^ 2 * C_c * x_c ^ 2
        + 4 * Real.sqrt 6 * b_p * b_r * (Real.sqrt C_c * Real.sqrt C_o) * x_c * x_o
        + 24 * b_r ^ 2 * C_o * x_o ^ 2 := by
      have h0 : (b_p * Real.sqrt C_c * x_c + 2 * Real.sqrt 6 * b_r * Real.sqrt C_o * x_o) ^ 2 =
          b_p ^ 2 * Real.sqrt C_c ^ 2 * x_c ^ 2
          + 4 * Real.sqrt 6 * b_p * b_r * (Real.sqrt C_c * Real.sqrt C_o) * x_c * x_o
          + 4 * Real.sqrt 6 ^ 2 * b_r ^ 2 * Real.sqrt C_o ^ 2 * x_o ^ 2 := by ring
      rw [h0, hsqCc, hsqCo, hsq6]
      ring
    rw [hexp]
    field_simp [hθ0.ne', h1θ]
    ring
  have hnn : 0 ≤ x_c ^ 2 * M₁₁ + 2 * x_c * x_o * M₁₂ + x_o ^ 2 * M₂₂ := by
    rw [hdecomp]
    have h1 : 0 ≤ 1 - θ_p := by linarith
    positivity
  exact ⟨hdecomp, hnn, rayleigh_2x2_top_eig M₁₁ M₁₂ M₂₂ x_c x_o⟩

/-- Zero-buffer active-region distance `d_A(t)` on `[2, s₁ - 2]` (`0` outside). -/
def activeDist (s₁ t : ℤ) : ℤ :=
  if 2 ≤ t ∧ t ≤ s₁ - 2 then min (t - 2) (s₁ - 2 - t) else 0

/-- Theorem 6 (`routeB_w15_slw_zero_buffer_weight_ineq`, Route B Wave 15 Thm W15-2B):
Zero-end-buffer (`l_buf = 0`) time-slice weight inequality for `S_LW` (`|Δt| ≤ 2`):
1. `activeDist s₁` is globally 1-Lipschitz on `ℤ`: `|d_A(t) - d_A(t')| ≤ |t - t'|` for ALL `t, t' : ℤ` (`s₁ ≥ 4`).
2. Exponential pricing inequality: `w(t) := exp(2 γ d_A(t))` satisfies
   `w(t) ≤ exp(2 γ |t - t'|) * w(t')` for ALL `γ ≥ 0` and ALL `t, t' : ℤ`.
3. Central-slice fundamental domain floor: for even `s₁ = 2 m` (`m ≥ 5`) and `t ∈ {m - 1, m, m + 1}`,
   `d_A(t) ≥ m - 3`.
4. Exact `C_LW(γ)` constant identity: `√(224 * 36) = 24 * √14`. -/
theorem routeB_w15_slw_zero_buffer_weight_ineq :
    (∀ s₁ t t' : ℤ, 4 ≤ s₁ → |activeDist s₁ t - activeDist s₁ t'| ≤ |t - t'|) ∧
    (∀ s₁ t t' : ℤ, 4 ≤ s₁ → ∀ γ : ℝ, 0 ≤ γ →
      Real.exp (2 * γ * (activeDist s₁ t : ℝ)) ≤
        Real.exp (2 * γ * (|t - t'| : ℝ)) * Real.exp (2 * γ * (activeDist s₁ t' : ℝ))) ∧
    (∀ m t : ℤ, 5 ≤ m → (t = m - 1 ∨ t = m ∨ t = m + 1) → m - 3 ≤ activeDist (2 * m) t) ∧
    (Real.sqrt (224 * 36) = 24 * Real.sqrt 14) := by
  have hlip : ∀ s₁ t t' : ℤ, 4 ≤ s₁ → |activeDist s₁ t - activeDist s₁ t'| ≤ |t - t'| := by
    intro s₁ t t' hs
    have hact : ∀ u : ℤ, activeDist s₁ u = max 0 (min (u - 2) (s₁ - 2 - u)) := by
      intro u; unfold activeDist; split_ifs <;> omega
    rw [hact t, hact t']
    rcases abs_cases (t - t') with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases (max 0 (min (t - 2) (s₁ - 2 - t)) - max 0 (min (t' - 2) (s₁ - 2 - t'))) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      omega
  refine ⟨hlip, ?_, ?_, ?_⟩
  · intro s₁ t t' hs γ hγ
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : activeDist s₁ t - activeDist s₁ t' ≤ |t - t'| :=
      le_trans (le_abs_self _) (hlip s₁ t t' hs)
    have h1R : (activeDist s₁ t : ℝ) - (activeDist s₁ t' : ℝ) ≤ (|t - t'| : ℝ) := by
      exact_mod_cast h1
    nlinarith
  · intro m t hm ht
    unfold activeDist
    rcases ht with rfl | rfl | rfl <;> split_ifs <;> omega
  · calc Real.sqrt (224 * 36)
        = Real.sqrt (24 ^ 2 * 14) := by norm_num
      _ = Real.sqrt (24 ^ 2) * Real.sqrt 14 := Real.sqrt_mul (by norm_num) 14
      _ = 24 * Real.sqrt 14 := by rw [Real.sqrt_sq (by norm_num)]

/-! ============================================================================
    PART II — ROUTE D WAVE 16 (5 THEOREMS: `D16-1 .. D16-5`)
    ============================================================================ -/

/-- Theorem 7 (`routeD_w16_bianchi_schur_stabilization_bound`, Route D Wave 16 `D16-1`):
Exact 4D Bianchi Schur-complement stabilization bound (with Route E's exact factorization):
For ANY `L₂ ≥ 0`, `c₀ ∈ (0, 1)`, `S ∈ [0, 4]`, setting `γ_* = L₂/4 + L₂²/(1 - c₀) - (1 - c₀)/16`:
1. Exact factorization at `γ = γ_*`:
   `(1 - c₀) + (4 γ_* - L₂) S - (L₂² / (1 - c₀)) S² = (4 - S) * ((1 - c₀)/4 + (L₂²/(1 - c₀)) S) ≥ 0`.
2. Global Schur positivity for ALL `γ ≥ γ_*`:
   `(1 - c₀) + (4 γ - L₂) S - (L₂² / (1 - c₀)) S² ≥ 0`. -/
theorem routeD_w16_bianchi_schur_stabilization_bound
    (L₂ c₀ S γ : ℝ) (hc0 : c₀ < 1) (hS0 : 0 ≤ S) (hS4 : S ≤ 4) :
    let γ_star := L₂ / 4 + L₂ ^ 2 / (1 - c₀) - (1 - c₀) / 16
    ((1 - c₀) + (4 * γ_star - L₂) * S - (L₂ ^ 2 / (1 - c₀)) * S ^ 2
      = (4 - S) * ((1 - c₀) / 4 + (L₂ ^ 2 / (1 - c₀)) * S)) ∧
    (0 ≤ (1 - c₀) + (4 * γ_star - L₂) * S - (L₂ ^ 2 / (1 - c₀)) * S ^ 2) ∧
    (γ_star ≤ γ → 0 ≤ (1 - c₀) + (4 * γ - L₂) * S - (L₂ ^ 2 / (1 - c₀)) * S ^ 2) := by
  intro γ_star
  have h1c : 0 < 1 - c₀ := sub_pos.2 hc0
  have hfact :
      (1 - c₀) + (4 * γ_star - L₂) * S - (L₂ ^ 2 / (1 - c₀)) * S ^ 2
      = (4 - S) * ((1 - c₀) / 4 + (L₂ ^ 2 / (1 - c₀)) * S) := by
    dsimp only [γ_star]
    field_simp [h1c.ne']
    ring
  have hpos : 0 ≤ (1 - c₀) + (4 * γ_star - L₂) * S - (L₂ ^ 2 / (1 - c₀)) * S ^ 2 := by
    rw [hfact]
    have h4S : 0 ≤ 4 - S := by linarith
    have hterm : 0 ≤ (1 - c₀) / 4 + (L₂ ^ 2 / (1 - c₀)) * S := by positivity
    exact mul_nonneg h4S hterm
  refine ⟨hfact, hpos, ?_⟩
  intro hγ
  nlinarith

/-- Unit identity quaternion `1 = (1, 0, 0, 0) ∈ ℝ⁴`. -/
def qone : Fin 4 → ℝ := fun i => match i.val with | 0 => 1 | _ => 0

private lemma qmul_sub_right (a b c : Fin 4 → ℝ) : qmul a (b - c) = qmul a b - qmul a c := by
  ext i; fin_cases i <;> simp [qmul] <;> ring

private lemma qmul_one_right (a : Fin 4 → ℝ) : qmul a qone = a := by
  ext i; fin_cases i <;> simp [qmul, qone]

private lemma qnorm_sub_one_mul_le (a b : Fin 4 → ℝ) (ha : qnorm a = 1) :
    qnorm (qmul a b - qone) ≤ qnorm (a - qone) + qnorm (b - qone) := by
  have hsplit : qmul a b - qone = (a - qone) + qmul a (b - qone) := by
    rw [qmul_sub_right, qmul_one_right]
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hsplit]
  calc qnorm ((a - qone) + qmul a (b - qone))
      ≤ qnorm (a - qone) + qnorm (qmul a (b - qone)) := qnorm_add_le _ _
    _ = qnorm (a - qone) + qnorm a * qnorm (b - qone) := by rw [qnorm_qmul]
    _ = qnorm (a - qone) + qnorm (b - qone) := by rw [ha, one_mul]

/-- Theorem 8 (`routeD_w16_nonabelian_telescoping_bianchi_bound`, Route D Wave 16 `D16-2`):
Exact 3-line global non-abelian 4D lattice 3-cube Bianchi bound on ALL of `SU(2)⁶`:
1. Exact 15-squares inequality: for ALL `x₁..x₆ ∈ ℝ`,
   `∑_{a < b} x_a x_b ≤ (5/2) ∑ x_a²` (exact gap `(1/2) ∑_{a < b} (x_a - x_b)² ≥ 0`).
2. Exact 6-factor noncommutative telescoping identity in ANY associative ring `R`.
3. Full global 3-cube Bianchi bound on `SU(2)`: for ANY 6 unit quaternions `q₁..q₆ ∈ S³` with
   `q₁ q₂ q₃ q₄ q₅ q₆ = 1`, setting `F_a = Im(q_a)` and `d_a = 1 - Re(q_a)`:
   `‖∑_{a=1}^6 F_a‖ ≤ (5/2) ∑_{a=1}^6 ‖q_a - 1‖² = 5 ∑_{a=1}^6 d_a`! -/
theorem routeD_w16_nonabelian_telescoping_bianchi_bound :
    (∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ,
      x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₁ * x₅ + x₁ * x₆
      + x₂ * x₃ + x₂ * x₄ + x₂ * x₅ + x₂ * x₆
      + x₃ * x₄ + x₃ * x₅ + x₃ * x₆
      + x₄ * x₅ + x₄ * x₆ + x₅ * x₆
      ≤ (5 / 2 : ℝ) * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2 + x₆ ^ 2)) ∧
    (∀ {R : Type*} [Ring R] (q₁ q₂ q₃ q₄ q₅ q₆ : R),
      q₁ * q₂ * q₃ * q₄ * q₅ * q₆ - 1 =
        (q₁ - 1) + (q₂ - 1) + (q₃ - 1) + (q₄ - 1) + (q₅ - 1) + (q₆ - 1)
        + (q₁ - 1) * (q₂ - 1)
        + (q₁ * q₂ - 1) * (q₃ - 1)
        + (q₁ * q₂ * q₃ - 1) * (q₄ - 1)
        + (q₁ * q₂ * q₃ * q₄ - 1) * (q₅ - 1)
        + (q₁ * q₂ * q₃ * q₄ * q₅ - 1) * (q₆ - 1)) ∧
    (∀ q₁ q₂ q₃ q₄ q₅ q₆ : Fin 4 → ℝ,
      qnormSq q₁ = 1 → qnormSq q₂ = 1 → qnormSq q₃ = 1 →
      qnormSq q₄ = 1 → qnormSq q₅ = 1 → qnormSq q₆ = 1 →
      qmul (qmul (qmul (qmul (qmul q₁ q₂) q₃) q₄) q₅) q₆ = qone →
      let Fsum1 := q₁ 1 + q₂ 1 + q₃ 1 + q₄ 1 + q₅ 1 + q₆ 1
      let Fsum2 := q₁ 2 + q₂ 2 + q₃ 2 + q₄ 2 + q₅ 2 + q₆ 2
      let Fsum3 := q₁ 3 + q₂ 3 + q₃ 3 + q₄ 3 + q₅ 3 + q₆ 3
      Real.sqrt (Fsum1 ^ 2 + Fsum2 ^ 2 + Fsum3 ^ 2) ≤
        5 * ((1 - q₁ 0) + (1 - q₂ 0) + (1 - q₃ 0) + (1 - q₄ 0) + (1 - q₅ 0) + (1 - q₆ 0))) := by
  have h15 : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ,
      x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₁ * x₅ + x₁ * x₆
      + x₂ * x₃ + x₂ * x₄ + x₂ * x₅ + x₂ * x₆
      + x₃ * x₄ + x₃ * x₅ + x₃ * x₆
      + x₄ * x₅ + x₄ * x₆ + x₅ * x₆
      ≤ (5 / 2 : ℝ) * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2 + x₆ ^ 2) := by
    intro x₁ x₂ x₃ x₄ x₅ x₆
    nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - x₄),
      sq_nonneg (x₁ - x₅), sq_nonneg (x₁ - x₆), sq_nonneg (x₂ - x₃),
      sq_nonneg (x₂ - x₄), sq_nonneg (x₂ - x₅), sq_nonneg (x₂ - x₆),
      sq_nonneg (x₃ - x₄), sq_nonneg (x₃ - x₅), sq_nonneg (x₃ - x₆),
      sq_nonneg (x₄ - x₅), sq_nonneg (x₄ - x₆), sq_nonneg (x₅ - x₆)]
  refine ⟨h15, ?_, ?_⟩
  · intro R _ q₁ q₂ q₃ q₄ q₅ q₆; noncomm_ring
  intro q₁ q₂ q₃ q₄ q₅ q₆ h1 h2 h3 h4 h5 h6 hprod Fsum1 Fsum2 Fsum3
  set p₂ := qmul q₁ q₂
  set p₃ := qmul p₂ q₃
  set p₄ := qmul p₃ q₄
  set p₅ := qmul p₄ q₅
  set R := qmul (q₁ - qone) (q₂ - qone)
    + qmul (p₂ - qone) (q₃ - qone)
    + qmul (p₃ - qone) (q₄ - qone)
    + qmul (p₄ - qone) (q₅ - qone)
    + qmul (p₅ - qone) (q₆ - qone)
  -- Exact telescoping in ℝ⁴: ((q₁-1)+...+(q₆-1)) + R = p₆ - 1 = 0
  have hstep : ∀ a b : Fin 4 → ℝ, qmul a b - qone = (a - qone) + (b - qone) + qmul (a - qone) (b - qone) := by
    intro a b
    ext i
    fin_cases i <;> simp [qmul, qone] <;> ring
  have hzero : (q₁ - qone) + (q₂ - qone) + (q₃ - qone) + (q₄ - qone) + (q₅ - qone) + (q₆ - qone) + R = 0 := by
    have h6' := hstep p₅ q₆
    have h5' := hstep p₄ q₅
    have h4' := hstep p₃ q₄
    have h3' := hstep p₂ q₃
    have h2' := hstep q₁ q₂
    have hp6 : qmul p₅ q₆ - qone = 0 := by rw [hprod, sub_self]
    ext i
    have e6 := congr_fun h6' i; have e5 := congr_fun h5' i
    have e4 := congr_fun h4' i; have e3 := congr_fun h3' i
    have e2 := congr_fun h2' i; have e0 := congr_fun hp6 i
    simp only [R, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e6 e5 e4 e3 e2 e0 ⊢
    linarith
  -- Imaginary part of (q₁-1)+...+(q₆-1) is (Fsum1, Fsum2, Fsum3) = -(R 1, R 2, R 3)
  have hF1 : Fsum1 = -R 1 := by
    have e := congr_fun hzero 1
    simp only [qone, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e
    dsimp only [Fsum1]; linarith
  have hF2 : Fsum2 = -R 2 := by
    have e := congr_fun hzero 2
    simp only [qone, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e
    dsimp only [Fsum2]; linarith
  have hF3 : Fsum3 = -R 3 := by
    have e := congr_fun hzero 3
    simp only [qone, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e
    dsimp only [Fsum3]; linarith
  have him_le : Real.sqrt (Fsum1 ^ 2 + Fsum2 ^ 2 + Fsum3 ^ 2) ≤ qnorm R := by
    rw [hF1, hF2, hF3]
    unfold qnorm qnormSq
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (R 0)]
  -- Norm bounds on unit quaternions and prefix products
  have hn1 : qnorm q₁ = 1 := by unfold qnorm; rw [h1, Real.sqrt_one]
  have hn2 : qnorm q₂ = 1 := by unfold qnorm; rw [h2, Real.sqrt_one]
  have hn3 : qnorm q₃ = 1 := by unfold qnorm; rw [h3, Real.sqrt_one]
  have hn4 : qnorm q₄ = 1 := by unfold qnorm; rw [h4, Real.sqrt_one]
  have hn5 : qnorm q₅ = 1 := by unfold qnorm; rw [h5, Real.sqrt_one]
  have hnp2 : qnorm p₂ = 1 := by dsimp only [p₂]; rw [qnorm_qmul, hn1, hn2, mul_one]
  have hnp3 : qnorm p₃ = 1 := by dsimp only [p₃]; rw [qnorm_qmul, hnp2, hn3, mul_one]
  have hnp4 : qnorm p₄ = 1 := by dsimp only [p₄]; rw [qnorm_qmul, hnp3, hn4, mul_one]
  have hnp5 : qnorm p₅ = 1 := by dsimp only [p₅]; rw [qnorm_qmul, hnp4, hn5, mul_one]
  set x₁ := qnorm (q₁ - qone); set x₂ := qnorm (q₂ - qone); set x₃ := qnorm (q₃ - qone)
  set x₄ := qnorm (q₄ - qone); set x₅ := qnorm (q₅ - qone); set x₆ := qnorm (q₆ - qone)
  have hp2_le : qnorm (p₂ - qone) ≤ x₁ + x₂ := qnorm_sub_one_mul_le q₁ q₂ hn1
  have hp3_le : qnorm (p₃ - qone) ≤ x₁ + x₂ + x₃ :=
    le_trans (qnorm_sub_one_mul_le p₂ q₃ hnp2) (by linarith)
  have hp4_le : qnorm (p₄ - qone) ≤ x₁ + x₂ + x₃ + x₄ :=
    le_trans (qnorm_sub_one_mul_le p₃ q₄ hnp3) (by linarith)
  have hp5_le : qnorm (p₅ - qone) ≤ x₁ + x₂ + x₃ + x₄ + x₅ :=
    le_trans (qnorm_sub_one_mul_le p₄ q₅ hnp4) (by linarith)
  have hR_le : qnorm R ≤
      x₁ * x₂ + (x₁ + x₂) * x₃ + (x₁ + x₂ + x₃) * x₄ + (x₁ + x₂ + x₃ + x₄) * x₅
      + (x₁ + x₂ + x₃ + x₄ + x₅) * x₆ := by
    have ht1 := qnorm_add_le (qmul (q₁ - qone) (q₂ - qone) + qmul (p₂ - qone) (q₃ - qone)
      + qmul (p₃ - qone) (q₄ - qone) + qmul (p₄ - qone) (q₅ - qone)) (qmul (p₅ - qone) (q₆ - qone))
    have ht2 := qnorm_add_le (qmul (q₁ - qone) (q₂ - qone) + qmul (p₂ - qone) (q₃ - qone)
      + qmul (p₃ - qone) (q₄ - qone)) (qmul (p₄ - qone) (q₅ - qone))
    have ht3 := qnorm_add_le (qmul (q₁ - qone) (q₂ - qone) + qmul (p₂ - qone) (q₃ - qone))
      (qmul (p₃ - qone) (q₄ - qone))
    have ht4 := qnorm_add_le (qmul (q₁ - qone) (q₂ - qone)) (qmul (p₂ - qone) (q₃ - qone))
    simp only [qnorm_qmul] at ht1 ht2 ht3 ht4
    have hx3 : 0 ≤ x₃ := Real.sqrt_nonneg _; have hx4 : 0 ≤ x₄ := Real.sqrt_nonneg _
    have hx5 : 0 ≤ x₅ := Real.sqrt_nonneg _; have hx6 : 0 ≤ x₆ := Real.sqrt_nonneg _
    have m2 := mul_le_mul_of_nonneg_right hp2_le hx3
    have m3 := mul_le_mul_of_nonneg_right hp3_le hx4
    have m4 := mul_le_mul_of_nonneg_right hp4_le hx5
    have m5 := mul_le_mul_of_nonneg_right hp5_le hx6
    dsimp only [R, x₁, x₂, x₃, x₄, x₅, x₆] at ht1 ht2 ht3 ht4 m2 m3 m4 m5 ⊢
    linarith
  have hunit_d : ∀ q : Fin 4 → ℝ, qnormSq q = 1 → qnorm (q - qone) ^ 2 = 2 * (1 - q 0) := by
    intro q hq
    have hnn := qnormSq_nonneg (q - qone)
    rw [qnorm, Real.sq_sqrt hnn]
    simp only [qnormSq, qone, Pi.sub_apply] at hq ⊢
    linarith
  have hd1 := hunit_d q₁ h1; have hd2 := hunit_d q₂ h2; have hd3 := hunit_d q₃ h3
  have hd4 := hunit_d q₄ h4; have hd5 := hunit_d q₅ h5; have hd6 := hunit_d q₆ h6
  have h15' := h15 x₁ x₂ x₃ x₄ x₅ x₆
  dsimp only [x₁, x₂, x₃, x₄, x₅, x₆] at h15' hR_le
  linarith

/-- Theorem 9 (`routeD_w16_positive_square_mixture_nonneg`, Route D Wave 16 `D16-3`):
Global all-depth mixture coercivity with ZERO `η`-cost from positive-square nonlocal terms:
adding any pointwise-nonnegative quadratic Type-3 forms `q₃ p ≥ 0` and nonlinear Type-3 forms
obeying `∑ θ₃ p h₃ p ≥ -C Δ N` to a coercive local Type-1+2 mixture `≥ c₁ N` preserves
global mixture coercivity `≥ (c₁ - C Δ) N` for ALL `θ₃ p ∈ [0, 1]`. -/
theorem routeD_w16_positive_square_mixture_nonneg {ι₁₂ ι₃ : Type*}
    (S₁₂ : Finset ι₁₂) (S₃ : Finset ι₃)
    (θ₁₂ h₁₂ q₁₂ : ι₁₂ → ℝ) (θ₃ h₃ q₃ : ι₃ → ℝ)
    (c₁ C Δ N : ℝ)
    (hloc : c₁ * N ≤ ∑ i ∈ S₁₂, (θ₁₂ i * h₁₂ i + (1 - θ₁₂ i) * q₁₂ i))
    (hθ₃ : ∀ p ∈ S₃, θ₃ p ≤ 1)
    (hq₃ : ∀ p ∈ S₃, 0 ≤ q₃ p)
    (hh₃ : -(C * Δ * N) ≤ ∑ p ∈ S₃, θ₃ p * h₃ p) :
    (c₁ - C * Δ) * N ≤
      (∑ i ∈ S₁₂, (θ₁₂ i * h₁₂ i + (1 - θ₁₂ i) * q₁₂ i)) +
      (∑ p ∈ S₃, (θ₃ p * h₃ p + (1 - θ₃ p) * q₃ p)) := by
  have hq3_sum : 0 ≤ ∑ p ∈ S₃, (1 - θ₃ p) * q₃ p :=
    Finset.sum_nonneg fun p hp => mul_nonneg (sub_nonneg.2 (hθ₃ p hp)) (hq₃ p hp)
  have hsplit3 : ∑ p ∈ S₃, (θ₃ p * h₃ p + (1 - θ₃ p) * q₃ p) =
      (∑ p ∈ S₃, θ₃ p * h₃ p) + (∑ p ∈ S₃, (1 - θ₃ p) * q₃ p) :=
    Finset.sum_add_distrib
  rw [hsplit3]
  linarith

/-- Theorem 10 (`routeD_w16_balaban_peierls_beats_haar_norm`, Route D Wave 16 `D16-4`):
Exact Pareto-rational Balaban large-field Peierls vs. Haar+collar gluing inequality at `q = 4/3`:
for ALL `x ≥ 33` (`x = log b_k`), `(1/4) x^(8/3) > (147/2) x + 130` (using Route E's slick
`y = x^(1/3) ≥ 16/5` polynomial factorization `(1/4) y⁸ - (147/2) y³ - 130 > 199 > 0`!). -/
theorem routeD_w16_balaban_peierls_beats_haar_norm (x : ℝ) (hx : 33 ≤ x) :
    (147 / 2 : ℝ) * x + 130 < (1 / 4 : ℝ) * x ^ (8 / 3 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  set y := x ^ (1 / 3 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos (1 / 3)
  have hy3 : y ^ 3 = x := by
    dsimp only [y]
    rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hy8 : y ^ 8 = x ^ (8 / 3 : ℝ) := by
    dsimp only [y]
    rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 8, ← Real.rpow_mul hx_pos.le]
    norm_num
  -- Since (16/5)^3 = 4096/125 = 32.768 < 33 ≤ x = y^3, we have y ≥ 16/5!
  have hy_ge : (16 / 5 : ℝ) ≤ y := by
    by_contra hlt
    push_neg at hlt
    have hcube : y ^ 3 < (16 / 5 : ℝ) ^ 3 := by nlinarith [sq_nonneg y, sq_nonneg (16 / 5 : ℝ)]
    have hnum : (16 / 5 : ℝ) ^ 3 < 33 := by norm_num
    linarith
  rw [← hy8, ← hy3]
  -- (1/4) y^8 - (147/2) y^3 - 130 > 0 for y ≥ 16/5:
  -- y^5 ≥ (16/5)^5 = 1048576/3125 > 335.54, so (1/4) y^5 > 83.88 > 73.5, giving (1/4) y^8 - (147/2) y^3 > 10.38 y^3 > 340 > 130!
  have hy2 : (256 / 25 : ℝ) ≤ y ^ 2 := by nlinarith
  have hy4 : (65536 / 625 : ℝ) ≤ y ^ 4 := by nlinarith
  have hy5 : (1048576 / 3125 : ℝ) ≤ y ^ 5 := by
    have : y ^ 5 = y ^ 4 * y := by ring
    rw [this]; nlinarith
  have hterm : (10 : ℝ) * y ^ 3 < ((1 / 4 : ℝ) * y ^ 5 - (147 / 2 : ℝ)) * y ^ 3 := by
    have hcoeff : (10 : ℝ) < (1 / 4 : ℝ) * y ^ 5 - (147 / 2 : ℝ) := by linarith
    have hy3_pos : 0 < y ^ 3 := by positivity
    nlinarith
  have h1 : (1 / 4 : ℝ) * y ^ 8 - (147 / 2 : ℝ) * y ^ 3 = ((1 / 4 : ℝ) * y ^ 5 - (147 / 2 : ℝ)) * y ^ 3 := by
    ring
  linarith

/-- Discrete 4D exterior derivative `d₁(b) : Λ¹(ℂ⁴) → Λ²(ℂ⁴)` (`6 × 4` matrix) in canonical
2-form ordering `(01, 02, 03, 12, 13, 23)`. -/
def matD1 (b : Fin 4 → ℂ) : Matrix (Fin 6) (Fin 4) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
  | 0, 0 => -b 1 | 0, 1 => b 0
  | 1, 0 => -b 2 | 1, 2 => b 0
  | 2, 0 => -b 3 | 2, 3 => b 0
  | 3, 1 => -b 2 | 3, 2 => b 1
  | 4, 1 => -b 3 | 4, 3 => b 1
  | 5, 2 => -b 3 | 5, 3 => b 2
  | _, _ => 0

/-- Discrete 4D exterior derivative `d₂(b) : Λ²(ℂ⁴) → Λ³(ℂ⁴)` (`4 × 6` matrix) in canonical
3-form ordering `(012, 013, 023, 123)`. -/
def matD2 (b : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 6) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
  | 0, 0 => b 2  | 0, 1 => -b 1 | 0, 3 => b 0
  | 1, 0 => b 3  | 1, 2 => -b 1 | 1, 4 => b 0
  | 2, 1 => b 3  | 2, 2 => -b 2 | 2, 5 => b 0
  | 3, 3 => b 3  | 3, 4 => -b 2 | 3, 5 => b 1
  | _, _ => 0

/-- Theorem 11 (`routeD_w16_hodge_2form_eigenvalue_split`, Route D Wave 16 `D16-5`):
Exact 4D momentum-space Hodge–de Rham 2-form identities for ANY `b : Fin 4 → ℂ`:
1. Exact Bianchi cochain identity: `d₂(b) * d₁(b) = 0`.
2. Exact 4D Hodge–Laplace resolution of the identity on `Λ²(ℂ⁴)`:
   `d₁(b) * d₁(b)ᴴ + d₂(b)ᴴ * d₂(b) = (∑ μ : Fin 4, star (b μ) * b μ) • I₆`. -/
theorem routeD_w16_hodge_2form_eigenvalue_split (b : Fin 4 → ℂ) :
    (matD2 b * matD1 b = 0) ∧
    (matD1 b * (matD1 b)ᴴ + (matD2 b)ᴴ * matD2 b =
      (∑ μ : Fin 4, star (b μ) * b μ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [matD1, matD2, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply,
        Fin.sum_univ_six]; ring)
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_four]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, mul_one]
      fin_cases i <;> (simp only [matD1, matD2, Matrix.of_apply, star_neg, star_zero]; ring)
    · rw [if_neg hij, mul_zero]
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (simp only [matD1, matD2, Matrix.of_apply, star_neg, star_zero]; ring)

end SwarmWave18_B15_D16

/-! ## Strict Axiom Audit (`11 / 11` Theorems) -/
#print axioms SwarmWave18_B15_D16.routeB_w15_s3_diag_cancellation_ratio
#print axioms SwarmWave18_B15_D16.routeB_w15_four_ball_convex_secant_bound
#print axioms SwarmWave18_B15_D16.routeB_w15_four_ball_cone_iteration
#print axioms SwarmWave18_B15_D16.routeB_w15_slw_quaternion_chord_product_speed
#print axioms SwarmWave18_B15_D16.routeB_w15_slw_k8_perron_matrix_2x2
#print axioms SwarmWave18_B15_D16.routeB_w15_slw_zero_buffer_weight_ineq
#print axioms SwarmWave18_B15_D16.routeD_w16_bianchi_schur_stabilization_bound
#print axioms SwarmWave18_B15_D16.routeD_w16_nonabelian_telescoping_bianchi_bound
#print axioms SwarmWave18_B15_D16.routeD_w16_positive_square_mixture_nonneg
#print axioms SwarmWave18_B15_D16.routeD_w16_balaban_peierls_beats_haar_norm
#print axioms SwarmWave18_B15_D16.routeD_w16_hodge_2form_eigenvalue_split
