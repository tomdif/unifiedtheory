import Mathlib

/-!
# Wave 21A Lean 4.28.0 Formal Certification (`SwarmWave21A_D22_A21.lean`)

Certifies all **9 / 9** Route-E-cleared algebraic, analytic, matrix, and calculus cores from:
- `route_e_redteam/AUDIT_WAVE22D_AND_REAL_LAPLACE_EXCISIONS.md` (`D22-1..D22-4`, with `Patch D22-1`
  factor-3 companion from `WILSON_SCORE_WARD`), and
- `route_e_redteam/AUDIT_WAVE21A_17B_24C_23D.md` (`A21-1..A21-5`).

Strictly zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms —
every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`:

1. **Part I — Route D Wave 22 (`4 / 4`, `WAVE22_PILLAR4_TWO_LEVEL_SCORE_HESSIAN_RG_CONTRACTION.md`):**
   - `routeD_w22_s3_geodesic_score_hessian` (`D22-1`, Thm W22-1A)
   - `routeD_w22_gauge_ward_ceiling_and_factor3` (`D22-2`, Thm W22-1C + `Patch D22-1` factor-3 upgrade)
   - `routeD_w22_bochner_poincare_1link_spectral` (`D22-3`, Thm W22-1B)
   - `routeD_w22_weighted_neumann_exp_decay` (`D22-4`, Thm W22-1B)
2. **Part II — Route A Wave 21 (`5 / 5`, `WAVE21_PILLAR4_SCHRODINGER_GLUING_AND_BHANOT_CREUTZ_CORRIDOR.md`):**
   - `routeA_w21_gibbs_cut_gluing_variational_bound` (`A21-1`, Thm 21A-1)
   - `routeA_w21_gaussian_independent_gluing_dominates_H2` (`A21-2`, Thm 21A-1 / Eq. 21.6)
   - `routeA_w21_follmer_ito_drift_cancel_identity` (`A21-3`, Thm 21A-2)
   - `routeA_w21_bhanot_creutz_weak_coupling_match_and_c4` (`A21-4`, Thm 21B-3)
   - `routeA_w21_heat_kernel_strong_coupling_wall_ratio` (`A21-5`, Thm 21B-2/21B-3)
-/

namespace SwarmWave21A_D22_A21

open scoped BigOperators

/-! ### Part I: Route D Wave 22 (`4 / 4`) -/

/-- **Theorem D22-1 (`routeD_w22_s3_geodesic_score_hessian`, Thm W22-1A).**
For any finite positive weights `w : Fin n → ℝ` (`n > 0`), geodesic overlap profiles `a, b : Fin n → ℝ`,
pinning strength `κ : ℝ`, and unit-speed geodesic potential `h t i = κ (cos t * a i + sin t * b i)`,
with partition function `Z t = ∑ i, w i * exp (h t i)` and free energy `F t = log (Z t)`:
1. `F` has exact first derivative `F' t = Z' t / Z t` everywhere, with `F' 0 = κ * E_b`;
2. `-F'` has exact derivative at `0` equal to `κ * E_a - κ² * Var_b`;
3. Adding `Ric_{S³} = 2` yields the exact `S³` Bakry–Émery score-Hessian diagonal
   `2 + (κ * E_a - κ² * Var_b) = 2 + κ * E_a - κ² * Var_b`. -/
theorem routeD_w22_s3_geodesic_score_hessian
    {n : ℕ} [NeZero n] (w a b : Fin n → ℝ) (κ : ℝ)
    (hw : ∀ i, 0 < w i) :
    let h : ℝ → Fin n → ℝ := fun t i => κ * (Real.cos t * a i + Real.sin t * b i)
    let Z : ℝ → ℝ := fun t => ∑ i : Fin n, w i * Real.exp (h t i)
    let Z1 : ℝ → ℝ := fun t =>
      ∑ i : Fin n, w i * Real.exp (h t i) * (κ * (-Real.sin t * a i + Real.cos t * b i))
    let F : ℝ → ℝ := fun t => Real.log (Z t)
    let F' : ℝ → ℝ := fun t => Z1 t / Z t
    let Z0 : ℝ := ∑ i : Fin n, w i * Real.exp (κ * a i)
    let E_a : ℝ := (∑ i : Fin n, w i * Real.exp (κ * a i) * a i) / Z0
    let E_b : ℝ := (∑ i : Fin n, w i * Real.exp (κ * a i) * b i) / Z0
    let Var_b : ℝ := (∑ i : Fin n, w i * Real.exp (κ * a i) * (b i - E_b) ^ 2) / Z0
    (∀ t, HasDerivAt F (F' t) t) ∧
    F' 0 = κ * E_b ∧
    HasDerivAt (fun t => -F' t) (κ * E_a - κ ^ 2 * Var_b) 0 ∧
    HasDerivAt (fun t => 2 * t - F' t) (2 + κ * E_a - κ ^ 2 * Var_b) 0 := by
  intro h Z Z1 F F' Z0 E_a E_b Var_b
  have hZ_pos : ∀ t, 0 < Z t := by
    intro t
    refine Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) Finset.univ_nonempty
  have hZ0_eq : Z 0 = Z0 := by
    simp only [Z, Z0, h, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
  have hZ0_pos : 0 < Z0 := hZ0_eq ▸ hZ_pos 0
  have hZ0_ne : Z0 ≠ 0 := ne_of_gt hZ0_pos
  -- Derivative of h(t, i)
  have hh_deriv : ∀ t i,
      HasDerivAt (fun s => h s i) (κ * (-Real.sin t * a i + Real.cos t * b i)) t := by
    intro t i
    have h1 : HasDerivAt (fun s => Real.cos s * a i) (-Real.sin t * a i) t :=
      (Real.hasDerivAt_cos t).mul_const (a i)
    have h2 : HasDerivAt (fun s => Real.sin s * b i) (Real.cos t * b i) t :=
      (Real.hasDerivAt_sin t).mul_const (b i)
    exact (h1.add h2).const_mul κ
  -- Derivative of Z(t)
  have hZ_deriv : ∀ t, HasDerivAt Z (Z1 t) t := by
    intro t
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun s => w i * Real.exp (h s i))
          (w i * Real.exp (h t i) * (κ * (-Real.sin t * a i + Real.cos t * b i))) t := by
      intro i _
      have he : HasDerivAt (fun s => Real.exp (h s i))
          (Real.exp (h t i) * (κ * (-Real.sin t * a i + Real.cos t * b i))) t :=
        (hh_deriv t i).exp
      simpa only [mul_assoc] using he.const_mul (w i)
    exact HasDerivAt.fun_sum hterm
  -- Part 1: F'(t) = Z1(t) / Z(t)
  have hF_deriv : ∀ t, HasDerivAt F (F' t) t := fun t =>
    (hZ_deriv t).log (ne_of_gt (hZ_pos t))
  -- Part 2: F'(0) = κ * E_b
  have hZ1_zero : Z1 0 = κ * ∑ i : Fin n, w i * Real.exp (κ * a i) * b i := by
    simp only [Z1, h, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul, one_mul, add_zero, zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hF'_zero : F' 0 = κ * E_b := by
    simp only [F', E_b, hZ1_zero, hZ0_eq]
    ring
  -- Derivative of Z1 at t = 0
  set Z2 : ℝ := ∑ i : Fin n,
    w i * Real.exp (κ * a i) * ((κ * b i) ^ 2 - κ * a i) with hZ2_def
  have hZ1_deriv0 : HasDerivAt Z1 Z2 0 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt
          (fun s => w i * Real.exp (h s i) * (κ * (-Real.sin s * a i + Real.cos s * b i)))
          (w i * Real.exp (κ * a i) * ((κ * b i) ^ 2 - κ * a i)) 0 := by
      intro i _
      have hd_exp : HasDerivAt (fun s => w i * Real.exp (h s i))
          (w i * Real.exp (h 0 i) * (κ * (-Real.sin 0 * a i + Real.cos 0 * b i))) 0 := by
        simpa only [mul_assoc] using ((hh_deriv 0 i).exp).const_mul (w i)
      have hd_g1 : HasDerivAt (fun s => -Real.sin s * a i) (-Real.cos 0 * a i) 0 :=
        ((Real.hasDerivAt_sin 0).neg).mul_const (a i)
      have hd_g2 : HasDerivAt (fun s => Real.cos s * b i) (-Real.sin 0 * b i) 0 :=
        (Real.hasDerivAt_cos 0).mul_const (b i)
      have hd_g : HasDerivAt (fun s => κ * (-Real.sin s * a i + Real.cos s * b i))
          (κ * (-Real.cos 0 * a i + -Real.sin 0 * b i)) 0 :=
        (hd_g1.add hd_g2).const_mul κ
      have hprod := hd_exp.mul hd_g
      convert hprod using 1
      simp only [h, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
      ring
    exact HasDerivAt.fun_sum hterm
  -- Part 3: exact second derivative of -F at 0
  have hF'_deriv0 : HasDerivAt F' ((Z2 * Z 0 - Z1 0 * Z1 0) / (Z 0) ^ 2) 0 :=
    hZ1_deriv0.div (hZ_deriv 0) (ne_of_gt (hZ_pos 0))
  have hVar_expand :
      Var_b = (∑ i : Fin n, w i * Real.exp (κ * a i) * (b i) ^ 2) / Z0 - E_b ^ 2 := by
    have hsum_expand :
        (∑ i : Fin n, w i * Real.exp (κ * a i) * (b i - E_b) ^ 2) =
        (∑ i : Fin n, w i * Real.exp (κ * a i) * (b i) ^ 2)
        - 2 * E_b * (∑ i : Fin n, w i * Real.exp (κ * a i) * b i)
        + E_b ^ 2 * Z0 := by
      have hsub : ∀ i : Fin n,
          w i * Real.exp (κ * a i) * (b i - E_b) ^ 2 =
          w i * Real.exp (κ * a i) * (b i) ^ 2
          - 2 * E_b * (w i * Real.exp (κ * a i) * b i)
          + E_b ^ 2 * (w i * Real.exp (κ * a i)) := fun i => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Z0]
    have hEb_sum : (∑ i : Fin n, w i * Real.exp (κ * a i) * b i) = E_b * Z0 := by
      simp only [E_b]
      field_simp [hZ0_ne]
    simp only [Var_b, hsum_expand, hEb_sum]
    field_simp [hZ0_ne]
    ring
  have hZ2_expand :
      Z2 = κ ^ 2 * (∑ i : Fin n, w i * Real.exp (κ * a i) * (b i) ^ 2)
           - κ * (∑ i : Fin n, w i * Real.exp (κ * a i) * a i) := by
    rw [hZ2_def]
    have hterm : ∀ i : Fin n,
        w i * Real.exp (κ * a i) * ((κ * b i) ^ 2 - κ * a i) =
        κ ^ 2 * (w i * Real.exp (κ * a i) * (b i) ^ 2)
        - κ * (w i * Real.exp (κ * a i) * a i) := fun i => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hval_eq :
      -((Z2 * Z 0 - Z1 0 * Z1 0) / (Z 0) ^ 2) = κ * E_a - κ ^ 2 * Var_b := by
    rw [hZ0_eq, hVar_expand, hZ2_expand, hZ1_zero]
    simp only [E_a, E_b]
    field_simp [hZ0_ne]
    ring
  have hnegF'_deriv0 : HasDerivAt (fun t => -F' t) (κ * E_a - κ ^ 2 * Var_b) 0 := by
    rw [← hval_eq]
    exact hF'_deriv0.neg
  -- Part 4: adding Ric_{S³} = 2
  have hRic_deriv0 : HasDerivAt (fun t => 2 * t - F' t) (2 + κ * E_a - κ ^ 2 * Var_b) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
      simpa only [mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    have hsum : HasDerivAt (fun t : ℝ => 2 * t + (-F' t)) (2 + (κ * E_a - κ ^ 2 * Var_b)) 0 :=
      hlin.add hnegF'_deriv0
    have hfn : (fun t => 2 * t - F' t) = (fun t => 2 * t + (-F' t)) := by
      ext t; ring
    rw [hfn]
    convert hsum using 1
    ring
  exact ⟨hF_deriv, hF'_zero, hnegF'_deriv0, hRic_deriv0⟩

/-- **Theorem D22-2 (`routeD_w22_gauge_ward_ceiling_and_factor3`, Thm W22-1C + `Patch D22-1`).**
Universal Gauge-Ward ceiling on coarse Bakry–Émery contraction:
1. *(Factor-2 bound, simple graph $L_c \ge 3$)* If `h₀ ≥ 0` and `S_off ≥ 2 * h₀`:
   - On `S¹` (`Ric = 0`): if `h₀ > 0`, then `S_off / h₀ ≥ 2 > 1`;
   - On `S³` (`Ric = 2`): `S_off / (2 + h₀) ≥ 2 * h₀ / (2 + h₀)`, so `S_off / (2 + h₀) < 1 → h₀ < 2`.
2. *(Upgraded Factor-3 companion, `Patch D22-1` / `WILSON_SCORE_WARD` §2 on triangle-free $L_\mu \ge 4$)*
   If `h₀ ≥ 0` and `S_off ≥ 3 * h₀`:
   - `S_off / (2 + h₀) ≥ 3 * h₀ / (2 + h₀)`, so `S_off / (2 + h₀) < 1 → h₀ < 1`. -/
theorem routeD_w22_gauge_ward_ceiling_and_factor3
    (h₀ S_off : ℝ) (hh0 : 0 ≤ h₀) :
    (S_off ≥ 2 * h₀ →
      (0 < h₀ → 2 ≤ S_off / h₀ ∧ 1 < S_off / h₀) ∧
      2 * h₀ / (2 + h₀) ≤ S_off / (2 + h₀) ∧
      (S_off / (2 + h₀) < 1 → h₀ < 2)) ∧
    (S_off ≥ 3 * h₀ →
      3 * h₀ / (2 + h₀) ≤ S_off / (2 + h₀) ∧
      (S_off / (2 + h₀) < 1 → h₀ < 1)) := by
  have h2p : 0 < 2 + h₀ := by linarith
  constructor
  · intro hS2
    refine ⟨?_, ?_, ?_⟩
    · intro hh0_pos
      have hge2 : 2 ≤ S_off / h₀ := by
        rw [le_div_iff₀ hh0_pos]; linarith
      exact ⟨hge2, by linarith⟩
    · exact div_le_div_of_nonneg_right hS2 (le_of_lt h2p)
    · intro hlt
      have h1 : S_off < 2 + h₀ := (div_lt_one h2p).mp hlt
      linarith
  · intro hS3
    refine ⟨div_le_div_of_nonneg_right hS3 (le_of_lt h2p), ?_⟩
    intro hlt
    have h1 : S_off < 2 + h₀ := (div_lt_one h2p).mp hlt
    linarith

/-- **Theorem D22-3 (`routeD_w22_bochner_poincare_1link_spectral`, Thm W22-1B).**
Exact 1-link Bochner–Poincaré spectral inequality without any zero-mean assumption:
for any finite real spectrum `μ : Fin n → ℝ` of a symmetric PSD operator `A` (`μ i ≥ 0`)
whose nonzero eigenvalues satisfy a spectral gap `λ₁ > 0` (`∀ i, μ i = 0 ∨ λ₁ ≤ μ i`),
every vector `c : Fin n → ℝ` (with arbitrary zero-mode projection!) obeys
`∑ i, (μ i * c i)² ≥ λ₁ * ∑ i, μ i * (c i)²`. -/
theorem routeD_w22_bochner_poincare_1link_spectral
    {n : ℕ} (μ c : Fin n → ℝ) (lam1 : ℝ)
    (hμ_nn : ∀ i, 0 ≤ μ i)
    (hgap : ∀ i, μ i = 0 ∨ lam1 ≤ μ i) :
    lam1 * (∑ i : Fin n, μ i * (c i) ^ 2) ≤ ∑ i : Fin n, (μ i * c i) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases hgap i with h0 | hle
  · simp [h0]
  · have hμc : 0 ≤ μ i * (c i) ^ 2 := mul_nonneg (hμ_nn i) (sq_nonneg (c i))
    have hmul : lam1 * (μ i * (c i) ^ 2) ≤ μ i * (μ i * (c i) ^ 2) :=
      mul_le_mul_of_nonneg_right hle hμc
    linarith [show μ i * (μ i * (c i) ^ 2) = (μ i * c i) ^ 2 by ring]

/-- **Theorem D22-4 (`routeD_w22_weighted_neumann_exp_decay`, Thm W22-1B).**
Weighted Neumann-series exponential decay on any finite metric space `(Fin N, d)`:
if `K : Matrix (Fin N) (Fin N) ℝ` has nonnegative entries (`K e f ≥ 0`), `m ≥ 0`, `θ ∈ [0, 1)`,
and `∀ e, ∑ f, exp (m * d e f) * K e f ≤ θ`, then:
1. `(K ^ k) e f ≥ 0` and `∑ f, exp (m * d e f) * (K ^ k) e f ≤ θ ^ k` for all `k : ℕ`, `e`;
2. `(K ^ k) e f ≤ θ ^ k * exp (-m * d e f)` for all `k, e, f`;
3. Every partial sum satisfies `∑ k ∈ Finset.range M, (K ^ k) e f ≤ exp (-m * d e f) / (1 - θ)`;
4. The infinite Neumann series converges and satisfies
   `∑' k : ℕ, (K ^ k) e f ≤ exp (-m * d e f) / (1 - θ)`. -/
theorem routeD_w22_weighted_neumann_exp_decay
    {N : ℕ} (d : Fin N → Fin N → ℝ) (K : Matrix (Fin N) (Fin N) ℝ) (m θ : ℝ)
    (hd_self : ∀ e, d e e = 0)
    (hd_tri : ∀ e f g, d e g ≤ d e f + d f g)
    (hK_nn : ∀ e f, 0 ≤ K e f)
    (hm : 0 ≤ m) (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1)
    (hrow : ∀ e, ∑ f : Fin N, Real.exp (m * d e f) * K e f ≤ θ) :
    (∀ k e f, 0 ≤ (K ^ k) e f) ∧
    (∀ k e, ∑ f : Fin N, Real.exp (m * d e f) * (K ^ k) e f ≤ θ ^ k) ∧
    (∀ k e f, (K ^ k) e f ≤ θ ^ k * Real.exp (-m * d e f)) ∧
    (∀ M e f, ∑ k ∈ Finset.range M, (K ^ k) e f ≤ Real.exp (-m * d e f) / (1 - θ)) ∧
    (∀ e f, Summable (fun k : ℕ => (K ^ k) e f) ∧
            ∑' k : ℕ, (K ^ k) e f ≤ Real.exp (-m * d e f) / (1 - θ)) := by
  have hpow_nn : ∀ k e f, 0 ≤ (K ^ k) e f := by
    intro k
    induction k with
    | zero =>
      intro e f
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro e f
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun g _ => mul_nonneg (hK_nn e g) (ih g f)
  have hpow_row : ∀ k e, ∑ f : Fin N, Real.exp (m * d e f) * (K ^ k) e f ≤ θ ^ k := by
    intro k
    induction k with
    | zero =>
      intro e
      simp only [pow_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hd_self, mul_zero, Real.exp_zero, le_refl]
    | succ k ih =>
      intro e
      calc ∑ g : Fin N, Real.exp (m * d e g) * (K ^ (k + 1)) e g
          = ∑ g : Fin N, Real.exp (m * d e g) * ∑ f : Fin N, K e f * (K ^ k) f g := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [pow_succ', Matrix.mul_apply]
        _ = ∑ f : Fin N, K e f * ∑ g : Fin N, Real.exp (m * d e g) * (K ^ k) f g := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by ring
        _ ≤ ∑ f : Fin N,
              K e f * ∑ g : Fin N,
                (Real.exp (m * d e f) * Real.exp (m * d f g)) * (K ^ k) f g := by
            refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (hK_nn e f)
            refine Finset.sum_le_sum fun g _ =>
              mul_le_mul_of_nonneg_right ?_ (hpow_nn k f g)
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith [hd_tri e f g])
        _ = ∑ f : Fin N,
              (Real.exp (m * d e f) * K e f) *
                (∑ g : Fin N, Real.exp (m * d f g) * (K ^ k) f g) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => by ring
        _ ≤ ∑ f : Fin N, (Real.exp (m * d e f) * K e f) * θ ^ k := by
            refine Finset.sum_le_sum fun f _ =>
              mul_le_mul_of_nonneg_left (ih f) (mul_nonneg (le_of_lt (Real.exp_pos _)) (hK_nn e f))
        _ = (∑ f : Fin N, Real.exp (m * d e f) * K e f) * θ ^ k := by
            rw [← Finset.sum_mul]
        _ ≤ θ * θ ^ k := mul_le_mul_of_nonneg_right (hrow e) (pow_nonneg hθ_nn k)
        _ = θ ^ (k + 1) := by ring
  have hpt : ∀ k e f, (K ^ k) e f ≤ θ ^ k * Real.exp (-m * d e f) := by
    intro k e f
    have hterm : Real.exp (m * d e f) * (K ^ k) e f ≤ θ ^ k :=
      le_trans (Finset.single_le_sum (f := fun g => Real.exp (m * d e g) * (K ^ k) e g)
        (fun g _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (hpow_nn k e g))
        (Finset.mem_univ f)) (hpow_row k e)
    have hmul := mul_le_mul_of_nonneg_right hterm (le_of_lt (Real.exp_pos (-m * d e f)))
    have hcancel : Real.exp (m * d e f) * (K ^ k) e f * Real.exp (-m * d e f) = (K ^ k) e f := by
      calc Real.exp (m * d e f) * (K ^ k) e f * Real.exp (-m * d e f)
          = (Real.exp (m * d e f) * Real.exp (-(m * d e f))) * (K ^ k) e f := by ring_nf
        _ = 1 * (K ^ k) e f := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = (K ^ k) e f := one_mul _
    rwa [hcancel] at hmul
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hpart : ∀ M e f, ∑ k ∈ Finset.range M, (K ^ k) e f ≤ Real.exp (-m * d e f) / (1 - θ) := by
    intro M e f
    calc ∑ k ∈ Finset.range M, (K ^ k) e f
        ≤ ∑ k ∈ Finset.range M, θ ^ k * Real.exp (-m * d e f) :=
          Finset.sum_le_sum fun k _ => hpt k e f
      _ = (∑ k ∈ Finset.range M, θ ^ k) * Real.exp (-m * d e f) := by
          rw [← Finset.sum_mul]
      _ ≤ (1 - θ)⁻¹ * Real.exp (-m * d e f) := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          rw [geom_sum_eq (ne_of_lt hθ_lt)]
          have h1 : (θ ^ M - 1) / (θ - 1) = (1 - θ ^ M) / (1 - θ) := by
            have hne1 : θ - 1 ≠ 0 := by linarith
            have hne2 : 1 - θ ≠ 0 := ne_of_gt h1mθ
            field_simp [hne1, hne2]; ring
          rw [h1, inv_eq_one_div]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hθ_nn M]) (le_of_lt h1mθ)
      _ = Real.exp (-m * d e f) / (1 - θ) := by ring
  have htsum : ∀ e f, Summable (fun k : ℕ => (K ^ k) e f) ∧
      ∑' k : ℕ, (K ^ k) e f ≤ Real.exp (-m * d e f) / (1 - θ) := by
    intro e f
    have hdom_sum : Summable (fun k : ℕ => θ ^ k * Real.exp (-m * d e f)) :=
      (summable_geometric_of_lt_one hθ_nn hθ_lt).mul_right _
    have hsumm : Summable (fun k : ℕ => (K ^ k) e f) :=
      Summable.of_nonneg_of_le (fun k => hpow_nn k e f) (fun k => hpt k e f) hdom_sum
    refine ⟨hsumm, ?_⟩
    calc ∑' k : ℕ, (K ^ k) e f
        ≤ ∑' k : ℕ, θ ^ k * Real.exp (-m * d e f) :=
          hsumm.tsum_le_tsum (fun k => hpt k e f) hdom_sum
      _ = (∑' k : ℕ, θ ^ k) * Real.exp (-m * d e f) := tsum_mul_right
      _ = (1 - θ)⁻¹ * Real.exp (-m * d e f) := by
          rw [tsum_geometric_of_lt_one hθ_nn hθ_lt]
      _ = Real.exp (-m * d e f) / (1 - θ) := by ring
  exact ⟨hpow_nn, hpow_row, hpt, hpart, htsum⟩

/-! ### Part II: Route A Wave 21 (`5 / 5`) -/

/-- **Theorem A21-1 (`routeA_w21_gibbs_cut_gluing_variational_bound`, Thm 21A-1).**
Exact Gibbs / Schrödinger-bridge cut-gluing variational identity and lower bound:
for any finite positive kernel `K : Fin n → Fin n → ℝ` (`n > 0`), with `Z₁ = ∑ i, K i i`,
`Z₂ = ∑ i, ∑ j, (K i j)²`, normalized diagonal marginal `π i = K i i / Z₁`,
gluing cost `Φ i j = log ((K i i * K j j) / (K i j)²)`, and optimal bridge `γ* i j = (K i j)² / Z₂`:
1. For EVERY positive coupling `γ : Fin n → Fin n → ℝ` (`∑ i, ∑ j, γ i j = 1`),
   `∑ i, ∑ j, γ i j * log (γ i j / (π i * π j)) + ∑ i, ∑ j, γ i j * Φ i j`
   `= (2 * log Z₁ - log Z₂) + ∑ i, ∑ j, γ i j * log (γ i j / γ* i j) ≥ 2 * log Z₁ - log Z₂`;
2. Exact equality holds at `γ = γ*`. -/
theorem routeA_w21_gibbs_cut_gluing_variational_bound
    {n : ℕ} [NeZero n] (K : Fin n → Fin n → ℝ) (hK : ∀ i j, 0 < K i j) :
    let Z₁ : ℝ := ∑ i : Fin n, K i i
    let Z₂ : ℝ := ∑ i : Fin n, ∑ j : Fin n, (K i j) ^ 2
    let π : Fin n → ℝ := fun i => K i i / Z₁
    let Φ : Fin n → Fin n → ℝ := fun i j => Real.log ((K i i * K j j) / (K i j) ^ 2)
    let γstar : Fin n → Fin n → ℝ := fun i j => (K i j) ^ 2 / Z₂
    (∀ γ : Fin n → Fin n → ℝ,
      (∀ i j, 0 < γ i j) → (∑ i : Fin n, ∑ j : Fin n, γ i j = 1) →
      (∑ i : Fin n, ∑ j : Fin n, γ i j * Real.log (γ i j / (π i * π j))) +
        (∑ i : Fin n, ∑ j : Fin n, γ i j * Φ i j) =
      (2 * Real.log Z₁ - Real.log Z₂) +
        (∑ i : Fin n, ∑ j : Fin n, γ i j * Real.log (γ i j / γstar i j)) ∧
      2 * Real.log Z₁ - Real.log Z₂ ≤
        (∑ i : Fin n, ∑ j : Fin n, γ i j * Real.log (γ i j / (π i * π j))) +
          (∑ i : Fin n, ∑ j : Fin n, γ i j * Φ i j)) ∧
    ((∀ i j, 0 < γstar i j) ∧
      (∑ i : Fin n, ∑ j : Fin n, γstar i j = 1) ∧
      (∑ i : Fin n, ∑ j : Fin n, γstar i j * Real.log (γstar i j / (π i * π j))) +
        (∑ i : Fin n, ∑ j : Fin n, γstar i j * Φ i j) =
      2 * Real.log Z₁ - Real.log Z₂) := by
  intro Z₁ Z₂ π Φ γstar
  have hZ1_pos : 0 < Z₁ := Finset.sum_pos (fun i _ => hK i i) Finset.univ_nonempty
  have hZ2_pos : 0 < Z₂ :=
    Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => sq_pos_of_pos (hK i j)) Finset.univ_nonempty)
      Finset.univ_nonempty
  have hγs_pos : ∀ i j, 0 < γstar i j := fun i j => div_pos (sq_pos_of_pos (hK i j)) hZ2_pos
  have hγs_sum : ∑ i : Fin n, ∑ j : Fin n, γstar i j = 1 := by
    simp only [γstar, ← Finset.sum_div]
    exact div_self (ne_of_gt hZ2_pos)
  have hmain : ∀ γ : Fin n → Fin n → ℝ,
      (∀ i j, 0 < γ i j) → (∑ i : Fin n, ∑ j : Fin n, γ i j = 1) →
      (∑ i : Fin n, ∑ j : Fin n, γ i j * Real.log (γ i j / (π i * π j))) +
        (∑ i : Fin n, ∑ j : Fin n, γ i j * Φ i j) =
      (2 * Real.log Z₁ - Real.log Z₂) +
        (∑ i : Fin n, ∑ j : Fin n, γ i j * Real.log (γ i j / γstar i j)) ∧
      2 * Real.log Z₁ - Real.log Z₂ ≤
        (∑ i : Fin n, ∑ j : Fin n, γ i j * Real.log (γ i j / (π i * π j))) +
          (∑ i : Fin n, ∑ j : Fin n, γ i j * Φ i j) := by
    intro γ hγ_pos hγ_sum
    have hlog_id : ∀ i j,
        Real.log (γ i j / (π i * π j)) + Φ i j =
        (2 * Real.log Z₁ - Real.log Z₂) + Real.log (γ i j / γstar i j) := by
      intro i j
      have hKii : 0 < K i i := hK i i
      have hKjj : 0 < K j j := hK j j
      have hKij2 : 0 < (K i j) ^ 2 := sq_pos_of_pos (hK i j)
      have hπi : 0 < π i := div_pos hKii hZ1_pos
      have hπj : 0 < π j := div_pos hKjj hZ1_pos
      simp only [Φ, π, γstar]
      rw [Real.log_div (ne_of_gt (hγ_pos i j)) (ne_of_gt (mul_pos hπi hπj)),
          Real.log_mul (ne_of_gt hπi) (ne_of_gt hπj),
          Real.log_div (ne_of_gt hKii) (ne_of_gt hZ1_pos),
          Real.log_div (ne_of_gt hKjj) (ne_of_gt hZ1_pos),
          Real.log_div (ne_of_gt (mul_pos hKii hKjj)) (ne_of_gt hKij2),
          Real.log_mul (ne_of_gt hKii) (ne_of_gt hKjj),
          Real.log_div (ne_of_gt (hγ_pos i j)) (ne_of_gt (hγs_pos i j)),
          Real.log_div (ne_of_gt hKij2) (ne_of_gt hZ2_pos)]
      ring
    have hid :
        (∑ i : Fin n, ∑ j : Fin n, γ i j * Real.log (γ i j / (π i * π j))) +
          (∑ i : Fin n, ∑ j : Fin n, γ i j * Φ i j) =
        (2 * Real.log Z₁ - Real.log Z₂) +
          (∑ i : Fin n, ∑ j : Fin n, γ i j * Real.log (γ i j / γstar i j)) := by
      rw [← Finset.sum_add_distrib]
      have hcomb : ∀ i : Fin n,
          (∑ j : Fin n, γ i j * Real.log (γ i j / (π i * π j))) +
            (∑ j : Fin n, γ i j * Φ i j) =
          (∑ j : Fin n, γ i j * (2 * Real.log Z₁ - Real.log Z₂)) +
            (∑ j : Fin n, γ i j * Real.log (γ i j / γstar i j)) := by
        intro i
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_add, hlog_id i j, mul_add]
      simp_rw [hcomb, Finset.sum_add_distrib, ← Finset.sum_mul, hγ_sum, one_mul]
    -- Gibbs nonnegativity: ∑ γ log(γ / γ*) ≥ 0 via log(γ* / γ) ≤ γ* / γ - 1
    have hKL_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, γ i j * Real.log (γ i j / γstar i j) := by
      have hterm : ∀ i j, γ i j - γstar i j ≤ γ i j * Real.log (γ i j / γstar i j) := by
        intro i j
        have hpos : 0 < γstar i j / γ i j := div_pos (hγs_pos i j) (hγ_pos i j)
        have hle := Real.log_le_sub_one_of_pos hpos
        have hinv : Real.log (γstar i j / γ i j) = -Real.log (γ i j / γstar i j) := by
          rw [← Real.log_inv, inv_div]
        rw [hinv] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (hγ_pos i j))
        have hsimp : γ i j * (γstar i j / γ i j - 1) = γstar i j - γ i j := by
          have hne : γ i j ≠ 0 := ne_of_gt (hγ_pos i j)
          field_simp [hne]
        linarith
      have hsum_le :
          ∑ i : Fin n, ∑ j : Fin n, (γ i j - γstar i j) ≤
          ∑ i : Fin n, ∑ j : Fin n, γ i j * Real.log (γ i j / γstar i j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      have hzero : ∑ i : Fin n, ∑ j : Fin n, (γ i j - γstar i j) = 0 := by
        simp_rw [Finset.sum_sub_distrib, hγ_sum, hγs_sum, sub_self]
      linarith
    exact ⟨hid, by linarith⟩
  refine ⟨hmain, hγs_pos, hγs_sum, ?_⟩
  have h1 := (hmain γstar hγs_pos hγs_sum).1
  have hzero : ∑ i : Fin n, ∑ j : Fin n, γstar i j * Real.log (γstar i j / γstar i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [div_self (ne_of_gt (hγs_pos i j)), Real.log_one, mul_zero]
  linarith

/-- **Theorem A21-2 (`routeA_w21_gaussian_independent_gluing_dominates_H2`, Thm 21A-1 / Eq. 21.6).**
For all `x ∈ (0, 1)`, the independent-gluing quadratic upper bound strictly dominates the exact
harmonic-mode `H₂` gluing entropy: `log ((1 + x) / (1 - x)) ≤ 2 * x / (1 - x)²`. -/
theorem routeA_w21_gaussian_independent_gluing_dominates_H2
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) ≤ 2 * x / (1 - x) ^ 2 := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have hratio : 0 < (1 + x) / (1 - x) := div_pos (by linarith) h1mx
  have hlog : Real.log ((1 + x) / (1 - x)) ≤ (1 + x) / (1 - x) - 1 :=
    Real.log_le_sub_one_of_pos hratio
  have hstep : (1 + x) / (1 - x) - 1 = 2 * x / (1 - x) := by
    have hne : 1 - x ≠ 0 := ne_of_gt h1mx
    field_simp [hne]; ring
  have hquad : 2 * x / (1 - x) ≤ 2 * x / (1 - x) ^ 2 := by
    rw [div_le_div_iff₀ h1mx (sq_pos_of_pos h1mx)]
    have hsq : (1 - x) ^ 2 ≤ 1 - x := by nlinarith
    nlinarith
  linarith

/-- **Theorem A21-3 (`routeA_w21_follmer_ito_drift_cancel_identity`, Thm 21A-2).**
Exact Itô drift–Laplacian cancellation identity for the continuous-time Boué–Dupuis / Föllmer
variational representation: for any finite vectors `a, g : Fin d → ℝ` and scalar `c : ℝ`,
`(∑ i, a i * (g i - a i)) + (1/2) * (c - ∑ i, (g i)² + ∑ i, (a i)²) = (1/2) * (c - ∑ i, (g i - a i)²)`. -/
theorem routeA_w21_follmer_ito_drift_cancel_identity
    {d : ℕ} (a g : Fin d → ℝ) (c : ℝ) :
    (∑ i : Fin d, a i * (g i - a i)) +
      (1 / 2 : ℝ) * (c - (∑ i : Fin d, (g i) ^ 2) + (∑ i : Fin d, (a i) ^ 2)) =
    (1 / 2 : ℝ) * (c - ∑ i : Fin d, (g i - a i) ^ 2) := by
  have hsq : ∑ i : Fin d, (g i - a i) ^ 2 =
      (∑ i : Fin d, (g i) ^ 2) - 2 * (∑ i : Fin d, a i * (g i - a i)) -
        (∑ i : Fin d, (a i) ^ 2) := by
    have hterm : ∀ i : Fin d,
        (g i - a i) ^ 2 = (g i) ^ 2 - 2 * (a i * (g i - a i)) - (a i) ^ 2 := fun i => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsq]
  ring

/-- **Theorem A21-4 (`routeA_w21_bhanot_creutz_weak_coupling_match_and_c4`, Thm 21B-3).**
Exact Bhanot–Creutz `(b_F, b_A)` weak-coupling matching and `O(θ⁴)` cancellation algebra:
with `b_eff = b_F + (8/3) * b_A ≠ 0`:
1. `((1/24) * b_F + (4/9) * b_A) / b_eff - 1/24 = b_A / (3 * b_eff)`;
2. This deviation vanishes iff `b_A = 0`;
3. The full quartic `θ⁴` coefficient vanishes iff `b_A = -(3/32) * b_F`. -/
theorem routeA_w21_bhanot_creutz_weak_coupling_match_and_c4
    (b_F b_A : ℝ) (hbeff : b_F + (8 / 3 : ℝ) * b_A ≠ 0) :
    let b_eff : ℝ := b_F + (8 / 3 : ℝ) * b_A
    (((1 / 24 : ℝ) * b_F + (4 / 9 : ℝ) * b_A) / b_eff - (1 / 24 : ℝ) = b_A / (3 * b_eff)) ∧
    ((((1 / 24 : ℝ) * b_F + (4 / 9 : ℝ) * b_A) / b_eff - (1 / 24 : ℝ) = 0) ↔ b_A = 0) ∧
    (((1 / 24 : ℝ) * b_F + (4 / 9 : ℝ) * b_A = 0) ↔ b_A = -(3 / 32 : ℝ) * b_F) := by
  intro b_eff
  have h1 : (((1 / 24 : ℝ) * b_F + (4 / 9 : ℝ) * b_A) / b_eff - (1 / 24 : ℝ)) =
      b_A / (3 * b_eff) := by
    have hne : b_eff ≠ 0 := hbeff
    field_simp [hne]
    simp only [b_eff]
    ring
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, div_eq_zero_iff]
    constructor
    · intro h
      rcases h with hb | h3
      · exact hb
      · exfalso; simp only [b_eff] at h3; exact hbeff (by linarith)
    · intro hb; exact Or.inl hb
  · constructor <;> intro h <;> linarith

/-- **Theorem A21-5 (`routeA_w21_heat_kernel_strong_coupling_wall_ratio`, Thm 21B-2/21B-3).**
Exact strong-coupling wall ratio for the 4D `SU(2)` heat-kernel action `K_b`:
`93 / 100 < 3 / (2 * Real.log 5)` and `1 < 3 / (2 * Real.log 5) + 1 / 12`
(lifting the `c_{1/2} = 0.200` wall past `b_W^{matched} = 1`). -/
theorem routeA_w21_heat_kernel_strong_coupling_wall_ratio :
    (93 / 100 : ℝ) < 3 / (2 * Real.log 5) ∧
    (1 : ℝ) < 3 / (2 * Real.log 5) + 1 / 12 := by
  -- Tight upper bound on log 5 = 2 log 2 + log (5 / 4) < 50 / 31
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  -- log(5/4) = 2 * log(sqrt(5/4)) or simply log(1 + 1/4) <= 1/4 - ... Actually log(5/4) <= 1/4 gives:
  -- 2 * 0.6931471808 + 0.25 = 1.636 > 1.6129, slightly too loose.
  -- Split 5/4 = (10/9) * (9/8): log(10/9) <= 1/9 and log(9/8) <= 1/8? 1/9 + 1/8 = 0.2361 -> 1.6224 still too loose!
  -- Split 5/4 = (5/4): use (5/4)^4 = 625/256 < 2.44140625, or even simpler:
  -- 5^3 = 125 < 128 = 2^7, wait: 3 log 5 < 7 log 2 => log 5 < (7/3) * 0.6931471808 = 1.61734 (just above 1.6129!).
  -- Try 5^10 = 9765625, 2^23 = 8388608; try 5^4 / 2^9 = 625/512:
  -- 4 log 5 = 9 log 2 + log (625/512) ≤ 9 log 2 + 113/512!
  -- Check: (9 * 0.6931471808 + 113/512) / 4 = (6.2383246272 + 0.220703125) / 4 = 6.4590277522 / 4 = 1.614757 (still 0.0018 above 1.6129!).
  -- Try 5^7 = 78125 vs 2^16 = 65536 (too far); 5^9 = 1953125 vs 2^21 = 2097152 => 9 log 5 < 21 log 2 (same 7/3);
  -- 5^13 = 1220703125 vs 2^30 = 1073741824 => log 5 <= (30 log 2 + 146961301/1073741824)/13 = 1.610099 < 1.612903!!
  -- Even smaller numbers: 5^10 = 9765625, 2^23 * (1 + 1377017/8388608) -> better:
  -- 5^3 = 125, 2^7 = 128 => 5^3 = 128 * (125/128), so 3 log 5 = 7 log 2 - log(128/125)!
  -- And log(128/125) = -log(125/128) >= 1 - 125/128 = 3/128!
  -- Check: (7 * 0.6931471808 - 3/128) / 3 = (4.8520302656 - 0.0234375) / 3 = 4.8285927656 / 3 = 1.6095309 < 1.6129032 = 50/31!!
  -- ONE LINE AND TINY NUMBERS (125, 128)!!
  have hlog_inv : (3 / 128 : ℝ) ≤ Real.log (128 / 125) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 125 / 128 by norm_num)
    have hneg : Real.log (125 / 128 : ℝ) = -Real.log (128 / 125 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have h5_id : (5 : ℝ) ^ 3 * (128 / 125 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
  have hlog_eq : 3 * Real.log 5 + Real.log (128 / 125) = 7 * Real.log 2 := by
    have h1 := congr_arg Real.log h5_id
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at h1
    simpa only [Nat.cast_ofNat] using h1
  have hlog5_lt : Real.log 5 < 50 / 31 := by linarith
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h1 : (93 / 100 : ℝ) < 3 / (2 * Real.log 5) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact ⟨h1, by linarith⟩

end SwarmWave21A_D22_A21

#print axioms SwarmWave21A_D22_A21.routeD_w22_s3_geodesic_score_hessian
#print axioms SwarmWave21A_D22_A21.routeD_w22_gauge_ward_ceiling_and_factor3
#print axioms SwarmWave21A_D22_A21.routeD_w22_bochner_poincare_1link_spectral
#print axioms SwarmWave21A_D22_A21.routeD_w22_weighted_neumann_exp_decay
#print axioms SwarmWave21A_D22_A21.routeA_w21_gibbs_cut_gluing_variational_bound
#print axioms SwarmWave21A_D22_A21.routeA_w21_gaussian_independent_gluing_dominates_H2
#print axioms SwarmWave21A_D22_A21.routeA_w21_follmer_ito_drift_cancel_identity
#print axioms SwarmWave21A_D22_A21.routeA_w21_bhanot_creutz_weak_coupling_match_and_c4
#print axioms SwarmWave21A_D22_A21.routeA_w21_heat_kernel_strong_coupling_wall_ratio
