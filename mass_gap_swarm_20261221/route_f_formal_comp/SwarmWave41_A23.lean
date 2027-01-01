import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Wave 41 — Route A Wave 23 Certified Algebraic Cores (`A23-1..A23-5`)

Formalizes all 5 Red-Team-cleared cores from
`route_a_pressure/WAVE23_PILLAR4_HEAT_KERNEL_UNCONDITIONAL_0905_AND_TROTTER.md`
(audited `5 / 5 GREEN-LIT` in `route_e_redteam/AUDIT_WAVE23A_31C_22B_AND_74.md`):
- `A23-1`: `hk_rho23_discriminant`: `∀ c : ℝ, (4/9)(1 + 3 c) < 1 + 3 c²` via exact SOS
  `9(1 + 3 c²) - 4(1 + 3 c) = (1/3)(9 c - 2)² + 11/3 > 0`.
- `A23-2`: `hk_miracle13_contraction`: General finite-dimensional `MIRACLE_13` rank-1 split
  (Eq. 23.4) and exact rank-1 Eckart–Young contraction defect `⟨u, (P_x - L P_y⁻¹ Lᵀ) u⟩ = ⟨v, u⟩² ≥ 0`
  (Eq. 23.5) for arbitrary `x, y : ι → ℝ` with `‖x‖² < 1, ‖y‖² < 1, 1 + ⟨x, y⟩ > 0`.
- `A23-3`: `hk_reciprocal_product_convex`: Exact 2nd-derivative convexity identity
  `2 (h')² - h h'' = (3/2)(α + β)² + (1/2)(α - β)² ≥ 0` AND actual Mathlib `HasDerivAt`
  2nd-derivative certification of `f(r) = ((1 + c_w r)(a_D + κ r))⁻¹` (`f''(r) ≥ 0`).
- `A23-4`: `hk_q4_positivity_cancellation`: Exact finite-sum simultaneous numerator–denominator
  positivity cancellation (`Lemma 23.5`) for `Q₄ ≤ q_ub`.
- `A23-5`: `hk_mehler_riccati_fixed_point`: Exact 4D Mehler–Riccati fixed point
  `Ω = √(K(1 + K/4)) = K/2 + (1 + (Ω + K/2)⁻¹)⁻¹` and `(1/2)(λ + λ⁻¹) = 1 + K/2`.

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace SwarmWave41A23

open Finset

/-- **Core A23-1 (`hk_rho23_discriminant`):**
    For all `c : ℝ`, `(4/9)(1 + 3 c) < 1 + 3 c²`, witnessed by the exact SOS identity
    `9(1 + 3 c²) - 4(1 + 3 c) = (1/3)(9 c - 2)² + 11/3`. -/
theorem routeA_w23_hk_rho23_discriminant (c : ℝ) :
    (9 * (1 + 3 * c ^ 2) - 4 * (1 + 3 * c) = (1 / 3 : ℝ) * (9 * c - 2) ^ 2 + 11 / 3) ∧
    ((4 / 9 : ℝ) * (1 + 3 * c) < 1 + 3 * c ^ 2) := by
  have hsos : 9 * (1 + 3 * c ^ 2) - 4 * (1 + 3 * c) =
      (1 / 3 : ℝ) * (9 * c - 2) ^ 2 + 11 / 3 := by ring
  exact ⟨hsos, by nlinarith [sq_nonneg (9 * c - 2)]⟩

/-- **Core A23-2 (`hk_miracle13_contraction` — Exact Finite-Dimensional `MIRACLE_13` Rank-1 Split & Defect):**
    For ANY finite type `ι` (`[Fintype ι]`) and vectors `x, y : ι → ℝ` with `∑ xᵢ² < 1`,
    `∑ yᵢ² < 1`, and `s := 1 + ∑ xᵢ yᵢ > 0`:
    (1) Exact rank-1 split (Eq. 23.4) for any `ψX, ψY : ι → ℝ`;
    (2) Exact rank-1 Eckart–Young contraction defect (Eq. 23.5): for EVERY `u : ι → ℝ`,
        `⟨u, P_x u⟩ - ⟨Lᵀ u, P_y⁻¹ (Lᵀ u)⟩ = ⟨v, u⟩² ≥ 0`! -/
theorem routeA_w23_hk_miracle13_contraction
    {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (hx : ∑ i : ι, (x i) ^ 2 < 1)
    (_hy : ∑ i : ι, (y i) ^ 2 < 1)
    (hs : 0 < 1 + ∑ i : ι, x i * y i) :
    let s := 1 + ∑ i : ι, x i * y i
    let dx := 1 - ∑ i : ι, (x i) ^ 2
    (∀ ψX ψY : ι → ℝ,
      1 + ∑ i : ι, ψX i * ψY i =
        ((1 + ∑ i : ι, y i * ψX i) * (1 + ∑ i : ι, x i * ψY i)) / s +
        (∑ i : ι, (ψX i - x i) * (ψY i - y i)) -
        ((∑ i : ι, (ψX i - x i) * y i) * (∑ i : ι, x i * (ψY i - y i))) / s) ∧
    (∀ u : ι → ℝ,
      let Lu : ι → ℝ := fun i => u i - ((∑ j : ι, y j * u j) / s) * x i
      let v : ι → ℝ := fun i =>
        x i / Real.sqrt dx + (Real.sqrt dx / s) * y i
      ((∑ i : ι, (u i) ^ 2) + (∑ i : ι, x i * u i) ^ 2 / dx) -
        ((∑ i : ι, (Lu i) ^ 2) - (∑ i : ι, y i * Lu i) ^ 2) =
        (∑ i : ι, v i * u i) ^ 2 ∧
      0 ≤ ((∑ i : ι, (u i) ^ 2) + (∑ i : ι, x i * u i) ^ 2 / dx) -
        ((∑ i : ι, (Lu i) ^ 2) - (∑ i : ι, y i * Lu i) ^ 2)) := by
  dsimp only
  set s : ℝ := 1 + ∑ i : ι, x i * y i with hs_def
  set dx : ℝ := 1 - ∑ i : ι, (x i) ^ 2 with hdx_def
  have hdx_pos : 0 < dx := by linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hdx_ne : dx ≠ 0 := ne_of_gt hdx_pos
  have hsq_dx : Real.sqrt dx ^ 2 = dx := Real.sq_sqrt (le_of_lt hdx_pos)
  have hsqrt_ne : Real.sqrt dx ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdx_pos)
  constructor
  · intro ψX ψY
    have h1 : ∑ i : ι, (ψX i - x i) * (ψY i - y i) =
        (∑ i : ι, ψX i * ψY i) - (∑ i : ι, ψX i * y i) -
        (∑ i : ι, x i * ψY i) + (∑ i : ι, x i * y i) := by
      have ht : ∀ i : ι, (ψX i - x i) * (ψY i - y i) =
          ψX i * ψY i - ψX i * y i - x i * ψY i + x i * y i := fun i => by ring
      simp_rw [ht, sum_add_distrib, sum_sub_distrib]
    have h2 : ∑ i : ι, (ψX i - x i) * y i =
        (∑ i : ι, y i * ψX i) - (∑ i : ι, x i * y i) := by
      have ht : ∀ i : ι, (ψX i - x i) * y i = y i * ψX i - x i * y i := fun i => by ring
      simp_rw [ht, sum_sub_distrib]
    have h3 : ∑ i : ι, x i * (ψY i - y i) =
        (∑ i : ι, x i * ψY i) - (∑ i : ι, x i * y i) := by
      have ht : ∀ i : ι, x i * (ψY i - y i) = x i * ψY i - x i * y i := fun i => by ring
      simp_rw [ht, sum_sub_distrib]
    have h4 : ∑ i : ι, ψX i * y i = ∑ i : ι, y i * ψX i :=
      sum_congr rfl (fun i _ => mul_comm _ _)
    rw [h1, h2, h3, h4]
    have hxy : ∑ i : ι, x i * y i = s - 1 := by linarith
    rw [hxy]
    field_simp [hs_ne]; ring
  · intro u
    set xu : ℝ := ∑ i : ι, x i * u i with hxu
    set yu : ℝ := ∑ i : ι, y i * u i with hyu
    set uu : ℝ := ∑ i : ι, (u i) ^ 2 with huu
    set xx : ℝ := ∑ i : ι, (x i) ^ 2 with hxx
    set xy : ℝ := ∑ i : ι, x i * y i with hxy
    have hLu_sq : ∑ i : ι, (u i - (yu / s) * x i) ^ 2 =
        uu - 2 * (yu / s) * xu + (yu / s) ^ 2 * xx := by
      have ht : ∀ i : ι, (u i - (yu / s) * x i) ^ 2 =
          (u i) ^ 2 - (2 * (yu / s)) * (x i * u i) + (yu / s) ^ 2 * (x i) ^ 2 := fun i => by ring
      simp_rw [ht, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      ring
    have hyLu : ∑ i : ι, y i * (u i - (yu / s) * x i) = yu / s := by
      have ht : ∀ i : ι, y i * (u i - (yu / s) * x i) =
          y i * u i - (yu / s) * (x i * y i) := fun i => by ring
      simp_rw [ht, sum_sub_distrib, ← mul_sum]
      have hxy' : xy = s - 1 := by linarith
      rw [← hyu, ← hxy, hxy']
      field_simp [hs_ne]; ring
    have hvu : ∑ i : ι, (x i / Real.sqrt dx + Real.sqrt dx / s * y i) * u i =
        xu / Real.sqrt dx + (Real.sqrt dx / s) * yu := by
      have ht : ∀ i : ι, (x i / Real.sqrt dx + Real.sqrt dx / s * y i) * u i =
          (1 / Real.sqrt dx) * (x i * u i) + (Real.sqrt dx / s) * (y i * u i) := fun i => by ring
      simp_rw [ht, sum_add_distrib, ← mul_sum]
      rw [← hxu, ← hyu]; ring
    rw [hLu_sq, hyLu, hvu]
    have hxx' : xx = 1 - dx := by linarith
    rw [hxx']
    have heq : (uu + xu ^ 2 / dx) -
        (uu - 2 * (yu / s) * xu + (yu / s) ^ 2 * (1 - dx) - (yu / s) ^ 2) =
        (xu / Real.sqrt dx + Real.sqrt dx / s * yu) ^ 2 := by
      field_simp [hs_ne, hdx_ne, hsqrt_ne]
      rw [hsq_dx]; ring
    exact ⟨heq, by rw [heq]; exact sq_nonneg _⟩

/-- **Core A23-3 (`hk_reciprocal_product_convex` — Exact 2nd Derivative & Global Convexity):**
    For `aD > 0`, `c_w ≥ 0`, and `r` with `1 + c_w r > 0` and `aD + κ r > 0`, letting
    `h(r) := (1 + c_w r)(aD + κ r)`, `α := c_w (aD + κ r)`, `β := κ (1 + c_w r)`:
    (1) `2 (α + β)² - h · (2 c_w κ) = (3/2)(α + β)² + (1/2)(α - β)² ≥ 0`;
    (2) Exact Mathlib `HasDerivAt` 2nd derivative of `f(r) = h(r)⁻¹` equals
        `(2 (α + β)² - h · (2 c_w κ)) / h³ ≥ 0` identically for EVERY sign of `κ`! -/
theorem routeA_w23_hk_reciprocal_product_convex
    (aD c_w κ r : ℝ)
    (h1 : 0 < 1 + c_w * r) (h2 : 0 < aD + κ * r) :
    let h := (1 + c_w * r) * (aD + κ * r)
    let α := c_w * (aD + κ * r)
    let β := κ * (1 + c_w * r)
    let f : ℝ → ℝ := fun t => ((1 + c_w * t) * (aD + κ * t))⁻¹
    let fp : ℝ → ℝ := fun t =>
      -((c_w * (aD + κ * t) + κ * (1 + c_w * t)) / ((1 + c_w * t) * (aD + κ * t)) ^ 2)
    (2 * (α + β) ^ 2 - h * (2 * c_w * κ) =
      (3 / 2 : ℝ) * (α + β) ^ 2 + (1 / 2 : ℝ) * (α - β) ^ 2) ∧
    (0 ≤ (2 * (α + β) ^ 2 - h * (2 * c_w * κ)) / h ^ 3) ∧
    HasDerivAt f (fp r) r ∧
    HasDerivAt fp ((2 * (α + β) ^ 2 - h * (2 * c_w * κ)) / h ^ 3) r := by
  dsimp only
  set h : ℝ := (1 + c_w * r) * (aD + κ * r) with hh
  set α : ℝ := c_w * (aD + κ * r) with hα
  set β : ℝ := κ * (1 + c_w * r) with hβ
  have hh_pos : 0 < h := mul_pos h1 h2
  have hh_ne : h ≠ 0 := ne_of_gt hh_pos
  have hident : 2 * (α + β) ^ 2 - h * (2 * c_w * κ) =
      (3 / 2 : ℝ) * (α + β) ^ 2 + (1 / 2 : ℝ) * (α - β) ^ 2 := by
    rw [hh, hα, hβ]; ring
  have hnn : 0 ≤ (2 * (α + β) ^ 2 - h * (2 * c_w * κ)) / h ^ 3 := by
    rw [hident]
    have hnum : 0 ≤ (3 / 2 : ℝ) * (α + β) ^ 2 + (1 / 2 : ℝ) * (α - β) ^ 2 := by positivity
    exact div_nonneg hnum (by positivity)
  have hd1 : HasDerivAt (fun t => 1 + c_w * t) c_w r := by
    have := ((hasDerivAt_id r).const_mul c_w).const_add 1
    simpa using this
  have hd2 : HasDerivAt (fun t => aD + κ * t) κ r := by
    have := ((hasDerivAt_id r).const_mul κ).const_add aD
    simpa using this
  have hdh : HasDerivAt (fun t => (1 + c_w * t) * (aD + κ * t)) (α + β) r := by
    have := hd1.mul hd2
    convert this using 1
    rw [hα, hβ]; ring
  have hdf : HasDerivAt (fun t => ((1 + c_w * t) * (aD + κ * t))⁻¹)
      (-((α + β) / h ^ 2)) r := by
    have := hdh.inv hh_ne
    convert this using 1
    rw [hh]; ring
  have hdnum : HasDerivAt (fun t => c_w * (aD + κ * t) + κ * (1 + c_w * t)) (2 * c_w * κ) r := by
    have hA := hd2.const_mul c_w
    have hB := hd1.const_mul κ
    convert hA.add hB using 1
    ring
  have hdden : HasDerivAt (fun t => ((1 + c_w * t) * (aD + κ * t)) ^ 2)
      (2 * h * (α + β)) r := by
    have := hdh.pow 2
    convert this using 1
    rw [hh]; ring
  have hq := (hdnum.div hdden (pow_ne_zero 2 hh_ne)).neg
  have hfp : HasDerivAt
      (fun t => -((c_w * (aD + κ * t) + κ * (1 + c_w * t)) /
        ((1 + c_w * t) * (aD + κ * t)) ^ 2))
      ((2 * (α + β) ^ 2 - h * (2 * c_w * κ)) / h ^ 3) r := by
    convert hq using 1
    rw [← hh, ← hα, ← hβ]
    field_simp [hh_ne]; ring
  exact ⟨hident, hnn, hdf, hfp⟩

/-- **Core A23-4 (`hk_q4_positivity_cancellation` — Exact `Lemma 23.5`):**
    Simultaneous numerator–denominator positivity cancellation for `Q₄`:
    if `D_- := 1 - ∑_{j ∈ S} (j+1)² c_j a_j⁴ > 0`, `(j+1) c_j ≤ s_j`, `|t_j| ≤ a_j⁴`,
    and `q_ub := 1 + (3 c₂ + ∑ (j+1) s_j a_j⁴) / (1 + ∑ (j+1)² c_j a_j⁴) < 2`, then
    `D(t) > 0` and `1 + (3 c₂ + ∑ (j+1) s_j t_j) / D(t) ≤ q_ub`! -/
theorem routeA_w23_hk_q4_positivity_cancellation
    (S : Finset ℕ) (c s a t : ℕ → ℝ) (c2 : ℝ)
    (hc : ∀ j ∈ S, 0 ≤ c j)
    (hs : ∀ j ∈ S, ((j : ℝ) + 1) * c j ≤ s j)
    (ht : ∀ j ∈ S, |t j| ≤ a j ^ 4)
    (hDminus : 0 < 1 - ∑ j ∈ S, ((j : ℝ) + 1) ^ 2 * c j * a j ^ 4)
    (hqub_lt2 : 1 + (3 * c2 + ∑ j ∈ S, ((j : ℝ) + 1) * s j * a j ^ 4) /
        (1 + ∑ j ∈ S, ((j : ℝ) + 1) ^ 2 * c j * a j ^ 4) < 2) :
    let D_t := 1 + ∑ j ∈ S, ((j : ℝ) + 1) ^ 2 * c j * t j
    let N_t := 3 * c2 + ∑ j ∈ S, ((j : ℝ) + 1) * s j * t j
    let q_ub := 1 + (3 * c2 + ∑ j ∈ S, ((j : ℝ) + 1) * s j * a j ^ 4) /
        (1 + ∑ j ∈ S, ((j : ℝ) + 1) ^ 2 * c j * a j ^ 4)
    0 < D_t ∧ 1 + N_t / D_t ≤ q_ub := by
  dsimp only
  set D_plus : ℝ := 1 + ∑ j ∈ S, ((j : ℝ) + 1) ^ 2 * c j * a j ^ 4 with hDp
  set N_plus : ℝ := 3 * c2 + ∑ j ∈ S, ((j : ℝ) + 1) * s j * a j ^ 4 with hNp
  set D_t : ℝ := 1 + ∑ j ∈ S, ((j : ℝ) + 1) ^ 2 * c j * t j with hDt
  set N_t : ℝ := 3 * c2 + ∑ j ∈ S, ((j : ℝ) + 1) * s j * t j with hNt
  set r : ℝ := N_plus / D_plus with hr
  have hsum_nn : 0 ≤ ∑ j ∈ S, ((j : ℝ) + 1) ^ 2 * c j * a j ^ 4 :=
    sum_nonneg (fun j hj => by
      have h1 : 0 ≤ c j := hc j hj
      have h2 : 0 ≤ a j ^ 4 := by positivity
      positivity)
  have hDp_pos : 0 < D_plus := by linarith
  have hDt_pos : 0 < D_t := by
    have hle : ∑ j ∈ S, ((j : ℝ) + 1) ^ 2 * c j * (-a j ^ 4) ≤
        ∑ j ∈ S, ((j : ℝ) + 1) ^ 2 * c j * t j := by
      refine sum_le_sum (fun j hj => ?_)
      have h1 : 0 ≤ ((j : ℝ) + 1) ^ 2 * c j := by
        have := hc j hj; positivity
      have h2 : -a j ^ 4 ≤ t j := (abs_le.mp (ht j hj)).1
      exact mul_le_mul_of_nonneg_left h2 h1
    have hneg : ∑ j ∈ S, ((j : ℝ) + 1) ^ 2 * c j * (-a j ^ 4) =
        -(∑ j ∈ S, ((j : ℝ) + 1) ^ 2 * c j * a j ^ 4) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl (fun j _ => by ring)
    linarith
  have hr_lt1 : r < 1 := by linarith
  have hdiff_le : N_t - r * D_t ≤ N_plus - r * D_plus := by
    have hrew : ∀ u : ℕ → ℝ,
        (3 * c2 + ∑ j ∈ S, ((j : ℝ) + 1) * s j * u j) -
        r * (1 + ∑ j ∈ S, ((j : ℝ) + 1) ^ 2 * c j * u j) =
        (3 * c2 - r) + ∑ j ∈ S, (((j : ℝ) + 1) * (s j - r * ((j : ℝ) + 1) * c j)) * u j := by
      intro u
      rw [mul_add, mul_sum, ← sub_sub, add_sub_assoc]
      have hsub : (∑ j ∈ S, ((j : ℝ) + 1) * s j * u j) -
          (∑ j ∈ S, r * (((j : ℝ) + 1) ^ 2 * c j * u j)) =
          ∑ j ∈ S, (((j : ℝ) + 1) * (s j - r * ((j : ℝ) + 1) * c j)) * u j := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl (fun j _ => by ring)
      linarith
    rw [hNt, hDt, hNp, hDp, hrew t, hrew (fun j => a j ^ 4)]
    have hsum_le :
        (∑ j ∈ S, (((j : ℝ) + 1) * (s j - r * ((j : ℝ) + 1) * c j)) * t j) ≤
        (∑ j ∈ S, (((j : ℝ) + 1) * (s j - r * ((j : ℝ) + 1) * c j)) * (a j ^ 4)) := by
      refine sum_le_sum (fun j hj => ?_)
      have hcoeff : 0 ≤ ((j : ℝ) + 1) * (s j - r * ((j : ℝ) + 1) * c j) := by
        have hj1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
        have hcj : 0 ≤ c j := hc j hj
        have hsj : ((j : ℝ) + 1) * c j ≤ s j := hs j hj
        have hprod : 0 ≤ ((j : ℝ) + 1) * c j := mul_nonneg hj1 hcj
        have hinner : 0 ≤ s j - r * ((j : ℝ) + 1) * c j := by nlinarith
        exact mul_nonneg hj1 hinner
      have htu : t j ≤ a j ^ 4 := (abs_le.mp (ht j hj)).2
      exact mul_le_mul_of_nonneg_left htu hcoeff
    linarith
  have hzero : N_plus - r * D_plus = 0 := by
    rw [hr]; field_simp [ne_of_gt hDp_pos]; ring
  have hle_zero : N_t - r * D_t ≤ 0 := by linarith
  have hdiv : N_t / D_t ≤ r := (div_le_iff₀ hDt_pos).mpr (by linarith)
  exact ⟨hDt_pos, by linarith⟩

/-- **Core A23-5 (`hk_mehler_riccati_fixed_point` — Exact 4D Mehler–Riccati Dispersion):**
    For every `K > 0`, setting `Ω := √(K (1 + K / 4))` and `lam := (1 + K / 2 + Ω)⁻¹`:
    (1) `Ω = K / 2 + (1 + (Ω + K / 2)⁻¹)⁻¹`;
    (2) `(1 / 2) (lam + lam⁻¹) = 1 + K / 2`. -/
theorem routeA_w23_hk_mehler_riccati_fixed_point (K : ℝ) (hK : 0 < K) :
    let Ω := Real.sqrt (K * (1 + K / 4))
    let lam := (1 + K / 2 + Ω)⁻¹
    Ω = K / 2 + (1 + (Ω + K / 2)⁻¹)⁻¹ ∧
    (1 / 2 : ℝ) * (lam + lam⁻¹) = 1 + K / 2 := by
  dsimp only
  set Ω : ℝ := Real.sqrt (K * (1 + K / 4)) with hΩ
  have harg : 0 < K * (1 + K / 4) := by positivity
  have hΩ_pos : 0 < Ω := Real.sqrt_pos.mpr harg
  have hΩ_sq : Ω ^ 2 = K * (1 + K / 4) := Real.sq_sqrt (le_of_lt harg)
  have hd1 : Ω + K / 2 ≠ 0 := ne_of_gt (by positivity)
  have hd2 : 1 + (Ω + K / 2)⁻¹ ≠ 0 := ne_of_gt (by positivity)
  have hd3 : 1 + K / 2 + Ω ≠ 0 := ne_of_gt (by positivity)
  constructor
  · field_simp [hd1, hd2]
    nlinarith [hΩ_sq]
  · rw [inv_inv]
    field_simp [hd3]
    nlinarith [hΩ_sq]

end SwarmWave41A23

#print axioms SwarmWave41A23.routeA_w23_hk_rho23_discriminant
#print axioms SwarmWave41A23.routeA_w23_hk_miracle13_contraction
#print axioms SwarmWave41A23.routeA_w23_hk_reciprocal_product_convex
#print axioms SwarmWave41A23.routeA_w23_hk_q4_positivity_cancellation
#print axioms SwarmWave41A23.routeA_w23_hk_mehler_riccati_fixed_point
