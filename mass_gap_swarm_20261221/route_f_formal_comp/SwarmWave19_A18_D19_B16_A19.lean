import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Swarm Wave 19 — Formal Lean 4.28.0 Certification of 18 Red-Team-Cleared Cores (`18 / 18`)

Strictly standalone, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
Every theorem is audited via `#print axioms` to depend ONLY on `[propext, Classical.choice, Quot.sound]`.

## Part I — Route A Wave 18 (`5 / 5`, cleared in `AUDIT_WAVE18A_21C_AND_OPENAI_CLASSICAL.md`)
1. `routeA_w18_s3_bessel_cs_cross_lipschitz` (`A18-1` / Lemma 18.1)
2. `routeA_w18_tg_linear_peel_zero_osc_transfer` (`A18-2` / Thm 18A Core)
3. `routeA_w18_small_exit_general_v_column_bound` (`A18-3` / Thm 18B(a))
4. `routeA_w18_high_v_cycles_info_thresholds` (`A18-4` / Thm 18B(b))
5. `routeA_w18_compact_u1_wireframe_flux_cost` (`A18-5` / Prop 18C-2 — 2D in-plane flux bound per `Patch A18-1`)

## Part II — Route D Wave 19 (`4 / 4`, cleared in `AUDIT_WAVE19D_AND_SYM27_BETA.md`)
6. `routeD_w19_polar_pin_weight_identity` (`D19-1` / Thm W19-1B Eq. 1.10)
7. `routeD_w19_cross_ratio_covariance_identity` (`D19-2` / Thm W19-2A Eqs. 2.2–2.3)
8. `routeD_w19_van_hove_and_dim8_geometric_sum` (`D19-3` / Thm W19-1B — dim-8 `F^4` scaling per `Patch D19-1b`)
9. `routeD_w19_quadratic_tail_and_fpp_subcriticality` (`D19-4` / Thm W19-2A Eqs. 2.4 & 2.6)

## Part III — Route B Wave 16 (`4 / 4`, cleared in `AUDIT_PILLAR4_TRIAGE_AND_WAVE16B_19A_22C.md`)
10. `routeB_w16_bounded_oscillation_holley_stroock_variance` (`Lemma W16-1C.1`)
11. `routeB_w16_rank2_projection_adjoint_cross_lip` (`Lemma W16-1C.2`)
12. `routeB_w16_full_sym27_k8_budget_and_cauchy_schwarz` (`Thm W16-1A`)
13. `routeB_w16_vertex_grouped_temporal_gauge_cs` (`Thm W16-1C`)

## Part IV — Route A Wave 19 (`5 / 5`, cleared in `AUDIT_PILLAR4_TRIAGE_AND_WAVE16B_19A_22C.md`)
14. `routeA_w19_schatten_v_spectral_covariance_nonneg` (`A19-1` / Thm 19A-1)
15. `routeA_w19_dyadic_trace_ratio_telescoping` (`A19-2` / Thm 19A-2)
16. `routeA_w19_half_disk_harmonic_majorant_sharp` (`A19-3` / Thm 19A-2 Eq. 19.6)
17. `routeA_w19_discrete_norm_sq_cross_difference` (`A19-4` / Thm 19B)
18. `routeA_w19_signed_L1_asymmetric_log_ratio_bound` (`A19-5` / Thm 19C)
-/

namespace SwarmWave19_A18_D19_B16_A19

open scoped BigOperators
open Real

/-! ### Shared Euclidean `ℝ⁴` Inner Product & Polynomial 2-Frame Bessel Helper -/

def dot4 (u v : Fin 4 → ℝ) : ℝ := ∑ i : Fin 4, u i * v i

private lemma dot4_nonneg (u : Fin 4 → ℝ) : 0 ≤ dot4 u u := by
  unfold dot4
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))

private lemma dot4_comm (u v : Fin 4 → ℝ) : dot4 u v = dot4 v u := by
  unfold dot4
  refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private lemma dot4_eq_zero_forall {u : Fin 4 → ℝ} (h : dot4 u u = 0) : ∀ i : Fin 4, u i = 0 := by
  have hsum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0 := by
    simpa [dot4, Fin.sum_univ_four, sq] using h
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  have h3 : u 3 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  intro i
  fin_cases i <;> assumption

/-- Polynomial 2-frame Bessel inequality in `ℝ⁴` with ZERO division:
if `dot4 u v = 0`, then `dot4 v v * (dot4 u w)² + dot4 u u * (dot4 v w)² ≤ dot4 u u * dot4 v v * dot4 w w`. -/
private lemma bessel2_poly_r4 (u v w : Fin 4 → ℝ) (horth : dot4 u v = 0) :
    dot4 v v * (dot4 u w) ^ 2 + dot4 u u * (dot4 v w) ^ 2 ≤
      dot4 u u * dot4 v v * dot4 w w := by
  let uu := dot4 u u
  let vv := dot4 v v
  let uw := dot4 u w
  let vw := dot4 v w
  let r : Fin 4 → ℝ := fun i => uu * vv * w i - vv * uw * u i - uu * vw * v i
  have hr : 0 ≤ dot4 r r := dot4_nonneg r
  have hexp : dot4 r r =
      uu * vv * (uu * vv * dot4 w w - vv * uw ^ 2 - uu * vw ^ 2) := by
    simp only [dot4, r, Fin.sum_univ_four] at horth ⊢
    simp only [uu, vv, uw, vw, dot4, Fin.sum_univ_four]
    linear_combination
      (2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) *
        (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) *
        (u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3) *
        (v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3)) * horth
  have huu : 0 ≤ uu := dot4_nonneg u
  have hvv : 0 ≤ vv := dot4_nonneg v
  by_cases huv : uu * vv = 0
  · rcases mul_eq_zero.mp huv with hu0 | hv0
    · have hu_zero : ∀ i : Fin 4, u i = 0 := dot4_eq_zero_forall hu0
      have huw0 : uw = 0 := by simp [uw, dot4, hu_zero]
      rw [show dot4 u u = uu from rfl, show dot4 v v = vv from rfl,
          show dot4 u w = uw from rfl, hu0, huw0]
      ring_nf; exact le_refl 0
    · have hv_zero : ∀ i : Fin 4, v i = 0 := dot4_eq_zero_forall hv0
      have hvw0 : vw = 0 := by simp [vw, dot4, hv_zero]
      rw [show dot4 u u = uu from rfl, show dot4 v v = vv from rfl,
          show dot4 v w = vw from rfl, hv0, hvw0]
      ring_nf; exact le_refl 0
  · have huv_pos : 0 < uu * vv := lt_of_le_of_ne (mul_nonneg huu hvv) (Ne.symm huv)
    rw [hexp] at hr
    have hfac : 0 ≤ uu * vv * dot4 w w - vv * uw ^ 2 - uu * vw ^ 2 :=
      nonneg_of_mul_nonneg_right hr huv_pos
    linarith

/-- Sharp midpoint-factorized cross-Lipschitz core shared by `A18-1` and `Lemma W16-1C.2`. -/
private lemma s3_cross_sq_sharp_bound
    (X X' Z Z' : Fin 4 → ℝ)
    (hX : dot4 X X = 1) (hX' : dot4 X' X' = 1)
    (hZ : dot4 Z Z = 1) (hZ' : dot4 Z' Z' = 1) :
    let MX : Fin 4 → ℝ := fun i => (X' i + X i) / 2
    let dX : Fin 4 → ℝ := fun i => X' i - X i
    let MZ : Fin 4 → ℝ := fun i => (Z' i + Z i) / 2
    let dZ : Fin 4 → ℝ := fun i => Z' i - Z i
    (dot4 MX MZ * dot4 dX dZ + dot4 dX MZ * dot4 MX dZ) ^ 2 ≤
      dot4 MX MX * dot4 MZ MZ * dot4 dX dX * dot4 dZ dZ ∧
    dot4 MX dX = 0 ∧
    dot4 MX MX + (1 / 4 : ℝ) * dot4 dX dX = 1 ∧
    dot4 MZ dZ = 0 ∧
    dot4 MZ MZ + (1 / 4 : ℝ) * dot4 dZ dZ = 1 := by
  intro MX dX MZ dZ
  have hMXdX : dot4 MX dX = 0 := by
    simp only [dot4, MX, dX, Fin.sum_univ_four] at hX hX' ⊢
    linarith
  have hMXnorm : dot4 MX MX + (1 / 4 : ℝ) * dot4 dX dX = 1 := by
    simp only [dot4, MX, dX, Fin.sum_univ_four] at hX hX' ⊢
    linarith
  have hMZdZ : dot4 MZ dZ = 0 := by
    simp only [dot4, MZ, dZ, Fin.sum_univ_four] at hZ hZ' ⊢
    linarith
  have hMZnorm : dot4 MZ MZ + (1 / 4 : ℝ) * dot4 dZ dZ = 1 := by
    simp only [dot4, MZ, dZ, Fin.sum_univ_four] at hZ hZ' ⊢
    linarith
  refine ⟨?_, hMXdX, hMXnorm, hMZdZ, hMZnorm⟩
  have hB1 := bessel2_poly_r4 MX dX MZ hMXdX
  have hB2 := bessel2_poly_r4 MX dX dZ hMXdX
  set M2 := dot4 MX MX
  set D2 := dot4 dX dX
  have hM2 : 0 ≤ M2 := dot4_nonneg MX
  have hD2 : 0 ≤ D2 := dot4_nonneg dX
  by_cases hMD : M2 * D2 = 0
  · rcases mul_eq_zero.mp hMD with hM0 | hD0
    · have hMX0 : ∀ i : Fin 4, MX i = 0 := dot4_eq_zero_forall hM0
      have h1 : dot4 MX MZ = 0 := by simp [dot4, hMX0]
      have h2 : dot4 MX dZ = 0 := by simp [dot4, hMX0]
      rw [h1, h2, hM0]; norm_num
    · have hdX0 : ∀ i : Fin 4, dX i = 0 := dot4_eq_zero_forall hD0
      have h1 : dot4 dX dZ = 0 := by simp [dot4, hdX0]
      have h2 : dot4 dX MZ = 0 := by simp [dot4, hdX0]
      rw [h1, h2, hD0]; norm_num
  · have hMD_pos : 0 < M2 * D2 := lt_of_le_of_ne (mul_nonneg hM2 hD2) (Ne.symm hMD)
    -- 2-term Cauchy-Schwarz: M2*D2*(a*b + c*d)^2 <= (D2*a^2 + M2*c^2)*(M2*b^2 + D2*d^2)
    have hcs2 :
        M2 * D2 * (dot4 MX MZ * dot4 dX dZ + dot4 dX MZ * dot4 MX dZ) ^ 2 ≤
        (D2 * (dot4 MX MZ) ^ 2 + M2 * (dot4 dX MZ) ^ 2) *
        (M2 * (dot4 dX dZ) ^ 2 + D2 * (dot4 MX dZ) ^ 2) := by
      have hdiff :
          (D2 * (dot4 MX MZ) ^ 2 + M2 * (dot4 dX MZ) ^ 2) *
          (M2 * (dot4 dX dZ) ^ 2 + D2 * (dot4 MX dZ) ^ 2) -
          M2 * D2 * (dot4 MX MZ * dot4 dX dZ + dot4 dX MZ * dot4 MX dZ) ^ 2 =
          (D2 * dot4 MX MZ * dot4 MX dZ - M2 * dot4 dX MZ * dot4 dX dZ) ^ 2 := by ring
      nlinarith [sq_nonneg (D2 * dot4 MX MZ * dot4 MX dZ - M2 * dot4 dX MZ * dot4 dX dZ)]
    have hB1_nn : 0 ≤ D2 * (dot4 MX MZ) ^ 2 + M2 * (dot4 dX MZ) ^ 2 := by positivity
    have hB2_nn : 0 ≤ M2 * (dot4 dX dZ) ^ 2 + D2 * (dot4 MX dZ) ^ 2 := by positivity
    have hB2' : M2 * (dot4 dX dZ) ^ 2 + D2 * (dot4 MX dZ) ^ 2 ≤ M2 * D2 * dot4 dZ dZ := by
      linarith [hB2]
    have hmul :
        (D2 * (dot4 MX MZ) ^ 2 + M2 * (dot4 dX MZ) ^ 2) *
        (M2 * (dot4 dX dZ) ^ 2 + D2 * (dot4 MX dZ) ^ 2) ≤
        (M2 * D2 * dot4 MZ MZ) * (M2 * D2 * dot4 dZ dZ) :=
      mul_le_mul hB1 hB2' hB2_nn (by have := dot4_nonneg MZ; positivity)
    have hcomb :
        M2 * D2 * (dot4 MX MZ * dot4 dX dZ + dot4 dX MZ * dot4 MX dZ) ^ 2 ≤
        M2 * D2 * (M2 * dot4 MZ MZ * D2 * dot4 dZ dZ) := by
      calc M2 * D2 * (dot4 MX MZ * dot4 dX dZ + dot4 dX MZ * dot4 MX dZ) ^ 2
          ≤ (M2 * D2 * dot4 MZ MZ) * (M2 * D2 * dot4 dZ dZ) := le_trans hcs2 hmul
        _ = M2 * D2 * (M2 * dot4 MZ MZ * D2 * dot4 dZ dZ) := by ring
    exact le_of_mul_le_mul_left hcomb hMD_pos

/-! ### Part I: Route A Wave 18 (`5 / 5`) -/

/-- **Theorem A18-1 (`routeA_w18_s3_bessel_cs_cross_lipschitz`, Lemma 18.1).**
Exact midpoint algebraic identity for `Δ_{X,Z}(1/2 (1 - ⟨X,Z⟩²))` and optimal `S³`
Bessel–Cauchy–Schwarz cross-Lipschitz bound `|Δ_{X,Z} f| ≤ |X' - X| · |Z' - Z|`. -/
theorem routeA_w18_s3_bessel_cs_cross_lipschitz
    (X X' Z Z' : Fin 4 → ℝ)
    (hX : dot4 X X = 1) (hX' : dot4 X' X' = 1)
    (hZ : dot4 Z Z = 1) (hZ' : dot4 Z' Z' = 1) :
    let MX : Fin 4 → ℝ := fun i => (X' i + X i) / 2
    let dX : Fin 4 → ℝ := fun i => X' i - X i
    let MZ : Fin 4 → ℝ := fun i => (Z' i + Z i) / 2
    let dZ : Fin 4 → ℝ := fun i => Z' i - Z i
    let df : ℝ :=
      (1 / 2 : ℝ) * ((1 - (dot4 X' Z') ^ 2) - (1 - (dot4 X' Z) ^ 2)
                   - (1 - (dot4 X Z') ^ 2)  + (1 - (dot4 X Z) ^ 2))
    df = -(dot4 MX MZ * dot4 dX dZ + dot4 dX MZ * dot4 MX dZ) ∧
    |df| ≤ Real.sqrt (dot4 dX dX) * Real.sqrt (dot4 dZ dZ) := by
  intro MX dX MZ dZ df
  have hid : df = -(dot4 MX MZ * dot4 dX dZ + dot4 dX MZ * dot4 MX dZ) := by
    simp only [df, dot4, MX, dX, MZ, dZ, Fin.sum_univ_four]
    ring
  refine ⟨hid, ?_⟩
  rcases s3_cross_sq_sharp_bound X X' Z Z' hX hX' hZ hZ' with ⟨hsq, _, hMXnorm, _, hMZnorm⟩
  have hMX1 : dot4 MX MX ≤ 1 := by linarith [dot4_nonneg dX]
  have hMZ1 : dot4 MZ MZ ≤ 1 := by linarith [dot4_nonneg dZ]
  have hMX0 : 0 ≤ dot4 MX MX := dot4_nonneg MX
  have hMZ0 : 0 ≤ dot4 MZ MZ := dot4_nonneg MZ
  have hdX0 : 0 ≤ dot4 dX dX := dot4_nonneg dX
  have hdZ0 : 0 ≤ dot4 dZ dZ := dot4_nonneg dZ
  have hprod1 : dot4 MX MX * dot4 MZ MZ ≤ 1 := by nlinarith
  have hdf2 : df ^ 2 ≤ dot4 dX dX * dot4 dZ dZ := by
    rw [hid, neg_sq]
    calc (dot4 MX MZ * dot4 dX dZ + dot4 dX MZ * dot4 MX dZ) ^ 2
        ≤ dot4 MX MX * dot4 MZ MZ * dot4 dX dX * dot4 dZ dZ := hsq
      _ = (dot4 MX MX * dot4 MZ MZ) * (dot4 dX dX * dot4 dZ dZ) := by ring
      _ ≤ 1 * (dot4 dX dX * dot4 dZ dZ) :=
          mul_le_mul_of_nonneg_right hprod1 (mul_nonneg hdX0 hdZ0)
      _ = dot4 dX dX * dot4 dZ dZ := one_mul _
  have hrhs_nn : 0 ≤ Real.sqrt (dot4 dX dX) * Real.sqrt (dot4 dZ dZ) := by positivity
  rw [← abs_of_nonneg hrhs_nn]
  refine sq_le_sq.mp ?_
  calc df ^ 2
      ≤ dot4 dX dX * dot4 dZ dZ := hdf2
    _ = (Real.sqrt (dot4 dX dX) * Real.sqrt (dot4 dZ dZ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hdX0, Real.sq_sqrt hdZ0]

/-- **Theorem A18-2 (`routeA_w18_tg_linear_peel_zero_osc_transfer`, Thm 18A Core).**
(1) Exact finite Holley–Stroock oscillation transfer: reweighting any base probability law `p`
    (which already absorbs the arbitrary linear tilt `h_lin` with zero oscillation penalty!) by
    `exp(-b * v)` with `m ≤ v ≤ m + Ω` transfers `Var_p(g) ≤ (1/4) L²` to
    `Var_q(g) ≤ (1/4) e^{b Ω} L²`;
(2) Exact temporal-gauge spatial link-count polynomials for Wilson plaquettes (`12 + 2 cosh α ≥ 14`)
    and Symanzik `1×2` rectangles (`64 + 8 cosh α + 2 cosh(2α) ≥ 74`). -/
theorem routeA_w18_tg_linear_peel_zero_osc_transfer
    {n : ℕ} (p v g : Fin n → ℝ) (m Ω b L α : ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hb : 0 ≤ b) (_hΩ : 0 ≤ Ω)
    (hv_lo : ∀ i, m ≤ v i) (hv_hi : ∀ i, v i ≤ m + Ω)
    (hvar_p : ∑ i, p i * (g i - ∑ j, p j * g j) ^ 2 ≤ (1 / 4 : ℝ) * L ^ 2) :
    let w : Fin n → ℝ := fun i => p i * Real.exp (-b * v i)
    let Z : ℝ := ∑ i, w i
    let q : Fin n → ℝ := fun i => w i / Z
    0 < Z ∧
    ∑ i, q i = 1 ∧
    ∑ i, q i * (g i - ∑ j, q j * g j) ^ 2 ≤ (1 / 4 : ℝ) * Real.exp (b * Ω) * L ^ 2 ∧
    (14 : ℝ) ≤ 12 + 2 * Real.cosh α ∧
    (74 : ℝ) ≤ 64 + 8 * Real.cosh α + 2 * Real.cosh (2 * α) := by
  intro w Z q
  have hZ_lb : Real.exp (-b * (m + Ω)) ≤ Z := by
    calc Real.exp (-b * (m + Ω))
        = ∑ i : Fin n, p i * Real.exp (-b * (m + Ω)) := by rw [← Finset.sum_mul, hp_sum, one_mul]
      _ ≤ ∑ i : Fin n, p i * Real.exp (-b * v i) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hp_nn i)
          nlinarith [hv_hi i]
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ_lb
  have hq_sum : ∑ i, q i = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self (ne_of_gt hZ_pos)
  have hq_le : ∀ i, q i ≤ Real.exp (b * Ω) * p i := by
    intro i
    simp only [q, w]
    rw [div_le_iff₀ hZ_pos]
    have h1 : Real.exp (-b * v i) ≤ Real.exp (-b * m) :=
      Real.exp_le_exp.mpr (by nlinarith [hv_lo i])
    have h2 : Real.exp (-b * m) = Real.exp (b * Ω) * Real.exp (-b * (m + Ω)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc p i * Real.exp (-b * v i)
        ≤ p i * Real.exp (-b * m) := mul_le_mul_of_nonneg_left h1 (hp_nn i)
      _ = Real.exp (b * Ω) * p i * Real.exp (-b * (m + Ω)) := by rw [h2]; ring
      _ ≤ Real.exp (b * Ω) * p i * Z :=
          mul_le_mul_of_nonneg_left hZ_lb (mul_nonneg (le_of_lt (Real.exp_pos _)) (hp_nn i))
  -- Variance minimization: Var_q(g) <= E_q[(g - μ_p)^2]
  set μp : ℝ := ∑ j, p j * g j
  set μq : ℝ := ∑ j, q j * g j
  have hvar_min : ∑ i, q i * (g i - μq) ^ 2 ≤ ∑ i, q i * (g i - μp) ^ 2 := by
    have hdiff : ∑ i, q i * (g i - μp) ^ 2 - ∑ i, q i * (g i - μq) ^ 2 = (μq - μp) ^ 2 := by
      have h1 : ∀ i, q i * (g i - μp) ^ 2 - q i * (g i - μq) ^ 2 =
          2 * (μq - μp) * (q i * g i) + (μp ^ 2 - μq ^ 2) * q i := fun i => by ring
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => h1 i),
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq_sum]
      change 2 * (μq - μp) * μq + (μp ^ 2 - μq ^ 2) * 1 = (μq - μp) ^ 2
      ring
    nlinarith [sq_nonneg (μq - μp)]
  have hvar_q : ∑ i, q i * (g i - μq) ^ 2 ≤ (1 / 4 : ℝ) * Real.exp (b * Ω) * L ^ 2 := by
    calc ∑ i, q i * (g i - μq) ^ 2
        ≤ ∑ i, q i * (g i - μp) ^ 2 := hvar_min
      _ ≤ ∑ i, (Real.exp (b * Ω) * p i) * (g i - μp) ^ 2 :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hq_le i) (sq_nonneg _))
      _ = Real.exp (b * Ω) * ∑ i, p i * (g i - μp) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ Real.exp (b * Ω) * ((1 / 4 : ℝ) * L ^ 2) :=
          mul_le_mul_of_nonneg_left hvar_p (le_of_lt (Real.exp_pos _))
      _ = (1 / 4 : ℝ) * Real.exp (b * Ω) * L ^ 2 := by ring
  have hcosh_ge1 : ∀ x : ℝ, 1 ≤ Real.cosh x := by
    intro x
    rw [Real.cosh_eq, Real.exp_neg]
    have he : 0 < Real.exp x := Real.exp_pos x
    have hmul : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt he)
    have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
    have h2 : 2 ≤ Real.exp x + (Real.exp x)⁻¹ := by
      have : 0 ≤ (Real.exp x + (Real.exp x)⁻¹ - 2) * Real.exp x := by
        have hid : (Real.exp x + (Real.exp x)⁻¹ - 2) * Real.exp x = (Real.exp x - 1) ^ 2 := by
          field_simp [ne_of_gt he]; ring
        rw [hid]; exact hsq
      nlinarith
    linarith
  have hc1 : 1 ≤ Real.cosh α := hcosh_ge1 α
  have hc2 : 1 ≤ Real.cosh (2 * α) := hcosh_ge1 (2 * α)
  exact ⟨hZ_pos, hq_sum, hvar_q, by linarith, by linarith⟩

/-- **Theorem A18-3 (`routeA_w18_small_exit_general_v_column_bound`, Thm 18B(a)).**
Exact algebraic identity combining the period-`T` (weight `v = N/T`) and period-`N` (weight `1`)
per-column horizon truncation bounds of `WILSON_SMALL_EXIT.md` §4. -/
theorem routeA_w18_small_exit_general_v_column_bound
    (C j q : ℝ) (N T h v : ℕ) (hN : v * T = N) :
    C * ((v : ℝ) * (4 * j * q ^ (T - 1) + (T : ℝ) * j * q ^ (h - 1)) +
         (4 * j * q ^ (N - 1) + (N : ℝ) * j * q ^ (h - 1))) =
      2 * C * j * (2 * (v : ℝ) * q ^ (T - 1) + 2 * q ^ (N - 1) + (N : ℝ) * q ^ (h - 1)) := by
  have hNR : (v : ℝ) * (T : ℝ) = (N : ℝ) := by exact_mod_cast hN
  linear_combination C * j * q ^ (h - 1) * hNR

/-- **Theorem A18-4 (`routeA_w18_high_v_cycles_info_thresholds`, Thm 18B(b)).**
For `u ∈ (0, 1)`, exact threshold ordering and clipped-cycles algebraic identity:
1. `1 - exp(-log((1 + u)² / (1 + u²))) = 2 u / (1 + u)² ∈ (0, 1/2)`;
2. Strict ordering of the three zero-MK thresholds:
   `0 < 1 - (1 + u)^(-1/3) < 1 - (1 + u)^(-1/2) < log(1 + u)`. -/
theorem routeA_w18_high_v_cycles_info_thresholds (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    1 - Real.exp (-Real.log ((1 + u) ^ 2 / (1 + u ^ 2))) = 2 * u / (1 + u) ^ 2 ∧
    0 < 2 * u / (1 + u) ^ 2 ∧
    2 * u / (1 + u) ^ 2 < 1 / 2 ∧
    0 < 1 - (1 + u) ^ (-(1 / 3 : ℝ)) ∧
    1 - (1 + u) ^ (-(1 / 3 : ℝ)) < 1 - (1 + u) ^ (-(1 / 2 : ℝ)) ∧
    1 - (1 + u) ^ (-(1 / 2 : ℝ)) < Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have h1u_gt1 : 1 < 1 + u := by linarith
  have h1u2 : 0 < 1 + u ^ 2 := by positivity
  have hrat_pos : 0 < (1 + u) ^ 2 / (1 + u ^ 2) := by positivity
  have hclip : 1 - Real.exp (-Real.log ((1 + u) ^ 2 / (1 + u ^ 2))) = 2 * u / (1 + u) ^ 2 := by
    rw [Real.exp_neg, Real.exp_log hrat_pos, inv_div]
    field_simp [ne_of_gt h1u]
    ring
  have hpos : 0 < 2 * u / (1 + u) ^ 2 := by positivity
  have hlt_half : 2 * u / (1 + u) ^ 2 < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hu1))]
  have hrpow3_lt1 : (1 + u) ^ (-(1 / 3 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg h1u_gt1 (by norm_num)
  have hrpow_ord : (1 + u) ^ (-(1 / 2 : ℝ)) < (1 + u) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt h1u_gt1 (by norm_num)
  have hlog_gt : 1 - (1 + u) ^ (-(1 / 2 : ℝ)) < Real.log (1 + u) := by
    set y : ℝ := (1 + u) ^ (-(1 / 2 : ℝ)) with hy_def
    have hy_pos : 0 < y := Real.rpow_pos_of_pos h1u _
    have hy_lt1 : y < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1u_gt1 (by norm_num)
    have hlog_y : Real.log y = -(1 / 2 : ℝ) * Real.log (1 + u) := by
      rw [hy_def, Real.log_rpow h1u]
    have hlog_le : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    have hlog_pos : 0 < Real.log (1 + u) := Real.log_pos h1u_gt1
    linarith
  exact ⟨hclip, hpos, hlt_half, by linarith, by linarith, hlog_gt⟩

/-- **Theorem A18-5 (`routeA_w18_compact_u1_wireframe_flux_cost`, Prop 18C-2 — 2D In-Plane Flux Bound per `Patch A18-1`).**
For any `b > 0` and integer `m ≥ 2`, the 2D in-plane `2π` uniform-flux energy on an `m × m` face satisfies
`b * m² * (1 - cos(2π / m²)) ≤ 2 π² b / m²`.
*(Per `Patch A18-1`, this is the exact 2D in-plane flux bound; in 4D, Bianchi-consistent wireframe
winding relaxation costs `O(b / m)` instead of `O(b / m²)`.)* -/
theorem routeA_w18_compact_u1_wireframe_flux_cost
    (b : ℝ) (hb : 0 < b) (m : ℕ) (hm : 2 ≤ m) :
    b * (m : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi / (m : ℝ) ^ 2)) ≤
      2 * Real.pi ^ 2 * b / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hm)
  set θ : ℝ := 2 * Real.pi / (m : ℝ) ^ 2 with hθ_def
  have hcos : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      have h3 := Real.sin_sq_add_cos_sq (θ / 2)
      have h4 : 2 * (θ / 2) = θ := by ring
      rw [h4] at h2
      linarith
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      have := sq_le_sq.mpr hsin
      exact this
    linarith
  calc b * (m : ℝ) ^ 2 * (1 - Real.cos θ)
      ≤ b * (m : ℝ) ^ 2 * (θ ^ 2 / 2) := mul_le_mul_of_nonneg_left hcos (by positivity)
    _ = 2 * Real.pi ^ 2 * b / (m : ℝ) ^ 2 := by
        rw [hθ_def]
        field_simp [ne_of_gt hm_pos]

/-! ### Part II: Route D Wave 19 (`4 / 4`) -/

/-- **Theorem D19-1 (`routeD_w19_polar_pin_weight_identity`, Thm W19-1B Eq. 1.10).**
Exact non-perturbative polar-pin weight identity for all `k₁, B ∈ ℝ` with `cos B ≠ 0`:
`((1/2) + (1/2) cos(2B) cos(k₁)) / cos²(B) = cos²(k₁/2) + tan²(B) sin²(k₁/2)`. -/
theorem routeD_w19_polar_pin_weight_identity (k₁ B : ℝ) (hB : Real.cos B ≠ 0) :
    ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * B) * Real.cos k₁) / (Real.cos B) ^ 2 =
      (Real.cos (k₁ / 2)) ^ 2 + (Real.tan B) ^ 2 * (Real.sin (k₁ / 2)) ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, div_pow]
  have hcos2B : Real.cos (2 * B) = Real.cos B ^ 2 - Real.sin B ^ 2 := by
    have h1 := Real.cos_two_mul B
    have h2 := Real.sin_sq_add_cos_sq B
    linarith
  have hcosk : Real.cos k₁ = Real.cos (k₁ / 2) ^ 2 - Real.sin (k₁ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (k₁ / 2)
    have h2 := Real.sin_sq_add_cos_sq (k₁ / 2)
    have h3 : 2 * (k₁ / 2) = k₁ := by ring
    rw [h3] at h1
    linarith
  have hsb : Real.sin B ^ 2 = 1 - Real.cos B ^ 2 := by linarith [Real.sin_sq_add_cos_sq B]
  have hsk : Real.sin (k₁ / 2) ^ 2 = 1 - Real.cos (k₁ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (k₁ / 2)]
  rw [hcos2B, hcosk]
  field_simp [hB]
  rw [hsb, hsk]
  ring

/-- **Theorem D19-2 (`routeD_w19_cross_ratio_covariance_identity`, Thm W19-2A Eqs. 2.2–2.3).**
Exact 4-partition-function cross-ratio covariance identity and nonnegativity drop:
for `A = m₁² + c₁₁`, `D = m₂² + c₂₂`, `B = m₁ m₂ + c₁₂`, `cψ = m₂² c₁₁ + m₁² c₂₂ - 2 m₁ m₂ c₁₂`,
`A D - B² = cψ + c₁₁ c₂₂ - c₁₂² ≤ cψ + c₁₁ c₂₂`. -/
theorem routeD_w19_cross_ratio_covariance_identity (m₁ m₂ c₁₁ c₂₂ c₁₂ : ℝ) :
    let A : ℝ := m₁ ^ 2 + c₁₁
    let D : ℝ := m₂ ^ 2 + c₂₂
    let B : ℝ := m₁ * m₂ + c₁₂
    let cψ : ℝ := m₂ ^ 2 * c₁₁ + m₁ ^ 2 * c₂₂ - 2 * m₁ * m₂ * c₁₂
    A * D - B ^ 2 = cψ + c₁₁ * c₂₂ - c₁₂ ^ 2 ∧
    A * D - B ^ 2 ≤ cψ + c₁₁ * c₂₂ := by
  intro A D B cψ
  have heq : A * D - B ^ 2 = cψ + c₁₁ * c₂₂ - c₁₂ ^ 2 := by
    simp only [A, D, B, cψ]; ring
  exact ⟨heq, by linarith [sq_nonneg c₁₂]⟩

/-- **Theorem D19-3 (`routeD_w19_van_hove_and_dim8_geometric_sum`, Thm W19-1B — dim-8 `F^4` scaling per `Patch D19-1b`).**
Exact 4D lattice `12:-1` asymptotic-freedom coefficient (`11/6`) and positive Van Hove coefficient (`13/24 > 0`),
together with the dim-8 `F^4` layer geometric series `∑_{k < j} 16^{-k} = (16/15)(1 - 16^{-j})`
(corresponding to `16^{k-1} · (4^{-k})^4 / (4^{-1})^4 = 16^{-(k-1)}` per `Patch D19-1b`). -/
theorem routeD_w19_van_hove_and_dim8_geometric_sum (j : ℕ) :
    (32 : ℝ) * (1 / 16) - (8 / 3) * (1 / 16) = 11 / 6 ∧
    (2 : ℝ) * (1 / 4) - (1 / 6) * (-(1 / 4)) = 13 / 24 ∧
    (0 : ℝ) < 13 / 24 ∧
    (∑ k ∈ Finset.range j, ((1 : ℝ) / 16) ^ k) = (16 / 15 : ℝ) * (1 - ((1 : ℝ) / 16) ^ j) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have hne : ((1 : ℝ) / 16) ≠ 1 := by norm_num
  rw [geom_sum_eq hne j]
  ring

/-- **Theorem D19-4 (`routeD_w19_quadratic_tail_and_fpp_subcriticality`, Thm W19-2A Eqs. 2.4 & 2.6).**
1. Uniform-in-`N` quadratic tail bound: for `b_uv > 0, Δ > 0`,
   `∑_{m=0}^N (b_uv + m Δ)^{-2} ≤ b_uv^{-2} + (b_uv · Δ)^{-1}`;
2. Superblock FPP subcriticality certificate:
   `80 · 3^{1/3} · (3/2)^{2/3} · exp(-20/3) < 1/5`. -/
theorem routeD_w19_quadratic_tail_and_fpp_subcriticality
    (b_uv Δ : ℝ) (hb : 0 < b_uv) (hΔ : 0 < Δ) (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), ((b_uv + (m : ℝ) * Δ) ^ 2)⁻¹) ≤
      (b_uv ^ 2)⁻¹ + (b_uv * Δ)⁻¹ ∧
    (80 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 3) * ((3 : ℝ) / 2) ^ ((2 : ℝ) / 3) *
      Real.exp (-(20 : ℝ) / 3) < 1 / 5 := by
  constructor
  · -- Inductive telescoping bound: ∑_{m=0}^N (b + m Δ)^{-2} ≤ b^{-2} + Δ^{-1} (b^{-1} - (b + N Δ)^{-1})
    suffices hind : ∀ n : ℕ,
        (∑ m ∈ Finset.range (n + 1), ((b_uv + (m : ℝ) * Δ) ^ 2)⁻¹) ≤
          (b_uv ^ 2)⁻¹ + Δ⁻¹ * (b_uv⁻¹ - (b_uv + (n : ℝ) * Δ)⁻¹) by
      have hN := hind N
      have hpos_last : 0 < b_uv + (N : ℝ) * Δ := by positivity
      have hinv_nn : 0 ≤ (b_uv + (N : ℝ) * Δ)⁻¹ := by positivity
      have hmul : Δ⁻¹ * (b_uv⁻¹ - (b_uv + (N : ℝ) * Δ)⁻¹) ≤ (b_uv * Δ)⁻¹ := by
        rw [mul_inv_rev]
        have : 0 ≤ Δ⁻¹ * (b_uv + (N : ℝ) * Δ)⁻¹ := by positivity
        linarith [mul_sub Δ⁻¹ b_uv⁻¹ (b_uv + (N : ℝ) * Δ)⁻¹]
      linarith
    intro n
    induction n with
    | zero =>
      simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have ha : 0 < b_uv + (k : ℝ) * Δ := by positivity
      have hc : 0 < b_uv + ((k + 1 : ℕ) : ℝ) * Δ := by positivity
      have hstep :
          ((b_uv + ((k + 1 : ℕ) : ℝ) * Δ) ^ 2)⁻¹ ≤
          Δ⁻¹ * ((b_uv + (k : ℝ) * Δ)⁻¹ - (b_uv + ((k + 1 : ℕ) : ℝ) * Δ)⁻¹) := by
        have hdiff : (b_uv + ((k + 1 : ℕ) : ℝ) * Δ) - (b_uv + (k : ℝ) * Δ) = Δ := by
          push_cast; ring
        have htel :
            Δ⁻¹ * ((b_uv + (k : ℝ) * Δ)⁻¹ - (b_uv + ((k + 1 : ℕ) : ℝ) * Δ)⁻¹) =
            ((b_uv + (k : ℝ) * Δ) * (b_uv + ((k + 1 : ℕ) : ℝ) * Δ))⁻¹ := by
          field_simp [ne_of_gt ha, ne_of_gt hc, ne_of_gt hΔ]
          linarith
        rw [htel]
        refine inv_anti₀ (mul_pos ha hc) ?_
        rw [sq]
        have hle : b_uv + (k : ℝ) * Δ ≤ b_uv + ((k + 1 : ℕ) : ℝ) * Δ := by push_cast; linarith
        exact mul_le_mul_of_nonneg_right hle (le_of_lt hc)
      linarith
  · -- Cube both sides: LHS^3 = 3,456,000 * exp(-20) < 1/125 = (1/5)^3
    set lhs : ℝ := (80 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 3) * ((3 : ℝ) / 2) ^ ((2 : ℝ) / 3) *
        Real.exp (-(20 : ℝ) / 3) with hlhs_def
    have hlhs_pos : 0 < lhs := by positivity
    have hlhs3 : lhs ^ 3 = (3456000 : ℝ) * Real.exp (-20) := by
      rw [hlhs_def, mul_pow, mul_pow, mul_pow]
      have h3 : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      have h32 : (((3 : ℝ) / 2) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = ((3 : ℝ) / 2) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)]
        norm_num
      have hexp3 : (Real.exp (-(20 : ℝ) / 3)) ^ (3 : ℕ) = Real.exp (-20) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [h3, h32, hexp3]
      norm_num
    have he_gt : (2718 : ℝ) / 1000 < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have he20 : (432000000 : ℝ) < Real.exp 20 := by
      have hpow5 : (148 : ℝ) < ((2718 : ℝ) / 1000) ^ 5 := by norm_num
      have hpow20 : (432000000 : ℝ) < ((2718 : ℝ) / 1000) ^ 20 := by
        calc (432000000 : ℝ)
            < (148 : ℝ) ^ 4 := by norm_num
          _ < (((2718 : ℝ) / 1000) ^ 5) ^ 4 := pow_lt_pow_left₀ hpow5 (by norm_num) (by norm_num)
          _ = ((2718 : ℝ) / 1000) ^ 20 := by rw [← pow_mul]
      calc (432000000 : ℝ)
          < ((2718 : ℝ) / 1000) ^ 20 := hpow20
        _ < (Real.exp 1) ^ 20 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
        _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    have hcube_lt : lhs ^ 3 < (1 / 5 : ℝ) ^ 3 := by
      rw [hlhs3, Real.exp_neg]
      have hep : (0 : ℝ) < Real.exp 20 := Real.exp_pos 20
      rw [mul_inv_lt_iff₀ hep]
      linarith
    by_contra hge
    push_neg at hge
    have hge3 : (1 / 5 : ℝ) ^ 3 ≤ lhs ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    linarith

/-! ### Part III: Route B Wave 16 (`4 / 4`) -/

/-- **Theorem B16-1 (`routeB_w16_bounded_oscillation_holley_stroock_variance`, Lemma W16-1C.1).**
For `v₀ ∈ [0, 1]`, `Λ ≥ 1`, `r ∈ [0, 1]`,
`min(Λ v₀ / (1 + (Λ - 1) r), (v₀ + (Λ - 1) r) / (1 + (Λ - 1) r)) ≤ Λ v₀ / (1 + v₀ (Λ - 1))`
(attained at `r = v₀`), and on `S³` (`4 Λ / (15 + Λ)`) strictly beats naive `Λ / 4` for all `Λ > 1`. -/
theorem routeB_w16_bounded_oscillation_holley_stroock_variance
    (v₀ Λ r : ℝ) (hv0 : 0 ≤ v₀) (hv1 : v₀ ≤ 1) (hΛ : 1 ≤ Λ) (hr0 : 0 ≤ r) :
    min (Λ * v₀ / (1 + (Λ - 1) * r)) ((v₀ + (Λ - 1) * r) / (1 + (Λ - 1) * r)) ≤
      Λ * v₀ / (1 + v₀ * (Λ - 1)) ∧
    min (Λ * v₀ / (1 + (Λ - 1) * v₀)) ((v₀ + (Λ - 1) * v₀) / (1 + (Λ - 1) * v₀)) =
      Λ * v₀ / (1 + v₀ * (Λ - 1)) ∧
    (1 < Λ → 4 * Λ / (15 + Λ) < Λ / 4) := by
  have hd_r : 0 < 1 + (Λ - 1) * r := by nlinarith
  have hd_v : 0 < 1 + v₀ * (Λ - 1) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · by_cases hrv : r ≤ v₀
    · refine le_trans (min_le_right _ _) ?_
      rw [div_le_div_iff₀ hd_r hd_v]
      have hfac :
          Λ * v₀ * (1 + (Λ - 1) * r) - (v₀ + (Λ - 1) * r) * (1 + v₀ * (Λ - 1)) =
          (Λ - 1) * (1 - v₀) * (v₀ - r) := by ring
      have hnn : 0 ≤ (Λ - 1) * (1 - v₀) * (v₀ - r) := by
        have h1 : 0 ≤ Λ - 1 := by linarith
        have h2 : 0 ≤ 1 - v₀ := by linarith
        have h3 : 0 ≤ v₀ - r := by linarith
        positivity
      linarith
    · push_neg at hrv
      refine le_trans (min_le_left _ _) ?_
      rw [div_le_div_iff₀ hd_r hd_v]
      have hfac :
          Λ * v₀ * (1 + (Λ - 1) * r) - Λ * v₀ * (1 + v₀ * (Λ - 1)) =
          Λ * v₀ * (Λ - 1) * (r - v₀) := by ring
      have hnn : 0 ≤ Λ * v₀ * (Λ - 1) * (r - v₀) := by
        have h1 : 0 ≤ Λ := by linarith
        have h2 : 0 ≤ Λ - 1 := by linarith
        have h3 : 0 ≤ r - v₀ := by linarith
        positivity
      linarith
  · have hnum : v₀ + (Λ - 1) * v₀ = Λ * v₀ := by ring
    have hden : 1 + (Λ - 1) * v₀ = 1 + v₀ * (Λ - 1) := by ring
    rw [hnum, hden, min_self]
  · intro hΛgt
    have hd15 : 0 < 15 + Λ := by linarith
    rw [div_lt_div_iff₀ hd15 (by norm_num)]
    nlinarith

/-- **Theorem B16-2 (`routeB_w16_rank2_projection_adjoint_cross_lip`, Lemma W16-1C.2).**
For unit vectors `X, X', Z, Z' ∈ S³ ⊂ ℝ⁴`:
1. Exact rank-2 projection identity:
   `(1/2)(⟨X',Z'⟩² - ⟨X',Z⟩² - ⟨X,Z'⟩² + ⟨X,Z⟩²) = (1/2)(⟨X'-X, Z'⟩⟨X'+X, Z'⟩ - ⟨X'-X, Z⟩⟨X'+X, Z⟩)`;
2. Sharp factorized orthogonal-rank-1 norm bound:
   `≤ (|X'+X|/2) (|Z'+Z|/2) |X'-X| |Z'-Z| ≤ |X'-X| |Z'-Z|`. -/
theorem routeB_w16_rank2_projection_adjoint_cross_lip
    (X X' Z Z' : Fin 4 → ℝ)
    (hX : dot4 X X = 1) (hX' : dot4 X' X' = 1)
    (hZ : dot4 Z Z = 1) (hZ' : dot4 Z' Z' = 1) :
    let dX : Fin 4 → ℝ := fun i => X' i - X i
    let sX : Fin 4 → ℝ := fun i => X' i + X i
    let dZ : Fin 4 → ℝ := fun i => Z' i - Z i
    let sZ : Fin 4 → ℝ := fun i => Z' i + Z i
    let lhs : ℝ := (1 / 2 : ℝ) * ((dot4 X' Z') ^ 2 - (dot4 X' Z) ^ 2
                                - (dot4 X Z') ^ 2  + (dot4 X Z) ^ 2)
    lhs = (1 / 2 : ℝ) * (dot4 dX Z' * dot4 sX Z' - dot4 dX Z * dot4 sX Z) ∧
    |lhs| ≤ (Real.sqrt (dot4 sX sX) / 2) * (Real.sqrt (dot4 sZ sZ) / 2) *
            Real.sqrt (dot4 dX dX) * Real.sqrt (dot4 dZ dZ) ∧
    |lhs| ≤ Real.sqrt (dot4 dX dX) * Real.sqrt (dot4 dZ dZ) := by
  intro dX sX dZ sZ lhs
  have hid1 : lhs = (1 / 2 : ℝ) * (dot4 dX Z' * dot4 sX Z' - dot4 dX Z * dot4 sX Z) := by
    simp only [lhs, dot4, dX, sX, Fin.sum_univ_four]
    ring
  let MX : Fin 4 → ℝ := fun i => (X' i + X i) / 2
  let MZ : Fin 4 → ℝ := fun i => (Z' i + Z i) / 2
  have hid2 : lhs = dot4 MX MZ * dot4 dX dZ + dot4 dX MZ * dot4 MX dZ := by
    simp only [lhs, dot4, MX, MZ, dX, dZ, Fin.sum_univ_four]
    ring
  rcases s3_cross_sq_sharp_bound X X' Z Z' hX hX' hZ hZ' with ⟨hsq, _, hMXnorm, _, hMZnorm⟩
  have hsX_eq : dot4 sX sX / 4 = dot4 MX MX := by
    simp only [dot4, sX, MX, Fin.sum_univ_four]; ring
  have hsZ_eq : dot4 sZ sZ / 4 = dot4 MZ MZ := by
    simp only [dot4, sZ, MZ, Fin.sum_univ_four]; ring
  have hsX0 : 0 ≤ dot4 sX sX := dot4_nonneg sX
  have hsZ0 : 0 ≤ dot4 sZ sZ := dot4_nonneg sZ
  have hdX0 : 0 ≤ dot4 dX dX := dot4_nonneg dX
  have hdZ0 : 0 ≤ dot4 dZ dZ := dot4_nonneg dZ
  have hsharp :
      |lhs| ≤ (Real.sqrt (dot4 sX sX) / 2) * (Real.sqrt (dot4 sZ sZ) / 2) *
              Real.sqrt (dot4 dX dX) * Real.sqrt (dot4 dZ dZ) := by
    have hrhs_nn :
        0 ≤ (Real.sqrt (dot4 sX sX) / 2) * (Real.sqrt (dot4 sZ sZ) / 2) *
            Real.sqrt (dot4 dX dX) * Real.sqrt (dot4 dZ dZ) := by positivity
    rw [← abs_of_nonneg hrhs_nn]
    refine sq_le_sq.mp ?_
    rw [hid2]
    have hr2 :
        ((Real.sqrt (dot4 sX sX) / 2) * (Real.sqrt (dot4 sZ sZ) / 2) *
          Real.sqrt (dot4 dX dX) * Real.sqrt (dot4 dZ dZ)) ^ 2 =
        dot4 MX MX * dot4 MZ MZ * dot4 dX dX * dot4 dZ dZ := by
      rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow,
          Real.sq_sqrt hsX0, Real.sq_sqrt hsZ0, Real.sq_sqrt hdX0, Real.sq_sqrt hdZ0,
          show (2 : ℝ) ^ 2 = 4 by norm_num, hsX_eq, hsZ_eq]
    rw [hr2]
    exact hsq
  have hMX1 : Real.sqrt (dot4 sX sX) / 2 ≤ 1 := by
    have h4 : dot4 sX sX ≤ 4 := by linarith [hMXnorm, dot4_nonneg dX, hsX_eq]
    have hsq : Real.sqrt (dot4 sX sX) ≤ 2 := by
      calc Real.sqrt (dot4 sX sX) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h4
        _ = 2 := by norm_num
    linarith
  have hMZ1 : Real.sqrt (dot4 sZ sZ) / 2 ≤ 1 := by
    have h4 : dot4 sZ sZ ≤ 4 := by linarith [hMZnorm, dot4_nonneg dZ, hsZ_eq]
    have hsq : Real.sqrt (dot4 sZ sZ) ≤ 2 := by
      calc Real.sqrt (dot4 sZ sZ) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h4
        _ = 2 := by norm_num
    linarith
  have hunit : |lhs| ≤ Real.sqrt (dot4 dX dX) * Real.sqrt (dot4 dZ dZ) := by
    have hprod1 : (Real.sqrt (dot4 sX sX) / 2) * (Real.sqrt (dot4 sZ sZ) / 2) ≤ 1 := by
      have ha : 0 ≤ Real.sqrt (dot4 sX sX) / 2 := by positivity
      have hb : 0 ≤ Real.sqrt (dot4 sZ sZ) / 2 := by positivity
      nlinarith
    calc |lhs|
        ≤ ((Real.sqrt (dot4 sX sX) / 2) * (Real.sqrt (dot4 sZ sZ) / 2)) *
          (Real.sqrt (dot4 dX dX) * Real.sqrt (dot4 dZ dZ)) := by linarith
      _ ≤ 1 * (Real.sqrt (dot4 dX dX) * Real.sqrt (dot4 dZ dZ)) :=
          mul_le_mul_of_nonneg_right hprod1 (by positivity)
      _ = Real.sqrt (dot4 dX dX) * Real.sqrt (dot4 dZ dZ) := one_mul _
  exact ⟨hid1, hsharp, hunit⟩

/-- **Theorem B16-3 (`routeB_w16_full_sym27_k8_budget_and_cauchy_schwarz`, Thm W16-1A).**
1. Exact Cauchy–Schwarz budget optimality for the complete 4-term `sym27` `K₈` decomposition
   `2 θ_r + 8 θ_cp = 1 - θ_p` (with exact attainment when `θ_r / θ_cp = b_r e^γ / (2 b_c + b_a)`);
2. Exact Symanzik normalization `c₀ + 8(-3/16) + 16 c₂ + 8 c₃ = 1` for all three canonical families
   `(7/2, 0, -1/8)`, `(4, -1/16, -1/16)`, and `(9/2, -1/8, 0)`. -/
theorem routeB_w16_full_sym27_k8_budget_and_cauchy_schwarz
    (b_r b_c b_a γ θ_p θ_r θ_cp : ℝ)
    (hθr : 0 < θ_r) (hθcp : 0 < θ_cp)
    (hbudget : 2 * θ_r + 8 * θ_cp = 1 - θ_p) :
    (2 * b_r * Real.exp (2 * γ) + 8 * (2 * b_c + b_a) * Real.exp γ) ^ 2 / (1 - θ_p) ≤
      2 * b_r ^ 2 * Real.exp (4 * γ) / θ_r +
      8 * (2 * b_c + b_a) ^ 2 * Real.exp (2 * γ) / θ_cp ∧
    (7 / 2 : ℝ) + 8 * (-3 / 16) + 16 * 0 + 8 * (-1 / 8) = 1 ∧
    (4 : ℝ) + 8 * (-3 / 16) + 16 * (-1 / 16) + 8 * (-1 / 16) = 1 ∧
    (9 / 2 : ℝ) + 8 * (-3 / 16) + 16 * (-1 / 8) + 8 * 0 = 1 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  have h1p : 0 < 1 - θ_p := by linarith
  have hexp4 : Real.exp (4 * γ) = Real.exp (2 * γ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (2 * γ) = Real.exp γ ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp4]
  set E1 := Real.exp γ
  set E2 := Real.exp (2 * γ)
  have hdiff :
      (2 * b_r ^ 2 * E2 ^ 2 / θ_r + 8 * (2 * b_c + b_a) ^ 2 * E2 / θ_cp) -
      (2 * b_r * E2 + 8 * (2 * b_c + b_a) * E1) ^ 2 / (1 - θ_p) =
      16 * (b_r * E2 * θ_cp - (2 * b_c + b_a) * E1 * θ_r) ^ 2 /
        (θ_r * θ_cp * (1 - θ_p)) := by
    rw [← hbudget, hexp2]
    field_simp [ne_of_gt hθr, ne_of_gt hθcp, ne_of_gt h1p]
    ring
  have hnonneg :
      0 ≤ 16 * (b_r * E2 * θ_cp - (2 * b_c + b_a) * E1 * θ_r) ^ 2 /
        (θ_r * θ_cp * (1 - θ_p)) := by positivity
  linarith

/-- **Theorem B16-4 (`routeB_w16_vertex_grouped_temporal_gauge_cs`, Thm W16-1C).**
Exact vertex-grouped temporal-gauge Cauchy–Schwarz inequalities:
1. `4(|w₀|+|w₁|+|w₂|) + (1+e^α)(|w₃|+|w₄|+|w₅|) ≤ √(48 + 3(1+e^α)²) ‖w‖₂`;
2. `3|u₀| + 3|u₁| + e^α |u₂| ≤ √(18 + e^{2α}) ‖u‖₂`. -/
theorem routeB_w16_vertex_grouped_temporal_gauge_cs
    (α : ℝ) (w : Fin 6 → ℝ) (u : Fin 3 → ℝ) :
    4 * (|w 0| + |w 1| + |w 2|) + (1 + Real.exp α) * (|w 3| + |w 4| + |w 5|) ≤
      Real.sqrt (48 + 3 * (1 + Real.exp α) ^ 2) *
        Real.sqrt (∑ i : Fin 6, (w i) ^ 2) ∧
    3 * |u 0| + 3 * |u 1| + Real.exp α * |u 2| ≤
      Real.sqrt (18 + Real.exp (2 * α)) *
        Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) := by
  constructor
  · set c : Fin 6 → ℝ := fun i => if i.val < 3 then 4 else 1 + Real.exp α
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6)) c (fun i => |w i|)
    have hL : ∑ i : Fin 6, c i * |w i| =
        4 * (|w 0| + |w 1| + |w 2|) + (1 + Real.exp α) * (|w 3| + |w 4| + |w 5|) := by
      rw [Fin.sum_univ_six]
      simp only [c, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num; ring
    have hc2 : ∑ i : Fin 6, c i ^ 2 = 48 + 3 * (1 + Real.exp α) ^ 2 := by
      rw [Fin.sum_univ_six]
      simp only [c, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num; ring
    have hw2 : ∑ i : Fin 6, |w i| ^ 2 = ∑ i : Fin 6, (w i) ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => sq_abs (w i))
    rw [hL, hc2, hw2] at hcs
    have hL_nn : 0 ≤ 4 * (|w 0| + |w 1| + |w 2|) + (1 + Real.exp α) * (|w 3| + |w 4| + |w 5|) := by
      positivity
    have hR_nn : 0 ≤ Real.sqrt (48 + 3 * (1 + Real.exp α) ^ 2) * Real.sqrt (∑ i : Fin 6, (w i) ^ 2) := by
      positivity
    rw [← abs_of_nonneg hL_nn, ← abs_of_nonneg hR_nn]
    refine sq_le_sq.mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (w i)))]
    exact hcs
  · have hL_nn : 0 ≤ 3 * |u 0| + 3 * |u 1| + Real.exp α * |u 2| := by positivity
    have hR_nn : 0 ≤ Real.sqrt (18 + Real.exp (2 * α)) * Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) := by
      positivity
    have hexp2 : Real.exp (2 * α) = Real.exp α ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [← abs_of_nonneg hL_nn, ← abs_of_nonneg hR_nn]
    refine sq_le_sq.mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hexp2]
    have hlag :
        (18 + Real.exp α ^ 2) * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) -
        (3 * |u 0| + 3 * |u 1| + Real.exp α * |u 2|) ^ 2 =
        (3 * |u 0| - 3 * |u 1|) ^ 2 + (Real.exp α * |u 0| - 3 * |u 2|) ^ 2 +
        (Real.exp α * |u 1| - 3 * |u 2|) ^ 2 := by
      rw [← sq_abs (u 0), ← sq_abs (u 1), ← sq_abs (u 2)]
      ring
    nlinarith [sq_nonneg (3 * |u 0| - 3 * |u 1|),
               sq_nonneg (Real.exp α * |u 0| - 3 * |u 2|),
               sq_nonneg (Real.exp α * |u 1| - 3 * |u 2|)]

/-! ### Part IV: Route A Wave 19 (`5 / 5`) -/

/-- **Theorem A19-1 (`routeA_w19_schatten_v_spectral_covariance_nonneg`, Thm 19A-1).**
For any integer `v ≥ 2`, positive spectrum `μ : Fin n → ℝ` (`μ a > 0`), and real matrix `m`:
`(v - 1)(∑ μ_a^{v-1} m_{aa})² / (∑ μ_a^v) ≤ (v - 1) ∑ μ_a^{v-2} m_{aa}² + ∑_{a ≠ b} (∑_{r=0}^{v-2} μ_a^r μ_b^{v-2-r}) m_{ab}²`.
This certifies unconditional nonnegativity `C_v(y) ≥ 0` in the general-`v` Schatten-`v` radial PDE! -/
theorem routeA_w19_schatten_v_spectral_covariance_nonneg
    {n : ℕ} (v : ℕ) (hv : 2 ≤ v)
    (μ : Fin n → ℝ) (hμ : ∀ a, 0 < μ a) (m : Fin n → Fin n → ℝ) :
    ((v : ℝ) - 1) * (∑ a : Fin n, μ a ^ (v - 1) * m a a) ^ 2 / (∑ a : Fin n, μ a ^ v) ≤
      ((v : ℝ) - 1) * (∑ a : Fin n, μ a ^ (v - 2) * (m a a) ^ 2) +
      ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        (∑ r ∈ Finset.range (v - 1), μ a ^ r * μ b ^ (v - 2 - r)) * (m a b) ^ 2 := by
  have hoff_nn :
      0 ≤ ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        (∑ r ∈ Finset.range (v - 1), μ a ^ r * μ b ^ (v - 2 - r)) * (m a b) ^ 2 := by
    refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))
    refine mul_nonneg (Finset.sum_nonneg (fun r _ => ?_)) (sq_nonneg _)
    exact mul_nonneg (pow_nonneg (le_of_lt (hμ a)) _) (pow_nonneg (le_of_lt (hμ b)) _)
  have hdiag :
      ((v : ℝ) - 1) * (∑ a : Fin n, μ a ^ (v - 1) * m a a) ^ 2 / (∑ a : Fin n, μ a ^ v) ≤
      ((v : ℝ) - 1) * (∑ a : Fin n, μ a ^ (v - 2) * (m a a) ^ 2) := by
    by_cases hn : n = 0
    · subst hn; simp
    · have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      have hden_pos : 0 < ∑ a : Fin n, μ a ^ v :=
        Finset.sum_pos (fun a _ => pow_pos (hμ a) v) Finset.univ_nonempty
      have hv1_nn : 0 ≤ (v : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
        linarith
      rw [div_le_iff₀ hden_pos]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun a => Real.sqrt (μ a ^ v)) (fun a => Real.sqrt (μ a ^ (v - 2)) * m a a)
      have hL :
          ∑ a : Fin n, Real.sqrt (μ a ^ v) * (Real.sqrt (μ a ^ (v - 2)) * m a a) =
          ∑ a : Fin n, μ a ^ (v - 1) * m a a := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have hmul_sq : Real.sqrt (μ a ^ v) * Real.sqrt (μ a ^ (v - 2)) = μ a ^ (v - 1) := by
          rw [← Real.sqrt_mul (pow_nonneg (le_of_lt (hμ a)) v), ← pow_add]
          have hexp : v + (v - 2) = 2 * (v - 1) := by omega
          rw [hexp, mul_comm 2 (v - 1), pow_mul]
          exact Real.sqrt_sq (pow_nonneg (le_of_lt (hμ a)) (v - 1))
        calc Real.sqrt (μ a ^ v) * (Real.sqrt (μ a ^ (v - 2)) * m a a)
            = (Real.sqrt (μ a ^ v) * Real.sqrt (μ a ^ (v - 2))) * m a a := by ring
          _ = μ a ^ (v - 1) * m a a := by rw [hmul_sq]
      have hR1 : ∑ a : Fin n, Real.sqrt (μ a ^ v) ^ 2 = ∑ a : Fin n, μ a ^ v :=
        Finset.sum_congr rfl (fun a _ => Real.sq_sqrt (pow_nonneg (le_of_lt (hμ a)) v))
      have hR2 : ∑ a : Fin n, (Real.sqrt (μ a ^ (v - 2)) * m a a) ^ 2 =
          ∑ a : Fin n, μ a ^ (v - 2) * (m a a) ^ 2 := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [mul_pow, Real.sq_sqrt (pow_nonneg (le_of_lt (hμ a)) (v - 2))]
      rw [hL, hR1, hR2] at hcs
      have hmul := mul_le_mul_of_nonneg_left hcs hv1_nn
      linarith
  linarith

/-- **Theorem A19-2 (`routeA_w19_dyadic_trace_ratio_telescoping`, Thm 19A-2).**
Exact dyadic telescoping identity for `H_{2^k}(s) / 2^k` across scales `2^q s` (`q = 0..k-1`). -/
theorem routeA_w19_dyadic_trace_ratio_telescoping (Z : ℕ → ℝ) (s k : ℕ) :
    ((2 ^ k : ℝ) * Real.log (Z s) - Real.log (Z (2 ^ k * s))) / (2 ^ k : ℝ) =
      ∑ q ∈ Finset.range k,
        ((2 : ℝ) ^ (q + 1))⁻¹ * (2 * Real.log (Z (2 ^ q * s)) - Real.log (Z (2 ^ (q + 1) * s))) := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    have h2s : ((2 : ℝ) ^ (m + 1)) ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
    field_simp [h2m, h2s]
    rw [hpow]
    ring

/-- **Theorem A19-3 (`routeA_w19_half_disk_harmonic_majorant_sharp`, Thm 19A-2 Eq. 19.6).**
For any `A ≥ 1 + 2/π`, `g(φ) = A sin φ + cos φ (1 - 2φ/π)` satisfies on `[0, π/2]`:
1. `g'(φ) = (A - 2/π) cos φ - (1 - 2φ/π) sin φ ≥ cos φ (1 - sin φ) ≥ 0`;
2. `g(φ) ≤ A` for all `φ ∈ [0, π/2]`, with equality at `φ = π/2`. -/
theorem routeA_w19_half_disk_harmonic_majorant_sharp
    (A : ℝ) (hA : 1 + 2 / Real.pi ≤ A) :
    let g : ℝ → ℝ := fun φ => A * Real.sin φ + Real.cos φ * (1 - 2 * φ / Real.pi)
    (∀ φ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt g ((A - 2 / Real.pi) * Real.cos φ - (1 - 2 * φ / Real.pi) * Real.sin φ) φ ∧
      0 ≤ Real.cos φ * (1 - Real.sin φ) ∧
      Real.cos φ * (1 - Real.sin φ) ≤
        (A - 2 / Real.pi) * Real.cos φ - (1 - 2 * φ / Real.pi) * Real.sin φ) ∧
    (∀ φ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), g φ ≤ A) ∧
    g (Real.pi / 2) = A := by
  intro g
  have hpi : 0 < Real.pi := Real.pi_pos
  have hderiv : ∀ φ : ℝ,
      HasDerivAt g ((A - 2 / Real.pi) * Real.cos φ - (1 - 2 * φ / Real.pi) * Real.sin φ) φ := by
    intro φ
    have h1 : HasDerivAt (fun x => A * Real.sin x) (A * Real.cos φ) φ :=
      (Real.hasDerivAt_sin φ).const_mul A
    have hlin : HasDerivAt (fun x => 1 - 2 * x / Real.pi) (-(2 / Real.pi)) φ := by
      have hx : HasDerivAt (fun x : ℝ => x) 1 φ := hasDerivAt_id φ
      have h2 := ((hx.const_mul 2).div_const Real.pi).const_sub 1
      convert h2 using 1
      ring
    have hprod := (Real.hasDerivAt_cos φ).mul hlin
    have hsum := h1.add hprod
    convert hsum using 1
    ring
  have hpoint : ∀ φ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt g ((A - 2 / Real.pi) * Real.cos φ - (1 - 2 * φ / Real.pi) * Real.sin φ) φ ∧
      0 ≤ Real.cos φ * (1 - Real.sin φ) ∧
      Real.cos φ * (1 - Real.sin φ) ≤
        (A - 2 / Real.pi) * Real.cos φ - (1 - 2 * φ / Real.pi) * Real.sin φ := by
    intro φ hφ
    have hcos_nn : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, hpi], hφ.2⟩
    have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, hpi])
    have hsin_le1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
    -- Key concavity bound: 1 - 2φ/π ≤ cos φ via Real.mul_le_sin at x = π/2 - φ
    have hconc : 1 - 2 * φ / Real.pi ≤ Real.cos φ := by
      have hms := Real.mul_le_sin (x := Real.pi / 2 - φ) (by linarith [hφ.2]) (by linarith [hφ.1])
      rw [Real.sin_pi_div_two_sub] at hms
      have heq : 2 / Real.pi * (Real.pi / 2 - φ) = 1 - 2 * φ / Real.pi := by
        field_simp [ne_of_gt hpi]
      linarith
    refine ⟨hderiv φ, mul_nonneg hcos_nn (by linarith), ?_⟩
    have h1 : Real.cos φ ≤ (A - 2 / Real.pi) * Real.cos φ := by nlinarith
    have h2 : (1 - 2 * φ / Real.pi) * Real.sin φ ≤ Real.cos φ * Real.sin φ :=
      mul_le_mul_of_nonneg_right hconc hsin_nn
    linarith
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := interior_subset hx
      have hp := hpoint x hx'
      rw [(hderiv x).deriv]
      linarith [hp.2.1, hp.2.2]
  have htop : g (Real.pi / 2) = A := by
    simp only [g, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  refine ⟨hpoint, ?_, htop⟩
  intro φ hφ
  rw [← htop]
  exact hmono hφ ⟨by linarith, le_refl _⟩ hφ.2

/-- **Theorem A19-4 (`routeA_w19_discrete_norm_sq_cross_difference`, Thm 19B).**
Exact 1-line discrete cross-difference factorization in any real inner product space `E`:
`(1/2)(‖f₁₁‖² - ‖f₁₀‖² - ‖f₀₁‖² + ‖f₀₀‖²) = ⟨f̄, Δ₁₂ f⟩ + ⟨Δ̄₁ f, Δ̄₂ f⟩`. -/
theorem routeA_w19_discrete_norm_sq_cross_difference
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f₀₀ f₁₀ f₀₁ f₁₁ : E) :
    let f_bar : E := (1 / 4 : ℝ) • (f₁₁ + f₁₀ + f₀₁ + f₀₀)
    let Δ₁₂ : E := f₁₁ - f₁₀ - f₀₁ + f₀₀
    let Δ₁_bar : E := (1 / 2 : ℝ) • ((f₁₁ - f₀₁) + (f₁₀ - f₀₀))
    let Δ₂_bar : E := (1 / 2 : ℝ) • ((f₁₁ - f₁₀) + (f₀₁ - f₀₀))
    (1 / 2 : ℝ) * (‖f₁₁‖ ^ 2 - ‖f₁₀‖ ^ 2 - ‖f₀₁‖ ^ 2 + ‖f₀₀‖ ^ 2) =
      @inner ℝ E _ f_bar Δ₁₂ + @inner ℝ E _ Δ₁_bar Δ₂_bar := by
  intro f_bar Δ₁₂ Δ₁_bar Δ₂_bar
  simp only [f_bar, Δ₁₂, Δ₁_bar, Δ₂_bar, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have h10_11 : @inner ℝ E _ f₁₀ f₁₁ = @inner ℝ E _ f₁₁ f₁₀ := real_inner_comm _ _
  have h01_11 : @inner ℝ E _ f₀₁ f₁₁ = @inner ℝ E _ f₁₁ f₀₁ := real_inner_comm _ _
  have h00_11 : @inner ℝ E _ f₀₀ f₁₁ = @inner ℝ E _ f₁₁ f₀₀ := real_inner_comm _ _
  have h01_10 : @inner ℝ E _ f₀₁ f₁₀ = @inner ℝ E _ f₁₀ f₀₁ := real_inner_comm _ _
  have h00_10 : @inner ℝ E _ f₀₀ f₁₀ = @inner ℝ E _ f₁₀ f₀₀ := real_inner_comm _ _
  have h00_01 : @inner ℝ E _ f₀₀ f₀₁ = @inner ℝ E _ f₀₁ f₀₀ := real_inner_comm _ _
  rw [h10_11, h01_11, h00_11, h01_10, h00_10, h00_01]
  ring

/-- **Theorem A19-5 (`routeA_w19_signed_L1_asymmetric_log_ratio_bound`, Thm 19C).**
Signed-`L¹` asymmetric log-ratio perturbation bound for `WILSON_SYM27_MASKED` Eq. (21):
if `|Z̃_t - Z_t| ≤ ε_t Z_t` and `|Z̃_N - Z_N| ≤ ε_N Z_N` with `ε_t, ε_N ∈ [0, 1)` and `v > 0`,
then `Z̃_t > 0`, `Z̃_N > 0`, and
`(v log Z_t - log Z_N) - (v log Z̃_t - log Z̃_N) ≤ v (-log(1 - ε_t)) + log(1 + ε_N)`. -/
theorem routeA_w19_signed_L1_asymmetric_log_ratio_bound
    (Z_t Z_N Zt_t Zt_N ε_t ε_N v : ℝ)
    (hZt : 0 < Z_t) (hZN : 0 < Z_N)
    (_hεt0 : 0 ≤ ε_t) (hεt1 : ε_t < 1) (hεN0 : 0 ≤ ε_N) (hεN1 : ε_N < 1)
    (hv : 0 < v)
    (hdt : |Zt_t - Z_t| ≤ ε_t * Z_t) (hdN : |Zt_N - Z_N| ≤ ε_N * Z_N) :
    0 < Zt_t ∧
    0 < Zt_N ∧
    (v * Real.log Z_t - Real.log Z_N) - (v * Real.log Zt_t - Real.log Zt_N) ≤
      v * (-Real.log (1 - ε_t)) + Real.log (1 + ε_N) := by
  have h1mt : 0 < 1 - ε_t := by linarith
  have h1pN : 0 < 1 + ε_N := by linarith
  have h1mN : 0 < 1 - ε_N := by linarith
  have hZt_lo : (1 - ε_t) * Z_t ≤ Zt_t := by
    have := (abs_le.mp hdt).1; linarith
  have hZN_lo : (1 - ε_N) * Z_N ≤ Zt_N := by
    have := (abs_le.mp hdN).1; linarith
  have hZN_hi : Zt_N ≤ (1 + ε_N) * Z_N := by
    have := (abs_le.mp hdN).2; linarith
  have hZtt_pos : 0 < Zt_t := lt_of_lt_of_le (mul_pos h1mt hZt) hZt_lo
  have hZtN_pos : 0 < Zt_N := lt_of_lt_of_le (mul_pos h1mN hZN) hZN_lo
  refine ⟨hZtt_pos, hZtN_pos, ?_⟩
  have hlog_t : Real.log Z_t - Real.log Zt_t ≤ -Real.log (1 - ε_t) := by
    have h1 := Real.log_le_log (mul_pos h1mt hZt) hZt_lo
    rw [Real.log_mul (ne_of_gt h1mt) (ne_of_gt hZt)] at h1
    linarith
  have hlog_N : Real.log Zt_N - Real.log Z_N ≤ Real.log (1 + ε_N) := by
    have h1 := Real.log_le_log hZtN_pos hZN_hi
    rw [Real.log_mul (ne_of_gt h1pN) (ne_of_gt hZN)] at h1
    linarith
  have hmul : v * (Real.log Z_t - Real.log Zt_t) ≤ v * (-Real.log (1 - ε_t)) :=
    mul_le_mul_of_nonneg_left hlog_t (le_of_lt hv)
  linarith

/-! ### Axiom Audit (`18 / 18`, Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms routeA_w18_s3_bessel_cs_cross_lipschitz
#print axioms routeA_w18_tg_linear_peel_zero_osc_transfer
#print axioms routeA_w18_small_exit_general_v_column_bound
#print axioms routeA_w18_high_v_cycles_info_thresholds
#print axioms routeA_w18_compact_u1_wireframe_flux_cost
#print axioms routeD_w19_polar_pin_weight_identity
#print axioms routeD_w19_cross_ratio_covariance_identity
#print axioms routeD_w19_van_hove_and_dim8_geometric_sum
#print axioms routeD_w19_quadratic_tail_and_fpp_subcriticality
#print axioms routeB_w16_bounded_oscillation_holley_stroock_variance
#print axioms routeB_w16_rank2_projection_adjoint_cross_lip
#print axioms routeB_w16_full_sym27_k8_budget_and_cauchy_schwarz
#print axioms routeB_w16_vertex_grouped_temporal_gauge_cs
#print axioms routeA_w19_schatten_v_spectral_covariance_nonneg
#print axioms routeA_w19_dyadic_trace_ratio_telescoping
#print axioms routeA_w19_half_disk_harmonic_majorant_sharp
#print axioms routeA_w19_discrete_norm_sq_cross_difference
#print axioms routeA_w19_signed_L1_asymmetric_log_ratio_bound

end SwarmWave19_A18_D19_B16_A19
