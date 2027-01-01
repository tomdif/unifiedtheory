/-
SwarmWave50_A25.lean

Route A Wave 25 (WAVE25_PILLAR4_HEAT_KERNEL_PAIR_TILT_AND_SEAM_POISSON.md, cleared E93):
Five zero-sorry algebraic/rational Lean 4.28.0 cores (A25-1 .. A25-5):
  1. routeA_w25_loewner_rank1_and_symmetrized_pair (A25-1)
  2. routeA_w25_degree4_quadratic_denominator_factorization (A25-2)
  3. routeA_w25_fourlink_bilinear_mono_and_convex_envelope (A25-3)
  4. routeA_w25_seam_poisson_spectral_variational_identity (A25-4)
  5. routeA_w25_heat_semigroup_cos4_7_40_and_power_obstruction (A25-5)

Strictly confined to route_f_formal_comp/. Zero sorry, zero admit, zero native_decide.
-/
import Mathlib

namespace SwarmWave50_A25

/-- A25-1: Loewner rank-1 monotonicity (1 - c1 r^2)^{-1} <= (1 - c2 r^2)^{-1}
    and symmetrized pair correlation nonnegativity & AM-GM upper bound. -/
theorem routeA_w25_loewner_rank1_and_symmetrized_pair :
    (∀ c1 c2 r : ℝ, 0 ≤ c1 → c1 ≤ c2 → 0 ≤ r → c2 * r ^ 2 < 1 →
      (1 - c1 * r ^ 2)⁻¹ ≤ (1 - c2 * r ^ 2)⁻¹) ∧
    (∀ Gij Gji dij : ℝ, 0 ≤ Gij → 0 ≤ Gji → 0 ≤ dij →
      0 ≤ Real.sqrt (Gij * Gji) + dij ∧ Real.sqrt (Gij * Gji) ≤ (Gij + Gji) / 2) := by
  constructor
  · intro c1 c2 r hc1 hc12 hr hlt
    have hpos2 : 0 < 1 - c2 * r ^ 2 := sub_pos.mpr hlt
    have hle : 1 - c2 * r ^ 2 ≤ 1 - c1 * r ^ 2 := by nlinarith [sq_nonneg r]
    exact inv_anti₀ hpos2 hle
  · intro Gij Gji dij h1 h2 h3
    refine ⟨by positivity, ?_⟩
    have hnn : 0 ≤ (Gij + Gji) / 2 := by linarith
    rw [Real.sqrt_le_iff]
    refine ⟨hnn, ?_⟩
    nlinarith [sq_nonneg (Gij - Gji)]

/-- A25-2: Exact degree-4 quadratic-denominator Hermite positivity factorization:
    q(s) D(s) - 1 = (s + 1)(s - s_*)^2 (A_1 s + A_0) >= 0 on [-1, 1]. -/
theorem routeA_w25_degree4_quadratic_denominator_factorization
    (aD κ β2 ss s : ℝ)
    (hdm1 : aD - κ + β2 ≠ 0)
    (hds : aD + κ * ss + β2 * ss ^ 2 ≠ 0)
    (hss : -1 - ss ≠ 0) :
    let dm1 := aD - κ + β2
    let ds := aD + κ * ss + β2 * ss ^ 2
    let wm1 := 1 / dm1
    let ws := 1 / ds
    let wps := -(κ + 2 * β2 * ss) / (ds ^ 2)
    let q2 := (wm1 - ws - wps * (-1 - ss)) / ((-1 - ss) ^ 2)
    let q0 := ws - wps * ss + q2 * ss ^ 2
    let q1 := wps - 2 * q2 * ss
    let A1 := q2 * β2
    let A0 := q2 * (κ + β2 * (2 * ss - 1)) + q1 * β2
    ((q0 + q1 * s + q2 * s ^ 2) * (aD + κ * s + β2 * s ^ 2) - 1 =
      (s + 1) * (s - ss) ^ 2 * (A1 * s + A0)) ∧
    (0 ≤ A1 → 0 < A0 - A1 → -1 ≤ s → s ≤ 1 →
      0 ≤ (q0 + q1 * s + q2 * s ^ 2) * (aD + κ * s + β2 * s ^ 2) - 1) := by
  intro dm1 ds wm1 ws wps q2 q0 q1 A1 A0
  have hid :
      (q0 + q1 * s + q2 * s ^ 2) * (aD + κ * s + β2 * s ^ 2) - 1 =
        (s + 1) * (s - ss) ^ 2 * (A1 * s + A0) := by
    have hds' : ds ≠ 0 := hds
    have hdm1' : dm1 ≠ 0 := hdm1
    have h1 : ws * ds - 1 = 0 := by
      simp only [ws]
      rw [one_div, inv_mul_cancel₀ hds', sub_self]
    have h2 : ws * (κ + 2 * β2 * ss) + wps * ds = 0 := by
      simp only [ws, wps]
      field_simp [hds']
      ring
    have h3 : q2 * (-1 - ss) ^ 2 * dm1 - (1 - ws * dm1 - wps * (-1 - ss) * dm1) = 0 := by
      simp only [q2, wm1]
      field_simp [hdm1', hss]
      ring
    have hstep1 :
        (-1 - ss) ^ 2 *
          ((q0 + q1 * s + q2 * s ^ 2) * (aD + κ * s + β2 * s ^ 2) - 1 -
            (s + 1) * (s - ss) ^ 2 * (A1 * s + A0)) =
        ((-1 - ss) ^ 2 - (s - ss) ^ 2) * (ws * ds - 1) +
        ((-1 - ss) ^ 2 * (s - ss) + (ss + 1) * (s - ss) ^ 2) * (ws * (κ + 2 * β2 * ss) + wps * ds) +
        (s - ss) ^ 2 * (q2 * (-1 - ss) ^ 2 * dm1 - (1 - ws * dm1 - wps * (-1 - ss) * dm1)) := by
      simp only [q0, q1, A1, A0, dm1, ds]
      ring
    rw [h1, h2, h3] at hstep1
    have hzero : (-1 - ss) ^ 2 *
        ((q0 + q1 * s + q2 * s ^ 2) * (aD + κ * s + β2 * s ^ 2) - 1 -
          (s + 1) * (s - ss) ^ 2 * (A1 * s + A0)) = 0 := by linarith
    have hne2 : (-1 - ss) ^ 2 ≠ 0 := pow_ne_zero 2 hss
    have hdiff0 := (mul_eq_zero.mp hzero).resolve_left hne2
    linarith
  refine ⟨hid, ?_⟩
  intro hA1 hA01 hs1 hs2
  rw [hid]
  have hs_add : 0 ≤ s + 1 := by linarith
  have hlin : 0 ≤ A1 * s + A0 := by nlinarith
  positivity

/-- A25-3: 4-link binned bilinear monotonicity x0^2 + (1 - x0^2) y0^2 <= x1^2 + (1 - x1^2) y1^2
    and convex secant upper-envelope inequality on [a, b]. -/
theorem routeA_w25_fourlink_bilinear_mono_and_convex_envelope :
    (∀ x0 x1 y0 y1 : ℝ, 0 ≤ x0 → x0 ≤ x1 → x1 ≤ 1 → 0 ≤ y0 → y0 ≤ y1 → y1 ≤ 1 →
      x0 ^ 2 + (1 - x0 ^ 2) * y0 ^ 2 ≤ x1 ^ 2 + (1 - x1 ^ 2) * y1 ^ 2) ∧
    (∀ (f : ℝ → ℝ) (a b t : ℝ), ConvexOn ℝ (Set.Icc a b) f → a ≤ b → 0 ≤ t → t ≤ 1 →
      f ((1 - t) * a + t * b) ≤ (1 - t) * f a + t * f b) := by
  constructor
  · intro x0 x1 y0 y1 hx0 hx01 hx1 hy0 hy01 hy1
    have hdiff :
        (x1 ^ 2 + (1 - x1 ^ 2) * y1 ^ 2) - (x0 ^ 2 + (1 - x0 ^ 2) * y0 ^ 2) =
          (x1 - x0) * (x1 + x0) * (1 - y0 ^ 2) + (1 - x1 ^ 2) * (y1 - y0) * (y1 + y0) := by
      ring
    have h1 : 0 ≤ 1 - y0 ^ 2 := by nlinarith
    have h2 : 0 ≤ 1 - x1 ^ 2 := by nlinarith
    have hdx : 0 ≤ x1 - x0 := by linarith
    have hsx : 0 ≤ x1 + x0 := by linarith
    have hdy : 0 ≤ y1 - y0 := by linarith
    have hsy : 0 ≤ y1 + y0 := by linarith
    have h3 : 0 ≤ (x1 - x0) * (x1 + x0) * (1 - y0 ^ 2) := by positivity
    have h4 : 0 ≤ (1 - x1 ^ 2) * (y1 - y0) * (y1 + y0) := by positivity
    linarith
  · intro f a b t hconv hab ht0 ht1
    have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    simpa [smul_eq_mul] using hconv.2 ha hb (sub_nonneg.mpr ht1) ht0 (by ring)

/-- A25-4: Exact #100 Eq. (5) scalar spectral variational identity for all x >= 0, η > 0. -/
theorem routeA_w25_seam_poisson_spectral_variational_identity (x η X h : ℝ)
    (hx : 0 ≤ x) (hη : 0 < η) :
    let B := x * (x + 2 * η)
    let A := 2 * X * B * h - (x + η) ^ 2 * B * h ^ 2
    let hstar := X / (x + η) ^ 2
    (X ^ 2 - A = (X - B * h) ^ 2 + η ^ 2 * B * h ^ 2) ∧
    (X ^ 2 - A = (η * X / (x + η)) ^ 2 + (x + η) ^ 2 * B * (h - hstar) ^ 2) ∧
    (0 ≤ X ^ 2 - A) := by
  dsimp only
  have hne : x + η ≠ 0 := ne_of_gt (by linarith)
  have hid1 : X ^ 2 - (2 * X * (x * (x + 2 * η)) * h - (x + η) ^ 2 * (x * (x + 2 * η)) * h ^ 2) =
      (X - x * (x + 2 * η) * h) ^ 2 + η ^ 2 * (x * (x + 2 * η)) * h ^ 2 := by ring
  have hid2 : X ^ 2 - (2 * X * (x * (x + 2 * η)) * h - (x + η) ^ 2 * (x * (x + 2 * η)) * h ^ 2) =
      (η * X / (x + η)) ^ 2 + (x + η) ^ 2 * (x * (x + 2 * η)) * (h - X / (x + η) ^ 2) ^ 2 := by
    field_simp [hne]
    ring
  refine ⟨hid1, hid2, ?_⟩
  rw [hid1]
  have hB : 0 ≤ x * (x + 2 * η) := by positivity
  positivity

/-- A25-5: Exact 50-digit rational degree-6 cos_lb(7/40)^4 > 94/100 and
    power-interpolation obstruction t^8 < (4/3) t^6 for all t ∈ (0, 1). -/
theorem routeA_w25_heat_semigroup_cos4_7_40_and_power_obstruction :
    (let a : ℚ := 7 / 40
     let cos_lb : ℚ := 1 - a ^ 2 / 2 + a ^ 4 / 24 - a ^ 6 / 720
     cos_lb > 0 ∧
     cos_lb ^ 4 =
       71126648923940319145308781785008850145379251406401 /
         75643179917255230095360000000000000000000000000000 ∧
     cos_lb ^ 4 > 94 / 100) ∧
    (∀ t : ℝ, 0 < t → t < 1 → t ^ 8 < (4 / 3 : ℝ) * t ^ 6) := by
  constructor
  · dsimp only
    norm_num
  · intro t ht0 ht1
    have ht6 : 0 < t ^ 6 := pow_pos ht0 6
    have ht2 : t ^ 2 < 4 / 3 := by nlinarith
    have hpow : t ^ 8 = t ^ 6 * t ^ 2 := by ring
    rw [hpow]
    nlinarith

#print axioms routeA_w25_loewner_rank1_and_symmetrized_pair
#print axioms routeA_w25_degree4_quadratic_denominator_factorization
#print axioms routeA_w25_fourlink_bilinear_mono_and_convex_envelope
#print axioms routeA_w25_seam_poisson_spectral_variational_identity
#print axioms routeA_w25_heat_semigroup_cos4_7_40_and_power_obstruction

end SwarmWave50_A25
