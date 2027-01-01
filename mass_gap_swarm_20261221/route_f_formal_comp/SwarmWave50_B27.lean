/-
SwarmWave50_B27.lean

Route B Wave 27 (WAVE27_THERMAL_RAYLEIGH_1LOOP_AND_BALL_TRACE_ECOVER.md, cleared E91):
Eight zero-sorry algebraic/rational Lean 4.28.0 cores (B27-1 .. B27-8):
  1. routeB_w27_cross_term_cancellation_and_cap_factor (B27-1)
  2. routeB_w27_unit_quaternion_norm_identity (B27-2)
  3. routeB_w27_regime3_series_and_barta_identities (B27-3)
  4. routeB_w27_kyfan_simplex_sos_and_holley_stroock (B27-4)
  5. routeB_w27_103_rational_bounds_mono_and_barta_young (B27-5)
  6. routeB_w27_radial_steklov_to_poincare (B27-6)
  7. routeB_w27_2d_str2_closed_form_and_w_ape_corner (B27-7)
  8. routeB_w27_nonabelian_color_bracket_identity (B27-8)

Strictly confined to route_f_formal_comp/. Zero sorry, zero admit, zero native_decide.
-/
import Mathlib

namespace SwarmWave50_B27

/-- B27-1: Lemma W27-2.2 cross-term cancellation on S^3 and scalar cap factorization. -/
theorem routeB_w27_cross_term_cancellation_and_cap_factor (a x s H : ℝ) :
    ((a * (1 - x ^ 2) - 3 * x) ^ 2 + (a * x + 3) ^ 2 * (1 - x ^ 2) = a ^ 2 * (1 - x ^ 2) + 9) ∧
    ((1 / 4 : ℝ) * (s ^ 2 - 9) - (1 / 2 : ℝ) * H * s + (3 / 2 : ℝ) * H =
      (1 / 4 : ℝ) * (s - 3) * (s + 3 - 2 * H)) ∧
    (3 ≤ s → H ≤ 3 → 0 ≤ (1 / 4 : ℝ) * (s ^ 2 - 9) - (1 / 2 : ℝ) * H * s + (3 / 2 : ℝ) * H) := by
  refine ⟨by ring, by ring, ?_⟩
  intro hs hH
  have hid : (1 / 4 : ℝ) * (s ^ 2 - 9) - (1 / 2 : ℝ) * H * s + (3 / 2 : ℝ) * H =
      (1 / 4 : ℝ) * (s - 3) * (s + 3 - 2 * H) := by ring
  rw [hid]
  have h1 : 0 ≤ s - 3 := by linarith
  have h2 : 0 ≤ s + 3 - 2 * H := by linarith
  positivity

/-- B27-2: Lemma W27-2.1 unit-quaternion norm identity proving |q_0 v + q × v|^2 <= |v|^2 on S^3. -/
theorem routeB_w27_unit_quaternion_norm_identity (q0 q1 q2 q3 v1 v2 v3 : ℝ) :
    let c1 := q0 * v1 + q2 * v3 - q3 * v2
    let c2 := q0 * v2 + q3 * v1 - q1 * v3
    let c3 := q0 * v3 + q1 * v2 - q2 * v1
    ((q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) =
      (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) + (q1 * v1 + q2 * v2 + q3 * v3) ^ 2) ∧
    (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1 →
      c1 ^ 2 + c2 ^ 2 + c3 ^ 2 ≤ v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by
  dsimp only
  constructor
  · ring
  · intro hq
    have hid :
        (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) =
          ((q0 * v1 + q2 * v3 - q3 * v2) ^ 2 + (q0 * v2 + q3 * v1 - q1 * v3) ^ 2 +
            (q0 * v3 + q1 * v2 - q2 * v1) ^ 2) + (q1 * v1 + q2 * v2 + q3 * v3) ^ 2 := by ring
    rw [hq, one_mul] at hid
    nlinarith [sq_nonneg (q1 * v1 + q2 * v2 + q3 * v3)]

/-- B27-3: Lemma W27-2.2 4th-derivative exponential rewrite, Regime 3 n_1/n_2 positive
    power-series identities (including m(m-1) - 8m + 24 = (m-4)(m-5) + 4 > 0),
    and tan(θ/2) Barta numerator identity. -/
theorem routeB_w27_regime3_series_and_barta_identities :
    (∀ z : ℝ,
      (4 + 2 * z) * (Real.sinh z ^ 2 - z ^ 2) - z * (Real.sinh (2 * z) - 2 * z) =
        Real.exp (2 * z) + (1 + z) * Real.exp (-2 * z) - (2 + z + 2 * z ^ 2 + 2 * z ^ 3)) ∧
    (∀ z : ℝ,
      2 * ((z + 3) * (z * Real.cosh z - Real.sinh z) - z ^ 2 * Real.sinh z) * Real.exp z =
        (2 * z - 3) * Real.exp (2 * z) + 2 * z ^ 2 + 4 * z + 3) ∧
    (∀ z : ℝ,
      2 * ((z + 3) * ((z ^ 2 + 2) * Real.sinh z - 2 * z * Real.cosh z) -
          z ^ 3 * Real.cosh z) * Real.exp z =
        (z ^ 2 - 4 * z + 6) * Real.exp (2 * z) - (2 * z ^ 3 + 5 * z ^ 2 + 8 * z + 6)) ∧
    (∀ m : ℤ, m * (m - 1) - 8 * m + 24 = (m - 4) * (m - 5) + 4 ∧
      (4 ≤ m → 0 < m * (m - 1) - 8 * m + 24)) ∧
    (∀ s c : ℝ, s ^ 2 + (c ^ 2 - s ^ 2) - (s ^ 2 + c ^ 2) = -s ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have hEpos : Real.exp z ≠ 0 := ne_of_gt (Real.exp_pos z)
    have h2 : Real.exp (2 * z) = (Real.exp z) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hm1 : Real.exp (-z) = (Real.exp z)⁻¹ := Real.exp_neg z
    have hm2 : Real.exp (-2 * z) = ((Real.exp z) ^ 2)⁻¹ := by
      have : -2 * z = -(2 * z) := by ring
      rw [this, Real.exp_neg, h2]
    rw [Real.sinh_eq, Real.sinh_eq, Real.exp_neg (2 * z), h2, hm1, hm2]
    field_simp [hEpos]
    ring
  · intro z
    have hEpos : Real.exp z ≠ 0 := ne_of_gt (Real.exp_pos z)
    have h2 : Real.exp (2 * z) = (Real.exp z) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hm1 : Real.exp (-z) = (Real.exp z)⁻¹ := Real.exp_neg z
    rw [Real.cosh_eq, Real.sinh_eq, h2, hm1]
    field_simp [hEpos]
    ring
  · intro z
    have hEpos : Real.exp z ≠ 0 := ne_of_gt (Real.exp_pos z)
    have h2 : Real.exp (2 * z) = (Real.exp z) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hm1 : Real.exp (-z) = (Real.exp z)⁻¹ := Real.exp_neg z
    rw [Real.cosh_eq, Real.sinh_eq, h2, hm1]
    field_simp [hEpos]
    ring
  · intro m
    refine ⟨by ring, ?_⟩
    intro hm
    have hid : m * (m - 1) - 8 * m + 24 = (m - 4) * (m - 5) + 4 := by ring
    rw [hid]
    have hge : 0 ≤ (m - 4) * (m - 5) := by
      by_cases h5 : m = 4
      · subst h5; norm_num
      · have h1 : 0 ≤ m - 4 := by omega
        have h2 : 0 ≤ m - 5 := by omega
        exact mul_nonneg h1 h2
    linarith
  · intro s c; ring

/-- B27-4: Ky-Fan triangle simplex SOS inequality and additive Holley-Stroock e^(-ω) >= 1 - ω. -/
theorem routeB_w27_kyfan_simplex_sos_and_holley_stroock (w1 w2 w3 ω : ℝ) :
    ((1 / 3 : ℝ) * (w1 + w2 + w3) ^ 2 - (w1 * w2 + w2 * w3 + w3 * w1) =
      (1 / 6 : ℝ) * ((w1 - w2) ^ 2 + (w2 - w3) ^ 2 + (w3 - w1) ^ 2)) ∧
    (w1 * w2 + w2 * w3 + w3 * w1 ≤ (1 / 3 : ℝ) * (w1 + w2 + w3) ^ 2) ∧
    (1 - ω ≤ Real.exp (-ω)) := by
  refine ⟨by ring, ?_, ?_⟩
  · have hid : (1 / 3 : ℝ) * (w1 + w2 + w3) ^ 2 - (w1 * w2 + w2 * w3 + w3 * w1) =
        (1 / 6 : ℝ) * ((w1 - w2) ^ 2 + (w2 - w3) ^ 2 + (w3 - w1) ^ 2) := by ring
    nlinarith [sq_nonneg (w1 - w2), sq_nonneg (w2 - w3), sq_nonneg (w3 - w1)]
  · have h := Real.add_one_le_exp (-ω)
    linarith

/-- B27-5: #103 Eq. (2) rational bounds, strict u-monotonicity derivative, and exact
    Barta-Young square completion. -/
theorem routeB_w27_103_rational_bounds_mono_and_barta_young :
    (∀ t : ℝ,
      let prat := (6 + t ^ 2 / 8) / (24 + (3 / 2 : ℝ) * t ^ 2)
      1 - 4 * prat = t ^ 2 / (24 + (3 / 2 : ℝ) * t ^ 2) ∧
      (1 - 16 * prat ^ 2) - t ^ 2 / (12 + (9 / 8 : ℝ) * t ^ 2) =
        64 * t ^ 4 / (3 * (16 + t ^ 2) ^ 2 * (96 + 9 * t ^ 2)) ∧
      t ^ 2 / (12 + (9 / 8 : ℝ) * t ^ 2) ≤ 1 - 16 * prat ^ 2) ∧
    (∀ s u : ℝ, 192 + 12 * s * u ≠ 0 →
      HasDerivAt (fun x : ℝ => x * (48 + s * x) / (192 + 12 * s * x))
        ((9216 + 384 * s * u + 12 * s ^ 2 * u ^ 2) / (192 + 12 * s * u) ^ 2) u) ∧
    (∀ h g : ℝ,
      (1 / 9 : ℝ) * h ^ 2 - (1 / 2 : ℝ) * h * g + (1 / 4 : ℝ) * g ^ 2 + (5 / 16 : ℝ) * g ^ 2 =
        (h / 3 - (3 / 4 : ℝ) * g) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    dsimp only
    have hden1 : (24 : ℝ) + (3 / 2 : ℝ) * t ^ 2 ≠ 0 := by positivity
    have hden2 : (12 : ℝ) + (9 / 8 : ℝ) * t ^ 2 ≠ 0 := by positivity
    have hden3 : (16 : ℝ) + t ^ 2 ≠ 0 := by positivity
    have hden4 : (96 : ℝ) + 9 * t ^ 2 ≠ 0 := by positivity
    have hid1 : 1 - 4 * ((6 + t ^ 2 / 8) / (24 + (3 / 2 : ℝ) * t ^ 2)) =
        t ^ 2 / (24 + (3 / 2 : ℝ) * t ^ 2) := by
      field_simp [hden1]; ring
    have hid2 :
        (1 - 16 * ((6 + t ^ 2 / 8) / (24 + (3 / 2 : ℝ) * t ^ 2)) ^ 2) -
          t ^ 2 / (12 + (9 / 8 : ℝ) * t ^ 2) =
        64 * t ^ 4 / (3 * (16 + t ^ 2) ^ 2 * (96 + 9 * t ^ 2)) := by
      have ha : (24 : ℝ) + (3 / 2 : ℝ) * t ^ 2 = (3 / 2 : ℝ) * (16 + t ^ 2) := by ring
      have hb : (12 : ℝ) + (9 / 8 : ℝ) * t ^ 2 = (1 / 8 : ℝ) * (96 + 9 * t ^ 2) := by ring
      rw [ha, hb]
      field_simp [hden3, hden4]
      ring
    refine ⟨hid1, hid2, ?_⟩
    have hnn : (0 : ℝ) ≤ 64 * t ^ 4 / (3 * (16 + t ^ 2) ^ 2 * (96 + 9 * t ^ 2)) := by positivity
    linarith
  · intro s u hden
    have hnum : HasDerivAt (fun x : ℝ => x * (48 + s * x)) (48 + 2 * s * u) u := by
      have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id' u
      have h2 : HasDerivAt (fun x : ℝ => 48 + s * x) s u := by
        have h := ((hasDerivAt_id' u).const_mul s).const_add (48 : ℝ)
        simpa [mul_one] using h
      have h3 := h1.mul h2
      have hsimp : 1 * (48 + s * u) + u * s = 48 + 2 * s * u := by ring
      rwa [hsimp] at h3
    have hbot : HasDerivAt (fun x : ℝ => 192 + 12 * s * x) (12 * s) u := by
      have h := ((hasDerivAt_id' u).const_mul (12 * s)).const_add (192 : ℝ)
      simpa [mul_one] using h
    have hq := hnum.div hbot hden
    have hsimp :
        ((48 + 2 * s * u) * (192 + 12 * s * u) - u * (48 + s * u) * (12 * s)) /
          (192 + 12 * s * u) ^ 2 =
        (9216 + 384 * s * u + 12 * s ^ 2 * u ^ 2) / (192 + 12 * s * u) ^ 2 := by
      field_simp [hden]; ring
    rwa [hsimp] at hq
  · intro h g; ring

/-- B27-6: Exact radial-extension Steklov-to-Poincaré identity recovering sharp λ_1(S^{n-1}) = n - 1. -/
theorem routeB_w27_radial_steklov_to_poincare (n α : ℝ) :
    (n + 2 * α - 2) - α ^ 2 = (n - 1) - (α - 1) ^ 2 ∧
    (n + 2 * α - 2) - α ^ 2 ≤ n - 1 := by
  refine ⟨by ring, ?_⟩
  nlinarith [sq_nonneg (α - 1)]

/-- B27-7: 2D L_c = 2 str2 exact rational dC_proj(α) = 647/2016 at α = 5/2 and
    4D Brillouin corner condition (1 - 6 w_ape) / (1 + 6 w_ape) >= 0 <-> w_ape <= 1/6. -/
theorem routeB_w27_2d_str2_closed_form_and_w_ape_corner :
    (∀ α : ℝ, α ≠ 0 → α + 1 ≠ 0 → α + 2 ≠ 0 →
      -(3 / 32 : ℝ) + 5 / (4 * α) - 1 / (4 * (α + 1)) - 1 / (16 * (α + 2)) =
        (-3 * α ^ 3 + 21 * α ^ 2 + 96 * α + 80) / (32 * α * (α + 1) * (α + 2))) ∧
    (-(3 / 32 : ℚ) + 5 / (4 * (5 / 2)) - 1 / (4 * ((5 / 2) + 1)) - 1 / (16 * ((5 / 2) + 2)) =
      647 / 2016) ∧
    (∀ w : ℝ, 0 ≤ w → (0 ≤ (1 - 6 * w) / (1 + 6 * w) ↔ w ≤ 1 / 6)) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro α h0 h1 h2
    field_simp [h0, h1, h2]
    ring
  · intro w hw
    have hpos : (0 : ℝ) < 1 + 6 * w := by linarith
    rw [div_nonneg_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
    · intro hwle
      exact Or.inl ⟨by linarith, le_of_lt hpos⟩

/-- B27-8: Non-abelian color-bracket Lagrange identity -Y × (Y × v) = |Y|^2 v - Y(Y · v),
    vanishing identically when Y and v are collinear (U(1) and O(2)_0). -/
theorem routeB_w27_nonabelian_color_bracket_identity (y1 y2 y3 v1 v2 v3 : ℝ) :
    let u1 := y2 * v3 - y3 * v2
    let u2 := y3 * v1 - y1 * v3
    let u3 := y1 * v2 - y2 * v1
    let ysq := y1 ^ 2 + y2 ^ 2 + y3 ^ 2
    let yv := y1 * v1 + y2 * v2 + y3 * v3
    (-(y2 * u3 - y3 * u2) = ysq * v1 - y1 * yv) ∧
    (-(y3 * u1 - y1 * u3) = ysq * v2 - y2 * yv) ∧
    (-(y1 * u2 - y2 * u1) = ysq * v3 - y3 * yv) ∧
    (∀ t : ℝ, -(y2 * (y1 * (t * y2) - y2 * (t * y1)) - y3 * (y3 * (t * y1) - y1 * (t * y3))) = 0) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, fun t => by ring⟩

#print axioms routeB_w27_cross_term_cancellation_and_cap_factor
#print axioms routeB_w27_unit_quaternion_norm_identity
#print axioms routeB_w27_regime3_series_and_barta_identities
#print axioms routeB_w27_kyfan_simplex_sos_and_holley_stroock
#print axioms routeB_w27_103_rational_bounds_mono_and_barta_young
#print axioms routeB_w27_radial_steklov_to_poincare
#print axioms routeB_w27_2d_str2_closed_form_and_w_ape_corner
#print axioms routeB_w27_nonabelian_color_bracket_identity

end SwarmWave50_B27
