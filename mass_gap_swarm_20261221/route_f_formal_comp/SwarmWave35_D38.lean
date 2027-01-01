import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Wave 35 — Route D Wave 38 Certified Algebraic Cores (`D38-1..D38-6`)

Formalizes all 6 Red-Team-cleared algebraic cores from
`route_d_rg_bridge/WAVE38_2LOOP_ANTISTOKES_COMPLEX_MK_AND_SINGLE_CUBE_DYADIC.md`
(audited `GREEN-LIT` in `route_e_redteam/AUDIT_WAVE19B_AND_WAVE38D.md`, enforcing both
`Patch D38-1` even-integer `r = 2m` and `Patch D38-2` `2×` stronger HK tube exponent `3 * 2^k * r / z`):
- `D38-1`: Exact 2-loop `SU(2)` beta constants (`51/121`, `17/11`, `17/6`).
- `D38-2`: Exact `Ψ_{2-loop}'` univalence positivity & rational boundary ceiling `1/(1 - a₂/D) = 1 + a₂/(D - a₂)`.
- `D38-3`: Exact `Ω_+` series positivity (`log((1+a)(1-b)/((1-a)(1+b))) > 2(a - b)`) & factor-of-2
  torelon anti-Stokes wall (`(1/2) * (11/6) = 11/12`, `π/(2 h_half) - κ_AF = κ_AF > 0`).
- `D38-4`: Exact dyadic telescoping geometric bound (`1/(1 - 1/16) = 16/15`, finite-sum bound `≤ (16/15) e^{-2X}`)
  + `Patch D38-1` (`r = 2m`) & `Patch D38-2` (`4 * 2^k * m = 2^{k+1} * r`, `2×` stronger HK tube exponent!).
- `D38-5`: Exact Riesz-tolerance equivalence & 4D Ising gap exponent `2 - 1/20 = 39/20`.
- `D38-6`: Exact complex half-strip wall identity `(1 + i e^{-iθ}) / (1 - i e^{-iθ}) = i cos θ / (1 - sin θ)`
  for `θ ∈ (-π/2, π/2)` & exact 4D MK Order-B/Order-A ratio `(1/2)/(1/8) = 4`.

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace SwarmWave35D38

/-- **Core D38-1 (Exact 2-Loop `SU(2)` Beta Constants):**
    `(17/96) / (2 * (11/24)^2) = 51/121`, `(51/121) / (3/11) = 17/11`, `(17/11) * (11/6) = 17/6`. -/
theorem routeD_w38_two_loop_beta_constants :
    ((17 / 96 : ℝ) / (2 * (11 / 24 : ℝ) ^ 2) = 51 / 121) ∧
    ((51 / 121 : ℝ) / (3 / 11 : ℝ) = 17 / 11) ∧
    ((17 / 11 : ℝ) * (11 / 6 : ℝ) = 17 / 6) := by
  norm_num

/-- **Core D38-2 (Exact `Ψ_{2-loop}'` Univalence Positivity & Rational Boundary Ceiling):**
    For `x + x₀ > a₂ > 0`, `y ∈ ℝ`, and `D > a₂ > 0`:
    (1) `(x + x₀)² + y² ≥ (x + x₀)²`;
    (2) `1 - a₂ * (x + x₀) / ((x + x₀)² + y²) ≥ 1 - a₂ / (x + x₀) > 0`;
    (3) `1 / (1 - a₂ / D) = 1 + a₂ / (D - a₂)`. -/
theorem routeD_w38_psi_2loop_univalence_and_ceiling
    (x x0 y a2 D : ℝ)
    (ha2 : 0 < a2) (hxx0 : a2 < x + x0) (hD : a2 < D) :
    ((x + x0) ^ 2 ≤ (x + x0) ^ 2 + y ^ 2) ∧
    (0 < 1 - a2 / (x + x0)) ∧
    (1 - a2 / (x + x0) ≤ 1 - a2 * (x + x0) / ((x + x0) ^ 2 + y ^ 2)) ∧
    (1 / (1 - a2 / D) = 1 + a2 / (D - a2)) := by
  have hxp : 0 < x + x0 := lt_trans ha2 hxx0
  have hsq : (x + x0) ^ 2 ≤ (x + x0) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
  have hpos1 : 0 < 1 - a2 / (x + x0) := by
    have : a2 / (x + x0) < 1 := (div_lt_one hxp).mpr hxx0
    linarith
  have hineq : 1 - a2 / (x + x0) ≤ 1 - a2 * (x + x0) / ((x + x0) ^ 2 + y ^ 2) := by
    have hden : 0 < (x + x0) ^ 2 + y ^ 2 := by positivity
    have hle : a2 * (x + x0) / ((x + x0) ^ 2 + y ^ 2) ≤ a2 / (x + x0) := by
      rw [div_le_div_iff₀ hden hxp]
      nlinarith [sq_nonneg y]
    linarith
  have hceil : 1 / (1 - a2 / D) = 1 + a2 / (D - a2) := by
    have hDp : D ≠ 0 := ne_of_gt (lt_trans ha2 hD)
    have hDm : D - a2 ≠ 0 := ne_of_gt (sub_pos.mpr hD)
    have h1m : 1 - a2 / D ≠ 0 := by
      intro h0
      have : a2 / D = 1 := by linarith
      have : a2 = D := by
        have := (div_eq_one_iff_eq hDp).mp this
        exact this
      linarith
    field_simp [hDp, hDm, h1m]
    ring
  exact ⟨hsq, hpos1, hineq, hceil⟩

/-- **Core D38-3 (Exact `Ω_+` Series Positivity & Factor-of-2 Torelon Anti-Stokes Wall):**
    (1) For `t ∈ (0, 1)`, `2 / (1 - t²) - 2 = 2 t² / (1 - t²) > 0`;
    (2) For `0 ≤ b < a < 1`, `log(((1 + a) * (1 - b)) / ((1 - a) * (1 + b))) > 2 * (a - b)`;
    (3) With `κ_AF := 3 π² / 11` (`m_gl ~ exp(-κ_AF b)`, `b = 4/g²`) and `h_half := 11 / (12 π)`,
        `(1/2) * (11/6) = 11/12` and `π / (2 * h_half) - κ_AF = κ_AF > 0`. -/
theorem routeD_w38_omega_plus_positivity_and_torelon_ceiling :
    (∀ t : ℝ, 0 < t → t < 1 →
      2 / (1 - t ^ 2) - 2 = 2 * t ^ 2 / (1 - t ^ 2) ∧ 0 < 2 * t ^ 2 / (1 - t ^ 2)) ∧
    (∀ a b : ℝ, 0 ≤ b → b < a → a < 1 →
      2 * (a - b) < Real.log (((1 + a) * (1 - b)) / ((1 - a) * (1 + b)))) ∧
    ((1 / 2 : ℝ) * (11 / 6 : ℝ) = 11 / 12) ∧
    (let κ_AF := 3 * Real.pi ^ 2 / 11
     let h_half := 11 / (12 * Real.pi)
     Real.pi / (2 * h_half) - κ_AF = κ_AF ∧ 0 < κ_AF) := by
  have h1 : ∀ t : ℝ, 0 < t → t < 1 →
      2 / (1 - t ^ 2) - 2 = 2 * t ^ 2 / (1 - t ^ 2) ∧ 0 < 2 * t ^ 2 / (1 - t ^ 2) := by
    intro t ht0 ht1
    have hden : 0 < 1 - t ^ 2 := by nlinarith
    refine ⟨?_, by positivity⟩
    field_simp [ne_of_gt hden]
    ring
  have h2 : ∀ a b : ℝ, 0 ≤ b → b < a → a < 1 →
      2 * (a - b) < Real.log (((1 + a) * (1 - b)) / ((1 - a) * (1 + b))) := by
    intro a b hb0 hba ha1
    let φ : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
    have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (2 * t ^ 2 / (1 - t ^ 2)) t := by
      intro t ht
      have h1p : 1 + t ≠ 0 := by linarith [ht.1]
      have h1m : 1 - t ≠ 0 := by linarith [ht.2]
      have d1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1p
      have d2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m
      have d3 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have d4 := (d1.sub d2).sub d3
      convert d4 using 1
      have hden : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp [h1p, h1m, hden]
      ring
    have hφ_cont : ContinuousOn φ (Set.Icc 0 a) := by
      intro t ht
      have h1p : 1 + t ≠ 0 := by linarith [ht.1]
      have h1m : 1 - t ≠ 0 := by linarith [ht.2, ha1]
      exact (((continuousAt_const.add continuousAt_id).log h1p).sub
             ((continuousAt_const.sub continuousAt_id).log h1m)).sub
             (continuousAt_const.mul continuousAt_id) |>.continuousWithinAt
    have hmono : StrictMonoOn φ (Set.Icc 0 a) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 a) hφ_cont
      intro x hx
      rw [interior_Icc] at hx
      have hx_in : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 ha1⟩
      rw [(hφ_deriv x hx_in).deriv]
      exact (h1 x hx_in.1 hx_in.2).2
    have hlt := hmono ⟨hb0, le_of_lt hba⟩ ⟨le_of_lt (lt_of_le_of_lt hb0 hba), le_refl a⟩ hba
    have h1pa : 0 < 1 + a := by linarith
    have h1ma : 0 < 1 - a := by linarith
    have h1pb : 0 < 1 + b := by linarith
    have h1mb : 0 < 1 - b := by linarith
    have hlog_id :
        Real.log (((1 + a) * (1 - b)) / ((1 - a) * (1 + b))) =
        (Real.log (1 + a) - Real.log (1 - a)) - (Real.log (1 + b) - Real.log (1 - b)) := by
      rw [Real.log_div (ne_of_gt (mul_pos h1pa h1mb)) (ne_of_gt (mul_pos h1ma h1pb)),
          Real.log_mul (ne_of_gt h1pa) (ne_of_gt h1mb),
          Real.log_mul (ne_of_gt h1ma) (ne_of_gt h1pb)]
      ring
    rw [hlog_id]
    dsimp only [φ] at hlt
    linarith
  have h3 : (1 / 2 : ℝ) * (11 / 6 : ℝ) = 11 / 12 := by norm_num
  have h4 :
      let κ_AF := 3 * Real.pi ^ 2 / 11
      let h_half := 11 / (12 * Real.pi)
      Real.pi / (2 * h_half) - κ_AF = κ_AF ∧ 0 < κ_AF := by
    intro κ_AF h_half
    have hpi : 0 < Real.pi := Real.pi_pos
    refine ⟨?_, by positivity⟩
    dsimp only [κ_AF, h_half]
    field_simp [ne_of_gt hpi]
    ring
  exact ⟨h1, h2, h3, h4⟩

/-- **Core D38-4 (Exact Dyadic Telescoping Geometric Bound + `Patch D38-1` & `Patch D38-2`):**
    (1) `1 / (1 - 1/16) = 16/15` and `2 ≤ 2^(k + 1)` for all `k : ℕ`;
    (2) For every `X ≥ 0` and `N : ℕ`, `∑ k ∈ Finset.range N, (1/16)^k * exp(-2^(k+1) * X) ≤ (16/15) * exp(-2 * X)`;
    (3) **`Patch D38-1` & `Patch D38-2`:** For even `r = 2 * m` (`m : ℕ`) and `z > 0`, the minimal
        wrapping 4-plaquette glueball tube has `4 * 2^k * m = 2^(k+1) * r` plaquettes, giving the
        `2×` stronger HK exponent `(3 / (2 * z)) * (2^(k+1) * r) = 3 * 2^k * r / z`. -/
theorem routeD_w38_dyadic_telescoping_and_hk_tube_patch :
    ((1 : ℝ) / (1 - 1 / 16 : ℝ) = 16 / 15) ∧
    (∀ k : ℕ, (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1)) ∧
    (∀ (X : ℝ) (N : ℕ), 0 ≤ X →
      ∑ k ∈ Finset.range N, (1 / 16 : ℝ) ^ k * Real.exp (-((2 : ℝ) ^ (k + 1)) * X) ≤
        (16 / 15 : ℝ) * Real.exp (-2 * X)) ∧
    (∀ (k m : ℕ) (z : ℝ), 0 < z →
      let r : ℝ := 2 * (m : ℝ)
      (4 * (2 : ℝ) ^ k * (m : ℝ) = (2 : ℝ) ^ (k + 1) * r) ∧
      ((3 / (2 * z)) * ((2 : ℝ) ^ (k + 1) * r) = 3 * (2 : ℝ) ^ k * r / z)) := by
  have hpow : ∀ k : ℕ, (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      linarith
  have hsum : ∀ (X : ℝ) (N : ℕ), 0 ≤ X →
      ∑ k ∈ Finset.range N, (1 / 16 : ℝ) ^ k * Real.exp (-((2 : ℝ) ^ (k + 1)) * X) ≤
        (16 / 15 : ℝ) * Real.exp (-2 * X) := by
    intro X N hX
    have hterm : ∀ k ∈ Finset.range N,
        (1 / 16 : ℝ) ^ k * Real.exp (-((2 : ℝ) ^ (k + 1)) * X) ≤
          (1 / 16 : ℝ) ^ k * Real.exp (-2 * X) := by
      intro k _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [hpow k]
    have hgeom : ∑ k ∈ Finset.range N, (1 / 16 : ℝ) ^ k ≤ 16 / 15 := by
      rw [geom_sum_eq (by norm_num : (1 / 16 : ℝ) ≠ 1)]
      have hpos : 0 ≤ (1 / 16 : ℝ) ^ N := by positivity
      have hrew : ((1 / 16 : ℝ) ^ N - 1) / (1 / 16 - 1) = (16 / 15 : ℝ) * (1 - (1 / 16 : ℝ) ^ N) := by
        ring
      rw [hrew]
      linarith
    calc ∑ k ∈ Finset.range N, (1 / 16 : ℝ) ^ k * Real.exp (-((2 : ℝ) ^ (k + 1)) * X)
        ≤ ∑ k ∈ Finset.range N, (1 / 16 : ℝ) ^ k * Real.exp (-2 * X) := Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range N, (1 / 16 : ℝ) ^ k) * Real.exp (-2 * X) := (Finset.sum_mul _ _ _).symm
      _ ≤ (16 / 15 : ℝ) * Real.exp (-2 * X) :=
          mul_le_mul_of_nonneg_right hgeom (le_of_lt (Real.exp_pos _))
  have hpatch : ∀ (k m : ℕ) (z : ℝ), 0 < z →
      let r : ℝ := 2 * (m : ℝ)
      (4 * (2 : ℝ) ^ k * (m : ℝ) = (2 : ℝ) ^ (k + 1) * r) ∧
      ((3 / (2 * z)) * ((2 : ℝ) ^ (k + 1) * r) = 3 * (2 : ℝ) ^ k * r / z) := by
    intro k m z hz r
    constructor
    · dsimp only [r]
      rw [pow_succ]
      ring
    · rw [pow_succ]
      field_simp [ne_of_gt hz]
  exact ⟨by norm_num, hpow, hsum, hpatch⟩

/-- **Core D38-5 (Exact Riesz-Tolerance Equivalence & 4D Ising `e^{-39H/20}` Gap):**
    For `S > exp(-H/20) > 0` and any `r, Rζ : ℝ`:
    (1) `S - r * Rζ ≥ exp(-H/20) ↔ (r * Rζ) / S ≤ 1 - exp(-H/20) / S`;
    (2) `2 - 1 / 20 = 39 / 20 > 0`. -/
theorem routeD_w38_riesz_tolerance_and_ising_gap
    (S H r Rz : ℝ) (hS : Real.exp (-H / 20) < S) :
    (Real.exp (-H / 20) ≤ S - r * Rz ↔ (r * Rz) / S ≤ 1 - Real.exp (-H / 20) / S) ∧
    ((2 : ℝ) - 1 / 20 = 39 / 20) ∧
    ((0 : ℝ) < 39 / 20) := by
  have hSpos : 0 < S := lt_trans (Real.exp_pos _) hS
  refine ⟨?_, by norm_num, by norm_num⟩
  constructor
  · intro h
    have h1 : r * Rz ≤ S - Real.exp (-H / 20) := by linarith
    calc (r * Rz) / S ≤ (S - Real.exp (-H / 20)) / S := div_le_div_of_nonneg_right h1 (le_of_lt hSpos)
      _ = 1 - Real.exp (-H / 20) / S := by field_simp [ne_of_gt hSpos]
  · intro h
    have h1 : (r * Rz) / S ≤ (S - Real.exp (-H / 20)) / S := by
      have : 1 - Real.exp (-H / 20) / S = (S - Real.exp (-H / 20)) / S := by
        field_simp [ne_of_gt hSpos]
      linarith
    have h2 : r * Rz ≤ S - Real.exp (-H / 20) := (div_le_div_iff_of_pos_right hSpos).mp h1
    linarith

/-- **Core D38-6 (Exact Half-Strip Wall Identity & 4D MK Order-B/Order-A Ratio):**
    (1) For all `θ ∈ (-π/2, π/2)`, in `ℂ`:
        `(1 + I * exp(-I * θ)) / (1 - I * exp(-I * θ)) = (I * cos θ) / (1 - sin θ)`;
    (2) Exact 4D Migdal–Kadanoff Order-B/Order-A ratio `(1/2) / (1/8) = 4`. -/
theorem routeD_w38_half_strip_wall_and_mk_ratio :
    (∀ θ : ℝ, -(Real.pi / 2) < θ → θ < Real.pi / 2 →
      ((1 : ℂ) + Complex.I * Complex.exp (-Complex.I * (θ : ℂ))) /
        ((1 : ℂ) - Complex.I * Complex.exp (-Complex.I * (θ : ℂ))) =
        (Complex.I * (Real.cos θ : ℂ)) / ((1 : ℂ) - (Real.sin θ : ℂ))) ∧
    ((1 / 2 : ℝ) / (1 / 8 : ℝ) = 4) := by
  refine ⟨?_, by norm_num⟩
  intro θ hlo hhi
  have hsin_lt : Real.sin θ < 1 := by
    have h1 : Real.sin θ < Real.sin (Real.pi / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (le_of_lt hlo) (le_refl _) hhi
    rwa [Real.sin_pi_div_two] at h1
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩
  have h1ms : ((1 : ℂ) - (Real.sin θ : ℂ)) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hexp : Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hden : (1 : ℂ) - Complex.I * Complex.exp (-Complex.I * (θ : ℂ)) ≠ 0 := by
    rw [hexp]
    intro h0
    have him := congr_arg Complex.im h0
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.sub_re, Complex.mul_re,
               Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him
    linarith
  rw [div_eq_div_iff hden h1ms, hexp]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.I_re,
               Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im,
               Complex.one_im, Complex.mul_im]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  · simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.I_re,
               Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.sub_re,
               Complex.one_re, Complex.mul_re]
    nlinarith [Real.cos_sq_add_sin_sq θ]

end SwarmWave35D38

#print axioms SwarmWave35D38.routeD_w38_two_loop_beta_constants
#print axioms SwarmWave35D38.routeD_w38_psi_2loop_univalence_and_ceiling
#print axioms SwarmWave35D38.routeD_w38_omega_plus_positivity_and_torelon_ceiling
#print axioms SwarmWave35D38.routeD_w38_dyadic_telescoping_and_hk_tube_patch
#print axioms SwarmWave35D38.routeD_w38_riesz_tolerance_and_ising_gap
#print axioms SwarmWave35D38.routeD_w38_half_strip_wall_and_mk_ratio
