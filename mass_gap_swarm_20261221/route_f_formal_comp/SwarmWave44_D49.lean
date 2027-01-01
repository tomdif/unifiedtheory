import Mathlib

/-!
# SwarmWave44_D49 — Formal Lean 4.28.0 Certification of Route D Wave 49 (`D49-1..D49-6`)

Red-Team Audited `6 / 6 GREEN-LIT` in `route_e_redteam/AUDIT_WAVE65_49D_AND_93_94.md` (Wave 65).
Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
Strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace SwarmWave44D49

/-- **Core D49-1 (2-State Gibbs Saturation Derivative — Genuine `HasDerivAt`!):**
    (1) Algebraic identity `2 u / (1 + u²) = 2 / (u + 1/u)` for all `u > 0`, and
    (2) Exact calculus derivative `d/dΔ (2 arctan(exp Δ) - π/2) = 2 / (exp Δ + exp (-Δ))`
        (`= sech Δ`) for every real `Δ`. -/
theorem routeD_w49_two_state_gibbs_saturation_deriv (u Δ : ℝ) (hu : 0 < u) :
    (2 * u / (1 + u ^ 2) = 2 / (u + 1 / u)) ∧
    HasDerivAt (fun x : ℝ => 2 * Real.arctan (Real.exp x) - Real.pi / 2)
      (2 / (Real.exp Δ + Real.exp (-Δ))) Δ := by
  constructor
  · have hu_ne : u ≠ 0 := ne_of_gt hu
    have h1 : 1 + u ^ 2 ≠ 0 := by positivity
    have h2 : u + 1 / u ≠ 0 := by positivity
    rw [div_eq_div_iff h1 h2]
    field_simp [hu_ne]
    ring
  · have h1 : HasDerivAt (fun x : ℝ => Real.arctan (Real.exp x))
        (1 / (1 + Real.exp Δ ^ 2) * Real.exp Δ) Δ :=
      (Real.hasDerivAt_arctan (Real.exp Δ)).comp Δ (Real.hasDerivAt_exp Δ)
    have h2 : HasDerivAt (fun x : ℝ => 2 * Real.arctan (Real.exp x) - Real.pi / 2)
        (2 * (1 / (1 + Real.exp Δ ^ 2) * Real.exp Δ)) Δ := by
      simpa using (h1.const_mul 2).sub_const (Real.pi / 2)
    have heq : 2 * (1 / (1 + Real.exp Δ ^ 2) * Real.exp Δ) =
        2 / (Real.exp Δ + Real.exp (-Δ)) := by
      rw [Real.exp_neg]
      have hp : 0 < Real.exp Δ := Real.exp_pos Δ
      have hne : Real.exp Δ ≠ 0 := ne_of_gt hp
      have hd1 : 1 + Real.exp Δ ^ 2 ≠ 0 := by positivity
      have hd2 : Real.exp Δ + (Real.exp Δ)⁻¹ ≠ 0 := by positivity
      field_simp [hne, hd1, hd2]
      ring
    rwa [heq] at h2

/-- **Core D49-2 (Exact Cross-Seam Polarization Identity):**
    For all real `a, b`, `(1 / 4) ((a + b)² - (a - b)²) = a b`. -/
theorem routeD_w49_cross_seam_polarization (a b : ℝ) :
    (1 / 4 : ℝ) * ((a + b) ^ 2 - (a - b) ^ 2) = a * b := by
  ring

/-- **Core D49-3 (`K₄` Weighted-Laplacian Eigenvalues & Depth-1 Jump):**
    For `wAA, wBB, wAB > 0`, letting `gAA = 1/(4 wAA)`, `gBB = 1/(4 wBB)`, `gAB = 1/(4 wAB)`:
    (1) `1 / (2 (2 gAA + 2 gAB)) = wAA wAB / (wAA + wAB)`,
    (2) `1 / (2 (2 gBB + 2 gAB)) = wBB wAB / (wBB + wAB)`,
    (3) `1 / (2 (4 gAB)) = wAB / 2`, and
    (4) strict Depth-1 jump `94 / 45 < 3532 / 1665`. -/
theorem routeD_w49_k4_weighted_laplacian_and_depth1_jump
    (wAA wBB wAB : ℝ) (hAA : 0 < wAA) (hBB : 0 < wBB) (hAB : 0 < wAB) :
    let gAA : ℝ := 1 / (4 * wAA)
    let gBB : ℝ := 1 / (4 * wBB)
    let gAB : ℝ := 1 / (4 * wAB)
    (1 / (2 * (2 * gAA + 2 * gAB)) = wAA * wAB / (wAA + wAB)) ∧
    (1 / (2 * (2 * gBB + 2 * gAB)) = wBB * wAB / (wBB + wAB)) ∧
    (1 / (2 * (4 * gAB)) = wAB / 2) ∧
    ((94 / 45 : ℝ) < 3532 / 1665) := by
  dsimp only
  have hAA_ne : wAA ≠ 0 := ne_of_gt hAA
  have hBB_ne : wBB ≠ 0 := ne_of_gt hBB
  have hAB_ne : wAB ≠ 0 := ne_of_gt hAB
  have hsA : wAA + wAB ≠ 0 := ne_of_gt (by linarith)
  have hsB : wBB + wAB ≠ 0 := ne_of_gt (by linarith)
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · field_simp [hAA_ne, hAB_ne, hsA]; ring
  · field_simp [hBB_ne, hAB_ne, hsB]; ring
  · field_simp [hAB_ne]

/-- **Core D49-4 (Exact 4D & 3D Depth-3 `#79` Rational Chains):**
    Certifies the complete 4D and 3D Depth-3 strict rational ordering chains. -/
theorem routeD_w49_depth3_79_rational_chains :
    ((8 / 5 : ℝ) < 596 / 363) ∧
    ((596 / 363 : ℝ) < 188536 / 114753) ∧
    ((188536 / 114753 : ℝ) < 275587 / 167709) ∧
    ((275587 / 167709 : ℝ) < 5 / 3) ∧
    ((94 / 45 : ℝ) < 3532 / 1665) ∧
    ((3532 / 1665 : ℝ) < 136032395 / 61095303) ∧
    ((136032395 / 61095303 : ℝ) < 807404525 / 362339457) ∧
    ((807404525 / 362339457 : ℝ) < 10342368695053463 / 4636118533341450) ∧
    ((10342368695053463 / 4636118533341450 : ℝ) < 40921007290922150 / 18310553127588447) ∧
    ((40921007290922150 / 18310553127588447 : ℝ) < 2175622559121784 / 973471942265625) := by
  norm_num

/-- **Core D49-5 (3-Line `S³` Barta Polynomial & `5/16` Weyl Completion):**
    For all real `x, A, B` with `|x| ≤ 1`:
    (1) `4/27 - x² (1 - x²)² = (1/27) (1 - 3 x²)² (4 - 3 x²) ≥ 0`,
    (2) exact rational margins `4/27 < 4/25`, `2/15 - 12/625 - 9/5625 = 211/1875 > 1/9`,
        `1/5 - 6/625 - 9/2500 = 467/2500 > 1/6`, and
    (3) exact `5/16` Weyl square-completion identity
        `(1/9) B² - (1/2) A B + (1/4) A² = (1/9) (B - (9/4) A)² - (5/16) A²`. -/
theorem routeD_w49_s3_barta_poly_and_weyl_5_16
    (x A B : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    ((4 / 27 : ℝ) - x ^ 2 * (1 - x ^ 2) ^ 2 =
      (1 / 27 : ℝ) * (1 - 3 * x ^ 2) ^ 2 * (4 - 3 * x ^ 2)) ∧
    (0 ≤ (1 / 27 : ℝ) * (1 - 3 * x ^ 2) ^ 2 * (4 - 3 * x ^ 2)) ∧
    ((4 / 27 : ℝ) < 4 / 25) ∧
    ((2 / 15 : ℝ) - 12 / 625 - 9 / 5625 = 211 / 1875) ∧
    ((1 / 9 : ℝ) < 211 / 1875) ∧
    ((1 / 5 : ℝ) - 6 / 625 - 9 / 2500 = 467 / 2500) ∧
    ((1 / 6 : ℝ) < 467 / 2500) ∧
    ((1 / 9 : ℝ) * B ^ 2 - (1 / 2) * A * B + (1 / 4) * A ^ 2 =
      (1 / 9) * (B - (9 / 4) * A) ^ 2 - (5 / 16) * A ^ 2) := by
  have hx2_le : x ^ 2 ≤ 1 := by nlinarith
  have h43 : 0 ≤ 4 - 3 * x ^ 2 := by linarith
  refine ⟨by ring, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by ring⟩
  exact mul_nonneg (by positivity) h43

/-- **Core D49-6 (Zero-Computer Weyl Min–Max Pure Rational Certificates):**
    (1) 4D at `b₄ = 4243/10000 > 0.4224`:
        `(25/16) b₄⁴ + (5/16) (25/16)² b₄⁸ + (51/2) b₄² < 3 + 275587/167709`, and
    (2) 3D at `b₃ = 6841/10000`:
        `(3/8) b₃⁴ + (5/16) (3/8)² b₃⁸ + 11 b₃² < 3 + 2175622559121784/973471942265625`. -/
theorem routeD_w49_zero_computer_weyl_minmax_certs :
    let b4 : ℝ := 4243 / 10000
    let b3 : ℝ := 6841 / 10000
    ((4224 / 10000 : ℝ) < b4) ∧
    ((25 / 16 : ℝ) * b4 ^ 4 + (5 / 16) * (25 / 16) ^ 2 * b4 ^ 8 + (51 / 2) * b4 ^ 2 <
      3 + 275587 / 167709) ∧
    ((3 / 8 : ℝ) * b3 ^ 4 + (5 / 16) * (3 / 8) ^ 2 * b3 ^ 8 + 11 * b3 ^ 2 <
      3 + 2175622559121784 / 973471942265625) := by
  dsimp only
  norm_num

end SwarmWave44D49

#print axioms SwarmWave44D49.routeD_w49_two_state_gibbs_saturation_deriv
#print axioms SwarmWave44D49.routeD_w49_cross_seam_polarization
#print axioms SwarmWave44D49.routeD_w49_k4_weighted_laplacian_and_depth1_jump
#print axioms SwarmWave44D49.routeD_w49_depth3_79_rational_chains
#print axioms SwarmWave44D49.routeD_w49_s3_barta_poly_and_weyl_5_16
#print axioms SwarmWave44D49.routeD_w49_zero_computer_weyl_minmax_certs
