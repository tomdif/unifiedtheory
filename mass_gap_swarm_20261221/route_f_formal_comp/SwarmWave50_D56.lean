/-
SwarmWave50_D56.lean

Route D Wave 56 (WAVE56_MIDPOINT_TRIALS_107_AND_SHARPENED_FLAT_LD.md, cleared E79):
Six zero-sorry algebraic/rational Lean 4.28.0 cores (D56-1 .. D56-6):
  1. routeD_w56_midpoint_tolerance_and_arsinh_deriv (D56-1)
  2. routeD_w56_piecewise_cs_defect_and_weak_seam_gain (D56-2)
  3. routeD_w56_kt2_o2_amgm_det_positivity (D56-3)
  4. routeD_w56_3d_triangular_plaquette_count_and_geom_sum (D56-4)
  5. routeD_w56_s3_walk_moments_and_5over4_budget (D56-5)
  6. routeD_w56_secant_cap_antideriv_and_ceiling_hierarchy (D56-6)

Strictly confined to route_f_formal_comp/. Zero sorry, zero admit, zero native_decide.
-/
import Mathlib

namespace SwarmWave50_D56

/-- D56-1: #107 Sec 2 rational tolerance checks, e^11 > 59874 purity margin,
    and exact derivative d/dα [α arsinh α - √(1 + α²) + 1] = arsinh α. -/
theorem routeD_w56_midpoint_tolerance_and_arsinh_deriv :
    (4 * ((1 : ℝ) / 250) ^ 2 = 1 / 15625) ∧
    (4 * ((7 : ℝ) / 40) ^ 2 = 49 / 400) ∧
    ((1 - (1 : ℝ) / 125000) ^ 4 > (1 + ((1 : ℝ) / 59874) ^ 2) / (1 + (1 : ℝ) / 59874) ^ 2) ∧
    ((59874 : ℝ) < Real.exp 11) ∧
    (∀ α : ℝ, HasDerivAt (fun x : ℝ => x * Real.arsinh x - Real.sqrt (1 + x ^ 2) + 1)
      (Real.arsinh α) α) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hpow : (2.7182818283 : ℝ) ^ (11 : ℕ) < (Real.exp 1) ^ (11 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have hexp : (Real.exp 1) ^ (11 : ℕ) = Real.exp 11 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp] at hpow
    have hnum : (59874 : ℝ) < (2.7182818283 : ℝ) ^ (11 : ℕ) := by norm_num
    linarith
  · intro α
    have hpos : (0 : ℝ) < 1 + α ^ 2 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => x * Real.arsinh x)
        (1 * Real.arsinh α + α * (Real.sqrt (1 + α ^ 2))⁻¹) α :=
      (hasDerivAt_id α).mul (Real.hasDerivAt_arsinh α)
    have hpoly : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * α) α := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℕ) * α ^ (2 - 1)) α := hasDerivAt_pow 2 α
      have hadd := hp.const_add (1 : ℝ)
      have hsimp : ((2 : ℕ) * α ^ (2 - 1) : ℝ) = 2 * α := by norm_num
      rwa [hsimp] at hadd
    have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2))
        ((2 * α) / (2 * Real.sqrt (1 + α ^ 2))) α :=
      hpoly.sqrt (ne_of_gt hpos)
    have h3 : HasDerivAt (fun x : ℝ => x * Real.arsinh x - Real.sqrt (1 + x ^ 2) + 1)
        ((1 * Real.arsinh α + α * (Real.sqrt (1 + α ^ 2))⁻¹) -
          (2 * α) / (2 * Real.sqrt (1 + α ^ 2)) + 0) α :=
      (h1.sub h2).add (hasDerivAt_const α (1 : ℝ))
    have hsimp :
        (1 * Real.arsinh α + α * (Real.sqrt (1 + α ^ 2))⁻¹) -
          (2 * α) / (2 * Real.sqrt (1 + α ^ 2)) + 0 = Real.arsinh α := by
      have hsq : Real.sqrt (1 + α ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp [hsq]
      ring
    rwa [hsimp] at h3

/-- D56-2: Exact piecewise Cauchy-Schwarz defect identity and exact 16/(7 g) weak-seam gain
    from antiderivatives of s^6 and s^3. -/
theorem routeD_w56_piecewise_cs_defect_and_weak_seam_gain :
    (∀ a b w : ℝ, w ≠ 0 → 1 - w ≠ 0 →
      a ^ 2 / w + b ^ 2 / (1 - w) - (a + b) ^ 2 = (a * (1 - w) - b * w) ^ 2 / (w * (1 - w))) ∧
    (∀ a b w : ℝ, 0 < w → w < 1 → (a + b) ^ 2 ≤ a ^ 2 / w + b ^ 2 / (1 - w)) ∧
    (∀ g : ℝ, g ≠ 0 → (g ^ 7 / 7) / (g ^ 4 / 4) ^ 2 = 16 / (7 * g)) ∧
    (∀ s : ℝ, HasDerivAt (fun x : ℝ => x ^ 7 / 7) (s ^ 6) s ∧
      HasDerivAt (fun x : ℝ => x ^ 4 / 4) (s ^ 3) s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b w hw h1w
    field_simp [hw, h1w]
    ring
  · intro a b w hw0 hw1
    have hw : w ≠ 0 := ne_of_gt hw0
    have h1w : 1 - w ≠ 0 := ne_of_gt (sub_pos.mpr hw1)
    have h1w_pos : 0 < 1 - w := sub_pos.mpr hw1
    have hid : a ^ 2 / w + b ^ 2 / (1 - w) - (a + b) ^ 2 =
        (a * (1 - w) - b * w) ^ 2 / (w * (1 - w)) := by
      field_simp [hw, h1w]
      ring
    have hnn : 0 ≤ (a * (1 - w) - b * w) ^ 2 / (w * (1 - w)) := by positivity
    linarith
  · intro g hg
    field_simp [hg]
    ring
  · intro s
    constructor
    · have hp : HasDerivAt (fun x : ℝ => x ^ 7) ((7 : ℕ) * s ^ (7 - 1)) s := hasDerivAt_pow 7 s
      have hd := hp.div_const (7 : ℝ)
      have hsimp : ((7 : ℕ) * s ^ (7 - 1) : ℝ) / 7 = s ^ 6 := by norm_num
      rwa [hsimp] at hd
    · have hp : HasDerivAt (fun x : ℝ => x ^ 4) ((4 : ℕ) * s ^ (4 - 1)) s := hasDerivAt_pow 4 s
      have hd := hp.div_const (4 : ℝ)
      have hsimp : ((4 : ℕ) * s ^ (4 - 1) : ℝ) / 4 = s ^ 3 := by norm_num
      rwa [hsimp] at hd

/-- D56-3: KT-2 ordered TRUE O(2) exact AM-GM determinant positivity and hyperbolic identity
    coth(ξ/2) - tanh(ξ/2) = 2 / sinh(ξ). -/
theorem routeD_w56_kt2_o2_amgm_det_positivity :
    (∀ u t ξ : ℝ, t ≠ 0 → ξ ≠ 0 →
      (1 + u * (t + t⁻¹) / ξ) ^ 2 - (1 + 2 * u * t / ξ) * (1 + 2 * u / (t * ξ)) =
        (u / ξ) ^ 2 * (t⁻¹ - t) ^ 2) ∧
    (∀ ξ : ℝ, Real.sinh (ξ / 2) ≠ 0 →
      Real.cosh (ξ / 2) / Real.sinh (ξ / 2) - Real.sinh (ξ / 2) / Real.cosh (ξ / 2) =
        2 / Real.sinh ξ) := by
  constructor
  · intro u t ξ ht hξ
    field_simp [ht, hξ]
    ring
  · intro ξ hsh
    have hch : Real.cosh (ξ / 2) ≠ 0 := ne_of_gt (Real.cosh_pos (ξ / 2))
    have h2 : Real.sinh ξ = 2 * Real.sinh (ξ / 2) * Real.cosh (ξ / 2) := by
      have h := Real.sinh_two_mul (ξ / 2)
      have harg : 2 * (ξ / 2) = ξ := by ring
      rw [harg] at h
      exact h
    have hsq : Real.cosh (ξ / 2) ^ 2 - Real.sinh (ξ / 2) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (ξ / 2)
    rw [h2]
    field_simp [hsh, hch]
    linarith [hsq]

/-- D56-4: 3D triangular plaquette count identity and exact telescoping remaining-plaquette
    geometric sum for all N ≥ 1. -/
theorem routeD_w56_3d_triangular_plaquette_count_and_geom_sum :
    (∀ N : ℝ, 3 * N ^ 3 - (N ^ 3 + N ^ 2 + N) = N * (N - 1) + 2 * N ^ 2 * (N - 1) ∧
      N * (N - 1) + 2 * N ^ 2 * (N - 1) = 2 * N ^ 3 - N ^ 2 - N) ∧
    (∀ (r : ℝ) (N : ℕ), 1 ≤ N →
      (1 - r ^ 4) * (Finset.Ico 1 N).sum (fun z => r ^ (4 * z + 1)) =
        r ^ 5 * (1 - r ^ (4 * (N - 1)))) := by
  constructor
  · intro N
    constructor <;> ring
  · intro r N hN
    induction N with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
      · simp
      · have h1m : 1 ≤ m := hm
        have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnotmem : m ∉ Finset.Ico 1 m := by simp
        rw [hIco, Finset.sum_insert hnotmem, mul_add, ih h1m]
        have heq1 : m + 1 - 1 = m := by omega
        have heq2 : 4 * (m - 1) + 5 = 4 * m + 1 := by omega
        rw [heq1]
        have hpow1 : r ^ 5 * r ^ (4 * (m - 1)) = r ^ (4 * m + 1) := by
          rw [← pow_add, add_comm 5 (4 * (m - 1)), heq2]
        have hpow2 : r ^ 5 * r ^ (4 * m) = r ^ (4 * m + 1) * r ^ 4 := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        linear_combination hpow2 - hpow1

/-- D56-5: Exact integer S^3 random-walk moments μ^(4) = [1,4,22,148,1144],
    μ^(6) = [1,6,51,546,6906] from characteristic-function convolution 2 J_1(|ξ|)/|ξ|,
    the general 4th-moment identity m^2 + m(m-1)/2, and 5/4-link free-energy budget. -/
theorem routeD_w56_s3_walk_moments_and_5over4_budget :
    let a : ℕ → ℚ := fun n => (-1 : ℚ) ^ n / ((4 : ℚ) ^ n * (Nat.factorial n : ℚ) * (Nat.factorial (n + 1) : ℚ))
    let conv : (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → ℚ) := fun p q k =>
      (Finset.range (k + 1)).sum (fun i => p i * q (k - i))
    let p2 := conv a a
    let p4 := conv p2 p2
    let p6 := conv p4 p2
    (p4 0 / a 0 = 1 ∧ p4 1 / a 1 = 4 ∧ p4 2 / a 2 = 22 ∧ p4 3 / a 3 = 148 ∧ p4 4 / a 4 = 1144) ∧
    (p6 0 / a 0 = 1 ∧ p6 1 / a 1 = 6 ∧ p6 2 / a 2 = 51 ∧ p6 3 / a 3 = 546 ∧ p6 4 / a 4 = 6906) ∧
    (4 ^ 2 + 4 * (4 - 1) / 2 = 22 ∧ 6 ^ 2 + 6 * (6 - 1) / 2 = 51) ∧
    ((3 : ℝ) / 4 + 1 / 2 = 5 / 4 ∧ (5 : ℝ) / 4 > 1) := by
  intro a conv p2 p4 p6
  have ha0 : a 0 = 1 := by simp [a, Nat.factorial]
  have ha1 : a 1 = -1 / 8 := by simp [a, Nat.factorial]; norm_num
  have ha2 : a 2 = 1 / 192 := by simp [a, Nat.factorial]; norm_num
  have ha3 : a 3 = -1 / 9216 := by simp [a, Nat.factorial]; norm_num
  have ha4 : a 4 = 1 / 737280 := by simp [a, Nat.factorial]; norm_num
  have hp20 : p2 0 = 1 := by simp [p2, conv, Finset.sum_range_succ, ha0]
  have hp21 : p2 1 = -1 / 4 := by simp [p2, conv, Finset.sum_range_succ, ha0, ha1]; norm_num
  have hp22 : p2 2 = 5 / 192 := by simp [p2, conv, Finset.sum_range_succ, ha0, ha1, ha2]; norm_num
  have hp23 : p2 3 = -7 / 4608 := by simp [p2, conv, Finset.sum_range_succ, ha0, ha1, ha2, ha3]; norm_num
  have hp24 : p2 4 = 7 / 122880 := by simp [p2, conv, Finset.sum_range_succ, ha0, ha1, ha2, ha3, ha4]; norm_num
  have hp40 : p4 0 = 1 := by simp [p4, conv, Finset.sum_range_succ, hp20]
  have hp41 : p4 1 = -1 / 2 := by simp [p4, conv, Finset.sum_range_succ, hp20, hp21]; norm_num
  have hp42 : p4 2 = 11 / 96 := by simp [p4, conv, Finset.sum_range_succ, hp20, hp21, hp22]; norm_num
  have hp43 : p4 3 = -37 / 2304 := by simp [p4, conv, Finset.sum_range_succ, hp20, hp21, hp22, hp23]; norm_num
  have hp44 : p4 4 = 143 / 92160 := by simp [p4, conv, Finset.sum_range_succ, hp20, hp21, hp22, hp23, hp24]; norm_num
  have hp60 : p6 0 = 1 := by simp [p6, conv, Finset.sum_range_succ, hp40, hp20]
  have hp61 : p6 1 = -3 / 4 := by simp [p6, conv, Finset.sum_range_succ, hp40, hp41, hp20, hp21]; norm_num
  have hp62 : p6 2 = 17 / 64 := by simp [p6, conv, Finset.sum_range_succ, hp40, hp41, hp42, hp20, hp21, hp22]; norm_num
  have hp63 : p6 3 = -91 / 1536 := by simp [p6, conv, Finset.sum_range_succ, hp40, hp41, hp42, hp43, hp20, hp21, hp22, hp23]; norm_num
  have hp64 : p6 4 = 1151 / 122880 := by simp [p6, conv, Finset.sum_range_succ, hp40, hp41, hp42, hp43, hp44, hp20, hp21, hp22, hp23, hp24]; norm_num
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, by norm_num, by norm_num⟩ <;>
    simp only [ha0, ha1, ha2, ha3, ha4, hp40, hp41, hp42, hp43, hp44, hp60, hp61, hp62, hp63, hp64] <;>
    norm_num

/-- D56-6: Exact convex-secant cap antiderivative and Wave 56 rational ceiling hierarchy. -/
theorem routeD_w56_secant_cap_antideriv_and_ceiling_hierarchy :
    (∀ A B θ : ℝ,
      HasDerivAt (fun t : ℝ => A * (t / 2 - Real.sin (2 * t) / 4) + B * Real.sin t ^ 3 / 3)
        ((A + B * Real.cos θ) * Real.sin θ ^ 2) θ) ∧
    ((2630 : ℝ) / 1000 > 230 / 100) ∧
    ((1424 : ℝ) / 1000 > 138 / 100 ∧ (138 : ℝ) / 100 > 1011 / 1000) ∧
    ((802 : ℝ) / 1000 > 7305 / 10000 ∧ (7305 : ℝ) / 10000 > 642 / 1000) ∧
    ((1958 : ℝ) / 1000 > 6 * (313 / 1000)) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro A B θ
  have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have hsin2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
    (Real.hasDerivAt_sin (2 * θ)).comp θ h2t
  have hpart1 : HasDerivAt (fun t : ℝ => t / 2 - Real.sin (2 * t) / 4)
      (1 / 2 - (Real.cos (2 * θ) * 2) / 4) θ :=
    ((hasDerivAt_id θ).div_const 2).sub (hsin2.div_const 4)
  have hsin3 : HasDerivAt (fun t : ℝ => Real.sin t ^ 3)
      (((3 : ℕ) * Real.sin θ ^ (3 - 1)) * Real.cos θ) θ :=
    (hasDerivAt_pow 3 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)
  have htot := (hpart1.const_mul A).add ((hsin3.const_mul B).div_const 3)
  have hsimp :
      A * (1 / 2 - Real.cos (2 * θ) * 2 / 4) +
        B * ((3 : ℕ) * Real.sin θ ^ (3 - 1) * Real.cos θ) / 3 =
      (A + B * Real.cos θ) * Real.sin θ ^ 2 := by
    have hc2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      have h1 := Real.cos_two_mul' θ
      have h2 := Real.sin_sq_add_cos_sq θ
      linarith
    rw [hc2]
    norm_num
    ring
  rwa [hsimp] at htot

#print axioms routeD_w56_midpoint_tolerance_and_arsinh_deriv
#print axioms routeD_w56_piecewise_cs_defect_and_weak_seam_gain
#print axioms routeD_w56_kt2_o2_amgm_det_positivity
#print axioms routeD_w56_3d_triangular_plaquette_count_and_geom_sum
#print axioms routeD_w56_s3_walk_moments_and_5over4_budget
#print axioms routeD_w56_secant_cap_antideriv_and_ceiling_hierarchy

end SwarmWave50_D56
