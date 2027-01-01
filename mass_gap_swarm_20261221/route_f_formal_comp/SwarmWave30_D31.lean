/-
SwarmWave30_D31.lean

Wave 30 Lean 4.28.0 Formal Certification of Route D Wave 31 Cores `D31-1..D31-4`
(ALL 4 GREEN-LIT in `route_e_redteam/AUDIT_OPENAI_SPIN_BUNDLES_AND_WAVE31D.md` §2.3):
  1. `routeD_w31_virtual_apex_two_end_and_frontier_0750_0500` (`D31-1`):
     9-vertex virtual-apex exponents, two-end macro-block counts (`1+7+7=15, 14+22=36, 8*15=120, 8*22=176`),
     and `WILSON_FRONTIER` `0.750 / 0.500 = 28.57× OS` exact rationals.
  2. `routeD_w31_signed_dipole_jump_and_exit_triangle` (`D31-2`):
     Exact signed-dipole jump `(-γ_+) - (-γ_-) = γ_- - γ_+`, genuine `HasDerivAt` antiderivative
     evaluation of the boundary-exit triangle integral `-(γ_+^2 + γ_-^2)/(2V) ≤ 0`,
     and sign check `η ≤ 0 → ∂_ν G ≤ 0 → -η * ∂_ν G ≤ 0`.
  3. `routeD_w31_hk_herglotz_ratio_and_kruskal_fractions` (`D31-3`):
     HK/Wilson Herglotz ratio `(36π²/11)/8 = 9π²/22 > 4` (with `9*314^2 = 887364 > 880000 = 88*100^2`) +
     `WILSON_WEIGHTED_FOREST` Kruskal fractions `M(j)/(j-1) ≤ 24/7` (`j = 2..8`), `17/24 > 1/2`,
     `3^5 = 243 ≤ 1024 = 4^5`, and `(3/4)^(17/24) ≤ √3 / 2`.
  4. `routeD_w31_klein_tubes_spectral_chain_and_clock` (`D31-4`):
     `WILSON_KLEIN_TUBES` spectral-loss chain `(1/100)*(1/3) = 1/300 > 1/500`, `(1/400)*(1/100) = 1/40000`,
     and exact clock budget `P - (t - 1/8)*(Q/(40000*B)) = -4Q - 3P + Q/(320000*B) ≤ -Q`
     for `t = 160000*B*(1 + P/Q)` and `B ≥ 4`.

Strictly zero `sorry`, zero `admit`, zero `native_decide`, zero warnings,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib

namespace SwarmWave30D31

open Real Finset

noncomputable section

def k2222MaxEdges : ℕ → ℕ
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 6
  | 5 => 9
  | 6 => 13
  | 7 => 18
  | 8 => 24
  | _ => 0

theorem routeD_w31_virtual_apex_two_end_and_frontier_0750_0500 :
    ((1 : ℝ) / 4 - 1 / 2 = 3 / 4 - 1) ∧
    ((3 : ℝ) / 4 - 7 / 24 = 11 / 24) ∧
    ((24 : ℝ) * (3 / 4) = 18) ∧
    ((8 : ℝ) * (207 / 1000) = 207 / 125 ∧ (207 : ℝ) / 125 < 361 / 125 ∧ (361 : ℝ) / 125 = 8 * (361 / 1000)) ∧
    ((1 : ℕ) + 7 + 7 = 15 ∧ 14 + 22 = 36 ∧ 8 * 15 = 120 ∧ 8 * 22 = 176) ∧
    ((500 : ℝ) / 1000 = 1 / 2 ∧ (1 : ℝ) / 2 = (200 / 7) * (175 / 10000)) ∧
    ((750 : ℝ) / 1000 = 3 / 4 ∧ (732 : ℝ) / 1000 < 750 / 1000 ∧ (750 : ℝ) / 2000 = 3 / 8) := by
  refine ⟨by norm_num, by norm_num, by norm_num,
          ⟨by norm_num, by norm_num, by norm_num⟩,
          ⟨by decide, by decide, by decide, by decide⟩,
          ⟨by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num⟩⟩

theorem routeD_w31_signed_dipole_jump_and_exit_triangle :
    (∀ γp γm : ℝ, (-γp) - (-γm) = γm - γp) ∧
    (∀ V γp γm : ℝ, 0 < V →
      let Fm : ℝ → ℝ := fun φ => -(V / 2) * φ ^ 2 - γm * φ
      let Fp : ℝ → ℝ := fun φ => (V / 2) * φ ^ 2 - γp * φ
      (∀ φ : ℝ, HasDerivAt Fm (-V * φ - γm) φ ∧ HasDerivAt Fp (V * φ - γp) φ) ∧
      (Fm 0 - Fm (-γm / V)) + (Fp (γp / V) - Fp 0) = -(γp ^ 2 + γm ^ 2) / (2 * V) ∧
      -(γp ^ 2 + γm ^ 2) / (2 * V) ≤ 0) ∧
    (∀ η dG : ℝ, η ≤ 0 → dG ≤ 0 → -(η * dG) ≤ 0) := by
  refine ⟨fun _ _ => by ring, ?_, ?_⟩
  · intro V γp γm hV
    dsimp only
    have hV_ne : V ≠ 0 := hV.ne'
    refine ⟨?_, ?_, ?_⟩
    · intro φ
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * φ) φ := by
        simpa using hasDerivAt_pow 2 φ
      have h1 : HasDerivAt (fun x : ℝ => -(V / 2) * x ^ 2 - γm * x) (-V * φ - γm) φ := by
        have ha := (hsq.const_mul (-(V / 2))).sub ((hasDerivAt_id φ).const_mul γm)
        convert ha using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => (V / 2) * x ^ 2 - γp * x) (V * φ - γp) φ := by
        have hb := (hsq.const_mul (V / 2)).sub ((hasDerivAt_id φ).const_mul γp)
        convert hb using 1; ring
      exact ⟨h1, h2⟩
    · have h2V : 2 * V ≠ 0 := mul_ne_zero (by norm_num) hV_ne
      rw [eq_div_iff h2V]
      have h_sq1 : (-(V / 2) * (-γm / V) ^ 2 - γm * (-γm / V)) * (2 * V) = γm ^ 2 := by
        rw [div_pow, sub_mul]
        have hm1 : -(V / 2) * ((-γm) ^ 2 / V ^ 2) * (2 * V) = -γm ^ 2 := by
          have hV2 : V ^ 2 ≠ 0 := pow_ne_zero 2 hV_ne
          rw [show -(V / 2) * ((-γm) ^ 2 / V ^ 2) * (2 * V) =
              -(((-γm) ^ 2 / V ^ 2) * V ^ 2) by ring, div_mul_cancel₀ _ hV2]; ring
        have hm2 : γm * (-γm / V) * (2 * V) = -2 * γm ^ 2 := by
          rw [show γm * (-γm / V) * (2 * V) = 2 * γm * ((-γm / V) * V) by ring,
              div_mul_cancel₀ _ hV_ne]; ring
        linarith [hm1, hm2]
      have h_sq2 : ((V / 2) * (γp / V) ^ 2 - γp * (γp / V)) * (2 * V) = -γp ^ 2 := by
        rw [div_pow, sub_mul]
        have hm1 : (V / 2) * (γp ^ 2 / V ^ 2) * (2 * V) = γp ^ 2 := by
          have hV2 : V ^ 2 ≠ 0 := pow_ne_zero 2 hV_ne
          rw [show (V / 2) * (γp ^ 2 / V ^ 2) * (2 * V) =
              (γp ^ 2 / V ^ 2) * V ^ 2 by ring, div_mul_cancel₀ _ hV2]
        have hm2 : γp * (γp / V) * (2 * V) = 2 * γp ^ 2 := by
          rw [show γp * (γp / V) * (2 * V) = 2 * γp * ((γp / V) * V) by ring,
              div_mul_cancel₀ _ hV_ne]; ring
        linarith [hm1, hm2]
      have h0 : (-(V / 2) * (0 : ℝ) ^ 2 - γm * 0) = 0 := by ring
      have h0' : ((V / 2) * (0 : ℝ) ^ 2 - γp * 0) = 0 := by ring
      rw [h0, h0', zero_sub, sub_zero, add_mul, neg_mul, h_sq1, h_sq2]; ring
    · have hnn : 0 ≤ (γp ^ 2 + γm ^ 2) / (2 * V) := by positivity
      linarith [show -(γp ^ 2 + γm ^ 2) / (2 * V) = -((γp ^ 2 + γm ^ 2) / (2 * V)) by ring]
  · intro η dG hη hdG
    have hmul : 0 ≤ η * dG := mul_nonneg_of_nonpos_of_nonpos hη hdG
    linarith

theorem routeD_w31_hk_herglotz_ratio_and_kruskal_fractions :
    (((36 * Real.pi ^ 2 / 11) / 8 = 9 * Real.pi ^ 2 / 22) ∧
     ((9 : ℕ) * 314 ^ 2 = 887364 ∧ 880000 = 88 * 100 ^ 2 ∧ 880000 < 887364) ∧
     (4 : ℝ) < 9 * Real.pi ^ 2 / 22) ∧
    (∀ j ∈ ({2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
      (k2222MaxEdges j : ℝ) / ((j - 1 : ℕ) : ℝ) ≤ 24 / 7) ∧
    ((1 : ℝ) / 2 < 17 / 24 ∧ (3 : ℕ) ^ 5 = 243 ∧ 243 ≤ 1024 ∧ (1024 : ℕ) = 4 ^ 5) ∧
    (((3 : ℝ) / 4) ^ ((17 : ℝ) / 24) ≤ Real.sqrt 3 / 2) := by
  refine ⟨⟨by ring, ⟨by decide, by decide, by decide⟩, ?_⟩, ?_,
          ⟨by norm_num, by decide, by decide, by decide⟩, ?_⟩
  · have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    nlinarith
  · intro j hj
    fin_cases hj <;> norm_num [k2222MaxEdges]
  · have h_half : Real.sqrt 3 / 2 = ((3 : ℝ) / 4) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h_half]
    exact le_of_lt (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num))

theorem routeD_w31_klein_tubes_spectral_chain_and_clock :
    ((1 : ℝ) / 100 * (1 / 3) = 1 / 300 ∧ (1 : ℝ) / 500 < 1 / 300) ∧
    ((1 : ℝ) / 400 * (1 / 100) = 1 / 40000) ∧
    (∀ P Q B : ℝ, 0 < P → 0 < Q → 4 ≤ B →
      let t := 160000 * B * (1 + P / Q)
      P - (t - 1 / 8) * (Q / (40000 * B)) = -4 * Q - 3 * P + Q / (320000 * B) ∧
      P - (t - 1 / 8) * (Q / (40000 * B)) ≤ -Q) := by
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  intro P Q B hP hQ hB
  dsimp only
  have hQ_ne : Q ≠ 0 := hQ.ne'
  have hB_pos : 0 < B := by linarith
  have hB_ne : B ≠ 0 := hB_pos.ne'
  have h40k_ne : (40000 : ℝ) * B ≠ 0 := mul_ne_zero (by norm_num) hB_ne
  have h_id : P - (160000 * B * (1 + P / Q) - 1 / 8) * (Q / (40000 * B)) =
      -4 * Q - 3 * P + Q / (320000 * B) := by
    have h1 : 160000 * B * (1 + P / Q) * (Q / (40000 * B)) = 4 * Q + 4 * P := by
      have ha : (160000 * B) * (Q / (40000 * B)) = 4 * Q := by
        rw [show (160000 : ℝ) * B = 4 * (40000 * B) by ring, mul_assoc,
            mul_div_cancel₀ _ h40k_ne]
      have hb : (4 * Q) * (1 + P / Q) = 4 * Q + 4 * P := by
        rw [mul_add, mul_one, show 4 * Q * (P / Q) = 4 * (Q * (P / Q)) by ring,
            mul_div_cancel₀ _ hQ_ne]
      rw [show 160000 * B * (1 + P / Q) * (Q / (40000 * B)) =
          (160000 * B * (Q / (40000 * B))) * (1 + P / Q) by ring, ha, hb]
    have h2 : (1 / 8 : ℝ) * (Q / (40000 * B)) = Q / (320000 * B) := by ring
    linarith [show (160000 * B * (1 + P / Q) - 1 / 8) * (Q / (40000 * B)) =
        160000 * B * (1 + P / Q) * (Q / (40000 * B)) - (1 / 8) * (Q / (40000 * B)) by ring, h1, h2]
  refine ⟨h_id, ?_⟩
  rw [h_id]
  have h_small : Q / (320000 * B) ≤ Q := by
    have hd : (1 : ℝ) ≤ 320000 * B := by linarith
    exact div_le_self hQ.le hd
  linarith

end

end SwarmWave30D31

#print axioms SwarmWave30D31.routeD_w31_virtual_apex_two_end_and_frontier_0750_0500
#print axioms SwarmWave30D31.routeD_w31_signed_dipole_jump_and_exit_triangle
#print axioms SwarmWave30D31.routeD_w31_hk_herglotz_ratio_and_kruskal_fractions
#print axioms SwarmWave30D31.routeD_w31_klein_tubes_spectral_chain_and_clock
