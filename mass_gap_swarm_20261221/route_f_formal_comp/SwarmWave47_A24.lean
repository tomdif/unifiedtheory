/-
SwarmWave47_A24.lean

Route A Wave 24 (WAVE24_PILLAR4_HEAT_KERNEL_CONTINUATION_AND_BALL_GAP.md, cleared E73):
Five zero-sorry algebraic/combinatorial Lean 4.28.0 cores (A24-1 .. A24-5):
  1. routeA_w24_hk_delta_tilt_contraction (A24-1)
  2. routeA_w24_girth4_three_cut_casimir_cap (A24-2)
  3. routeA_w24_char4_positive_transfer_trace_power (A24-3)
  4. routeA_w24_o3_harmonic_quadrupole_norm (A24-4)
  5. routeA_w24_scalar_flow_arcosh_monotone_in_J (A24-5)

Strictly confined to route_f_formal_comp/. Zero sorry, zero admit, zero native_decide.
-/
import Mathlib

namespace SwarmWave47_A24

private lemma step_ratio_le_one : ∀ k : ℕ, 2 ≤ k →
    (((k + 2 : ℕ) : ℝ) / 2) * ((2 : ℝ) / 3) ^ k ≤ 1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : ((2 : ℝ) / 3) ^ (m + 1) = ((2 : ℝ) / 3) ^ m * ((2 : ℝ) / 3) := pow_succ _ _
    have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hstep : (((m + 3 : ℕ) : ℝ) / 2) * ((2 : ℝ) / 3) ≤ (((m + 2 : ℕ) : ℝ) / 2) := by
      push_cast
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    calc (((m + 1 + 2 : ℕ) : ℝ) / 2) * ((2 : ℝ) / 3) ^ (m + 1)
        = ((((m + 3 : ℕ) : ℝ) / 2) * ((2 : ℝ) / 3)) * ((2 : ℝ) / 3) ^ m := by
            rw [hpow]; ring
      _ ≤ ((((m + 2 : ℕ) : ℝ) / 2)) * ((2 : ℝ) / 3) ^ m := by
            exact mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ 1 := ih

/-- A24-1: Exact Heat-Kernel delta-tilt contraction alpha_k <= 1 for all k >= 2. -/
theorem routeA_w24_hk_delta_tilt_contraction :
    ∀ k : ℕ, 2 ≤ k →
      ((Nat.factorial (k + 1) : ℝ) / (2 : ℝ) ^ k) * ((2 : ℝ) / 3) ^ (k * (k - 1) / 2) ≤ 1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hsub : 2 + r - 1 = 1 + r := by omega
      have h1 : (2 + r + 1) * (2 + r) = (2 + r) * (2 + r - 1) + 2 * (2 + r) := by
        rw [hsub]; ring
      omega
    have hfac : (Nat.factorial (m + 1 + 1) : ℝ) = ((m + 2 : ℕ) : ℝ) * (Nat.factorial (m + 1) : ℝ) := by
      have : Nat.factorial (m + 2) = (m + 2) * Nat.factorial (m + 1) := Nat.factorial_succ (m + 1)
      exact_mod_cast this
    have h2pow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
    have h3pow : ((2 : ℝ) / 3) ^ ((m + 1) * (m + 1 - 1) / 2) =
        ((2 : ℝ) / 3) ^ (m * (m - 1) / 2) * ((2 : ℝ) / 3) ^ m := by
      simp only [Nat.add_sub_cancel, htri, pow_add]
    have hstep := step_ratio_le_one m hm
    have hprev_nn : 0 ≤ ((Nat.factorial (m + 1) : ℝ) / (2 : ℝ) ^ m) *
        ((2 : ℝ) / 3) ^ (m * (m - 1) / 2) := by positivity
    calc ((Nat.factorial (m + 1 + 1) : ℝ) / (2 : ℝ) ^ (m + 1)) *
            ((2 : ℝ) / 3) ^ ((m + 1) * (m + 1 - 1) / 2)
        = ((((m + 2 : ℕ) : ℝ) / 2) * ((2 : ℝ) / 3) ^ m) *
            (((Nat.factorial (m + 1) : ℝ) / (2 : ℝ) ^ m) * ((2 : ℝ) / 3) ^ (m * (m - 1) / 2)) := by
            rw [hfac, h2pow, h3pow]
            field_simp
      _ ≤ 1 * 1 := mul_le_mul hstep ih hprev_nn (by norm_num)
      _ = 1 := one_mul 1

/-- A24-2: Girth-4 three-cut Casimir cap on any finite edge multiset with 4 * k_e <= N. -/
theorem routeA_w24_girth4_three_cut_casimir_cap
    {ι : Type*} (S : Finset ι) (k : ι → ℕ) (N : ℕ)
    (hsum : ∑ e ∈ S, k e = N)
    (hcap : ∀ e ∈ S, 4 * k e ≤ N) :
    ∑ e ∈ S, k e * (k e + 2) ≤ (N / 4 + 2) * N ∧
    4 * ∑ e ∈ S, k e * (k e + 2) ≤ N ^ 2 + 8 * N := by
  have h1 : ∑ e ∈ S, k e * (k e + 2) ≤ (N / 4 + 2) * N := by
    calc ∑ e ∈ S, k e * (k e + 2)
        ≤ ∑ e ∈ S, (N / 4 + 2) * k e := by
          apply Finset.sum_le_sum
          intro e he
          have hke : k e ≤ N / 4 := by
            have := hcap e he
            omega
          calc k e * (k e + 2) = (k e + 2) * k e := Nat.mul_comm _ _
            _ ≤ (N / 4 + 2) * k e := Nat.mul_le_mul_right _ (Nat.add_le_add_right hke 2)
      _ = (N / 4 + 2) * ∑ e ∈ S, k e := (Finset.mul_sum _ _ _).symm
      _ = (N / 4 + 2) * N := by rw [hsum]
  refine ⟨h1, ?_⟩
  have hdiv : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
  calc 4 * ∑ e ∈ S, k e * (k e + 2)
      ≤ 4 * ((N / 4 + 2) * N) := Nat.mul_le_mul_left 4 h1
    _ = (4 * (N / 4) + 8) * N := by ring
    _ ≤ (N + 8) * N := Nat.mul_le_mul_right N (Nat.add_le_add_right hdiv 8)
    _ = N ^ 2 + 8 * N := by ring

/-- A24-3: Positive transfer trace power inequality sum x_i^5 <= (sum x_i)^5. -/
theorem routeA_w24_char4_positive_transfer_trace_power
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i) :
    ∑ i ∈ S, (x i) ^ 5 ≤ (∑ i ∈ S, x i) ^ 5 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hs0
    have hih := ih hs0
    set B := ∑ i ∈ s, x i
    have hexp : (x a + B) ^ 5 - (x a) ^ 5 - B ^ 5 =
        5 * x a * B * ((x a) ^ 3 + 2 * (x a) ^ 2 * B + 2 * x a * B ^ 2 + B ^ 3) := by ring
    have hnn : 0 ≤ 5 * x a * B * ((x a) ^ 3 + 2 * (x a) ^ 2 * B + 2 * x a * B ^ 2 + B ^ 3) := by
      positivity
    linarith

/-- A24-4: Exact O(3)-harmonic quadrupole norm identity. -/
theorem routeA_w24_o3_harmonic_quadrupole_norm (u1 u2 u3 : ℝ) :
    (u1 ^ 2 - u2 ^ 2) ^ 2 / 2 + (u1 ^ 2 + u2 ^ 2 - 2 * u3 ^ 2) ^ 2 / 6 +
      2 * (u1 ^ 2 * u2 ^ 2 + u1 ^ 2 * u3 ^ 2 + u2 ^ 2 * u3 ^ 2) =
    (2 / 3 : ℝ) * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) ^ 2 := by
  ring

/-- A24-5: Scalar-flow arcosh argument monotonicity in the off-diagonal Hessian norm J. -/
theorem routeA_w24_scalar_flow_arcosh_monotone_in_J
    (J1 J2 lam Q : ℝ) (hJ1 : 0 < J1) (hJ : J1 ≤ J2) (hlamQ : lam ≤ Q) :
    1 + (Q - lam) / J2 ≤ 1 + (Q - lam) / J1 := by
  have hnum : 0 ≤ Q - lam := sub_nonneg.mpr hlamQ
  linarith [div_le_div_of_nonneg_left hnum hJ1 hJ]

end SwarmWave47_A24

#print axioms SwarmWave47_A24.routeA_w24_hk_delta_tilt_contraction
#print axioms SwarmWave47_A24.routeA_w24_girth4_three_cut_casimir_cap
#print axioms SwarmWave47_A24.routeA_w24_char4_positive_transfer_trace_power
#print axioms SwarmWave47_A24.routeA_w24_o3_harmonic_quadrupole_norm
#print axioms SwarmWave47_A24.routeA_w24_scalar_flow_arcosh_monotone_in_J
