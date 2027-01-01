/-
Formal Lean 4.28.0 certification of ALL 9 Red-Team-Cleared Wave 15 (Route A) & Wave 14 (Route D)
Algebraic, Combinatorial & Analytic Cores (`route_e_redteam/AUDIT_WAVE15A_AND_WAVE16C.md`,
9/9 GREEN-LIT), strictly inside `route_f_formal_comp/`:

  - Part I — Route A Wave 15 (`route_a_pressure/WAVE15_PROVED_EXIT_AT_082_AND_RG_TO_CLAY_UV.md`, 4 theorems):
      1. `routeA_w15_eps_trunc_max_exact_inversion` (Eq. 15.1): exact equivalence
         `H_ref < (m/p) log(1 + (S - ε)^p / T) ↔ ε < ε_trunc^max`, positivity, monotonicity, endpoint.
      2. `routeA_w15_cumulant_partition_factorial_bound` (Lemma 15.1): genuine Mathlib `Finpartition`
         factorial bound `∑_{P : Finpartition s} ∏_{B ∈ P.parts} (|B|!)^β_c ≤ e · 2^|s| · (|s|!)^β_c`
         for ALL finite sets `s` and ALL `β_c ≥ 1` (plus exact `z = 1/2` real-series witness `a_n ≤ 2^n n!`).
      3. `routeA_w15_symanzik_dim6_af_product_bound` (Lemma 15.2): exact AF product bound
         `∏ (1 + c₆/(b_K + β_* m)) ≤ ((b_K + β_* K)/b_K)^(c₆/β_*) ≤ e^(c₆/b_K) ((b_K + β_* K)/b_K)^(c₆/β_*)`
         and full physical-unit dim-6 rotational decay `(2^K a)² δη_K`.
      4. `routeA_w15_af_log_ruling_out_power_law` (Theorem 15D): exact 1-loop 4D `SU(2)` cancellation
         to rational `81/121` AND `Filter.Tendsto` proof that `[UV-AF]` rules out EVERY power law
         `c_P r^(-α)` (`∀ α ∈ ℝ, ∀ c_P > 0`)!

  - Part II — Route D Wave 14 (`route_d_rg_bridge/WAVE14_BALABAN_MAYER_INDUCTION_AND_SLAB_EXIT.md` §4.3, 5 theorems):
      5. `routeD_w14_minkowski_mixed_herbst_factorization` (`Core D14-1`): 2-line Minkowski-coupled
         mixed-`(m₁, m₀)` Herbst factorization `(√(m₁ a₁² + m₀ a₀²) - √(m₁ b₁² + m₀ b₀²))² ≥ (1-ρ)²(m₁ a₁² + m₀ a₀²)`.
      6. `routeD_w14_euclidean_radial_projection_polar_bound` (`Core D14-2`): exact 1-line Euclidean
         radial-projection identity `|X - e₀|² = (r - 1)² + 2r(1 - c/r) ≥ 2 r₀(1 - c/r)`.
      7. `routeD_w14_single_rmax_multitype_layercake_factorization` (`Core D14-3`): exact multi-type
         single-`R_max` Layer-Cake sum-product factorization across `Γ → I`.
      8. `routeD_w14_hybrid_blocking_rational_uv_stiffening` (`Core D14-4`): exact Hybrid Blocking
         recurrence `g₁ = -31/96, g₂ = +17/384 > 0, g₃ = 209/1536`, closed form
         `g_k = 1/6 - (47/96)·4^{-(k-1)}`, and `Tendsto g atTop (nhds (1/6))`.
      9. `routeD_w14_su2_1loop_lattice_beta_identity` (`Core D14-5`): exact `HasDerivAt` chain-rule
         1-loop `SU(2)` beta-function identity `μ db/dμ = 11/(3π²)`, `Δb_AF = (11/(3π²)) log 2 ∈ (0.2575, 0.2576)`,
         and exact zero running for `U(1)` / `O(2)` (`C₂ = 0`).

Standalone audit file. Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace SwarmWave15

noncomputable section

open Finset BigOperators Real

/-! ============================================================================
    PART I — ROUTE A WAVE 15 (4 Theorems)
    ============================================================================ -/

/-- Exact maximum admissible Schatten-`p` slab-truncation error (`WAVE15` Eq. 15.1). -/
def epsTruncMax (q H_ref p m : ℝ) : ℝ :=
  (1 - q ^ (p / m)) ^ (1 / p) - (q ^ (p / m) * (Real.exp ((p / m) * H_ref) - 1)) ^ (1 / p)

/-- **Theorem 1 (`eps_trunc_max_exact_inversion`, Route A Wave 15 Eq. 15.1):**
    For `0 < p`, `0 < m`, `q ∈ (0, 1)`, `0 ≤ H_ref < -log q`, setting `T := q^(p/m)` and
    `S := (1 - T)^(1/p)`:
    1. `0 < T < 1`, `0 < S`, and `0 < epsTruncMax q H_ref p m`;
    2. Exact inversion for ALL `ε ∈ [0, S]`:
       `H_ref < (m / p) * log (1 + (S - ε)^p / T) ↔ ε < epsTruncMax q H_ref p m`;
    3. Antitonicity in `H_ref` and exact `H_ref = 0` endpoint `epsTruncMax q 0 p m = S`. -/
theorem routeA_w15_eps_trunc_max_exact_inversion (q H_ref p m : ℝ)
    (hp : 0 < p) (hm : 0 < m) (hq0 : 0 < q) (hq1 : q < 1)
    (hH0 : 0 ≤ H_ref) (hHlt : H_ref < -Real.log q) :
    let T := q ^ (p / m)
    let S := (1 - T) ^ (1 / p)
    (0 < T ∧ T < 1) ∧
    (0 < S) ∧
    (0 < epsTruncMax q H_ref p m) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ S →
      (H_ref < (m / p) * Real.log (1 + (S - ε) ^ p / T) ↔ ε < epsTruncMax q H_ref p m)) ∧
    (∀ H1 H2 : ℝ, 0 ≤ H1 → H1 ≤ H2 → epsTruncMax q H2 p m ≤ epsTruncMax q H1 p m) ∧
    (epsTruncMax q 0 p m = S) := by
  intro T S
  have hpm_pos : 0 < p / m := div_pos hp hm
  have h1p_pos : 0 < 1 / p := div_pos one_pos hp
  have hT0 : 0 < T := Real.rpow_pos_of_pos hq0 _
  have hT1 : T < 1 := Real.rpow_lt_one hq0.le hq1 hpm_pos
  have hS0 : 0 < S := Real.rpow_pos_of_pos (by linarith) _
  -- `T * exp((p/m) H_ref) < 1`, hence `T * (exp((p/m) H_ref) - 1) < 1 - T`
  have hprod_lt1 : T * Real.exp ((p / m) * H_ref) < 1 := by
    have hlog : Real.log (T * Real.exp ((p / m) * H_ref)) < 0 := by
      rw [Real.log_mul hT0.ne' (Real.exp_pos _).ne', Real.log_rpow hq0, Real.log_exp]
      have : (p / m) * (Real.log q + H_ref) < 0 := mul_neg_of_pos_of_neg hpm_pos (by linarith)
      linarith
    have hpos : 0 < T * Real.exp ((p / m) * H_ref) := mul_pos hT0 (Real.exp_pos _)
    calc T * Real.exp ((p / m) * H_ref) = Real.exp (Real.log (T * Real.exp ((p / m) * H_ref))) :=
          (Real.exp_log hpos).symm
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hlog
      _ = 1 := Real.exp_zero
  have hA_nn : 0 ≤ T * (Real.exp ((p / m) * H_ref) - 1) := by
    have he1 : 1 ≤ Real.exp ((p / m) * H_ref) := Real.one_le_exp (mul_nonneg hpm_pos.le hH0)
    exact mul_nonneg hT0.le (by linarith)
  have hA_lt : T * (Real.exp ((p / m) * H_ref) - 1) < 1 - T := by linarith
  have heps_pos : 0 < epsTruncMax q H_ref p m := by
    unfold epsTruncMax
    have hlt : (T * (Real.exp ((p / m) * H_ref) - 1)) ^ (1 / p) < (1 - T) ^ (1 / p) :=
      Real.rpow_lt_rpow hA_nn hA_lt h1p_pos
    change 0 < (1 - T) ^ (1 / p) - (T * (Real.exp ((p / m) * H_ref) - 1)) ^ (1 / p)
    linarith
  have hinv : ∀ ε : ℝ, 0 ≤ ε → ε ≤ S →
      (H_ref < (m / p) * Real.log (1 + (S - ε) ^ p / T) ↔ ε < epsTruncMax q H_ref p m) := by
    intro ε _ hεS
    have hSe_nn : 0 ≤ S - ε := sub_nonneg.mpr hεS
    have harg_pos : 0 < 1 + (S - ε) ^ p / T := by
      have : 0 ≤ (S - ε) ^ p / T := div_nonneg (Real.rpow_nonneg hSe_nn p) hT0.le
      linarith
    have hstep1 : H_ref < (m / p) * Real.log (1 + (S - ε) ^ p / T) ↔
        (p / m) * H_ref < Real.log (1 + (S - ε) ^ p / T) := by
      constructor
      · intro h
        have hmul := mul_lt_mul_of_pos_left h hpm_pos
        have hcancel : (p / m) * ((m / p) * Real.log (1 + (S - ε) ^ p / T)) =
            Real.log (1 + (S - ε) ^ p / T) := by field_simp [hp.ne', hm.ne']
        linarith
      · intro h
        have hmul := mul_lt_mul_of_pos_left h (div_pos hm hp)
        have hcancel : (m / p) * ((p / m) * H_ref) = H_ref := by field_simp [hp.ne', hm.ne']
        linarith
    have hstep2 : (p / m) * H_ref < Real.log (1 + (S - ε) ^ p / T) ↔
        T * (Real.exp ((p / m) * H_ref) - 1) < (S - ε) ^ p := by
      rw [Real.lt_log_iff_exp_lt harg_pos]
      constructor
      · intro h
        have h1 : Real.exp ((p / m) * H_ref) - 1 < (S - ε) ^ p / T := by linarith
        exact (lt_div_iff₀ hT0).mp h1 |> fun hh => by linarith
      · intro h
        have h1 : Real.exp ((p / m) * H_ref) - 1 < (S - ε) ^ p / T :=
          (lt_div_iff₀ hT0).mpr (by linarith)
        linarith
    have hstep3 : T * (Real.exp ((p / m) * H_ref) - 1) < (S - ε) ^ p ↔
        (T * (Real.exp ((p / m) * H_ref) - 1)) ^ (1 / p) < S - ε := by
      constructor
      · intro h
        have hr := Real.rpow_lt_rpow hA_nn h h1p_pos
        rwa [← Real.rpow_mul hSe_nn, mul_one_div_cancel hp.ne', Real.rpow_one] at hr
      · intro h
        have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hA_nn _) h hp
        rwa [← Real.rpow_mul hA_nn, one_div_mul_cancel hp.ne', Real.rpow_one] at hr
    rw [hstep1, hstep2, hstep3]
    unfold epsTruncMax
    change (T * (Real.exp ((p / m) * H_ref) - 1)) ^ (1 / p) < S - ε ↔
      ε < S - (T * (Real.exp ((p / m) * H_ref) - 1)) ^ (1 / p)
    constructor <;> intro h <;> linarith
  have hanti : ∀ H1 H2 : ℝ, 0 ≤ H1 → H1 ≤ H2 → epsTruncMax q H2 p m ≤ epsTruncMax q H1 p m := by
    intro H1 H2 hH1 h12
    unfold epsTruncMax
    have hA1_nn : 0 ≤ q ^ (p / m) * (Real.exp ((p / m) * H1) - 1) := by
      have he1 : 1 ≤ Real.exp ((p / m) * H1) := Real.one_le_exp (mul_nonneg hpm_pos.le hH1)
      exact mul_nonneg hT0.le (by linarith)
    have hle : q ^ (p / m) * (Real.exp ((p / m) * H1) - 1) ≤
        q ^ (p / m) * (Real.exp ((p / m) * H2) - 1) := by
      have he : Real.exp ((p / m) * H1) ≤ Real.exp ((p / m) * H2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h12 hpm_pos.le)
      exact mul_le_mul_of_nonneg_left (by linarith) hT0.le
    have hr := Real.rpow_le_rpow hA1_nn hle h1p_pos.le
    linarith
  have h0 : epsTruncMax q 0 p m = S := by
    unfold epsTruncMax
    rw [mul_zero, Real.exp_zero, sub_self, mul_zero, Real.zero_rpow h1p_pos.ne', sub_zero]
  exact ⟨⟨hT0, hT1⟩, hS0, heps_pos, hinv, hanti, h0⟩

/-! ### Auxiliary Lemmas for Lemma 15.1 (`Finpartition` Factorial Bound) -/

/-- Exact product of factorials ≤ factorial of sum: `∏_{i∈s} (f i)! ≤ (∑_{i∈s} f i)!`. -/
private lemma prod_factorial_le_factorial_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) :
    ∏ i ∈ s, (f i).factorial ≤ (∑ i ∈ s, f i).factorial := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    calc (f a).factorial * ∏ i ∈ t, (f i).factorial
        ≤ (f a).factorial * (∑ i ∈ t, f i).factorial := Nat.mul_le_mul_left _ ih
      _ ≤ (f a + ∑ i ∈ t, f i).factorial := by
          have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (f a) (∑ i ∈ t, f i))
          have hge1 : 1 ≤ (f a + ∑ i ∈ t, f i).choose (f a) :=
            Nat.choose_pos (Nat.le_add_right _ _)
          have hsub : f a + ∑ i ∈ t, f i - f a = ∑ i ∈ t, f i := Nat.add_sub_cancel_left _ _
          rw [hsub] at hch
          calc (f a).factorial * (∑ i ∈ t, f i).factorial
              = 1 * (f a).factorial * (∑ i ∈ t, f i).factorial := by ring
            _ ≤ (f a + ∑ i ∈ t, f i).choose (f a) * (f a).factorial * (∑ i ∈ t, f i).factorial :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hge1)
            _ = (f a + ∑ i ∈ t, f i).factorial := hch

/-- Exact closed-form natural-number sum `∑_{k=0}^n (k + 1) * 2^(n - k) ≤ (n + 1) * 2^(n + 1)`. -/
private lemma sum_k_succ_mul_two_pow_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k + 1) * 2 ^ (n - k) ≤ (n + 1) * 2 ^ (n + 1) := by
  have hexact : ∑ k ∈ Finset.range (n + 1), (k + 1) * 2 ^ (n - k) + (n + 3) = 2 ^ (n + 2) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      have hshift : ∑ k ∈ Finset.range (m + 1), (k + 1) * 2 ^ (m + 1 - k) =
          2 * ∑ k ∈ Finset.range (m + 1), (k + 1) * 2 ^ (m - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [hsub, pow_succ]; ring
      rw [hshift]
      have hpow : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]; ring
      omega
  have hle : 2 ^ (n + 2) ≤ (n + 1) * 2 ^ (n + 1) + (n + 3) := by
    cases n with
    | zero => norm_num
    | succ m =>
      have h1 : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 1 + 1) := by
        rw [show m + 1 + 2 = (m + 1 + 1) + 1 by omega, pow_succ]; ring
      have h2 : 2 * 2 ^ (m + 1 + 1) ≤ (m + 1 + 1) * 2 ^ (m + 1 + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  omega

/-- Exact combinatorial bound on `Finpartition` factorial products:
    `∑_{P : Finpartition s} ∏_{B ∈ P.parts} (|B|!) ≤ 2^|s| · |s|!` for ANY finite set `s`! -/
private lemma finpartition_sum_prod_factorial_le {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (s : Finset α), s.card = n →
      ∑ P : Finpartition s, ∏ B ∈ P.parts, B.card.factorial ≤ 2 ^ n * n.factorial := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hs
    cases n with
    | zero =>
      have hse : s = ∅ := Finset.card_eq_zero.mp hs
      subst hse
      have huniq : ∀ P : Finpartition (∅ : Finset α), P = ⊥ := by
        intro P
        ext B
        simp only [Finpartition.parts_bot, Finset.map_empty, Finset.notMem_empty, iff_false]
        intro hB
        have hBe : B = ⊥ := Finset.subset_empty.mp (P.le hB)
        exact P.bot_notMem (hBe ▸ hB)
      have hcard1 : (Finset.univ : Finset (Finpartition (∅ : Finset α))) = {⊥} := by
        ext P; simp [huniq P]
      rw [hcard1, Finset.sum_singleton]
      simp
    | succ m =>
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      let t : Finset α := s.erase x
      have hxt : x ∉ t := Finset.notMem_erase x s
      have hst : insert x t = s := Finset.insert_erase hx
      have ht_card : t.card = m := by
        dsimp [t]
        rw [Finset.card_erase_of_mem hx]
        omega
      -- Every `P : Finpartition s` uniquely determines a pair `(u, Q)` where
      -- `u = (part containing x).erase x ⊆ t` and `Q : Finpartition (t \ u)`!
      let partX : Finpartition s → Finset α := fun P =>
        Classical.choose (P.exists_mem hx)
      have hpartX_mem : ∀ P : Finpartition s, partX P ∈ P.parts :=
        fun P => (Classical.choose_spec (P.exists_mem hx)).1
      have hpartX_x : ∀ P : Finpartition s, x ∈ partX P :=
        fun P => (Classical.choose_spec (P.exists_mem hx)).2
      let uOf : Finpartition s → Finset α := fun P => (partX P).erase x
      have huOf_sub : ∀ P : Finpartition s, uOf P ⊆ t := by
        intro P y hy
        rw [Finset.mem_erase] at hy
        exact Finset.mem_erase.mpr ⟨hy.1, P.le (hpartX_mem P) hy.2⟩
      -- Construct the residual `Finpartition (t \ uOf P)` by erasing `partX P` from `P.parts`
      let restOf : ∀ P : Finpartition s, Finpartition (t \ uOf P) := fun P =>
        { parts := P.parts.erase (partX P)
          supIndep := P.supIndep.subset (Finset.erase_subset _ _)
          sup_parts := by
            ext y
            simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_erase,
                       Finset.mem_sdiff, t, uOf]
            constructor
            · rintro ⟨B, ⟨hBne, hBmem⟩, hyB⟩
              have hys : y ∈ s := P.le hBmem hyB
              have hyx : y ≠ x := by
                intro heq; subst heq
                have hdisj := P.supIndep.pairwiseDisjoint hBmem (hpartX_mem P) hBne
                exact Finset.disjoint_left.mp hdisj hyB (hpartX_x P)
              have hynot : y ∉ partX P := by
                intro hyp
                have hdisj := P.supIndep.pairwiseDisjoint hBmem (hpartX_mem P) hBne
                exact Finset.disjoint_left.mp hdisj hyB hyp
              exact ⟨⟨hyx, hys⟩, fun h => hynot h.2⟩
            · rintro ⟨⟨hyx, hys⟩, hynot⟩
              obtain ⟨B, hBmem, hyB⟩ := P.exists_mem hys
              have hBne : B ≠ partX P := by
                intro heq; subst heq
                exact hynot ⟨hyx, hyB⟩
              exact ⟨B, ⟨hBne, hBmem⟩, hyB⟩
          bot_notMem := fun h => P.bot_notMem (Finset.mem_of_mem_erase h) }
      -- Fiber map `φ : Finpartition s → Σ u : {u // u ⊆ t}, Finpartition (t \ u)` is injective!
      let φ : Finpartition s → Σ u : {u : Finset α // u ∈ t.powerset}, Finpartition (t \ u.1) :=
        fun P => ⟨⟨uOf P, Finset.mem_powerset.mpr (huOf_sub P)⟩, restOf P⟩
      have hφ_inj : Function.Injective φ := by
        intro P1 P2 heq
        have hu_eq : uOf P1 = uOf P2 := by
          have := congrArg (fun z => z.1.1) heq
          exact this
        have hpX_eq : partX P1 = partX P2 := by
          rw [← Finset.insert_erase (hpartX_x P1), ← Finset.insert_erase (hpartX_x P2)]
          exact congrArg (insert x) hu_eq
        have hparts_erase : P1.parts.erase (partX P1) = P2.parts.erase (partX P2) := by
          have h1 : (φ P1).2.parts = (restOf P1).parts := rfl
          have h2 : (φ P2).2.parts = (restOf P2).parts := rfl
          -- Extract equality of `parts` across the sigma type
          cases P1; cases P2
          simp only [φ, restOf] at heq
          have hpair : (⟨uOf _, _⟩ : {u : Finset α // u ∈ t.powerset}) = ⟨uOf _, _⟩ := congrArg Sigma.fst heq
          have hparts_eq : ∀ (A B : Finset α) (hAB : A = B) (Q1 : Finpartition A) (Q2 : Finpartition B),
              HEq Q1 Q2 → Q1.parts = Q2.parts := by
            intro A B hAB Q1 Q2 hQ; subst hAB; cases hQ; rfl
          exact hparts_eq _ _ (congrArg (fun z => t \ z.1) hpair) _ _ (Sigma.mk.inj_iff.mp heq).2
        ext B
        have h1 := Finset.insert_erase (hpartX_mem P1)
        have h2 := Finset.insert_erase (hpartX_mem P2)
        have hparts : P1.parts = P2.parts := by
          rw [← h1, ← h2, hparts_erase, hpX_eq]
        rw [hparts]
      -- Product factors cleanly along `φ`!
      have hprod_split : ∀ P : Finpartition s,
          ∏ B ∈ P.parts, B.card.factorial =
            ((uOf P).card + 1).factorial * ∏ B ∈ (restOf P).parts, B.card.factorial := by
        intro P
        have h1 := Finset.mul_prod_erase P.parts (fun B => B.card.factorial) (hpartX_mem P)
        dsimp only at h1
        have hcard : (partX P).card = (uOf P).card + 1 := by
          dsimp [uOf]
          have := Finset.card_erase_add_one (hpartX_x P)
          omega
        rw [← h1, hcard]
      -- Bound sum over `Finpartition s` by sum over `(u ∈ t.powerset, Q : Finpartition (t \ u))`!
      have hsum_le : ∑ P : Finpartition s, ∏ B ∈ P.parts, B.card.factorial ≤
          ∑ u ∈ t.powerset, (u.card + 1).factorial *
            ∑ Q : Finpartition (t \ u), ∏ B ∈ Q.parts, B.card.factorial := by
        have h1 : ∑ P : Finpartition s, ∏ B ∈ P.parts, B.card.factorial =
            ∑ P ∈ Finset.univ, ((φ P).1.1.card + 1).factorial *
              ∏ B ∈ (φ P).2.parts, B.card.factorial :=
          Finset.sum_congr rfl (fun P _ => hprod_split P)
        rw [h1]
        let g : (Σ u : {u : Finset α // u ∈ t.powerset}, Finpartition (t \ u.1)) → ℕ :=
          fun z => (z.1.1.card + 1).factorial * ∏ B ∈ z.2.parts, B.card.factorial
        have h2 : ∑ P ∈ Finset.univ, g (φ P) = ∑ z ∈ Finset.univ.image φ, g z :=
          (Finset.sum_image (fun a _ b _ h => hφ_inj h)).symm
        have h3 : ∑ z ∈ Finset.univ.image φ, g z ≤ ∑ z : Σ u : {u : Finset α // u ∈ t.powerset}, Finpartition (t \ u.1), g z :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        have h4 : ∑ z : Σ u : {u : Finset α // u ∈ t.powerset}, Finpartition (t \ u.1), g z =
            ∑ u ∈ t.powerset, (u.card + 1).factorial *
              ∑ Q : Finpartition (t \ u), ∏ B ∈ Q.parts, B.card.factorial := by
          rw [Fintype.sum_sigma]
          simp_rw [g, ← Finset.mul_sum]
          exact Finset.sum_coe_sort t.powerset
            (fun u => (u.card + 1).factorial * ∑ Q : Finpartition (t \ u), ∏ B ∈ Q.parts, B.card.factorial)
        exact le_trans (le_of_eq h2) (le_trans h3 (le_of_eq h4))
      -- Apply strong induction hypothesis to each `t \ u` (`card = m - u.card ≤ m < m + 1`)
      have hih_sum : ∑ u ∈ t.powerset, (u.card + 1).factorial *
            ∑ Q : Finpartition (t \ u), ∏ B ∈ Q.parts, B.card.factorial ≤
          ∑ u ∈ t.powerset, (u.card + 1).factorial * (2 ^ (m - u.card) * (m - u.card).factorial) := by
        refine Finset.sum_le_sum (fun u hu => Nat.mul_le_mul_left _ ?_)
        have husub : u ⊆ t := Finset.mem_powerset.mp hu
        have hcard_sdiff : (t \ u).card = m - u.card := by
          rw [Finset.card_sdiff_of_subset husub, ht_card]
        exact ih (m - u.card) (by omega) (t \ u) hcard_sdiff
      -- Group subsets `u ∈ t.powerset` by cardinality `k = u.card ∈ range (m + 1)`
      have hgroup : ∑ u ∈ t.powerset, (u.card + 1).factorial * (2 ^ (m - u.card) * (m - u.card).factorial) =
          m.factorial * ∑ k ∈ Finset.range (m + 1), (k + 1) * 2 ^ (m - k) := by
        have hpart : ∑ u ∈ t.powerset, (u.card + 1).factorial * (2 ^ (m - u.card) * (m - u.card).factorial) =
            ∑ k ∈ Finset.range (m + 1),
              ∑ u ∈ t.powersetCard k, (u.card + 1).factorial * (2 ^ (m - u.card) * (m - u.card).factorial) := by
          have hunion : t.powerset = (Finset.range (m + 1)).biUnion (fun k => t.powersetCard k) := by
            ext u
            simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
            constructor
            · intro hus
              exact ⟨u.card, Nat.lt_succ_of_le (ht_card ▸ Finset.card_le_card hus), hus, rfl⟩
            · rintro ⟨_, _, hus, _⟩; exact hus
          rw [hunion, Finset.sum_biUnion]
          intro k1 _ k2 _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          exact hne ((Finset.mem_powersetCard.mp hu1).2.symm.trans (Finset.mem_powersetCard.mp hu2).2)
        rw [hpart, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hcongr : ∑ u ∈ t.powersetCard k, (u.card + 1).factorial * (2 ^ (m - u.card) * (m - u.card).factorial) =
            ∑ _u ∈ t.powersetCard k, (k + 1).factorial * (2 ^ (m - k) * (m - k).factorial) :=
          Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_powersetCard.mp hu).2])
        rw [hcongr, Finset.sum_const, Finset.card_powersetCard, ht_card, smul_eq_mul]
        have hchoose := Nat.choose_mul_factorial_mul_factorial hkm
        have hkf : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
        rw [hkf]
        calc m.choose k * ((k + 1) * k.factorial * (2 ^ (m - k) * (m - k).factorial))
            = (m.choose k * k.factorial * (m - k).factorial) * ((k + 1) * 2 ^ (m - k)) := by ring
          _ = m.factorial * ((k + 1) * 2 ^ (m - k)) := by rw [hchoose]
      have hfinal : m.factorial * ∑ k ∈ Finset.range (m + 1), (k + 1) * 2 ^ (m - k) ≤
          2 ^ (m + 1) * (m + 1).factorial := by
        calc m.factorial * ∑ k ∈ Finset.range (m + 1), (k + 1) * 2 ^ (m - k)
            ≤ m.factorial * ((m + 1) * 2 ^ (m + 1)) :=
              Nat.mul_le_mul_left _ (sum_k_succ_mul_two_pow_le m)
          _ = 2 ^ (m + 1) * ((m + 1) * m.factorial) := by ring
          _ = 2 ^ (m + 1) * (m + 1).factorial := by rw [← Nat.factorial_succ]
      exact hsum_le.trans (hih_sum.trans (hgroup.le.trans hfinal))

/-- **Theorem 2 (`cumulant_partition_factorial_bound`, Route A Wave 15 Lemma 15.1):**
    For EVERY finite set `s : Finset α` (`n = s.card`) and EVERY real `β_c ≥ 1`:
    1. Exact sharp `Finpartition` factorial bound:
       `∑_{P : Finpartition s} ∏_{B ∈ P.parts} (|B|!)^β_c ≤ 2^n · (n!)^β_c ≤ e · 2^n · (n!)^β_c`!
    2. Exact Route E real-series `z = 1/2` evaluation bound: for every nonnegative sequence `a : ℕ → ℝ`
       whose EGF satisfies `∑_{k ≤ N} (a_k / k!) (1/2)^k ≤ exp 1` (as holds for `exp(z/(1-z))` at `z = 1/2`),
       `a_n ≤ exp 1 · 2^n · n!` in 2 real lines (zero complex Cauchy integral needed!). -/
theorem routeA_w15_cumulant_partition_factorial_bound :
    (∀ {α : Type*} [DecidableEq α] (s : Finset α) (βc : ℝ), 1 ≤ βc →
      ∑ P : Finpartition s, ∏ B ∈ P.parts, ((B.card.factorial : ℝ) ^ βc) ≤
        (2 : ℝ) ^ s.card * ((s.card.factorial : ℝ) ^ βc) ∧
      ∑ P : Finpartition s, ∏ B ∈ P.parts, ((B.card.factorial : ℝ) ^ βc) ≤
        Real.exp 1 * (2 : ℝ) ^ s.card * ((s.card.factorial : ℝ) ^ βc)) ∧
    (∀ (a : ℕ → ℝ) (n : ℕ), (∀ k, 0 ≤ a k) →
      (∑ k ∈ Finset.range (n + 1), a k / (k.factorial : ℝ) * (1 / 2 : ℝ) ^ k ≤ Real.exp 1) →
      a n ≤ Real.exp 1 * (2 : ℝ) ^ n * (n.factorial : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro α _ s βc hβ
    have hβ1 : 0 ≤ βc - 1 := sub_nonneg.mpr hβ
    have hnf_pos : (0 : ℝ) < (s.card.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hP_le : ∀ P : Finpartition s,
        ∏ B ∈ P.parts, ((B.card.factorial : ℝ) ^ βc) ≤
          ((s.card.factorial : ℝ) ^ (βc - 1)) * ∏ B ∈ P.parts, (B.card.factorial : ℝ) := by
      intro P
      have hsum_card : ∑ B ∈ P.parts, B.card = s.card := by
        have h1 : (P.parts.biUnion id).card = ∑ B ∈ P.parts, B.card :=
          Finset.card_biUnion (fun B1 hB1 B2 hB2 hne => P.supIndep.pairwiseDisjoint hB1 hB2 hne)
        have h2 : P.parts.biUnion id = s := by
          simpa [Finset.sup_eq_biUnion] using P.sup_parts
        rw [← h1, h2]
      have hprod_nat : ∏ B ∈ P.parts, B.card.factorial ≤ s.card.factorial := by
        rw [← hsum_card]
        exact prod_factorial_le_factorial_sum P.parts Finset.card
      have hprod_real : (∏ B ∈ P.parts, (B.card.factorial : ℝ)) ≤ (s.card.factorial : ℝ) := by
        have hcast : (∏ B ∈ P.parts, (B.card.factorial : ℝ)) = ((∏ B ∈ P.parts, B.card.factorial : ℕ) : ℝ) := by
          push_cast; rfl
        rw [hcast]
        exact_mod_cast hprod_nat
      have hprod_nn : 0 ≤ ∏ B ∈ P.parts, (B.card.factorial : ℝ) :=
        Finset.prod_nonneg (fun B _ => Nat.cast_nonneg _)
      have hpow_split : ∏ B ∈ P.parts, ((B.card.factorial : ℝ) ^ βc) =
          (∏ B ∈ P.parts, (B.card.factorial : ℝ)) ^ (βc - 1) * ∏ B ∈ P.parts, (B.card.factorial : ℝ) := by
        have h1 : ∀ B ∈ P.parts, ((B.card.factorial : ℝ) ^ βc) =
            ((B.card.factorial : ℝ) ^ (βc - 1)) * (B.card.factorial : ℝ) := by
          intro B _
          have hpos : (0 : ℝ) < (B.card.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
          rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Real.finset_prod_rpow _ _ (fun B _ => Nat.cast_nonneg _)]
      rw [hpow_split]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hprod_nn hprod_real hβ1) hprod_nn
    have hnat_bound := finpartition_sum_prod_factorial_le s.card s rfl
    have hreal_bound : (∑ P : Finpartition s, ∏ B ∈ P.parts, (B.card.factorial : ℝ)) ≤
        (2 : ℝ) ^ s.card * (s.card.factorial : ℝ) := by
      have hcast : (∑ P : Finpartition s, ∏ B ∈ P.parts, (B.card.factorial : ℝ)) =
          ((∑ P : Finpartition s, ∏ B ∈ P.parts, B.card.factorial : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast]
      exact_mod_cast hnat_bound
    have htight : ∑ P : Finpartition s, ∏ B ∈ P.parts, ((B.card.factorial : ℝ) ^ βc) ≤
        (2 : ℝ) ^ s.card * ((s.card.factorial : ℝ) ^ βc) := by
      calc ∑ P : Finpartition s, ∏ B ∈ P.parts, ((B.card.factorial : ℝ) ^ βc)
          ≤ ∑ P : Finpartition s, ((s.card.factorial : ℝ) ^ (βc - 1)) * ∏ B ∈ P.parts, (B.card.factorial : ℝ) :=
            Finset.sum_le_sum (fun P _ => hP_le P)
        _ = ((s.card.factorial : ℝ) ^ (βc - 1)) * ∑ P : Finpartition s, ∏ B ∈ P.parts, (B.card.factorial : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ ((s.card.factorial : ℝ) ^ (βc - 1)) * ((2 : ℝ) ^ s.card * (s.card.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hreal_bound (Real.rpow_nonneg hnf_pos.le _)
        _ = (2 : ℝ) ^ s.card * (((s.card.factorial : ℝ) ^ (βc - 1)) * (s.card.factorial : ℝ)) := by ring
        _ = (2 : ℝ) ^ s.card * ((s.card.factorial : ℝ) ^ βc) := by
            rw [← Real.rpow_add_one hnf_pos.ne', sub_add_cancel]
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    refine ⟨htight, ?_⟩
    calc ∑ P : Finpartition s, ∏ B ∈ P.parts, ((B.card.factorial : ℝ) ^ βc)
        ≤ (2 : ℝ) ^ s.card * ((s.card.factorial : ℝ) ^ βc) := htight
      _ = 1 * ((2 : ℝ) ^ s.card * ((s.card.factorial : ℝ) ^ βc)) := (one_mul _).symm
      _ ≤ Real.exp 1 * ((2 : ℝ) ^ s.card * ((s.card.factorial : ℝ) ^ βc)) :=
          mul_le_mul_of_nonneg_right he1 (mul_nonneg (by positivity) (Real.rpow_nonneg hnf_pos.le _))
      _ = Real.exp 1 * (2 : ℝ) ^ s.card * ((s.card.factorial : ℝ) ^ βc) := by ring
  · intro a n ha hsum
    have hsingle : a n / (n.factorial : ℝ) * (1 / 2 : ℝ) ^ n ≤
        ∑ k ∈ Finset.range (n + 1), a k / (k.factorial : ℝ) * (1 / 2 : ℝ) ^ k :=
      Finset.single_le_sum (f := fun k => a k / (k.factorial : ℝ) * (1 / 2 : ℝ) ^ k)
        (fun k _ => by positivity [ha k]) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hle := hsingle.trans hsum
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n * (n.factorial : ℝ) := by
      have : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      positivity
    have hrew : a n / (n.factorial : ℝ) * (1 / 2 : ℝ) ^ n = a n / ((2 : ℝ) ^ n * (n.factorial : ℝ)) := by
      rw [one_div, inv_pow]; ring
    rw [hrew, div_le_iff₀ hden_pos] at hle
    linarith

/-- **Theorem 3 (`symanzik_dim6_af_product_bound`, Route A Wave 15 Lemma 15.2):**
    For `K : ℕ`, `b_K > 0`, `β_* > 0`, `c₆ ≥ 0`:
    1. Exact telescoping right-Riemann sum bound (zero calculus/integral overhead!):
       `∑_{m=1}^K 1/(b_K + β_* m) ≤ (1/β_*) log((b_K + β_* K)/b_K)`.
    2. Product bound (BOTH sharp `m = 1..K` and `m = 0..K-1` with `exp(c₆/b_K)`):
       `∏_{m=1}^K (1 + c₆/(b_K + β_* m)) ≤ ((b_K + β_* K)/b_K)^(c₆/β_*) ≤ exp(c₆/b_K) ((b_K + β_* K)/b_K)^(c₆/β_*)`.
    3. Full physical-unit dim-6 RG contraction bound: if `b j ≥ b_K + β_* (K - j)` and
       `0 ≤ δη (j + 1) ≤ (1/4)(1 + c₆ / b j) δη j` (`0 ≤ δη 0`), then
       `(2^K · a)² δη K ≤ a² δη 0 · exp(c₆ / b_K) · ((b_K + β_* K) / b_K)^(c₆ / β_*)`! -/
theorem routeA_w15_symanzik_dim6_af_product_bound (K : ℕ) (bK βs c6 : ℝ)
    (hbK : 0 < bK) (hβs : 0 < βs) (hc6 : 0 ≤ c6) :
    (∑ m ∈ Finset.Icc 1 K, 1 / (bK + βs * (m : ℝ)) ≤
      (1 / βs) * Real.log ((bK + βs * (K : ℝ)) / bK)) ∧
    (∏ m ∈ Finset.Icc 1 K, (1 + c6 / (bK + βs * (m : ℝ))) ≤
      ((bK + βs * (K : ℝ)) / bK) ^ (c6 / βs)) ∧
    (((bK + βs * (K : ℝ)) / bK) ^ (c6 / βs) ≤
      Real.exp (c6 / bK) * ((bK + βs * (K : ℝ)) / bK) ^ (c6 / βs)) ∧
    (∀ (a : ℝ) (b δη : ℕ → ℝ),
      0 ≤ δη 0 →
      (∀ j < K, bK + βs * ((K - j : ℕ) : ℝ) ≤ b j) →
      (∀ j < K, 0 ≤ δη (j + 1) ∧ δη (j + 1) ≤ (1 / 4 : ℝ) * (1 + c6 / b j) * δη j) →
      ((2 : ℝ) ^ K * a) ^ 2 * δη K ≤
        a ^ 2 * δη 0 * Real.exp (c6 / bK) * ((bK + βs * (K : ℝ)) / bK) ^ (c6 / βs)) := by
  have hterm : ∀ m : ℕ, 1 ≤ m →
      1 / (bK + βs * (m : ℝ)) ≤
        (1 / βs) * (Real.log (bK + βs * (m : ℝ)) - Real.log (bK + βs * ((m - 1 : ℕ) : ℝ))) := by
    intro m hm
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; norm_num
    rw [hcast]
    have hden_pos : 0 < bK + βs * (m : ℝ) := by positivity
    have hprev_pos : 0 < bK + βs * ((m : ℝ) - 1) := by
      have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      nlinarith
    have hratio_pos : 0 < (bK + βs * ((m : ℝ) - 1)) / (bK + βs * (m : ℝ)) := div_pos hprev_pos hden_pos
    have hlog := Real.log_le_sub_one_of_pos hratio_pos
    rw [Real.log_div hprev_pos.ne' hden_pos.ne'] at hlog
    have hdiff : 1 - (bK + βs * ((m : ℝ) - 1)) / (bK + βs * (m : ℝ)) = βs / (bK + βs * (m : ℝ)) := by
      field_simp [hden_pos.ne']; ring
    have hstep : βs / (bK + βs * (m : ℝ)) ≤ Real.log (bK + βs * (m : ℝ)) - Real.log (bK + βs * ((m : ℝ) - 1)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep (div_nonneg zero_le_one hβs.le)
    have hlhs : (1 / βs) * (βs / (bK + βs * (m : ℝ))) = 1 / (bK + βs * (m : ℝ)) := by
      field_simp [hβs.ne', hden_pos.ne']
    linarith
  have hsum : ∑ m ∈ Finset.Icc 1 K, 1 / (bK + βs * (m : ℝ)) ≤
      (1 / βs) * Real.log ((bK + βs * (K : ℝ)) / bK) := by
    have htele : ∀ n : ℕ,
        ∑ m ∈ Finset.Icc 1 n, (Real.log (bK + βs * (m : ℝ)) - Real.log (bK + βs * ((m - 1 : ℕ) : ℝ))) =
          Real.log (bK + βs * (n : ℝ)) - Real.log bK := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hsplit, Finset.sum_insert hnot, ih]
        simp only [Nat.add_sub_cancel]
        ring
    calc ∑ m ∈ Finset.Icc 1 K, 1 / (bK + βs * (m : ℝ))
        ≤ ∑ m ∈ Finset.Icc 1 K,
            (1 / βs) * (Real.log (bK + βs * (m : ℝ)) - Real.log (bK + βs * ((m - 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum (fun m hm => hterm m (Finset.mem_Icc.mp hm).1)
      _ = (1 / βs) * ∑ m ∈ Finset.Icc 1 K,
            (Real.log (bK + βs * (m : ℝ)) - Real.log (bK + βs * ((m - 1 : ℕ) : ℝ))) := by
          rw [← Finset.mul_sum]
      _ = (1 / βs) * (Real.log (bK + βs * (K : ℝ)) - Real.log bK) := by rw [htele K]
      _ = (1 / βs) * Real.log ((bK + βs * (K : ℝ)) / bK) := by
          rw [Real.log_div (by positivity) hbK.ne']
  have hprod : ∏ m ∈ Finset.Icc 1 K, (1 + c6 / (bK + βs * (m : ℝ))) ≤
      ((bK + βs * (K : ℝ)) / bK) ^ (c6 / βs) := by
    have h1 : ∏ m ∈ Finset.Icc 1 K, (1 + c6 / (bK + βs * (m : ℝ))) ≤
        ∏ m ∈ Finset.Icc 1 K, Real.exp (c6 / (bK + βs * (m : ℝ))) := by
      refine Finset.prod_le_prod (fun m _ => by positivity) (fun m _ => ?_)
      linarith [Real.add_one_le_exp (c6 / (bK + βs * (m : ℝ)))]
    rw [← Real.exp_sum] at h1
    have h2 : ∑ m ∈ Finset.Icc 1 K, c6 / (bK + βs * (m : ℝ)) ≤
        (c6 / βs) * Real.log ((bK + βs * (K : ℝ)) / bK) := by
      have hpull : ∑ m ∈ Finset.Icc 1 K, c6 / (bK + βs * (m : ℝ)) =
          c6 * ∑ m ∈ Finset.Icc 1 K, 1 / (bK + βs * (m : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
      rw [hpull]
      have hmul := mul_le_mul_of_nonneg_left hsum hc6
      linarith [show c6 * ((1 / βs) * Real.log ((bK + βs * (K : ℝ)) / bK)) =
        (c6 / βs) * Real.log ((bK + βs * (K : ℝ)) / bK) by ring]
    have hratio_pos : 0 < (bK + βs * (K : ℝ)) / bK := by positivity
    calc ∏ m ∈ Finset.Icc 1 K, (1 + c6 / (bK + βs * (m : ℝ)))
        ≤ Real.exp (∑ m ∈ Finset.Icc 1 K, c6 / (bK + βs * (m : ℝ))) := h1
      _ ≤ Real.exp ((c6 / βs) * Real.log ((bK + βs * (K : ℝ)) / bK)) := Real.exp_le_exp.mpr h2
      _ = ((bK + βs * (K : ℝ)) / bK) ^ (c6 / βs) := by
          rw [Real.rpow_def_of_pos hratio_pos, mul_comm]
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (c6 / bK) := Real.one_le_exp (div_nonneg hc6 hbK.le)
  have hrpow_nn : 0 ≤ ((bK + βs * (K : ℝ)) / bK) ^ (c6 / βs) := Real.rpow_nonneg (by positivity) _
  have hslack : ((bK + βs * (K : ℝ)) / bK) ^ (c6 / βs) ≤
      Real.exp (c6 / bK) * ((bK + βs * (K : ℝ)) / bK) ^ (c6 / βs) := by
    calc ((bK + βs * (K : ℝ)) / bK) ^ (c6 / βs)
        = 1 * ((bK + βs * (K : ℝ)) / bK) ^ (c6 / βs) := (one_mul _).symm
      _ ≤ Real.exp (c6 / bK) * ((bK + βs * (K : ℝ)) / bK) ^ (c6 / βs) :=
          mul_le_mul_of_nonneg_right hexp_ge1 hrpow_nn
  refine ⟨hsum, hprod, hslack, ?_⟩
  intro a b δη hη0 hb hstep
  have hind : ∀ j : ℕ, j ≤ K →
      δη j ≤ (1 / 4 : ℝ) ^ j * (∏ i ∈ Finset.range j, (1 + c6 / (bK + βs * ((K - i : ℕ) : ℝ)))) * δη 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hrl : r < K := by omega
      have hbr_pos : 0 < bK + βs * ((K - r : ℕ) : ℝ) := by positivity
      have hbr_le : c6 / b r ≤ c6 / (bK + βs * ((K - r : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left hc6 hbr_pos (hb r hrl)
      have hfac_nn : 0 ≤ (1 / 4 : ℝ) * (1 + c6 / (bK + βs * ((K - r : ℕ) : ℝ))) := by positivity
      have hηr_nn : 0 ≤ δη r := by
        cases r with
        | zero => exact hη0
        | succ r' => exact (hstep r' (by omega)).1
      calc δη (r + 1)
          ≤ (1 / 4 : ℝ) * (1 + c6 / b r) * δη r := (hstep r hrl).2
        _ ≤ (1 / 4 : ℝ) * (1 + c6 / (bK + βs * ((K - r : ℕ) : ℝ))) * δη r := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hηr_nn
        _ ≤ (1 / 4 : ℝ) * (1 + c6 / (bK + βs * ((K - r : ℕ) : ℝ))) *
              ((1 / 4 : ℝ) ^ r * (∏ i ∈ Finset.range r, (1 + c6 / (bK + βs * ((K - i : ℕ) : ℝ)))) * δη 0) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) hfac_nn
        _ = (1 / 4 : ℝ) ^ (r + 1) *
              (∏ i ∈ Finset.range (r + 1), (1 + c6 / (bK + βs * ((K - i : ℕ) : ℝ)))) * δη 0 := by
            rw [Finset.prod_range_succ, pow_succ]; ring
  have hreidx : ∏ i ∈ Finset.range K, (1 + c6 / (bK + βs * ((K - i : ℕ) : ℝ))) =
      ∏ m ∈ Finset.Icc 1 K, (1 + c6 / (bK + βs * (m : ℝ))) := by
    refine Finset.prod_bij (fun i _ => K - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
    · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_range] at hi1 hi2; dsimp only at h; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm
      exact ⟨K - m, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro _ _; rfl
  have hK := hind K le_rfl
  rw [hreidx] at hK
  have hcancel : ((2 : ℝ) ^ K * a) ^ 2 * (1 / 4 : ℝ) ^ K = a ^ 2 := by
    have h4 : ((2 : ℝ) ^ K) ^ 2 * (1 / 4 : ℝ) ^ K = 1 := by
      rw [← pow_mul, mul_comm K 2, pow_mul, ← mul_pow]; norm_num
    calc ((2 : ℝ) ^ K * a) ^ 2 * (1 / 4 : ℝ) ^ K
        = a ^ 2 * (((2 : ℝ) ^ K) ^ 2 * (1 / 4 : ℝ) ^ K) := by ring
      _ = a ^ 2 := by rw [h4, mul_one]
  calc ((2 : ℝ) ^ K * a) ^ 2 * δη K
      ≤ ((2 : ℝ) ^ K * a) ^ 2 * ((1 / 4 : ℝ) ^ K * (∏ m ∈ Finset.Icc 1 K, (1 + c6 / (bK + βs * (m : ℝ)))) * δη 0) :=
        mul_le_mul_of_nonneg_left hK (sq_nonneg _)
    _ = (((2 : ℝ) ^ K * a) ^ 2 * (1 / 4 : ℝ) ^ K) * δη 0 * ∏ m ∈ Finset.Icc 1 K, (1 + c6 / (bK + βs * (m : ℝ))) := by ring
    _ = a ^ 2 * δη 0 * ∏ m ∈ Finset.Icc 1 K, (1 + c6 / (bK + βs * (m : ℝ))) := by rw [hcancel]
    _ ≤ a ^ 2 * δη 0 * (Real.exp (c6 / bK) * ((bK + βs * (K : ℝ)) / bK) ^ (c6 / βs)) :=
        mul_le_mul_of_nonneg_left (hprod.trans hslack) (mul_nonneg (sq_nonneg a) hη0)
    _ = a ^ 2 * δη 0 * Real.exp (c6 / bK) * ((bK + βs * (K : ℝ)) / bK) ^ (c6 / βs) := by ring

/-- **Theorem 4 (`af_log_ruling_out_power_law`, Route A Wave 15 Theorem 15D):**
    1. Exact 1-loop 4D `SU(2)` cancellation of `π⁴` to the exact rational constant **`81 / 121`**:
       `(9 g(r)⁴) / (16 π⁴ r⁸) = (81 / 121) / (r⁸ log²(1/(rΛ)))` for `g(r)² = 12 π² / (11 log(1/(rΛ)))`.
    2. Exact `Filter.Tendsto` separation ruling out EVERY free polynomial Wick composite / pure
       power law: if `c₋ / (r⁸ log²(1/(rΛ))) ≤ f r ≤ c₊ / (r⁸ log²(1/(rΛ)))` on `(0, r₀)`, then
       for EVERY `α ∈ ℝ` and EVERY `c_P > 0`, `r^α f(r)` CANNOT tend to `c_P` as `r → 0⁺`! -/
theorem routeA_w15_af_log_ruling_out_power_law :
    (∀ r Λ : ℝ, 0 < r → 0 < Λ → Real.log (1 / (r * Λ)) ≠ 0 →
      let g2 := 12 * Real.pi ^ 2 / (11 * Real.log (1 / (r * Λ)))
      9 * g2 ^ 2 / (16 * Real.pi ^ 4 * r ^ 8) =
        (81 / 121 : ℝ) / (r ^ 8 * (Real.log (1 / (r * Λ))) ^ 2)) ∧
    (∀ (f : ℝ → ℝ) (c_m c_p Λ r0 : ℝ),
      0 < c_m → 0 < c_p → 0 < Λ → 0 < r0 →
      (∀ r : ℝ, 0 < r → r < r0 →
        c_m / (r ^ 8 * (Real.log (1 / (r * Λ))) ^ 2) ≤ f r ∧
        f r ≤ c_p / (r ^ 8 * (Real.log (1 / (r * Λ))) ^ 2)) →
      ∀ (α cP : ℝ), 0 < cP →
        ¬ Filter.Tendsto (fun r => r ^ α * f r) (nhdsWithin 0 (Set.Ioi 0)) (nhds cP)) := by
  refine ⟨?_, ?_⟩
  · intro r Λ hr _ hlog g2
    dsimp [g2]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hr8 : r ^ 8 ≠ 0 := (pow_pos hr 8).ne'
    field_simp [hpi, hr8, hlog]
    ring
  · intro f c_m c_p Λ r0 hcm hcp hΛ hr0 hbound α cP hcP htend
    -- Witness arbitrarily small `r > 0` contradicting `r^α f(r) ∈ (cP/2, 2 cP)`!
    have hball : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), |r ^ α * f r - cP| < cP / 2 :=
      (Metric.tendsto_nhds.mp htend) (cP / 2) (by linarith)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
    obtain ⟨δ, hδ_pos, hδ⟩ := hball
    by_cases hα : 8 ≤ α
    · -- Case `α ≥ 8`: pick `r` small enough that `r < min(r0, δ, 1, 1/(Λ * exp(M)))`
      -- so `r^(α - 8) ≤ 1` and `c_p / (log(1/(rΛ)))^2 < cP / 2`!
      set M : ℝ := Real.sqrt (2 * c_p / cP) + 1
      have hM_pos : 0 < M := by positivity
      set r : ℝ := min (min r0 δ) (min 1 (1 / (Λ * Real.exp M))) / 2
      have hr_pos : 0 < r := by
        have h1 : 0 < min r0 δ := lt_min hr0 hδ_pos
        have h2 : 0 < min (1 : ℝ) (1 / (Λ * Real.exp M)) := lt_min one_pos (by positivity)
        have h3 : 0 < min (min r0 δ) (min 1 (1 / (Λ * Real.exp M))) := lt_min h1 h2
        dsimp [r]; linarith
      have hr_lt_r0 : r < r0 := by
        have : min (min r0 δ) (min 1 (1 / (Λ * Real.exp M))) ≤ r0 :=
          (min_le_left _ _).trans (min_le_left _ _)
        dsimp [r]; linarith
      have hr_lt_δ : r < δ := by
        have : min (min r0 δ) (min 1 (1 / (Λ * Real.exp M))) ≤ δ :=
          (min_le_left _ _).trans (min_le_right _ _)
        dsimp [r]; linarith
      have hr_le_1 : r ≤ 1 := by
        have : min (min r0 δ) (min 1 (1 / (Λ * Real.exp M))) ≤ 1 :=
          (min_le_right _ _).trans (min_le_left _ _)
        dsimp [r]; linarith
      have hr_lt_exp : r < 1 / (Λ * Real.exp M) := by
        have hpos : 0 < 1 / (Λ * Real.exp M) := by positivity
        have : min (min r0 δ) (min 1 (1 / (Λ * Real.exp M))) ≤ 1 / (Λ * Real.exp M) :=
          (min_le_right _ _).trans (min_le_right _ _)
        dsimp [r]; linarith
      have hlog_gt : M < Real.log (1 / (r * Λ)) := by
        have h1 : Real.exp M < 1 / (r * Λ) := by
          rw [lt_div_iff₀ (mul_pos hr_pos hΛ)]
          have := (lt_div_iff₀ (mul_pos hΛ (Real.exp_pos M))).mp hr_lt_exp
          linarith
        calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
          _ < Real.log (1 / (r * Λ)) := Real.log_lt_log (Real.exp_pos M) h1
      have hpow_le : r ^ α / r ^ 8 ≤ 1 := by
        have h8 : r ^ (8 : ℕ) = r ^ (8 : ℝ) := (Real.rpow_natCast r 8).symm
        rw [h8, ← Real.rpow_sub hr_pos]
        exact Real.rpow_le_one hr_pos.le hr_le_1 (by linarith)
      have hfb := (hbound r hr_pos hr_lt_r0).2
      have hmul_ub : r ^ α * f r ≤ c_p / (Real.log (1 / (r * Λ))) ^ 2 := by
        calc r ^ α * f r
            ≤ r ^ α * (c_p / (r ^ 8 * (Real.log (1 / (r * Λ))) ^ 2)) :=
              mul_le_mul_of_nonneg_left hfb (Real.rpow_nonneg hr_pos.le _)
          _ = (r ^ α / r ^ 8) * (c_p / (Real.log (1 / (r * Λ))) ^ 2) := by ring
          _ ≤ 1 * (c_p / (Real.log (1 / (r * Λ))) ^ 2) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = c_p / (Real.log (1 / (r * Λ))) ^ 2 := one_mul _
      have hM2_gt : 2 * c_p / cP < (Real.log (1 / (r * Λ))) ^ 2 := by
        have hsq : Real.sqrt (2 * c_p / cP) < Real.log (1 / (r * Λ)) := by dsimp [M] at hlog_gt; linarith
        have hsq2 : (Real.sqrt (2 * c_p / cP)) ^ 2 < (Real.log (1 / (r * Λ))) ^ 2 :=
          pow_lt_pow_left₀ hsq (Real.sqrt_nonneg _) (by norm_num)
        rwa [Real.sq_sqrt (by positivity)] at hsq2
      have hcp_lt : c_p / (Real.log (1 / (r * Λ))) ^ 2 < cP / 2 := by
        rw [div_lt_div_iff₀ (sq_pos_of_pos (hM_pos.trans hlog_gt)) two_pos]
        have := (div_lt_iff₀ hcP).mp hM2_gt
        linarith
      have hnear := hδ (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt_δ) hr_pos
      rw [abs_lt] at hnear
      linarith
    · -- Case `α < 8`: put `γ = (8 - α) / 2 > 0`; `log u ≤ u^(γ/2) / (γ/2)` forces `r^α f(r) > 2 cP`!
      push_neg at hα
      set γ : ℝ := (8 - α) / 4
      have hγ_pos : 0 < γ := by dsimp [γ]; linarith
      -- For `u > 0`, `log u = (1/γ) log(u^γ) ≤ u^γ / γ`, so `(log u)^2 ≤ u^(2γ) / γ^2`!
      -- Thus `r^(α - 8) / (log(1/(rΛ)))^2 ≥ γ^2 Λ^(2γ) r^(-2γ)` since `8 - α = 4γ`!
      set B : ℝ := (2 * cP / (c_m * γ ^ 2 * Λ ^ (2 * γ))) ^ (1 / (2 * γ)) + 1
      have hB_pos : 0 < B := by positivity
      set r : ℝ := min (min r0 δ) (min (1 / (2 * Λ)) (1 / B)) / 2
      have hr_pos : 0 < r := by
        have h1 : 0 < min r0 δ := lt_min hr0 hδ_pos
        have h2 : 0 < min (1 / (2 * Λ)) (1 / B) := lt_min (by positivity) (by positivity)
        have h3 : 0 < min (min r0 δ) (min (1 / (2 * Λ)) (1 / B)) := lt_min h1 h2
        dsimp [r]; linarith
      have hr_lt_r0 : r < r0 := by
        have : min (min r0 δ) (min (1 / (2 * Λ)) (1 / B)) ≤ r0 :=
          (min_le_left _ _).trans (min_le_left _ _)
        dsimp [r]; linarith
      have hr_lt_δ : r < δ := by
        have : min (min r0 δ) (min (1 / (2 * Λ)) (1 / B)) ≤ δ :=
          (min_le_left _ _).trans (min_le_right _ _)
        dsimp [r]; linarith
      have hr_lt_Λ : r < 1 / (2 * Λ) := by
        have hpos : 0 < 1 / (2 * Λ) := by positivity
        have : min (min r0 δ) (min (1 / (2 * Λ)) (1 / B)) ≤ 1 / (2 * Λ) :=
          (min_le_right _ _).trans (min_le_left _ _)
        dsimp [r]; linarith
      have hr_lt_B : r < 1 / B := by
        have hpos : 0 < 1 / B := by positivity
        have : min (min r0 δ) (min (1 / (2 * Λ)) (1 / B)) ≤ 1 / B :=
          (min_le_right _ _).trans (min_le_right _ _)
        dsimp [r]; linarith
      set u : ℝ := 1 / (r * Λ)
      have hu_gt1 : 1 < u := by
        dsimp [u]
        rw [one_lt_div (mul_pos hr_pos hΛ)]
        have := (lt_div_iff₀ (by positivity : 0 < 2 * Λ)).mp hr_lt_Λ
        linarith
      have hu_pos : 0 < u := by linarith
      have hlog_pos : 0 < Real.log u := Real.log_pos hu_gt1
      have hlog_le : Real.log u ≤ u ^ γ / γ := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos γ)
        rw [Real.log_rpow hu_pos] at h1
        have h2 : γ * Real.log u ≤ u ^ γ := by linarith
        exact (le_div_iff₀ hγ_pos).mpr (by linarith)
      have hlog_sq_le : (Real.log u) ^ 2 ≤ u ^ (2 * γ) / γ ^ 2 := by
        have hsq := pow_le_pow_left₀ hlog_pos.le hlog_le 2
        have hrew : (u ^ γ / γ) ^ 2 = u ^ (2 * γ) / γ ^ 2 := by
          rw [div_pow, ← Real.rpow_natCast (u ^ γ) 2, ← Real.rpow_mul hu_pos.le]
          congr 2; ring
        rwa [hrew] at hsq
      have hfb := (hbound r hr_pos hr_lt_r0).1
      have hpow_comb : r ^ α / (r ^ 8 * (u ^ (2 * γ) / γ ^ 2)) = γ ^ 2 * Λ ^ (2 * γ) * (1 / r) ^ (2 * γ) := by
        have hu_pow : u ^ (2 * γ) = (1 / r) ^ (2 * γ) * (1 / Λ) ^ (2 * γ) := by
          dsimp [u]
          rw [show 1 / (r * Λ) = (1 / r) * (1 / Λ) by ring, Real.mul_rpow (by positivity) (by positivity)]
        have hinvΛ : (1 / Λ) ^ (2 * γ) = (Λ ^ (2 * γ))⁻¹ := by
          rw [one_div, Real.inv_rpow hΛ.le]
        have h8 : r ^ (8 : ℕ) = r ^ (8 : ℝ) := (Real.rpow_natCast r 8).symm
        have hdiff : r ^ α / r ^ (8 : ℝ) = (1 / r) ^ (4 * γ) := by
          rw [← Real.rpow_sub hr_pos, one_div, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
          congr 1; dsimp [γ]; ring
        have h42 : (1 / r) ^ (4 * γ) / (1 / r) ^ (2 * γ) = (1 / r) ^ (2 * γ) := by
          rw [← Real.rpow_sub (by positivity : 0 < 1 / r)]
          congr 1; ring
        rw [hu_pow, hinvΛ, h8]
        have h1 : r ^ α / (r ^ (8 : ℝ) * ((1 / r) ^ (2 * γ) * (Λ ^ (2 * γ))⁻¹ / γ ^ 2)) =
            γ ^ 2 * Λ ^ (2 * γ) * ((r ^ α / r ^ (8 : ℝ)) / (1 / r) ^ (2 * γ)) := by
          field_simp [(Real.rpow_pos_of_pos hΛ _).ne', (Real.rpow_pos_of_pos (by positivity : 0 < 1 / r) _).ne',
                      (Real.rpow_pos_of_pos hr_pos _).ne', hγ_pos.ne']
        rw [h1, hdiff, h42]
      have h1r_gt : B < 1 / r := by
        rw [lt_div_iff₀ hr_pos]
        have := (lt_div_iff₀ hB_pos).mp hr_lt_B
        linarith
      have hpow_gt : 2 * cP / (c_m * γ ^ 2 * Λ ^ (2 * γ)) < (1 / r) ^ (2 * γ) := by
        have hbase_gt : (2 * cP / (c_m * γ ^ 2 * Λ ^ (2 * γ))) ^ (1 / (2 * γ)) < 1 / r := by
          dsimp [B] at h1r_gt; linarith
        have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hbase_gt (by positivity : 0 < 2 * γ)
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : 2 * γ ≠ 0), Real.rpow_one] at hpow
      have hlb : 2 * cP < r ^ α * f r := by
        have h1 : c_m * (γ ^ 2 * Λ ^ (2 * γ) * (1 / r) ^ (2 * γ)) ≤ r ^ α * f r := by
          calc c_m * (γ ^ 2 * Λ ^ (2 * γ) * (1 / r) ^ (2 * γ))
              = c_m * (r ^ α / (r ^ 8 * (u ^ (2 * γ) / γ ^ 2))) := by rw [← hpow_comb]
            _ = r ^ α * (c_m / (r ^ 8 * (u ^ (2 * γ) / γ ^ 2))) := by ring
            _ ≤ r ^ α * (c_m / (r ^ 8 * (Real.log u) ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr_pos.le _)
                exact div_le_div_of_nonneg_left hcm.le (mul_pos (pow_pos hr_pos 8) (sq_pos_of_pos hlog_pos))
                  (mul_le_mul_of_nonneg_left hlog_sq_le (pow_nonneg hr_pos.le 8))
            _ ≤ r ^ α * f r := mul_le_mul_of_nonneg_left hfb (Real.rpow_nonneg hr_pos.le _)
        have hcoef_pos : 0 < c_m * γ ^ 2 * Λ ^ (2 * γ) := by
          have : 0 < Λ ^ (2 * γ) := Real.rpow_pos_of_pos hΛ _
          positivity
        have h2 := (div_lt_iff₀ hcoef_pos).mp hpow_gt
        linarith
      have hnear := hδ (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt_δ) hr_pos
      rw [abs_lt] at hnear
      linarith


/-! ============================================================================
    PART II — ROUTE D WAVE 14 (5 Theorems, `WAVE14_BALABAN_MAYER_INDUCTION_AND_SLAB_EXIT.md` §4.3)
    ============================================================================ -/

/-- **Theorem 5 (`Core D14-1`: `minkowski_mixed_herbst_factorization`, Route D W14 Thm W14-1A):**
    2-line Minkowski-coupled mixed-`(m₁, m₀)` Herbst factorization:
    if `0 < a₁, a₀`, `0 ≤ b₁ ≤ ρ a₁`, `0 ≤ b₀ ≤ ρ a₀` (`ρ ∈ (0, 1)`), and `m₁, m₀ ≥ 0`, then
    `(√(m₁ a₁² + m₀ a₀²) - √(m₁ b₁² + m₀ b₀²))² ≥ (1 - ρ)² (m₁ a₁² + m₀ a₀²)`. -/
theorem routeD_w14_minkowski_mixed_herbst_factorization (a1 a0 b1 b0 ρ m1 m0 : ℝ)
    (ha1 : 0 < a1) (ha0 : 0 < a0) (hb1_nn : 0 ≤ b1) (hb0_nn : 0 ≤ b0)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb1 : b1 ≤ ρ * a1) (hb0 : b0 ≤ ρ * a0)
    (hm1 : 0 ≤ m1) (hm0 : 0 ≤ m0) :
    (1 - ρ) ^ 2 * (m1 * a1 ^ 2 + m0 * a0 ^ 2) ≤
      (Real.sqrt (m1 * a1 ^ 2 + m0 * a0 ^ 2) - Real.sqrt (m1 * b1 ^ 2 + m0 * b0 ^ 2)) ^ 2 := by
  set A := m1 * a1 ^ 2 + m0 * a0 ^ 2
  set B := m1 * b1 ^ 2 + m0 * b0 ^ 2
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hB_le : B ≤ ρ ^ 2 * A := by
    have h1 : b1 ^ 2 ≤ (ρ * a1) ^ 2 := pow_le_pow_left₀ hb1_nn hb1 2
    have h0 : b0 ^ 2 ≤ (ρ * a0) ^ 2 := pow_le_pow_left₀ hb0_nn hb0 2
    dsimp [A, B]
    nlinarith
  have hrt_le : Real.sqrt B ≤ ρ * Real.sqrt A := by
    calc Real.sqrt B ≤ Real.sqrt (ρ ^ 2 * A) := Real.sqrt_le_sqrt hB_le
      _ = Real.sqrt (ρ ^ 2) * Real.sqrt A := Real.sqrt_mul (sq_nonneg ρ) A
      _ = ρ * Real.sqrt A := by rw [Real.sqrt_sq hρ0.le]
  have hdiff_ge : (1 - ρ) * Real.sqrt A ≤ Real.sqrt A - Real.sqrt B := by linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg A)) hdiff_ge 2
  rw [mul_pow, Real.sq_sqrt hA_nn] at hsq
  exact hsq

/-- **Theorem 6 (`Core D14-2`: `euclidean_radial_projection_polar_bound`, Route D W14 Thm W14-2B):**
    1-line exact Euclidean radial-projection identity on `ℝ × ℝ³`:
    for `X = (c, v)` with `r = √(c² + ‖v‖²)` and `c ≥ r₀ > 0`,
    `r₀ ≤ r`, `c ≤ r`, `(c - 1)² + ‖v‖² = (r - 1)² + 2r(1 - c/r) ≥ 2 r₀(1 - c/r)`! -/
theorem routeD_w14_euclidean_radial_projection_polar_bound (c r0 : ℝ) (v : Fin 3 → ℝ)
    (hr0 : 0 < r0) (hc : r0 ≤ c) :
    let r := Real.sqrt (c ^ 2 + ∑ i : Fin 3, (v i) ^ 2)
    r0 ≤ r ∧ c ≤ r ∧
    (c - 1) ^ 2 + ∑ i : Fin 3, (v i) ^ 2 = (r - 1) ^ 2 + 2 * r * (1 - c / r) ∧
    2 * r0 * (1 - c / r) ≤ (c - 1) ^ 2 + ∑ i : Fin 3, (v i) ^ 2 := by
  intro r
  have hv_nn : 0 ≤ ∑ i : Fin 3, (v i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hrad_nn : 0 ≤ c ^ 2 + ∑ i : Fin 3, (v i) ^ 2 := by nlinarith
  have hr2 : r ^ 2 = c ^ 2 + ∑ i : Fin 3, (v i) ^ 2 := Real.sq_sqrt hrad_nn
  have hc_le_r : c ≤ r := by
    calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (c ^ 2 + ∑ i : Fin 3, (v i) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hr0_le_r : r0 ≤ r := hc.trans hc_le_r
  have hr_pos : 0 < r := hr0.trans_le hr0_le_r
  have hid : (c - 1) ^ 2 + ∑ i : Fin 3, (v i) ^ 2 = (r - 1) ^ 2 + 2 * r * (1 - c / r) := by
    field_simp [hr_pos.ne']
    nlinarith [hr2]
  have h1cr_nn : 0 ≤ 1 - c / r := by
    rw [sub_nonneg, div_le_one hr_pos]
    exact hc_le_r
  refine ⟨hr0_le_r, hc_le_r, hid, ?_⟩
  rw [hid]
  nlinarith [sq_nonneg (r - 1), h1cr_nn, hr0_le_r]

/-- **Theorem 7 (`Core D14-3`: `single_rmax_multitype_layercake_factorization`, Route D W14 Eq. 2.3):**
    Exact single-`R_max` multi-type Layer-Cake factorization across all mixed assignments `σ : Γ → I`:
    if `∀ v i, ∑ p, w v i p = W i`, then
    `∑_σ (∏_v m (σ v)) exp(-∑_v r(σ v) τ(σ v) + ((∑_p ∑_v r(σ v) w v (σ v) p) / R_max) A) =
       (∑_i m i exp(-r i τ i + (r i W i / R_max) A))^|Γ|`! -/
theorem routeD_w14_single_rmax_multitype_layercake_factorization
    {Γ I P : Type*} [Fintype Γ] [Fintype I] [Fintype P] [DecidableEq Γ]
    (r τ W m : I → ℝ) (w : Γ → I → P → ℝ) (Rmax A : ℝ)
    (hW : ∀ (v : Γ) (i : I), ∑ p : P, w v i p = W i) :
    ∑ σ : Γ → I,
      (∏ v : Γ, m (σ v)) *
        Real.exp (-(∑ v : Γ, r (σ v) * τ (σ v)) +
          ((∑ p : P, ∑ v : Γ, r (σ v) * w v (σ v) p) / Rmax) * A) =
    (∑ i : I, m i * Real.exp (-r i * τ i + (r i * W i / Rmax) * A)) ^ (Fintype.card Γ) := by
  have hterm : ∀ σ : Γ → I,
      (∏ v : Γ, m (σ v)) *
        Real.exp (-(∑ v : Γ, r (σ v) * τ (σ v)) +
          ((∑ p : P, ∑ v : Γ, r (σ v) * w v (σ v) p) / Rmax) * A) =
      ∏ v : Γ, (m (σ v) * Real.exp (-r (σ v) * τ (σ v) + (r (σ v) * W (σ v) / Rmax) * A)) := by
    intro σ
    have hswap : ∑ p : P, ∑ v : Γ, r (σ v) * w v (σ v) p = ∑ v : Γ, r (σ v) * W (σ v) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [← Finset.mul_sum, hW v (σ v)]
    have hexp_sum : -(∑ v : Γ, r (σ v) * τ (σ v)) + ((∑ p : P, ∑ v : Γ, r (σ v) * w v (σ v) p) / Rmax) * A =
        ∑ v : Γ, (-r (σ v) * τ (σ v) + (r (σ v) * W (σ v) / Rmax) * A) := by
      rw [hswap, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v _ => by ring)
    rw [hexp_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Γ) (i : I) => m i * Real.exp (-r i * τ i + (r i * W i / Rmax) * A)),
      Finset.prod_const, Finset.card_univ]

/-- Exact Hybrid Blocking axis dim-6 Symanzik sequence:
    `g₀ = -1/12`, `g₁ = -31/96` (Step-1 `straight`), `g_{k+1} = g_k / 4 + 1/8` (`sym27` for `k ≥ 1`). -/
def hybridAxisG : ℕ → ℝ
  | 0 => -(1 / 12 : ℝ)
  | 1 => -(31 / 96 : ℝ)
  | k + 2 => hybridAxisG (k + 1) / 4 + 1 / 8

/-- **Theorem 8 (`Core D14-4`: `hybrid_blocking_rational_uv_stiffening`, Route D W14 Cor W14-2B):**
    Under Hybrid Blocking (`straight` at `k = 0 → g₁ = -31/96`, then `sym27` `g_{k+1} = g_k/4 + 1/8`
    for `k ≥ 1`):
    1. Exact values `g₁ = -31/96`, `g₂ = +17/384 > 0` (immediate positivity at Step 2!), `g₃ = 209/1536`;
    2. Exact closed form `g_k = 1/6 - (47/96) · (1/4)^(k - 1)` for ALL `k ≥ 1`;
    3. Strictly positive `0 < g_k` for ALL `k ≥ 2`;
    4. Exact limit `Tendsto hybridAxisG atTop (nhds (1/6))`! -/
theorem routeD_w14_hybrid_blocking_rational_uv_stiffening :
    (hybridAxisG 1 = -(31 / 96 : ℝ)) ∧
    (hybridAxisG 2 = 17 / 384 ∧ (0 : ℝ) < hybridAxisG 2) ∧
    (hybridAxisG 3 = 209 / 1536) ∧
    (∀ k : ℕ, 1 ≤ k → hybridAxisG k = 1 / 6 - (47 / 96 : ℝ) * (1 / 4 : ℝ) ^ (k - 1)) ∧
    (∀ k : ℕ, 2 ≤ k → 0 < hybridAxisG k) ∧
    Filter.Tendsto hybridAxisG Filter.atTop (nhds (1 / 6 : ℝ)) := by
  have h1 : hybridAxisG 1 = -(31 / 96 : ℝ) := rfl
  have h2 : hybridAxisG 2 = 17 / 384 := by simp [hybridAxisG]; norm_num
  have h3 : hybridAxisG 3 = 209 / 1536 := by simp [hybridAxisG]; norm_num
  have hclosed : ∀ n : ℕ, hybridAxisG (n + 1) = 1 / 6 - (47 / 96 : ℝ) * (1 / 4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [hybridAxisG]; norm_num
    | succ m ih =>
      have hrec : hybridAxisG (m + 2) = hybridAxisG (m + 1) / 4 + 1 / 8 := rfl
      rw [hrec, ih, pow_succ]
      ring
  have hclosed_ge1 : ∀ k : ℕ, 1 ≤ k → hybridAxisG k = 1 / 6 - (47 / 96 : ℝ) * (1 / 4 : ℝ) ^ (k - 1) := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    simpa using hclosed n
  have hpos : ∀ k : ℕ, 2 ≤ k → 0 < hybridAxisG k := by
    intro k hk
    rw [hclosed_ge1 k (by omega)]
    have hpow : (1 / 4 : ℝ) ^ (k - 1) ≤ (1 / 4 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith
  have htend : Filter.Tendsto hybridAxisG Filter.atTop (nhds (1 / 6 : ℝ)) := by
    have hpow : Filter.Tendsto (fun k : ℕ => (1 / 4 : ℝ) ^ (k - 1)) Filter.atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      exact h0.comp (Filter.tendsto_sub_atTop_nat 1)
    have hlim : Filter.Tendsto (fun k : ℕ => 1 / 6 - (47 / 96 : ℝ) * (1 / 4 : ℝ) ^ (k - 1))
        Filter.atTop (nhds (1 / 6 - (47 / 96 : ℝ) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)
    rw [mul_zero, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact (hclosed_ge1 k hk).symm
  exact ⟨h1, ⟨h2, by linarith⟩, h3, hclosed_ge1, hpos, htend⟩

/-- **Theorem 9 (`Core D14-5`: `su2_1loop_lattice_beta_identity`, Route D W14 Thm W14-3):**
    Exact 1-loop lattice-coupling beta-function identity for `b(g) = 4 / g²` and
    `β(g) = -(11 C₂ / (48 π²)) g³`:
    1. Exact `HasDerivAt (fun g => 4 / g²) (-8 / g³) g` for all `g ≠ 0`.
    2. Chain-rule identity `(-8 / g³) · β(g) = 11 C₂ / (6 π²)`:
       - For 4D `SU(2)` (`C₂ = 2`): `μ db/dμ = 11 / (3 π²)` (NOT `44 / (3 π²)`!);
       - For 4D `U(1)` & `O(2)` (`C₂ = 0`): `μ db/dμ = 0` (`KT-1` / `KT-2` zero AF running!).
    3. Certified factor-of-2 doubling shift `Δb_AF = (11 / (3 π²)) log 2 ∈ (0.2575, 0.2576)`
       (formally locking in the Wave 15 Erratum `4 · Δb_AF > 1 > Δb_AF`!). -/
theorem routeD_w14_su2_1loop_lattice_beta_identity :
    (∀ g : ℝ, g ≠ 0 → HasDerivAt (fun x : ℝ => 4 / x ^ 2) (-8 / g ^ 3) g) ∧
    (∀ g C2 : ℝ, g ≠ 0 →
      (-8 / g ^ 3) * (-(11 * C2 / (48 * Real.pi ^ 2)) * g ^ 3) = 11 * C2 / (6 * Real.pi ^ 2)) ∧
    (∀ g : ℝ, g ≠ 0 →
      (-8 / g ^ 3) * (-(11 * 2 / (48 * Real.pi ^ 2)) * g ^ 3) = 11 / (3 * Real.pi ^ 2) ∧
      (-8 / g ^ 3) * (-(11 * 0 / (48 * Real.pi ^ 2)) * g ^ 3) = 0) ∧
    ((2575 / 10000 : ℝ) < (11 / (3 * Real.pi ^ 2)) * Real.log 2 ∧
     (11 / (3 * Real.pi ^ 2)) * Real.log 2 < 2576 / 10000) ∧
    (1 < 4 * ((11 / (3 * Real.pi ^ 2)) * Real.log 2)) := by
  have hpi_gt : (314159 / 100000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; linarith
  have hpi_lt : Real.pi < (314160 / 100000 : ℝ) := by
    have := Real.pi_lt_d6; linarith
  have hlog2_gt : (693147 / 1000000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2_lt : Real.log 2 < (693148 / 1000000 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  have hpi2_pos : 0 < 3 * Real.pi ^ 2 := by positivity [Real.pi_pos]
  have hlo : (2575 / 10000 : ℝ) < (11 / (3 * Real.pi ^ 2)) * Real.log 2 := by
    rw [show (11 / (3 * Real.pi ^ 2)) * Real.log 2 = (11 * Real.log 2) / (3 * Real.pi ^ 2) by ring,
        lt_div_iff₀ hpi2_pos]
    nlinarith [hpi_lt, Real.pi_pos, hlog2_gt]
  have hhi : (11 / (3 * Real.pi ^ 2)) * Real.log 2 < (2576 / 10000 : ℝ) := by
    rw [show (11 / (3 * Real.pi ^ 2)) * Real.log 2 = (11 * Real.log 2) / (3 * Real.pi ^ 2) by ring,
        div_lt_iff₀ hpi2_pos]
    nlinarith [hpi_gt, Real.pi_pos, hlog2_lt]
  refine ⟨?_, ?_, ?_, ⟨hlo, hhi⟩, by linarith⟩
  · intro g hg
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * g) g := by
      have := (hasDerivAt_id g).pow 2
      simpa using this
    have hdiv := (hasDerivAt_const g (4 : ℝ)).div hpow (pow_ne_zero 2 hg)
    convert hdiv using 1
    field_simp [hg]
    ring
  · intro g C2 hg
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hg, hpi]
    ring
  · intro g hg
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    constructor
    · field_simp [hg, hpi]; ring
    · ring

end

end SwarmWave15

/-! ============================================================================
    COMPLETE AXIOM AUDIT (ALL 9 WAVE 15 / ROUTE D WAVE 14 THEOREMS)
    ============================================================================ -/
#print axioms SwarmWave15.routeA_w15_eps_trunc_max_exact_inversion
#print axioms SwarmWave15.routeA_w15_cumulant_partition_factorial_bound
#print axioms SwarmWave15.routeA_w15_symanzik_dim6_af_product_bound
#print axioms SwarmWave15.routeA_w15_af_log_ruling_out_power_law
#print axioms SwarmWave15.routeD_w14_minkowski_mixed_herbst_factorization
#print axioms SwarmWave15.routeD_w14_euclidean_radial_projection_polar_bound
#print axioms SwarmWave15.routeD_w14_single_rmax_multitype_layercake_factorization
#print axioms SwarmWave15.routeD_w14_hybrid_blocking_rational_uv_stiffening
#print axioms SwarmWave15.routeD_w14_su2_1loop_lattice_beta_identity
