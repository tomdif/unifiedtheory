import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Swarm Wave 18 — Formal Lean 4.28.0 Certification of Route D Wave 17 & Wave 18 UV-Stability Cores (`8 / 8`)

Strictly standalone, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
Every theorem is audited via `#print axioms` to depend ONLY on `[propext, Classical.choice, Quot.sound]`.

## Part I — Route D Wave 17 (`4 / 4`, cleared in `AUDIT_WAVE17D_20C_AND_OPENAI_SLICE_PACK.md`)
1. `routeD_w17_schur_trace_scalar_chord_bound` (`D17-1`):
   Sharp chordal log bound `0 ≤ t ≤ -log(1 - t) ≤ (log(c₊/c₋) / (1 - c₋/c₊)) * t` on `[0, 1 - c₋/c₊]`.
2. `routeD_w17_z4_manhattan_boundary_area_law` (`D17-2`):
   Exact 1D double-sided exponential series `∑_{n ∈ ℤ} e^{-2ρ|n|} = (1 + e^{-2ρ})/(1 - e^{-2ρ}) = cosh ρ / sinh ρ`
   AND full 4D `ℤ⁴` exponential Manhattan boundary area law
   `∑_{x ∈ Λ, y ∈ Y} e^{-2ρ ‖x - y‖₁} ≤ e^{-2ρ} (cosh ρ / sinh ρ)⁸ |∂_edge Λ|` for EVERY finite disjoint `Λ, Y ⊂ ℤ⁴`!
3. `routeD_w17_kyfan_rank_tail_logdet_split` (`D17-3`, with Route E's precision fix):
   Unordered Ky Fan / Weyl rank-tail log-det split for ANY `λ : Fin n → ℝ` with `λ_i ∈ [0, 1 - c₋/c₊]`
   and ANY subset `S ⊆ Fin n` of size `|S| ≤ r₀` (no monotonicity assumption required!).
4. `routeD_w17_su2_tr_F3_zero_and_triple_nonzero` (`D17-4`):
   Exact `su(2)` Pauli-matrix trace identities `Tr(M(v₁)³) = 0` and
   `Tr(M(v₁)[M(v₂), M(v₃)]) = 4 v₁ · (v₂ × v₃)` with explicit nonzero witness `= 4`.

## Part II — Route D Wave 18 (`4 / 4`, cleared in `AUDIT_WAVE18D_AND_SYM27_MASKED.md`)
5. `routeD_w18_coarse_to_fine_4d_distance_amplification` (`D18-1`):
   Exact 4D `L`-coarse-to-fine Manhattan distance amplification `‖x₁ - x₂‖₁ ≥ L d - (L - 1) min(4, d) ≥ d`
   plus `L = 64` specialization `64 d - 63 min(4, d) ≤ d_fine`.
6. `routeD_w18_dim6_geometric_accumulation_cap` (`D18-2`):
   Exact dim-6 `O_{F³}` geometric sum `∑_{r < m} (1/4096)^r = (4096/4095)(1 - (1/4096)^m) < 4096/4095`.
7. `routeD_w18_superblock_lattice_animal_convergence` (`D18-3`):
   Superblock Fuss–Catalan lattice-animal convergence `∑_{n ≥ 1} K^n e^{-τn} ≤ 1/(e - 1) < 1`
   and `L = 64` large-polymer checkerboard contraction `64⁴ e^{-17 σ_sb} < 10^{-360}`.
8. `routeD_w18_zero_collar_hole_pin_shift` (`D18-4`):
   Zero-collar hole polydisk pin-shift certificate `r = 1/(288 b) ≤ 1/2 ⟹ e^r - 1 ≤ 2r ⟹ 18 b (e^r - 1) · 64 ≤ 8`.
-/

namespace SwarmWave18_D17_D18

open scoped BigOperators
open Real

/-! ### Part I: Route D Wave 17 (`4 / 4`) -/

/-- **Theorem D17-1 (`routeD_w17_schur_trace_scalar_chord_bound`).**
For `0 < c_minus < c_plus` and `t ∈ [0, 1 - c_minus / c_plus]`,
`0 ≤ t ≤ -log(1 - t) ≤ (log(c_plus / c_minus) / (1 - c_minus / c_plus)) * t`. -/
theorem routeD_w17_schur_trace_scalar_chord_bound
    (c_minus c_plus t : ℝ)
    (hcm : 0 < c_minus) (hcmp : c_minus < c_plus)
    (ht0 : 0 ≤ t) (htr : t ≤ 1 - c_minus / c_plus) :
    0 ≤ t ∧
    t ≤ -Real.log (1 - t) ∧
    -Real.log (1 - t) ≤ (Real.log (c_plus / c_minus) / (1 - c_minus / c_plus)) * t := by
  have hcp : 0 < c_plus := lt_trans hcm hcmp
  have hratio_pos : 0 < c_minus / c_plus := div_pos hcm hcp
  have hratio_lt1 : c_minus / c_plus < 1 := (div_lt_one hcp).2 hcmp
  set r : ℝ := 1 - c_minus / c_plus with hr_def
  have hr_pos : 0 < r := by linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  refine ⟨ht0, ?_, ?_⟩
  · have hlog : Real.log (1 - t) ≤ (1 - t) - 1 := Real.log_le_sub_one_of_pos h1mt_pos
    linarith
  · set θ : ℝ := t / r with hθ_def
    have hθ0 : 0 ≤ θ := div_nonneg ht0 (le_of_lt hr_pos)
    have hθ1 : θ ≤ 1 := (div_le_one hr_pos).2 htr
    have h1mθ0 : 0 ≤ 1 - θ := by linarith
    have hcomb : (1 - θ) * (1 : ℝ) + θ * (c_minus / c_plus) = 1 - t := by
      have hsub : c_plus - c_minus ≠ 0 := by linarith
      rw [hθ_def, hr_def]
      field_simp [ne_of_gt hr_pos, ne_of_gt hcp, hsub]
      ring
    have hamgm : (1 : ℝ) ^ (1 - θ) * (c_minus / c_plus) ^ θ ≤
        (1 - θ) * (1 : ℝ) + θ * (c_minus / c_plus) :=
      Real.geom_mean_le_arith_mean2_weighted h1mθ0 hθ0
        (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hratio_pos) (by ring)
    rw [Real.one_rpow, one_mul, hcomb] at hamgm
    have hlog_le : Real.log ((c_minus / c_plus) ^ θ) ≤ Real.log (1 - t) :=
      Real.log_le_log (Real.rpow_pos_of_pos hratio_pos θ) hamgm
    rw [Real.log_rpow hratio_pos] at hlog_le
    have hlog_inv : Real.log (c_minus / c_plus) = -Real.log (c_plus / c_minus) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv] at hlog_le
    have hneg : -Real.log (1 - t) ≤ θ * Real.log (c_plus / c_minus) := by linarith
    calc -Real.log (1 - t)
        ≤ θ * Real.log (c_plus / c_minus) := hneg
      _ = (Real.log (c_plus / c_minus) / r) * t := by
          rw [hθ_def]; ring

/-! #### Helpers for Theorem D17-2 (`z4_manhattan_boundary_area_law`) -/

private def manhattan4 (x y : Fin 4 → ℤ) : ℕ :=
  ∑ μ : Fin 4, (x μ - y μ).natAbs

private def stepDir4 (u : Fin 4 → ℤ) (d : Fin 4 × Bool) : Fin 4 → ℤ :=
  Function.update u d.1 (u d.1 + if d.2 then 1 else -1)

private def bdyEdges4 (Λ : Finset (Fin 4 → ℤ)) : Finset ((Fin 4 → ℤ) × (Fin 4 × Bool)) :=
  (Λ ×ˢ (Finset.univ : Finset (Fin 4 × Bool))).filter (fun p => stepDir4 p.1 p.2 ∉ Λ)

private lemma manhattan4_self (x : Fin 4 → ℤ) : manhattan4 x x = 0 := by
  simp [manhattan4]

private lemma manhattan4_triangle (x y z : Fin 4 → ℤ) :
    manhattan4 x z ≤ manhattan4 x y + manhattan4 y z := by
  unfold manhattan4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun μ _ => ?_)
  have h1 : x μ - z μ = (x μ - y μ) + (y μ - z μ) := by ring
  rw [h1]
  exact Int.natAbs_add_le _ _

private lemma manhattan4_stepDir4 (u : Fin 4 → ℤ) (d : Fin 4 × Bool) :
    manhattan4 u (stepDir4 u d) = 1 := by
  unfold manhattan4 stepDir4
  rw [Finset.sum_eq_single d.1]
  · simp only [Function.update_self]
    cases d.2 <;> simp
  · intro μ _ hμ
    simp [Function.update_of_ne hμ]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma exists_step_toward {x y : Fin 4 → ℤ} (hxy : x ≠ y) :
    ∃ d : Fin 4 × Bool, manhattan4 (stepDir4 x d) y + 1 = manhattan4 x y := by
  have hdiff : ∃ μ : Fin 4, x μ ≠ y μ := by
    by_contra hall
    push_neg at hall
    exact hxy (funext hall)
  rcases hdiff with ⟨μ₀, hμ₀⟩
  let b : Bool := decide (x μ₀ < y μ₀)
  refine ⟨(μ₀, b), ?_⟩
  unfold manhattan4 stepDir4
  have hsplit : ∀ f : Fin 4 → ℕ,
      ∑ μ : Fin 4, f μ = f μ₀ + ∑ μ ∈ Finset.univ.erase μ₀, f μ := fun f =>
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ μ₀)).symm
  rw [hsplit (fun μ => (Function.update x μ₀ (x μ₀ + if b then 1 else -1) μ - y μ).natAbs),
      hsplit (fun μ => (x μ - y μ).natAbs)]
  have hrest :
      ∑ μ ∈ Finset.univ.erase μ₀,
        (Function.update x μ₀ (x μ₀ + if b then 1 else -1) μ - y μ).natAbs =
      ∑ μ ∈ Finset.univ.erase μ₀, (x μ - y μ).natAbs := by
    refine Finset.sum_congr rfl (fun μ hμ => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hμ)]
  rw [hrest, Function.update_self]
  have h0 : ((x μ₀ + if b then 1 else -1) - y μ₀).natAbs + 1 = (x μ₀ - y μ₀).natAbs := by
    dsimp [b]
    by_cases hlt : x μ₀ < y μ₀
    · simp only [hlt, decide_true, ↓reduceIte]
      omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  omega

private lemma exists_bdy_exit (Λ : Finset (Fin 4 → ℤ)) {x y : Fin 4 → ℤ}
    (hx : x ∈ Λ) (hy : y ∉ Λ) :
    ∃ e ∈ bdyEdges4 Λ, manhattan4 x e.1 + 1 + manhattan4 (stepDir4 e.1 e.2) y ≤ manhattan4 x y := by
  suffices h : ∀ n : ℕ, ∀ x : Fin 4 → ℤ, x ∈ Λ → manhattan4 x y = n →
      ∃ e ∈ bdyEdges4 Λ,
        manhattan4 x e.1 + 1 + manhattan4 (stepDir4 e.1 e.2) y ≤ manhattan4 x y from
    h (manhattan4 x y) x hx rfl
  intro n
  induction n with
  | zero =>
    intro x hx h0
    have hxy : x = y := by
      funext μ
      have hle : (x μ - y μ).natAbs ≤ ∑ ν : Fin 4, (x ν - y ν).natAbs :=
        Finset.single_le_sum (f := fun ν : Fin 4 => (x ν - y ν).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ)
      have hμ0 : (x μ - y μ).natAbs = 0 := by
        unfold manhattan4 at h0; omega
      omega
    exact absurd (hxy ▸ hx) hy
  | succ m ih =>
    intro x hx hsm
    have hxy : x ≠ y := by
      intro h; rw [h, manhattan4_self] at hsm; omega
    rcases exists_step_toward hxy with ⟨d, hd⟩
    set x' := stepDir4 x d with hx'_def
    have hm : manhattan4 x' y = m := by omega
    by_cases hx'Λ : x' ∈ Λ
    · rcases ih x' hx'Λ hm with ⟨e, he, hineq⟩
      refine ⟨e, he, ?_⟩
      have htri : manhattan4 x e.1 ≤ manhattan4 x x' + manhattan4 x' e.1 :=
        manhattan4_triangle x x' e.1
      have hstep : manhattan4 x x' = 1 := manhattan4_stepDir4 x d
      omega
    · refine ⟨(x, d), ?_, ?_⟩
      · simp only [bdyEdges4, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨hx, hx'Λ⟩
      · simp only [manhattan4_self]
        rw [← hx'_def]
        omega

private lemma hasSum_int_exp_abs {ρ : ℝ} (hρ : 0 < ρ) :
    HasSum (fun n : ℤ => Real.exp (-2 * ρ * (n.natAbs : ℝ)))
      ((1 + Real.exp (-2 * ρ)) / (1 - Real.exp (-2 * ρ))) := by
  set q : ℝ := Real.exp (-2 * ρ) with hq_def
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos_geom : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq0 hq1
  have hneg_geom : HasSum (fun n : ℕ => q ^ (n + 1)) (q * (1 - q)⁻¹) := by
    have h := hpos_geom.mul_left q
    simpa [pow_succ'] using h
  let f₁ : ℤ → ℝ := fun z => if 0 ≤ z then q ^ z.natAbs else 0
  let f₂ : ℤ → ℝ := fun z => if z < 0 then q ^ z.natAbs else 0
  have hf₁ : HasSum f₁ (1 - q)⁻¹ := by
    have hinj : Function.Injective (Int.ofNat : ℕ → ℤ) := fun _ _ h => Int.ofNat.inj h
    have hsupp : ∀ z ∉ Set.range (Int.ofNat : ℕ → ℤ), f₁ z = 0 := by
      intro z hz
      dsimp only [f₁]
      split_ifs with h0
      · exfalso
        exact hz ⟨z.toNat, Int.toNat_of_nonneg h0⟩
      · rfl
    refine (Function.Injective.hasSum_iff hinj hsupp).mp ?_
    refine hpos_geom.congr_fun (fun n => ?_)
    simp [f₁]
  have hf₂ : HasSum f₂ (q * (1 - q)⁻¹) := by
    have hinj : Function.Injective Int.negSucc := fun _ _ h => Int.negSucc.inj h
    have hsupp : ∀ z ∉ Set.range Int.negSucc, f₂ z = 0 := by
      intro z hz
      dsimp only [f₂]
      split_ifs with h0
      · exfalso
        cases z with
        | ofNat n => exact absurd h0 (not_lt.mpr (Int.natCast_nonneg n))
        | negSucc n => exact hz ⟨n, rfl⟩
      · rfl
    refine (Function.Injective.hasSum_iff hinj hsupp).mp ?_
    refine hneg_geom.congr_fun (fun n => ?_)
    have hlt : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    simp [f₂, hlt]
  have hadd := hf₁.add hf₂
  have hsum_eq : (1 - q)⁻¹ + q * (1 - q)⁻¹ = (1 + q) / (1 - q) := by
    have hne : 1 - q ≠ 0 := by linarith
    field_simp [hne]
  rw [hsum_eq] at hadd
  refine hadd.congr_fun (fun z => ?_)
  have hterm : f₁ z + f₂ z = q ^ z.natAbs := by
    dsimp only [f₁, f₂]
    by_cases h0 : 0 ≤ z
    · have hnot : ¬ z < 0 := not_lt.mpr h0
      simp [h0, hnot]
    · have hlt : z < 0 := lt_of_not_ge h0
      simp [h0, hlt]
  rw [hterm, hq_def, ← Real.exp_nat_mul]
  congr 1; ring

private lemma one_add_exp_div_eq_cosh_div_sinh {ρ : ℝ} (hρ : 0 < ρ) :
    (1 + Real.exp (-2 * ρ)) / (1 - Real.exp (-2 * ρ)) = Real.cosh ρ / Real.sinh ρ := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have hexp : Real.exp (-2 * ρ) = Real.exp (-ρ) * Real.exp (-ρ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hne1 : 1 - Real.exp (-2 * ρ) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hne2 : Real.exp ρ - Real.exp (-ρ) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  have hprod : Real.exp ρ * Real.exp (-ρ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hexp] at hne1 ⊢
  have h2ne : (Real.exp ρ - Real.exp (-ρ)) / 2 ≠ 0 := by
    exact div_ne_zero hne2 (by norm_num)
  rw [div_eq_div_iff hne1 h2ne]
  have hcancel : (Real.exp ρ + Real.exp (-ρ)) / 2 * (1 - Real.exp (-ρ) * Real.exp (-ρ)) -
      (1 + Real.exp (-ρ) * Real.exp (-ρ)) * ((Real.exp ρ - Real.exp (-ρ)) / 2) =
      Real.exp (-ρ) * (1 - Real.exp ρ * Real.exp (-ρ)) := by ring
  rw [hprod] at hcancel
  linarith [hcancel]

private lemma sum_z4_exp_le_coth_pow_four {ρ : ℝ} (hρ : 0 < ρ)
    (S : Finset (Fin 4 → ℤ)) (u : Fin 4 → ℤ) :
    ∑ x ∈ S, Real.exp (-2 * ρ * (manhattan4 x u : ℝ)) ≤ (Real.cosh ρ / Real.sinh ρ) ^ 4 := by
  set C : ℝ := (1 + Real.exp (-2 * ρ)) / (1 - Real.exp (-2 * ρ)) with hC_def
  rw [← one_add_exp_div_eq_cosh_div_sinh hρ]
  have h1d := hasSum_int_exp_abs hρ
  have hsum_finite : ∀ A : Finset ℤ,
      ∑ z ∈ A, Real.exp (-2 * ρ * (z.natAbs : ℝ)) ≤ C := by
    intro A
    rw [hC_def, ← h1d.tsum_eq]
    exact h1d.summable.sum_le_tsum A (fun _ _ => le_of_lt (Real.exp_pos _))
  let A : Fin 4 → Finset ℤ := fun μ => S.image (fun x => x μ - u μ)
  let tup : (Fin 4 → ℤ) → (ℤ × ℤ × ℤ × ℤ) :=
    fun x => (x 0 - u 0, x 1 - u 1, x 2 - u 2, x 3 - u 3)
  let box : Finset (ℤ × ℤ × ℤ × ℤ) := A 0 ×ˢ (A 1 ×ˢ (A 2 ×ˢ A 3))
  have hsub : S.image tup ⊆ box := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
    simp only [box, tup, A, Finset.mem_product]
    exact ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩,
           Finset.mem_image.mpr ⟨x, hx, rfl⟩,
           Finset.mem_image.mpr ⟨x, hx, rfl⟩,
           Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hinj : Set.InjOn tup (S : Set (Fin 4 → ℤ)) := by
    intro x₁ _ x₂ _ h
    simp only [tup, Prod.mk.injEq] at h
    rcases h with ⟨h0, h1, h2, h3⟩
    funext μ
    fin_cases μ
    · exact sub_left_inj.mp h0
    · exact sub_left_inj.mp h1
    · exact sub_left_inj.mp h2
    · exact sub_left_inj.mp h3
  let g : ℤ → ℝ := fun z => Real.exp (-2 * ρ * (z.natAbs : ℝ))
  have hrew : ∑ x ∈ S, Real.exp (-2 * ρ * (manhattan4 x u : ℝ)) =
      ∑ t ∈ S.image tup, g t.1 * (g t.2.1 * (g t.2.2.1 * g t.2.2.2)) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold manhattan4
    rw [Fin.sum_univ_four]
    simp only [Nat.cast_add, g, tup, mul_add, Real.exp_add]
    ring
  rw [hrew]
  calc ∑ t ∈ S.image tup, g t.1 * (g t.2.1 * (g t.2.2.1 * g t.2.2.2))
      ≤ ∑ t ∈ box, g t.1 * (g t.2.1 * (g t.2.2.1 * g t.2.2.2)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ?_)
        simp only [g]; positivity
    _ = (∑ z ∈ A 0, g z) * ((∑ z ∈ A 1, g z) * ((∑ z ∈ A 2, g z) * (∑ z ∈ A 3, g z))) := by
        simp only [box, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ C * (C * (C * C)) := by
        have h0 := hsum_finite (A 0)
        have h1 := hsum_finite (A 1)
        have h2 := hsum_finite (A 2)
        have h3 := hsum_finite (A 3)
        have hn0 : 0 ≤ ∑ z ∈ A 0, g z := Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))
        have hn1 : 0 ≤ ∑ z ∈ A 1, g z := Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))
        have hn2 : 0 ≤ ∑ z ∈ A 2, g z := Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))
        have hn3 : 0 ≤ ∑ z ∈ A 3, g z := Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))
        have hC0 : 0 ≤ C := le_trans hn0 h0
        have h23 : (∑ z ∈ A 2, g z) * (∑ z ∈ A 3, g z) ≤ C * C := mul_le_mul h2 h3 hn3 hC0
        have h123 : (∑ z ∈ A 1, g z) * ((∑ z ∈ A 2, g z) * (∑ z ∈ A 3, g z)) ≤ C * (C * C) :=
          mul_le_mul h1 h23 (mul_nonneg hn2 hn3) hC0
        exact mul_le_mul h0 h123 (mul_nonneg hn1 (mul_nonneg hn2 hn3)) hC0
    _ = C ^ 4 := by ring

/-- **Theorem D17-2 (`routeD_w17_z4_manhattan_boundary_area_law`).**
(1) Exact 1D double-sided exponential series `∑_{n ∈ ℤ} e^{-2ρ|n|} = (1 + e^{-2ρ})/(1 - e^{-2ρ}) = cosh ρ / sinh ρ`;
(2) Full 4D `ℤ⁴` exponential Manhattan boundary area law: for EVERY finite disjoint `Λ, Y ⊂ ℤ⁴` and `ρ > 0`,
`∑_{x ∈ Λ} ∑_{y ∈ Y} e^{-2ρ ‖x - y‖₁} ≤ e^{-2ρ} (cosh ρ / sinh ρ)⁸ |∂_edge Λ|`. -/
theorem routeD_w17_z4_manhattan_boundary_area_law
    (ρ : ℝ) (hρ : 0 < ρ)
    (Λ Y : Finset (Fin 4 → ℤ)) (hdisj : Disjoint Λ Y) :
    HasSum (fun n : ℤ => Real.exp (-2 * ρ * (n.natAbs : ℝ)))
      ((1 + Real.exp (-2 * ρ)) / (1 - Real.exp (-2 * ρ))) ∧
    (1 + Real.exp (-2 * ρ)) / (1 - Real.exp (-2 * ρ)) = Real.cosh ρ / Real.sinh ρ ∧
    ∑ x ∈ Λ, ∑ y ∈ Y, Real.exp (-2 * ρ * (manhattan4 x y : ℝ)) ≤
      Real.exp (-2 * ρ) * (Real.cosh ρ / Real.sinh ρ) ^ 8 * ((bdyEdges4 Λ).card : ℝ) := by
  refine ⟨hasSum_int_exp_abs hρ, one_add_exp_div_eq_cosh_div_sinh hρ, ?_⟩
  have hpoint : ∀ x ∈ Λ, ∀ y ∈ Y,
      Real.exp (-2 * ρ * (manhattan4 x y : ℝ)) ≤
        ∑ e ∈ bdyEdges4 Λ,
          Real.exp (-2 * ρ) *
          Real.exp (-2 * ρ * (manhattan4 x e.1 : ℝ)) *
          Real.exp (-2 * ρ * (manhattan4 (stepDir4 e.1 e.2) y : ℝ)) := by
    intro x hx y hy
    have hyΛ : y ∉ Λ := Finset.disjoint_right.mp hdisj hy
    rcases exists_bdy_exit Λ hx hyΛ with ⟨e, he, hineq⟩
    have hterm :
        Real.exp (-2 * ρ * (manhattan4 x y : ℝ)) ≤
        Real.exp (-2 * ρ) *
          Real.exp (-2 * ρ * (manhattan4 x e.1 : ℝ)) *
          Real.exp (-2 * ρ * (manhattan4 (stepDir4 e.1 e.2) y : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hineqR : ((manhattan4 x e.1 : ℝ) + 1 + (manhattan4 (stepDir4 e.1 e.2) y : ℝ)) ≤
          (manhattan4 x y : ℝ) := by exact_mod_cast hineq
      nlinarith
    exact le_trans hterm
      (Finset.single_le_sum
        (f := fun e : (Fin 4 → ℤ) × (Fin 4 × Bool) =>
          Real.exp (-2 * ρ) *
          Real.exp (-2 * ρ * (manhattan4 x e.1 : ℝ)) *
          Real.exp (-2 * ρ * (manhattan4 (stepDir4 e.1 e.2) y : ℝ)))
        (fun _ _ => by positivity) he)
  calc ∑ x ∈ Λ, ∑ y ∈ Y, Real.exp (-2 * ρ * (manhattan4 x y : ℝ))
      ≤ ∑ x ∈ Λ, ∑ y ∈ Y, ∑ e ∈ bdyEdges4 Λ,
          Real.exp (-2 * ρ) *
          Real.exp (-2 * ρ * (manhattan4 x e.1 : ℝ)) *
          Real.exp (-2 * ρ * (manhattan4 (stepDir4 e.1 e.2) y : ℝ)) := by
        refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => hpoint x hx y hy))
    _ = ∑ e ∈ bdyEdges4 Λ,
          Real.exp (-2 * ρ) *
          (∑ x ∈ Λ, Real.exp (-2 * ρ * (manhattan4 x e.1 : ℝ))) *
          (∑ y ∈ Y, Real.exp (-2 * ρ * (manhattan4 (stepDir4 e.1 e.2) y : ℝ))) := by
        rw [Finset.sum_comm]
        trans ∑ y ∈ Y, ∑ e ∈ bdyEdges4 Λ, ∑ x ∈ Λ,
            Real.exp (-2 * ρ) *
            Real.exp (-2 * ρ * (manhattan4 x e.1 : ℝ)) *
            Real.exp (-2 * ρ * (manhattan4 (stepDir4 e.1 e.2) y : ℝ))
        · refine Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          have h1 : ∀ y ∈ Y, ∑ x ∈ Λ,
              Real.exp (-2 * ρ) *
              Real.exp (-2 * ρ * (manhattan4 x e.1 : ℝ)) *
              Real.exp (-2 * ρ * (manhattan4 (stepDir4 e.1 e.2) y : ℝ)) =
              (Real.exp (-2 * ρ) * ∑ x ∈ Λ, Real.exp (-2 * ρ * (manhattan4 x e.1 : ℝ))) *
              Real.exp (-2 * ρ * (manhattan4 (stepDir4 e.1 e.2) y : ℝ)) := by
            intro y _
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    _ ≤ ∑ _e ∈ bdyEdges4 Λ,
          Real.exp (-2 * ρ) * (Real.cosh ρ / Real.sinh ρ) ^ 4 *
            (Real.cosh ρ / Real.sinh ρ) ^ 4 := by
        refine Finset.sum_le_sum (fun e _ => ?_)
        have hX := sum_z4_exp_le_coth_pow_four hρ Λ e.1
        have hY := sum_z4_exp_le_coth_pow_four hρ Y (stepDir4 e.1 e.2)
        have hY' : ∑ y ∈ Y, Real.exp (-2 * ρ * (manhattan4 (stepDir4 e.1 e.2) y : ℝ)) ≤
            (Real.cosh ρ / Real.sinh ρ) ^ 4 := by
          refine le_trans (le_of_eq ?_) hY
          refine Finset.sum_congr rfl (fun y _ => ?_)
          congr 2
          unfold manhattan4
          congr 1
          refine Finset.sum_congr rfl (fun μ _ => ?_)
          rw [← Int.natAbs_neg]; congr 1; ring
        have hX0 : 0 ≤ ∑ x ∈ Λ, Real.exp (-2 * ρ * (manhattan4 x e.1 : ℝ)) :=
          Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))
        have hY0 : 0 ≤ ∑ y ∈ Y, Real.exp (-2 * ρ * (manhattan4 (stepDir4 e.1 e.2) y : ℝ)) :=
          Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))
        have hc0 : 0 ≤ (Real.cosh ρ / Real.sinh ρ) ^ 4 := by
          have hsinh : 0 < Real.sinh ρ := by
            rw [Real.sinh_eq]
            have : Real.exp (-ρ) < Real.exp ρ := Real.exp_lt_exp.mpr (by linarith)
            linarith
          have hcosh : 0 < Real.cosh ρ := Real.cosh_pos ρ
          positivity
        have hmul :
            (∑ x ∈ Λ, Real.exp (-2 * ρ * (manhattan4 x e.1 : ℝ))) *
            (∑ y ∈ Y, Real.exp (-2 * ρ * (manhattan4 (stepDir4 e.1 e.2) y : ℝ))) ≤
            (Real.cosh ρ / Real.sinh ρ) ^ 4 * (Real.cosh ρ / Real.sinh ρ) ^ 4 :=
          mul_le_mul hX hY' hY0 hc0
        have hepos : 0 < Real.exp (-2 * ρ) := Real.exp_pos _
        nlinarith
    _ = Real.exp (-2 * ρ) * (Real.cosh ρ / Real.sinh ρ) ^ 8 * ((bdyEdges4 Λ).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Theorem D17-3 (`routeD_w17_kyfan_rank_tail_logdet_split`, Route-E unordered precision form).**
For ANY unordered tuple `lam : Fin n → ℝ` with `0 ≤ lam i ≤ 1 - c_minus / c_plus` and ANY
subset `S : Finset (Fin n)` with `S.card ≤ r₀`:
`0 ≤ -(1/2) ∑ log(1 - lam i) ≤ (1/2) r₀ log(c_plus/c_minus) + (log(c_plus/c_minus)/(2(1 - c_minus/c_plus))) ∑_{i ∉ S} lam i`.
(Includes the explicit `r₀ ≤ n` split on `{i | i.val < r₀}` without any ordering hypothesis!) -/
theorem routeD_w17_kyfan_rank_tail_logdet_split
    (c_minus c_plus : ℝ) (hcm : 0 < c_minus) (hcmp : c_minus < c_plus)
    (n r₀ : ℕ) (S : Finset (Fin n)) (hS : S.card ≤ r₀)
    (lam : Fin n → ℝ) (hlam : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 - c_minus / c_plus) :
    0 ≤ -(1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 - lam i) ∧
    -(1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 - lam i) ≤
      (1 / 2 : ℝ) * (r₀ : ℝ) * Real.log (c_plus / c_minus) +
      (Real.log (c_plus / c_minus) / (2 * (1 - c_minus / c_plus))) *
        ∑ i ∈ Sᶜ, lam i := by
  have hcp : 0 < c_plus := lt_trans hcm hcmp
  have hlog_pos : 0 ≤ Real.log (c_plus / c_minus) :=
    Real.log_nonneg (le_of_lt ((one_lt_div hcm).2 hcmp))
  have hterm_nonneg : ∀ i : Fin n, 0 ≤ -Real.log (1 - lam i) := by
    intro i
    have h := routeD_w17_schur_trace_scalar_chord_bound c_minus c_plus (lam i)
      hcm hcmp (hlam i).1 (hlam i).2
    linarith
  constructor
  · have hsum_nn : 0 ≤ ∑ i : Fin n, (-Real.log (1 - lam i)) :=
      Finset.sum_nonneg (fun i _ => hterm_nonneg i)
    rw [Finset.sum_neg_distrib] at hsum_nn
    linarith
  · have hsplit : -(1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 - lam i) =
        (1 / 2 : ℝ) * ∑ i ∈ S, (-Real.log (1 - lam i)) +
        (1 / 2 : ℝ) * ∑ i ∈ Sᶜ, (-Real.log (1 - lam i)) := by
      have h1 := (Finset.sum_add_sum_compl S (fun i => Real.log (1 - lam i))).symm
      rw [h1, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
      ring
    rw [hsplit]
    have htop : ∑ i ∈ S, (-Real.log (1 - lam i)) ≤ (r₀ : ℝ) * Real.log (c_plus / c_minus) := by
      calc ∑ i ∈ S, (-Real.log (1 - lam i))
          ≤ ∑ _i ∈ S, Real.log (c_plus / c_minus) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have h1 : c_minus / c_plus ≤ 1 - lam i := by linarith [(hlam i).2]
            have h2 : Real.log (c_minus / c_plus) ≤ Real.log (1 - lam i) :=
              Real.log_le_log (div_pos hcm hcp) h1
            have h3 : Real.log (c_minus / c_plus) = -Real.log (c_plus / c_minus) := by
              rw [← Real.log_inv, inv_div]
            linarith
        _ = (S.card : ℝ) * Real.log (c_plus / c_minus) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (r₀ : ℝ) * Real.log (c_plus / c_minus) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hlog_pos
    have htail : ∑ i ∈ Sᶜ, (-Real.log (1 - lam i)) ≤
        (Real.log (c_plus / c_minus) / (1 - c_minus / c_plus)) * ∑ i ∈ Sᶜ, lam i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      exact (routeD_w17_schur_trace_scalar_chord_bound c_minus c_plus (lam i)
        hcm hcmp (hlam i).1 (hlam i).2).2.2
    have hcoeff :
        (1 / 2 : ℝ) * ((Real.log (c_plus / c_minus) / (1 - c_minus / c_plus)) * ∑ i ∈ Sᶜ, lam i) =
        (Real.log (c_plus / c_minus) / (2 * (1 - c_minus / c_plus))) * ∑ i ∈ Sᶜ, lam i := by
      have hne : 1 - c_minus / c_plus ≠ 0 := ne_of_gt (sub_pos.mpr ((div_lt_one hcp).2 hcmp))
      field_simp [hne]
    linarith

/-! #### Theorem D17-4 (`su2_tr_F3_zero_and_triple_nonzero`) -/

/-- The `su(2)` Lie algebra matrix `M(v) = i (v₀ σ₁ + v₁ σ₂ + v₂ σ₃)`. -/
def su2Mat (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => Complex.I * (v 2 : ℂ)
    | 0, 1 => (v 1 : ℂ) + Complex.I * (v 0 : ℂ)
    | 1, 0 => -(v 1 : ℂ) + Complex.I * (v 0 : ℂ)
    | _, _ => -(Complex.I * (v 2 : ℂ))

/-- **Theorem D17-4 (`routeD_w17_su2_tr_F3_zero_and_triple_nonzero`).**
For every `v₁ v₂ v₃ : Fin 3 → ℝ` with `M(v) = i ∑_{a=1}^3 v_a σ_a ∈ su(2)`:
1. `Tr(M(v₁)³) = 0` identically;
2. `Tr(M(v₁)[M(v₂), M(v₃)]) = 4 (v₁ · (v₂ × v₃))`;
3. For the orthonormal basis vectors `e₀, e₁, e₂`, `Tr(M(e₀)[M(e₁), M(e₂)]) = 4 ≠ 0`. -/
theorem routeD_w17_su2_tr_F3_zero_and_triple_nonzero (v₁ v₂ v₃ : Fin 3 → ℝ) :
    (su2Mat v₁ * su2Mat v₁ * su2Mat v₁).trace = 0 ∧
    (su2Mat v₁ * (su2Mat v₂ * su2Mat v₃ - su2Mat v₃ * su2Mat v₂)).trace =
      (4 : ℂ) * ((v₁ 0 : ℂ) * ((v₂ 1 : ℂ) * (v₃ 2 : ℂ) - (v₂ 2 : ℂ) * (v₃ 1 : ℂ)) +
                 (v₁ 1 : ℂ) * ((v₂ 2 : ℂ) * (v₃ 0 : ℂ) - (v₂ 0 : ℂ) * (v₃ 2 : ℂ)) +
                 (v₁ 2 : ℂ) * ((v₂ 0 : ℂ) * (v₃ 1 : ℂ) - (v₂ 1 : ℂ) * (v₃ 0 : ℂ))) ∧
    ∃ e₀ e₁ e₂ : Fin 3 → ℝ,
      (su2Mat e₀ * (su2Mat e₁ * su2Mat e₂ - su2Mat e₂ * su2Mat e₁)).trace = 4 := by
  have h1 : (su2Mat v₁ * su2Mat v₁ * su2Mat v₁).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, su2Mat,
      Matrix.of_apply, Fin.val_zero, Fin.val_one]
    ring
  have h2 : ∀ a b c : Fin 3 → ℝ,
      (su2Mat a * (su2Mat b * su2Mat c - su2Mat c * su2Mat b)).trace =
        (4 : ℂ) * ((a 0 : ℂ) * ((b 1 : ℂ) * (c 2 : ℂ) - (b 2 : ℂ) * (c 1 : ℂ)) +
                   (a 1 : ℂ) * ((b 2 : ℂ) * (c 0 : ℂ) - (b 0 : ℂ) * (c 2 : ℂ)) +
                   (a 2 : ℂ) * ((b 0 : ℂ) * (c 1 : ℂ) - (b 1 : ℂ) * (c 0 : ℂ))) := by
    intro a b c
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply,
      su2Mat, Matrix.of_apply, Fin.val_zero, Fin.val_one]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    apply Complex.ext <;> simp <;> ring
  refine ⟨h1, h2 v₁ v₂ v₃, ?_⟩
  refine ⟨fun i => if i.val = 0 then 1 else 0,
          fun i => if i.val = 1 then 1 else 0,
          fun i => if i.val = 2 then 1 else 0, ?_⟩
  rw [h2]
  norm_num

/-! ### Part II: Route D Wave 18 (`4 / 4`) -/

private lemma axis_coarse_to_fine_bound {L : ℕ} (hL : 1 ≤ L)
    (y₁ y₂ x₁ x₂ : ℤ)
    (hx₁_lo : (L : ℤ) * y₁ ≤ x₁) (hx₁_hi : x₁ ≤ (L : ℤ) * y₁ + ((L : ℤ) - 1))
    (hx₂_lo : (L : ℤ) * y₂ ≤ x₂) (hx₂_hi : x₂ ≤ (L : ℤ) * y₂ + ((L : ℤ) - 1)) :
    (L : ℤ) * ((y₁ - y₂).natAbs : ℤ) - ((L : ℤ) - 1) * (if y₁ = y₂ then 0 else 1) ≤
      ((x₁ - x₂).natAbs : ℤ) ∧
    ((y₁ - y₂).natAbs : ℤ) ≤ ((x₁ - x₂).natAbs : ℤ) := by
  by_cases heq : y₁ = y₂
  · subst heq
    simp
  · simp only [heq, ↓reduceIte, mul_one]
    have hL1 : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
    have hstep : (L : ℤ) * ((y₁ - y₂).natAbs : ℤ) - ((L : ℤ) - 1) ≤ ((x₁ - x₂).natAbs : ℤ) := by
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hdy : ((y₁ - y₂).natAbs : ℤ) = y₂ - y₁ := by omega
        rw [hdy]
        have hdiff : (L : ℤ) * (y₂ - y₁) - ((L : ℤ) - 1) ≤ x₂ - x₁ := by nlinarith
        have hpos : 0 ≤ x₂ - x₁ := by nlinarith
        have hdx : ((x₁ - x₂).natAbs : ℤ) = x₂ - x₁ := by omega
        linarith
      · have hdy : ((y₁ - y₂).natAbs : ℤ) = y₁ - y₂ := by omega
        rw [hdy]
        have hdiff : (L : ℤ) * (y₁ - y₂) - ((L : ℤ) - 1) ≤ x₁ - x₂ := by nlinarith
        have hpos : 0 ≤ x₁ - x₂ := by nlinarith
        have hdx : ((x₁ - x₂).natAbs : ℤ) = x₁ - x₂ := by omega
        linarith
    have hge1 : (1 : ℤ) ≤ ((y₁ - y₂).natAbs : ℤ) := by omega
    have hmono : ((y₁ - y₂).natAbs : ℤ) ≤ (L : ℤ) * ((y₁ - y₂).natAbs : ℤ) - ((L : ℤ) - 1) := by
      nlinarith
    exact ⟨hstep, le_trans hmono hstep⟩

/-- **Theorem D18-1 (`routeD_w18_coarse_to_fine_4d_distance_amplification`).**
For all `L ≥ 1`, coarse sites `Y₁, Y₂ ∈ ℤ⁴`, and fine sites `xᵢ ∈ L Yᵢ + {0, ..., L - 1}⁴`,
letting `d = ∑_μ |Y₁ μ - Y₂ μ|` and `d_fine = ∑_μ |x₁ μ - x₂ μ|`:
`L * d - (L - 1) * min 4 d ≤ d_fine ∧ d ≤ d_fine`,
and in particular `L * d - 4 * (L - 1) ≤ d_fine`. -/
theorem routeD_w18_coarse_to_fine_4d_distance_amplification
    (L : ℕ) (hL : 1 ≤ L)
    (Y₁ Y₂ x₁ x₂ : Fin 4 → ℤ)
    (hx₁ : ∀ μ, (L : ℤ) * Y₁ μ ≤ x₁ μ ∧ x₁ μ ≤ (L : ℤ) * Y₁ μ + ((L : ℤ) - 1))
    (hx₂ : ∀ μ, (L : ℤ) * Y₂ μ ≤ x₂ μ ∧ x₂ μ ≤ (L : ℤ) * Y₂ μ + ((L : ℤ) - 1)) :
    let d : ℤ := ∑ μ : Fin 4, ((Y₁ μ - Y₂ μ).natAbs : ℤ)
    let d_fine : ℤ := ∑ μ : Fin 4, ((x₁ μ - x₂ μ).natAbs : ℤ)
    (L : ℤ) * d - ((L : ℤ) - 1) * min 4 d ≤ d_fine ∧
    (L : ℤ) * d - 4 * ((L : ℤ) - 1) ≤ d_fine ∧
    d ≤ d_fine := by
  intro d d_fine
  let k : ℤ := ∑ μ : Fin 4, (if Y₁ μ = Y₂ μ then (0 : ℤ) else 1)
  have hk4 : k ≤ 4 := by
    calc k = ∑ μ : Fin 4, (if Y₁ μ = Y₂ μ then (0 : ℤ) else 1) := rfl
      _ ≤ ∑ _μ : Fin 4, (1 : ℤ) := by
          refine Finset.sum_le_sum (fun μ _ => ?_)
          split_ifs <;> norm_num
      _ = 4 := by simp
  have hkd : k ≤ d := by
    refine Finset.sum_le_sum (fun μ _ => ?_)
    split_ifs with h
    · exact Nat.cast_nonneg _
    · omega
  have hkmin : k ≤ min 4 d := le_min hk4 hkd
  have hsum_step : (L : ℤ) * d - ((L : ℤ) - 1) * k ≤ d_fine := by
    have h1 : (L : ℤ) * d - ((L : ℤ) - 1) * k =
        ∑ μ : Fin 4, ((L : ℤ) * ((Y₁ μ - Y₂ μ).natAbs : ℤ) -
          ((L : ℤ) - 1) * (if Y₁ μ = Y₂ μ then (0 : ℤ) else 1)) := by
      simp only [d, k, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [h1]
    exact Finset.sum_le_sum (fun μ _ =>
      (axis_coarse_to_fine_bound hL (Y₁ μ) (Y₂ μ) (x₁ μ) (x₂ μ)
        (hx₁ μ).1 (hx₁ μ).2 (hx₂ μ).1 (hx₂ μ).2).1)
  have hL_ge1 : (0 : ℤ) ≤ (L : ℤ) - 1 := by
    have : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
    linarith
  have hd_le : d ≤ d_fine :=
    Finset.sum_le_sum (fun μ _ =>
      (axis_coarse_to_fine_bound hL (Y₁ μ) (Y₂ μ) (x₁ μ) (x₂ μ)
        (hx₁ μ).1 (hx₁ μ).2 (hx₂ μ).1 (hx₂ μ).2).2)
  refine ⟨?_, ?_, hd_le⟩
  · have hmul : ((L : ℤ) - 1) * k ≤ ((L : ℤ) - 1) * min 4 d :=
      mul_le_mul_of_nonneg_left hkmin hL_ge1
    linarith
  · have hmul : ((L : ℤ) - 1) * k ≤ 4 * ((L : ℤ) - 1) := by nlinarith
    linarith

/-- **Theorem D18-2 (`routeD_w18_dim6_geometric_accumulation_cap`).**
For all `m : ℕ`, the dim-6 `O_{F³}` `L = 64` (`4⁻⁶ = 1/4096`) geometric accumulation sum obeys
`∑_{r < m} (1/4096)^r = (4096/4095)(1 - (1/4096)^m) < 4096/4095`. -/
theorem routeD_w18_dim6_geometric_accumulation_cap (m : ℕ) :
    (∑ r ∈ Finset.range m, ((1 : ℝ) / 4096) ^ r) =
      (4096 / 4095 : ℝ) * (1 - ((1 : ℝ) / 4096) ^ m) ∧
    (∑ r ∈ Finset.range m, ((1 : ℝ) / 4096) ^ r) < (4096 : ℝ) / 4095 := by
  have hne : ((1 : ℝ) / 4096) ≠ 1 := by norm_num
  have hsum : ∑ r ∈ Finset.range m, ((1 : ℝ) / 4096) ^ r =
      (((1 : ℝ) / 4096) ^ m - 1) / ((1 : ℝ) / 4096 - 1) := geom_sum_eq hne m
  have heq : ∑ r ∈ Finset.range m, ((1 : ℝ) / 4096) ^ r =
      (4096 / 4095 : ℝ) * (1 - ((1 : ℝ) / 4096) ^ m) := by
    rw [hsum]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpow : (0 : ℝ) < ((1 : ℝ) / 4096) ^ m := by positivity
  linarith

/-- **Theorem D18-3 (`routeD_w18_superblock_lattice_animal_convergence`).**
1. For any `K ≥ 1` and `τ ≥ log K + 1`, the Fuss–Catalan lattice-animal series converges with
   `∑_{n ≥ 1} K^n e^{-τ n} ≤ 1/(e - 1) < 1`;
2. For `K_an = 79 (80/79)^80` and `σ_sb ≥ 8 (log K_an + 1)`, the `L = 64` large-polymer
   checkerboard contraction satisfies `64⁴ e^{-17 σ_sb} < 10^{-360}`. -/
theorem routeD_w18_superblock_lattice_animal_convergence
    (K τ σ_sb : ℝ) (hK : 1 ≤ K) (hτ : Real.log K + 1 ≤ τ)
    (hσ : 8 * (Real.log ((79 : ℝ) * ((80 : ℝ) / 79) ^ 80) + 1) ≤ σ_sb) :
    Summable (fun n : ℕ => K ^ (n + 1) * Real.exp (-τ * ((n + 1 : ℕ) : ℝ))) ∧
    (∑' n : ℕ, K ^ (n + 1) * Real.exp (-τ * ((n + 1 : ℕ) : ℝ))) ≤
      1 / (Real.exp 1 - 1) ∧
    1 / (Real.exp 1 - 1) < 1 ∧
    (64 : ℝ) ^ 4 * Real.exp (-17 * σ_sb) < (10 : ℝ) ^ (-360 : ℤ) := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have he_gt : (2.7 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have he1_pos : 0 < Real.exp 1 - 1 := by linarith
  have hinv_e_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom_e : HasSum (fun n : ℕ => (Real.exp (-1)) ^ (n + 1)) (1 / (Real.exp 1 - 1)) := by
    have h0 := hasSum_geometric_of_lt_one (le_of_lt (Real.exp_pos (-1))) hinv_e_lt1
    have h1 := h0.mul_left (Real.exp (-1))
    have hval : Real.exp (-1) * (1 - Real.exp (-1))⁻¹ = 1 / (Real.exp 1 - 1) := by
      rw [Real.exp_neg]
      have he0 : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      have h1ne : 1 - (Real.exp 1)⁻¹ ≠ 0 := by
        have : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      field_simp [he0, h1ne, ne_of_gt he1_pos]
    rw [hval] at h1
    exact h1.congr_fun (fun n => by rw [pow_succ'])
  have hterm_le : ∀ n : ℕ,
      K ^ (n + 1) * Real.exp (-τ * ((n + 1 : ℕ) : ℝ)) ≤ (Real.exp (-1)) ^ (n + 1) := by
    intro n
    have hKeq : K = Real.exp (Real.log K) := (Real.exp_log hKpos).symm
    have hrew : K ^ (n + 1) * Real.exp (-τ * ((n + 1 : ℕ) : ℝ)) =
        (K * Real.exp (-τ)) ^ (n + 1) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    rw [hrew]
    refine pow_le_pow_left₀ (by positivity) ?_ (n + 1)
    calc K * Real.exp (-τ)
        = Real.exp (Real.log K) * Real.exp (-τ) := by rw [← hKeq]
      _ = Real.exp (Real.log K - τ) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hsumm : Summable (fun n : ℕ => K ^ (n + 1) * Real.exp (-τ * ((n + 1 : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le hgeom_e.summable
  have htsum_le : (∑' n : ℕ, K ^ (n + 1) * Real.exp (-τ * ((n + 1 : ℕ) : ℝ))) ≤
      1 / (Real.exp 1 - 1) := by
    rw [← hgeom_e.tsum_eq]
    exact hsumm.tsum_le_tsum hterm_le hgeom_e.summable
  have hlt1 : 1 / (Real.exp 1 - 1) < 1 := by
    rw [div_lt_one he1_pos]; linarith
  -- Part 2: 64^4 * exp(-17 * σ_sb) < 10^(-360)
  have hlarge : (64 : ℝ) ^ 4 * Real.exp (-17 * σ_sb) < (10 : ℝ) ^ (-360 : ℤ) := by
    set Kan : ℝ := (79 : ℝ) * ((80 : ℝ) / 79) ^ 80 with hKan_def
    have hKan_gt200 : (200 : ℝ) < Kan := by
      have h8 : ((11 : ℝ) / 10) ≤ ((80 : ℝ) / 79) ^ 8 := by norm_num
      have h80 : ((11 : ℝ) / 10) ^ 10 ≤ ((80 : ℝ) / 79) ^ 80 := by
        calc ((11 : ℝ) / 10) ^ 10
            ≤ (((80 : ℝ) / 79) ^ 8) ^ 10 := pow_le_pow_left₀ (by norm_num) h8 10
          _ = ((80 : ℝ) / 79) ^ 80 := by rw [← pow_mul]
      have h10 : (259 : ℝ) / 100 < ((11 : ℝ) / 10) ^ 10 := by norm_num
      rw [hKan_def]
      nlinarith
    have hKan_pos : 0 < Kan := by linarith
    have h520 : (520 : ℝ) < Kan * Real.exp 1 := by nlinarith
    have hexp_136 : (520 : ℝ) ^ 136 < Real.exp (17 * σ_sb) := by
      have h1 : (Kan * Real.exp 1) ^ 136 = Real.exp (136 * (Real.log Kan + 1)) := by
        have hke : Kan * Real.exp 1 = Real.exp (Real.log Kan + 1) := by
          rw [Real.exp_add, Real.exp_log hKan_pos]
        rw [hke, ← Real.exp_nat_mul]
        push_cast; rfl
      calc (520 : ℝ) ^ 136
          < (Kan * Real.exp 1) ^ 136 := by
            exact pow_lt_pow_left₀ h520 (by norm_num) (by norm_num)
        _ = Real.exp (136 * (Real.log Kan + 1)) := h1
        _ ≤ Real.exp (17 * σ_sb) := Real.exp_le_exp.mpr (by linarith)
    have hnum : (64 : ℝ) ^ 4 * (10 : ℝ) ^ 360 < (520 : ℝ) ^ 136 := by
      have hcore : (8 : ℝ) * (10 : ℝ) ^ 28 < (52 : ℝ) ^ 17 := by norm_num
      have hcore8 : ((8 : ℝ) * (10 : ℝ) ^ 45) ^ 8 < ((52 : ℝ) ^ 17 * (10 : ℝ) ^ 17) ^ 8 := by
        refine pow_lt_pow_left₀ ?_ (by positivity) (by norm_num)
        have h1017 : (0 : ℝ) < (10 : ℝ) ^ 17 := by positivity
        have hmul := mul_lt_mul_of_pos_right hcore h1017
        have hl : (8 : ℝ) * (10 : ℝ) ^ 28 * (10 : ℝ) ^ 17 = (8 : ℝ) * (10 : ℝ) ^ 45 := by ring
        linarith
      have hL : ((8 : ℝ) * (10 : ℝ) ^ 45) ^ 8 = (64 : ℝ) ^ 4 * (10 : ℝ) ^ 360 := by
        rw [mul_pow, ← pow_mul]
        have h8 : (8 : ℝ) ^ 8 = (64 : ℝ) ^ 4 := by norm_num
        rw [h8]
      have hR : ((52 : ℝ) ^ 17 * (10 : ℝ) ^ 17) ^ 8 = (520 : ℝ) ^ 136 := by
        calc ((52 : ℝ) ^ 17 * (10 : ℝ) ^ 17) ^ 8
            = ((52 * 10 : ℝ) ^ 17) ^ 8 := by rw [← mul_pow]
          _ = (520 : ℝ) ^ 136 := by norm_num [← pow_mul]
      rw [← hL, ← hR]
      exact hcore8
    have hprod : (64 : ℝ) ^ 4 * (10 : ℝ) ^ 360 < Real.exp (17 * σ_sb) :=
      lt_trans hnum hexp_136
    have hzpow : (10 : ℝ) ^ (-360 : ℤ) = ((10 : ℝ) ^ 360)⁻¹ := by
      rw [show (-360 : ℤ) = -((360 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have hneg17 : -17 * σ_sb = -(17 * σ_sb) := by ring
    rw [hzpow, hneg17, Real.exp_neg]
    have h10p : (0 : ℝ) < (10 : ℝ) ^ 360 := by positivity
    have hep : (0 : ℝ) < Real.exp (17 * σ_sb) := Real.exp_pos _
    rw [mul_inv_lt_iff₀ hep]
    calc (64 : ℝ) ^ 4
        = ((64 : ℝ) ^ 4 * (10 : ℝ) ^ 360) * ((10 : ℝ) ^ 360)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt h10p), mul_one]
      _ < Real.exp (17 * σ_sb) * ((10 : ℝ) ^ 360)⁻¹ :=
          mul_lt_mul_of_pos_right hprod (inv_pos.mpr h10p)
      _ = ((10 : ℝ) ^ 360)⁻¹ * Real.exp (17 * σ_sb) := mul_comm _ _
  exact ⟨hsumm, htsum_le, hlt1, hlarge⟩

/-- **Theorem D18-4 (`routeD_w18_zero_collar_hole_pin_shift`).**
For `α = 18`, `b ≥ 1`, and `r = 1 / (16 * α * b) = 1 / (288 * b)`:
`0 < r ≤ 1/2`, `e^r - 1 ≤ 2 r`, and the total pin-action shift over all `64` touching `sym27`
coarse links per `2⁴` fine cell satisfies `18 * b * (e^r - 1) * 64 ≤ 8`. -/
theorem routeD_w18_zero_collar_hole_pin_shift (b : ℝ) (hb : 1 ≤ b) :
    let α : ℝ := 18
    let r : ℝ := 1 / (16 * α * b)
    r = 1 / (288 * b) ∧
    0 < r ∧
    r ≤ 1 / 2 ∧
    Real.exp r - 1 ≤ 2 * r ∧
    α * b * (Real.exp r - 1) * 64 ≤ 8 := by
  intro α r
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hr_eq : r = 1 / (288 * b) := by
    simp only [r, α]; ring
  have hr_pos : 0 < r := by
    rw [hr_eq]; positivity
  have hr_le : r ≤ 1 / 2 := by
    rw [hr_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  have hexp_le : Real.exp r - 1 ≤ 2 * r := by
    have hinv : 1 - r ≤ (Real.exp r)⁻¹ := by
      rw [← Real.exp_neg]
      have := Real.add_one_le_exp (-r)
      linarith
    have hle_div : Real.exp r ≤ 1 / (1 - r) := by
      rw [le_div_iff₀ h1mr_pos]
      have := mul_le_mul_of_nonneg_left hinv (le_of_lt (Real.exp_pos r))
      rw [mul_inv_cancel₀ (ne_of_gt (Real.exp_pos r))] at this
      linarith
    have hsub : 1 / (1 - r) - 1 ≤ 2 * r := by
      have h1 : 1 / (1 - r) - 1 = r / (1 - r) := by
        field_simp [ne_of_gt h1mr_pos]; ring
      rw [h1, div_le_iff₀ h1mr_pos]
      nlinarith
    linarith
  have hshift : α * b * (Real.exp r - 1) * 64 ≤ 8 := by
    calc α * b * (Real.exp r - 1) * 64
        ≤ α * b * (2 * r) * 64 := by
          have hcoeff : 0 ≤ α * b * 64 := by positivity
          nlinarith
      _ = 8 := by
          rw [hr_eq]
          simp only [α]
          field_simp [ne_of_gt hb_pos]
          ring
  exact ⟨hr_eq, hr_pos, hr_le, hexp_le, hshift⟩

/-! ### Axiom Audit (`8 / 8`, Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms routeD_w17_schur_trace_scalar_chord_bound
#print axioms routeD_w17_z4_manhattan_boundary_area_law
#print axioms routeD_w17_kyfan_rank_tail_logdet_split
#print axioms routeD_w17_su2_tr_F3_zero_and_triple_nonzero
#print axioms routeD_w18_coarse_to_fine_4d_distance_amplification
#print axioms routeD_w18_dim6_geometric_accumulation_cap
#print axioms routeD_w18_superblock_lattice_animal_convergence
#print axioms routeD_w18_zero_collar_hole_pin_shift

end SwarmWave18_D17_D18
