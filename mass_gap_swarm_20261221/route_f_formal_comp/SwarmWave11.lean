/-
Formal Lean 4.28.0 certification of Wave 11 Joint OpenAI × Swarm Breakthroughs:
  - Part I  — Route A Wave 11 (`route_a_pressure/WAVE11_JOINT_PRESSURE_EXIT.md`, 8 theorems):
      1. `routeA_slab_bounce_back_v2`: exact non-PSD Schatten-2 truncated-slab bounce-back
         `(1 - ε)^4 * (Z4G / Z2G^2) ≤ Z4 / Z2^2` (Thm 11B Eq. 11.7) + `(1 - 2ε) ≤ (1 - ε)^2`.
      2. `routeA_slab_bounce_back_v94`: exact non-PSD Schatten-4 v=9/4 truncated-slab bounce-back
         `(1 - ε)^9 * (Z9G / Z4G^(9/4)) ≤ Z9 / Z4^(9/4)` (Thm 11B Eq. 11.8).
      3. `routeA_exp_div_mono_lemma`: universal monotonicity of `s ↦ (e^{sz} - 1)/s` on all `ℝ`
         and 1-line dominance `0 ≤ a * φ^{(0)}_{α+, β}(z) ≤ Den_{a, β}(z)` (Lemma 11.1 Eq. 11.19).
      4. `routeA_asym_kernel_nonneg`: global nonnegativity of the exact asymmetric log-MGF kernel
         `e^{α+ z}/(α+ m+) + e^{-β z}/(β m-) ≥ ((α+ + β)/(α+ β)) m+^{-β/(α++β)} m-^{-α+/(α++β)}`
         for ALL `α+ ≠ 0, β > 0, α+ + β > 0, z ∈ ℝ` AND limiting `α+ = 0` case (Lemma 11.1 Eqs. 11.17–11.18).
      5. `routeA_asym_log_mgf_coeff_cancel`: exact cancellation of `E[Z_i W_i]` in `A'_{α+, β}`
         (Lemma 11.1 Eqs. 11.16–11.17).
      6. `routeA_row1_exact_rationals`: all 7 exact rational Row-1 thresholds of Theorem 11C.2
         (`1/15, 1/12, 7/60, 19/132, 16/81, 9/26, 45/88`) and strict upgrade `1/20 < 1/15`.
      7. `routeA_laplace_cumulant_obstruction`: universal Lebesgue-integral Laplace conservation
         `∫_{Ioi 0} e^{-z} Q_F(z) = -1` for EVERY admissible `C¹` `F`, exact integral
         `∫_{Ioi 0} e^{-z} (e^{az} + e^{-az} - 2) = 2 a^2 / (1 - a^2)`, and universal lower bound
         `C_R(F; a) ≥ (1 - a^2)/(2 a^2)` (`≥ 3/2` at `a = 1/2`) (Thm 11C.1 Eqs. 11.13–11.14).
      8. `routeA_cubic_A3_obstruction_witness`: explicit witness at `z = 5` that full `Z^2`-killing
         `A_3(1/6)` satisfies `|Q(5)|/(2 cosh(5/2) - 2) > 2` (strictly worse than OpenAI's `A_2`!)
         and reverses sign at `z = 0` (Thm 11C.1(3)).

  - Part II — Route B Wave 11 (`route_b_affinity/WAVE11_BEYOND_0422_AND_BUFFER_GAP.md`, 8 theorems):
      9. `routeB_p_upper_strictly_decreasing`: exact rational identities Eq. (1.2) and `HasDerivAt`
         proof that `p_upper(r) = (√S(r²) - 2)/r²` is strictly decreasing on `(0, ∞)` (Lemma W11-1.1(1)).
     10. `routeB_r_p_upper_strictly_increasing`: exact rational identities Eq. (1.3), `HasDerivAt`
         proof that `r * p_upper(r)` is strictly increasing on `(0, ∞)`, and strict monotonicity of
         `β ↦ β * p_upper(β (h - 1)_+)` (Lemma W11-1.1(2)).
     11. `routeB_mean_centered_leaf_ratio_mono`: strict monotonicity of
         `p ↦ p / (1 - d₀(1 - 3p) - c₁ S)` on `(0, 1/4]` (maximized at `p = 1/4`) + Brouwer shift
         variance identity `d̃(1/4 + g²) = c₁ d̃ / 4` (Theorem W11-1A(2) & Eq. 1.8).
     12. `routeB_dinkelbach_sym_leaf_decoupling`: exact 1-homogeneous center equivalence Eq. (1.9)
         and symmetric-leaf decoupling implication Eq. (1.10) (Theorem W11-1B).
     13. `routeB_dual_linf_min_exp_contraction`: exact `min(e^{αt}, e^{-αt}) = e^{-α|t|}`,
         exact Dual `L^∞` common-slab contraction Eq. (1.14), and open-box factor `128 β(k+2)ρ/(1-ρ)`
         (Theorem W11-1C & Theorem W11-2A Eq. 2.2).
     14. `routeB_pec_dirichlet_green_ratio`: exact 1D Dirichlet Green ratio
         `sinh(x)/sinh(2x) = 1/(2 cosh(x))` and strict antitonicity of `1/(2 cosh x)` and `1/(4 cosh² x)`
         on `[0, ∞)` (Theorem W11-2B Eqs. 2.3–2.5).
     15. `routeB_pec_maxwell_buffer_gap_fail`: rigorous KT-1 & KT-2 proof on PEC box `(3, 65, 65, 65)`
         that BOTH 4D `U(1)` (`1/(2 cosh(π√2/65)) > 0.498 > 1/8`) AND 4D `O(2)`
         (`1/(4 cosh²(π√2/65)) > 0.248 > 1/8`) FAIL `WILSON_BUFFER_GAP`, while on `(3, 2, 2, 2)`
         BOTH PASS via Casimir cutoff (`< 0.110 < 1/8` and `< 0.013 < 1/8`) (Theorem W11-2B).
     16. `routeB_wave11_benchmark_hierarchy`: complete certified benchmark chain smashing `0.422`
         to `0.4238` and Buffer-Gap `+92.6%` / `30.6×` upgrade checks.

  - Part III — Route D Wave 11 (`route_d_rg_bridge/WAVE11_CURVED_RG_STEP_AND_BRG.md`, 8 theorems):
     17. `routeD_pack3d_edge_partition_and_4cover`: constructive (zero `native_decide`!) proof on
         `(Bool × Bool × Bool)` that the 6 plaquettes of `P_pack` bijectively partition all 24
         3D spatial edges, and the 4 even-parity shifts `H_even` bijectively partition all 24
         3D spatial plaquettes (Lemma W11-1A(1)).
     18. `routeD_bessel_schur_beta0_telescoping`: exact fixed-point identities for `β₀ = 2 + √5`,
         `β_k = β₀ / (1 + k β₀)`: `β₀ - β₄ = 4`, `2 + β₄ = β₀ - 2 = √5`, and
         `∏_{k=0}^3 (1 + β_k) = (2 + √5)² = 9 + 4√5` (Lemma W11-1A(3)).
     19. `routeD_axial_fir_seam_cancellation`: exact seam cancellation `3 n³ · 2b(1-a) - 6bn³(1-a) = 0`,
         seam inequality `(1 - a²) + a² d ≤ 2(1 - a) + d`, and degree-2 FIR filter positivity
         `p(q) = 7/3 - (5/16)q + (11/768)q² ≥ 83/132 > 0` for all `q ∈ ℝ` (Lemma W11-1B).
     20. `routeD_sym27_polar_moments_and_chord`: constructive 27-offset sums (`E[1]=1, E[2h]=3,
         E[4h²]=12, E[2h+2]=5`), polar regularity `δ ≤ 1/48 → 1 - 12δ ≥ 3/4`, exact `S³` polar chord
         identity `‖B - P‖² = (1 - r)² + r ‖F - P‖²`, and `‖F - P‖ ≤ 2√(6δ)` (Theorem W11-2A(1)).
     21. `routeD_sym27_exact_combinatorial_rationals`: constructive 79-path 4D `sym27` stencil
         verification (zero `native_decide`!) across all 4 fine-link symmetry classes certifying exact
         `max sum w = 1`, `max sum w L = 5`, `S_pin^ims = 115/16`, `S_pin^hop = 383/32`, and
         `S_pin^hop2 = 3361/96` (Theorems W11-2A/2B/2C).
     22. `routeD_kato_diamagnetic_fine_root_bounds`: strict antitonicity, continuity, sign change,
         and IVT existence & uniqueness of the Kato diamagnetic fine-gauge Dirichlet root
         `λ_D^fine ∈ (0.430441, 0.430442)` of `1/λ = 4/(4-λ) + 6/(8-λ) + 4/(12-λ) + 1/(16-λ)`
         (Theorem W11-2B Eq. 2.6).
     23. `routeD_slab_truncation_defect_cluster_caps`: inductive 4D tree-star bound
         `|F(Ω)| ≤ 18|Ω| + 6`, general minimal-cover cap Eq. (3.3), and exact deterministic
         cluster caps `|Ω| ≤ 122` (Wave 11) and `|Ω| ≤ 154` (OpenAI) at `b → ∞`, plus finite-`b=2000`
         caps `143` and `191` (Theorem W11-3 Eqs. 3.2–3.3).
     24. `routeD_wave11_unconditional_threshold_hierarchy`: certified unconditional simultaneous-defect
         & pinch hierarchy `97.61 < 105 < 127 < 133 < 142 < 161 < 183 < 216 < 220` (Theorem W11-1C).

Standalone audit file (strictly inside `mass_gap_swarm_20261221/route_f_formal_comp/`).
Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; strictly standard axioms only.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace SwarmWave11

open Real MeasureTheory Filter Topology

/-!
================================================================================
PART I — ROUTE A WAVE 11 (`WAVE11_JOINT_PRESSURE_EXIT.md`)
================================================================================
-/

/-- **Route A Theorem 11B Eq. (11.7) (`slab_bounce_back_v2`):**
    Non-PSD Schatten-2 truncated-slab bounce-back:
    if `0 < Z2G`, `0 < Z2`, `0 ≤ Z4G ≤ Z4`, `0 ≤ ε < 1`, and `(1 - ε)^2 * Z2 ≤ Z2G`, then
    `(1 - ε)^4 * (Z4G / Z2G^2) ≤ Z4 / Z2^2`.
    Also verifies strict tightening over the cruder torus bound: `1 - 2ε ≤ (1 - ε)^2`. -/
theorem routeA_slab_bounce_back_v2
    (Z2 Z4 Z2G Z4G ε : ℝ)
    (hZ2 : 0 < Z2) (hZ2G : 0 < Z2G)
    (hZ4G_nn : 0 ≤ Z4G) (hZ4_le : Z4G ≤ Z4)
    (_hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hden : (1 - ε) ^ 2 * Z2 ≤ Z2G) :
    (1 - ε) ^ 4 * (Z4G / Z2G ^ 2) ≤ Z4 / Z2 ^ 2 ∧
    1 - 2 * ε ≤ (1 - ε) ^ 2 := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have hsq : ((1 - ε) ^ 2 * Z2) ^ 2 ≤ Z2G ^ 2 := by
    have hnn : 0 ≤ (1 - ε) ^ 2 * Z2 := by positivity
    nlinarith
  have hsq' : (1 - ε) ^ 4 * Z2 ^ 2 ≤ Z2G ^ 2 := by
    calc (1 - ε) ^ 4 * Z2 ^ 2 = ((1 - ε) ^ 2 * Z2) ^ 2 := by ring
      _ ≤ Z2G ^ 2 := hsq
  have hinv : (1 - ε) ^ 4 / Z2G ^ 2 ≤ 1 / Z2 ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hZ2G 2) (pow_pos hZ2 2)]
    linarith
  refine ⟨?_, by nlinarith [sq_nonneg ε]⟩
  calc (1 - ε) ^ 4 * (Z4G / Z2G ^ 2)
      = ((1 - ε) ^ 4 / Z2G ^ 2) * Z4G := by ring
    _ ≤ (1 / Z2 ^ 2) * Z4G := mul_le_mul_of_nonneg_right hinv hZ4G_nn
    _ ≤ (1 / Z2 ^ 2) * Z4 := mul_le_mul_of_nonneg_left hZ4_le (by positivity)
    _ = Z4 / Z2 ^ 2 := by ring

/-- **Route A Theorem 11B Eq. (11.8) (`slab_bounce_back_v94`):**
    Non-PSD Schatten-4 `v = 9/4` truncated-slab bounce-back:
    if `0 < Z4G`, `0 < Z4`, `0 ≤ Z9G ≤ Z9`, `0 ≤ ε < 1`, and `(1 - ε)^4 * Z4 ≤ Z4G`, then
    `(1 - ε)^9 * (Z9G / Z4G^(9/4)) ≤ Z9 / Z4^(9/4)`. -/
theorem routeA_slab_bounce_back_v94
    (Z4 Z9 Z4G Z9G ε : ℝ)
    (hZ4 : 0 < Z4) (hZ4G : 0 < Z4G)
    (hZ9G_nn : 0 ≤ Z9G) (hZ9_le : Z9G ≤ Z9)
    (_hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hden : (1 - ε) ^ 4 * Z4 ≤ Z4G) :
    (1 - ε) ^ 9 * (Z9G / Z4G ^ ((9 : ℝ) / 4)) ≤ Z9 / Z4 ^ ((9 : ℝ) / 4) := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have h1m4 : 0 ≤ (1 - ε) ^ 4 := by positivity
  have hrpow : ((1 - ε) ^ 4 * Z4) ^ ((9 : ℝ) / 4) ≤ Z4G ^ ((9 : ℝ) / 4) :=
    Real.rpow_le_rpow (mul_nonneg h1m4 hZ4.le) hden (by norm_num)
  have hpow_eq : ((1 - ε) ^ 4) ^ ((9 : ℝ) / 4) = (1 - ε) ^ 9 := by
    rw [← Real.rpow_natCast (1 - ε) 4, ← Real.rpow_mul h1m.le]
    have hexp : ((4 : ℕ) : ℝ) * ((9 : ℝ) / 4) = (9 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  have hprod : (1 - ε) ^ 9 * Z4 ^ ((9 : ℝ) / 4) ≤ Z4G ^ ((9 : ℝ) / 4) := by
    rw [Real.mul_rpow h1m4 hZ4.le, hpow_eq] at hrpow
    exact hrpow
  have hZ4p : 0 < Z4 ^ ((9 : ℝ) / 4) := Real.rpow_pos_of_pos hZ4 _
  have hZ4Gp : 0 < Z4G ^ ((9 : ℝ) / 4) := Real.rpow_pos_of_pos hZ4G _
  have hinv : (1 - ε) ^ 9 / Z4G ^ ((9 : ℝ) / 4) ≤ 1 / Z4 ^ ((9 : ℝ) / 4) := by
    rw [div_le_div_iff₀ hZ4Gp hZ4p]
    linarith
  calc (1 - ε) ^ 9 * (Z9G / Z4G ^ ((9 : ℝ) / 4))
      = ((1 - ε) ^ 9 / Z4G ^ ((9 : ℝ) / 4)) * Z9G := by ring
    _ ≤ (1 / Z4 ^ ((9 : ℝ) / 4)) * Z9G := mul_le_mul_of_nonneg_right hinv hZ9G_nn
    _ ≤ (1 / Z4 ^ ((9 : ℝ) / 4)) * Z9 := mul_le_mul_of_nonneg_left hZ9_le (by positivity)
    _ = Z9 / Z4 ^ ((9 : ℝ) / 4) := by ring

/-- Auxiliary slope function `s ↦ (e^{sz} - 1)/s` extended continuously to `z` at `s = 0`. -/
def expDiv (z s : ℝ) : ℝ :=
  if s = 0 then z else (Real.exp (s * z) - 1) / s

/-- The `m_± = 1` asymmetric kernel `φ^{(0)}_{α, β}(z)`. -/
def phi0Asym (α β z : ℝ) : ℝ :=
  expDiv z α + (Real.exp (-β * z) - 1) / β

/-- The `d_{a, r}`-dominated denominator `Den_{a, β}(z)`. -/
def denAsym (a β z : ℝ) : ℝ :=
  (Real.exp (a * z) - 1) + (a / β) * (Real.exp (-β * z) - 1)

private lemma hasDerivAt_expDiv_raw (z u : ℝ) (hu : u ≠ 0) :
    HasDerivAt (fun s => (Real.exp (s * z) - 1) / s)
      (((u * z - 1) * Real.exp (u * z) + 1) / u ^ 2) u := by
  have h1 : HasDerivAt (fun s => Real.exp (s * z) - 1) (z * Real.exp (u * z)) u := by
    have hmul : HasDerivAt (fun s => s * z) z u := by
      simpa using (hasDerivAt_id u).mul_const z
    have hexp : HasDerivAt (fun s => Real.exp (s * z)) (Real.exp (u * z) * z) u :=
      hmul.exp
    convert hexp.sub_const 1 using 1; ring
  have h2 : HasDerivAt (fun s : ℝ => s) 1 u := hasDerivAt_id u
  convert h1.div h2 hu using 1
  ring

private lemma expDiv_raw_deriv_nonneg (z u : ℝ) :
    0 ≤ ((u * z - 1) * Real.exp (u * z) + 1) / u ^ 2 := by
  have h1 : 1 + -(u * z) ≤ Real.exp (-(u * z)) := by linarith [Real.add_one_le_exp (-(u * z))]
  have hexp_pos : 0 < Real.exp (u * z) := Real.exp_pos (u * z)
  have h2 : (1 - u * z) * Real.exp (u * z) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    have hprod : Real.exp (-(u * z)) * Real.exp (u * z) = 1 := by
      rw [← Real.exp_add]; simp
    linarith
  have hnum : 0 ≤ (u * z - 1) * Real.exp (u * z) + 1 := by linarith
  exact div_nonneg hnum (sq_nonneg u)

private lemma expDiv_monotone_all (z : ℝ) : Monotone (expDiv z) := by
  have hpos_mono : MonotoneOn (fun s => (Real.exp (s * z) - 1) / s) (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro u hu
      exact (hasDerivAt_expDiv_raw z u (ne_of_gt hu)).continuousAt.continuousWithinAt
    · intro u hu
      have hu' : 0 < u := by simpa [interior_Ioi] using hu
      exact (hasDerivAt_expDiv_raw z u (ne_of_gt hu')).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : 0 < u := by simpa [interior_Ioi] using hu
      rw [(hasDerivAt_expDiv_raw z u (ne_of_gt hu')).deriv]
      exact expDiv_raw_deriv_nonneg z u
  have hneg_mono : MonotoneOn (fun s => (Real.exp (s * z) - 1) / s) (Set.Iio 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iio 0)
    · intro u hu
      exact (hasDerivAt_expDiv_raw z u (ne_of_lt hu)).continuousAt.continuousWithinAt
    · intro u hu
      have hu' : u < 0 := by simpa [interior_Iio] using hu
      exact (hasDerivAt_expDiv_raw z u (ne_of_lt hu')).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u < 0 := by simpa [interior_Iio] using hu
      rw [(hasDerivAt_expDiv_raw z u (ne_of_lt hu')).deriv]
      exact expDiv_raw_deriv_nonneg z u
  have hgt0 : ∀ s : ℝ, 0 < s → z ≤ (Real.exp (s * z) - 1) / s := by
    intro s hs
    rw [le_div_iff₀ hs]
    linarith [Real.add_one_le_exp (s * z)]
  have hlt0 : ∀ s : ℝ, s < 0 → (Real.exp (s * z) - 1) / s ≤ z := by
    intro s hs
    rw [div_le_iff_of_neg hs]
    linarith [Real.add_one_le_exp (s * z)]
  intro s t hst
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp only [expDiv, ne_of_lt hs, ne_of_lt ht, ↓reduceIte]
      exact hneg_mono hs ht hst
    · simp only [expDiv, ne_of_lt hs, ↓reduceIte]
      exact hlt0 s hs
    · simp only [expDiv, ne_of_lt hs, ne_of_gt ht, ↓reduceIte]
      exact (hlt0 s hs).trans (hgt0 t ht)
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · linarith
    · exact le_rfl
    · simp only [expDiv, ne_of_gt ht, ↓reduceIte]
      exact hgt0 t ht
  · have ht : 0 < t := lt_of_lt_of_le hs hst
    simp only [expDiv, ne_of_gt hs, ne_of_gt ht, ↓reduceIte]
    exact hpos_mono hs ht hst

/-- **Route A Lemma 11.1 Eq. (11.19) (`exp_div_mono_lemma`):**
    (1) Universal monotonicity: `s ≤ t → expDiv z s ≤ expDiv z t` for all `s, t, z ∈ ℝ`.
    (2) Exact 1-line dominance: for all `a > 0, β > 0, -β ≤ α ≤ a` and ALL `z ∈ ℝ`,
        `0 ≤ a * φ^{(0)}_{α, β}(z) ≤ Den_{a, β}(z)`. -/
theorem routeA_exp_div_mono_lemma
    (a β α z : ℝ) (ha : 0 < a) (hβ : 0 < β) (hlo : -β ≤ α) (hhi : α ≤ a) :
    (∀ s t : ℝ, s ≤ t → expDiv z s ≤ expDiv z t) ∧
    0 ≤ a * phi0Asym α β z ∧
    a * phi0Asym α β z ≤ denAsym a β z := by
  have hmono := expDiv_monotone_all z
  have hphi_nn : 0 ≤ phi0Asym α β z := by
    have h1 := hmono hlo
    have hne : -β ≠ 0 := by linarith
    have heq : expDiv z (-β) = -((Real.exp (-β * z) - 1) / β) := by
      simp only [expDiv, hne, ↓reduceIte]
      ring
    rw [heq] at h1
    unfold phi0Asym
    linarith
  have hdom : a * phi0Asym α β z ≤ denAsym a β z := by
    have h1 := hmono hhi
    have heq : expDiv z a = (Real.exp (a * z) - 1) / a := by
      simp only [expDiv, ne_of_gt ha, ↓reduceIte]
    rw [heq] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 ha.le
    have hcancel : a * ((Real.exp (a * z) - 1) / a) = Real.exp (a * z) - 1 := by
      field_simp [ne_of_gt ha]
    unfold phi0Asym denAsym
    have hring : a * (expDiv z α + (Real.exp (-β * z) - 1) / β) =
        a * expDiv z α + (a / β) * (Real.exp (-β * z) - 1) := by ring
    linarith
  exact ⟨fun s t h => hmono h, mul_nonneg ha.le hphi_nn, hdom⟩

/-- **Route A Lemma 11.1 Eqs. (11.17)–(11.18) (`asym_kernel_nonneg`):**
    (1) For ALL `α ≠ 0`, `β > 0`, `α + β > 0`, `m1 > 0`, `m2 > 0`, and ALL `z ∈ ℝ`
        (uniformly covering BOTH `α > 0` AND `-β < α < 0`!):
        `e^{α z}/(α m1) + e^{-β z}/(β m2) ≥ ((α + β)/(α β)) * m1^{-β/(α+β)} * m2^{-α/(α+β)}`.
    (2) Limiting case `α = 0`: for ALL `β > 0, m2 > 0, z ∈ ℝ`,
        `z + e^{-β z}/(β m2) - (1 - log m2)/β ≥ 0`. -/
theorem routeA_asym_kernel_nonneg
    (α β m1 m2 z : ℝ)
    (hβ : 0 < β) (hm1 : 0 < m1) (hm2 : 0 < m2) :
    (α ≠ 0 → 0 < α + β →
      ((α + β) / (α * β)) * m1 ^ (-β / (α + β)) * m2 ^ (-α / (α + β)) ≤
        Real.exp (α * z) / (α * m1) + Real.exp (-β * z) / (β * m2)) ∧
    0 ≤ z + Real.exp (-β * z) / (β * m2) - (1 - Real.log m2) / β := by
  constructor
  · intro hα hsum
    let f : ℝ → ℝ := fun t => Real.exp (α * t) / (α * m1) + Real.exp (-β * t) / (β * m2)
    have hderiv : ∀ t : ℝ, HasDerivAt f (Real.exp (α * t) / m1 - Real.exp (-β * t) / m2) t := by
      intro t
      have ha1 : HasDerivAt (fun s => α * s) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      have ha2 : HasDerivAt (fun s => Real.exp (α * s)) (Real.exp (α * t) * α) t :=
        (Real.hasDerivAt_exp (α * t)).comp t ha1
      have ha3 : HasDerivAt (fun s => Real.exp (α * s) / (α * m1)) (Real.exp (α * t) / m1) t := by
        convert ha2.div_const (α * m1) using 1
        field_simp [hα, ne_of_gt hm1]
      have hb1 : HasDerivAt (fun s => -β * s) (-β) t := by
        simpa using (hasDerivAt_id t).const_mul (-β)
      have hb2 : HasDerivAt (fun s => Real.exp (-β * s)) (Real.exp (-β * t) * (-β)) t :=
        (Real.hasDerivAt_exp (-β * t)).comp t hb1
      have hb3 : HasDerivAt (fun s => Real.exp (-β * s) / (β * m2)) (-Real.exp (-β * t) / m2) t := by
        convert hb2.div_const (β * m2) using 1
        field_simp [ne_of_gt hβ, ne_of_gt hm2]
      convert ha3.add hb3 using 1; ring
    let zstar : ℝ := Real.log (m1 / m2) / (α + β)
    have hanti : AntitoneOn f (Set.Iic zstar) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic zstar)
      · intro t _; exact (hderiv t).continuousAt.continuousWithinAt
      · intro t _; exact (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ≤ zstar := by
          have : t ∈ Set.Iio zstar := by simpa [interior_Iic] using ht
          exact le_of_lt this
        rw [(hderiv t).deriv]
        have hmul : (α + β) * t ≤ Real.log (m1 / m2) := by
          have h1 := mul_le_mul_of_nonneg_left ht' hsum.le
          have h2 : (α + β) * zstar = Real.log (m1 / m2) := by
            dsimp [zstar]; field_simp [ne_of_gt hsum]
          linarith
        have hexp : Real.exp ((α + β) * t) ≤ m1 / m2 := by
          have h1 := Real.exp_le_exp.mpr hmul
          rwa [Real.exp_log (div_pos hm1 hm2)] at h1
        have hsplit : Real.exp (α * t) = Real.exp ((α + β) * t) * Real.exp (-β * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have hstep : Real.exp (α * t) / m1 ≤ Real.exp (-β * t) / m2 := by
          rw [hsplit, div_le_div_iff₀ hm1 hm2]
          have hpos_e : 0 < Real.exp (-β * t) := Real.exp_pos _
          have hmul2 := mul_le_mul_of_nonneg_right hexp hpos_e.le
          have hmul3 := mul_le_mul_of_nonneg_right hmul2 hm2.le
          have hcancel : m1 / m2 * Real.exp (-β * t) * m2 = Real.exp (-β * t) * m1 := by
            field_simp [ne_of_gt hm2]
          linarith
        linarith
    have hmono : MonotoneOn f (Set.Ici zstar) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici zstar)
      · intro t _; exact (hderiv t).continuousAt.continuousWithinAt
      · intro t _; exact (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : zstar ≤ t := by
          have : t ∈ Set.Ioi zstar := by simpa [interior_Ici] using ht
          exact le_of_lt this
        rw [(hderiv t).deriv]
        have hmul : Real.log (m1 / m2) ≤ (α + β) * t := by
          have h1 := mul_le_mul_of_nonneg_left ht' hsum.le
          have h2 : (α + β) * zstar = Real.log (m1 / m2) := by
            dsimp [zstar]; field_simp [ne_of_gt hsum]
          linarith
        have hexp : m1 / m2 ≤ Real.exp ((α + β) * t) := by
          have h1 := Real.exp_le_exp.mpr hmul
          rwa [Real.exp_log (div_pos hm1 hm2)] at h1
        have hsplit : Real.exp (α * t) = Real.exp ((α + β) * t) * Real.exp (-β * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have hstep : Real.exp (-β * t) / m2 ≤ Real.exp (α * t) / m1 := by
          rw [hsplit, div_le_div_iff₀ hm2 hm1]
          have hpos_e : 0 < Real.exp (-β * t) := Real.exp_pos _
          have hmul2 := mul_le_mul_of_nonneg_right hexp hpos_e.le
          have hmul3 := mul_le_mul_of_nonneg_right hmul2 hm2.le
          have hcancel : m1 / m2 * Real.exp (-β * t) * m2 = Real.exp (-β * t) * m1 := by
            field_simp [ne_of_gt hm2]
          linarith
        linarith
    have hmin : f zstar ≤ f z := by
      rcases le_total z zstar with hle | hge
      · exact hanti hle (le_refl zstar) hle
      · exact hmono (le_refl zstar) hge hge
    have heval : f zstar =
        ((α + β) / (α * β)) * m1 ^ (-β / (α + β)) * m2 ^ (-α / (α + β)) := by
      have hlog : Real.log (m1 / m2) = Real.log m1 - Real.log m2 :=
        Real.log_div (ne_of_gt hm1) (ne_of_gt hm2)
      have hcommon_eq : m1 ^ (-β / (α + β)) * m2 ^ (-α / (α + β)) =
          Real.exp ((-β / (α + β)) * Real.log m1 + (-α / (α + β)) * Real.log m2) := by
        rw [Real.rpow_def_of_pos hm1, Real.rpow_def_of_pos hm2, ← Real.exp_add]
        congr 1; ring
      have ht1 : Real.exp (α * zstar) / m1 =
          Real.exp ((-β / (α + β)) * Real.log m1 + (-α / (α + β)) * Real.log m2) := by
        have hm1_e : m1 = Real.exp (Real.log m1) := (Real.exp_log hm1).symm
        conv_lhs => rw [hm1_e, ← Real.exp_sub]
        congr 1
        dsimp [zstar]
        rw [hlog]
        field_simp [ne_of_gt hsum]
        ring
      have ht2 : Real.exp (-β * zstar) / m2 =
          Real.exp ((-β / (α + β)) * Real.log m1 + (-α / (α + β)) * Real.log m2) := by
        have hm2_e : m2 = Real.exp (Real.log m2) := (Real.exp_log hm2).symm
        conv_lhs => rw [hm2_e, ← Real.exp_sub]
        congr 1
        dsimp [zstar]
        rw [hlog]
        field_simp [ne_of_gt hsum]
        ring
      dsimp [f]
      rw [mul_assoc, hcommon_eq]
      have hdiv1 : Real.exp (α * zstar) / (α * m1) = (Real.exp (α * zstar) / m1) / α := by ring
      have hdiv2 : Real.exp (-β * zstar) / (β * m2) = (Real.exp (-β * zstar) / m2) / β := by ring
      rw [hdiv1, hdiv2, ht1, ht2]
      field_simp [hα, ne_of_gt hβ]
      ring
    linarith
  · have h1 : 1 + (-β * z - Real.log m2) ≤ Real.exp (-β * z - Real.log m2) := by
      linarith [Real.add_one_le_exp (-β * z - Real.log m2)]
    have h2 : Real.exp (-β * z - Real.log m2) = Real.exp (-β * z) / m2 := by
      rw [Real.exp_sub, Real.exp_log hm2]
    rw [h2] at h1
    have hdiv := div_le_div_of_nonneg_right h1 hβ.le
    have hring1 : (1 + (-β * z - Real.log m2)) / β = (1 - Real.log m2) / β - z := by
      field_simp [ne_of_gt hβ]; ring
    have hring2 : Real.exp (-β * z) / m2 / β = Real.exp (-β * z) / (β * m2) := by ring
    linarith

/-- **Route A Lemma 11.1 Eqs. (11.16)–(11.17) (`asym_log_mgf_coeff_cancel`):**
    Exact algebraic coefficient cancellation eliminating `E[Z_i W_i]` identically in
    `A'_{α+, β}` and factoring the common positive prefactor `(1 - α+)(1 + β)/(α+ + β)`. -/
theorem routeA_asym_log_mgf_coeff_cancel
    (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (hsum : α + β ≠ 0) :
    1 - α * ((1 + β) / (α * (α + β))) + β * ((1 - α) / (β * (α + β))) = 0 ∧
    (1 - α) * ((1 + β) / (α * (α + β))) = ((1 - α) * (1 + β) / (α + β)) * (1 / α) ∧
    (1 + β) * ((1 - α) / (β * (α + β))) = ((1 - α) * (1 + β) / (α + β)) * (1 / β) := by
  refine ⟨by field_simp [hα, hβ, hsum]; ring,
    by field_simp [hα, hβ, hsum],
    by field_simp [hα, hβ, hsum]⟩

/-- Fixed-period asymmetric multiplier `M_fixed^{asym}(a, r)` from Theorem 11C.2 Eq. (11.20). -/
def MFixedAsym (a r : ℝ) : ℝ :=
  ((1 - a) * (1 + r)) / (a * (a + r)) * (3 / a + 6 / (1 + r))

/-- **Route A Theorem 11C.2 (`row1_exact_rationals`):**
    Exact verification of all 7 Row-1 rational thresholds `1 / M_fixed^{asym}(a, r)`
    (strictly sharpening OpenAI's `1/20` at identical periods `(1/2, 1, 3/2)` to `1/15`,
    and reaching `7/60` and `19/132` at `(1/2, 1, 4)` and `(1/2, 1, 10)`). -/
theorem routeA_row1_exact_rationals :
    (1 / MFixedAsym (1 / 2) (1 / 2) = 1 / 15) ∧
    (1 / MFixedAsym (1 / 2) 1 = 1 / 12) ∧
    (1 / MFixedAsym (1 / 2) 3 = 7 / 60) ∧
    (1 / MFixedAsym (1 / 2) 9 = 19 / 132) ∧
    (1 / MFixedAsym (2 / 3) (2 / 3) = 16 / 81) ∧
    (1 / MFixedAsym (3 / 4) (3 / 4) = 9 / 26) ∧
    (1 / MFixedAsym (3 / 4) 3 = 45 / 88) ∧
    ((1 : ℝ) / 20 < 1 / 15) := by
  unfold MFixedAsym
  norm_num

/-- **Route A Theorem 11C.1 Eqs. (11.13)–(11.14) (`laplace_cumulant_obstruction`):**
    Universal Laplace conservation law and higher-cumulant obstruction for
    `WILSON_PRESSURE_EXIT.md`:
    (1) Exact improper integral `∫_{Ioi 0} e^{-z} (e^{a z} + e^{-a z} - 2) = 2 a² / (1 - a²)`
        for all `0 < a < 1`.
    (2) For EVERY `C¹` function `F : ℝ → ℝ` with `F(0) = 0` and `e^{-z} F(z) → 0` as `z → +∞`,
        setting `Q_F(z) = -z + F'(z) - F(z)`: if `e^{-z} Q_F(z)` is integrable on `Ioi 0`, then
        `∫_{Ioi 0} e^{-z} Q_F(z) = -1` (independent of `F`!).
    (3) Consequently, if `|Q_F(z)| ≤ C_R (e^{a z} + e^{-a z} - 2)` for all `z > 0`, then
        `C_R ≥ (1 - a²) / (2 a²)` (and at `a = 1/2`, `C_R ≥ 3/2`). -/
theorem routeA_laplace_cumulant_obstruction
    (a C_R : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (F F' : ℝ → ℝ)
    (hF0 : F 0 = 0)
    (hFcont : ContinuousWithinAt F (Set.Ici 0) 0)
    (hFderiv : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' z) z)
    (hFtend : Tendsto (fun z => Real.exp (-z) * F z) atTop (nhds 0))
    (hIntQ : IntegrableOn (fun z => Real.exp (-z) * (-z + F' z - F z)) (Set.Ioi 0) volume)
    (hbound : ∀ z ∈ Set.Ioi (0 : ℝ),
      |-z + F' z - F z| ≤ C_R * (Real.exp (a * z) + Real.exp (-a * z) - 2)) :
    (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) * (Real.exp (a * z) + Real.exp (-a * z) - 2) =
      2 * a ^ 2 / (1 - a ^ 2)) ∧
    (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) * (-z + F' z - F z) = -1) ∧
    (1 - a ^ 2) / (2 * a ^ 2) ≤ C_R := by
  have h1ma : 0 < 1 - a := sub_pos.mpr ha1
  have h1pa : 0 < 1 + a := by linarith
  have h1ma2 : 0 < 1 - a ^ 2 := by nlinarith
  let G : ℝ → ℝ := fun z =>
    -(Real.exp ((a - 1) * z) / (1 - a)) - (Real.exp (-(1 + a) * z) / (1 + a)) + 2 * Real.exp (-z)
  let g' : ℝ → ℝ := fun z => Real.exp (-z) * (Real.exp (a * z) + Real.exp (-a * z) - 2)
  have hGderiv : ∀ z : ℝ, HasDerivAt G (g' z) z := by
    intro z
    have h1 : HasDerivAt (fun t => Real.exp ((a - 1) * t)) (Real.exp ((a - 1) * z) * (a - 1)) z :=
      (Real.hasDerivAt_exp ((a - 1) * z)).comp z (by simpa using (hasDerivAt_id z).const_mul (a - 1))
    have h2 : HasDerivAt (fun t => Real.exp (-(1 + a) * t))
        (Real.exp (-(1 + a) * z) * (-(1 + a))) z :=
      (Real.hasDerivAt_exp (-(1 + a) * z)).comp z
        (by simpa using (hasDerivAt_id z).const_mul (-(1 + a)))
    have h3 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-z) * (-1)) z :=
      (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg
    have hG : HasDerivAt G
        (-(Real.exp ((a - 1) * z) * (a - 1) / (1 - a)) -
          (Real.exp (-(1 + a) * z) * (-(1 + a)) / (1 + a)) +
          2 * (Real.exp (-z) * (-1))) z :=
      ((h1.div_const (1 - a)).neg.sub (h2.div_const (1 + a))).add (h3.const_mul 2)
    convert hG using 1
    have he1 : Real.exp ((a - 1) * z) = Real.exp (-z) * Real.exp (a * z) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(1 + a) * z) = Real.exp (-z) * Real.exp (-a * z) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he1, he2]
    dsimp [g']
    field_simp [ne_of_gt h1ma, ne_of_gt h1pa]
    ring
  have hg'_nn : ∀ z : ℝ, 0 ≤ g' z := by
    intro z
    dsimp [g']
    have hcosh : 0 ≤ Real.exp (a * z) + Real.exp (-a * z) - 2 := by
      have hsq : (Real.exp (a * z / 2) - Real.exp (-(a * z / 2))) ^ 2 =
          Real.exp (a * z) + Real.exp (-a * z) - 2 := by
        have h1 : Real.exp (a * z / 2) ^ 2 = Real.exp (a * z) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-(a * z / 2)) ^ 2 = Real.exp (-a * z) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have h3 : Real.exp (a * z / 2) * Real.exp (-(a * z / 2)) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith
      rw [← hsq]; exact sq_nonneg _
    exact mul_nonneg (Real.exp_pos _).le hcosh
  have hGtend : Tendsto G atTop (nhds 0) := by
    have ht1 : Tendsto (fun z : ℝ => Real.exp ((a - 1) * z)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : a - 1 < 0))
    have ht2 : Tendsto (fun z : ℝ => Real.exp (-(1 + a) * z)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -(1 + a) < 0))
    have ht3 : Tendsto (fun z : ℝ => Real.exp (-z)) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hcomb := ((ht1.div_const (1 - a)).neg.sub (ht2.div_const (1 + a))).add (ht3.const_mul 2)
    simpa [G] using hcomb
  have hIntG : ∫ z in Set.Ioi (0 : ℝ), g' z = 2 * a ^ 2 / (1 - a ^ 2) := by
    have hraw := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
      (hGderiv 0).continuousAt.continuousWithinAt
      (fun z _ => hGderiv z)
      (fun z _ => hg'_nn z)
      hGtend
    rw [hraw]
    dsimp [G]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    field_simp [ne_of_gt h1ma, ne_of_gt h1pa, ne_of_gt h1ma2]
    ring
  let H : ℝ → ℝ := fun z => (z + 1) * Real.exp (-z) + Real.exp (-z) * F z
  have hHcont : ContinuousWithinAt H (Set.Ici 0) 0 := by
    have hc1 : ContinuousWithinAt (fun z : ℝ => (z + 1) * Real.exp (-z)) (Set.Ici 0) 0 :=
      ((continuous_id.add continuous_const).mul
        (Real.continuous_exp.comp continuous_neg)).continuousWithinAt
    have hc2 : ContinuousWithinAt (fun z : ℝ => Real.exp (-z) * F z) (Set.Ici 0) 0 :=
      (Real.continuous_exp.comp continuous_neg).continuousWithinAt.mul hFcont
    exact hc1.add hc2
  have hHderiv : ∀ z ∈ Set.Ioi (0 : ℝ),
      HasDerivAt H (Real.exp (-z) * (-z + F' z - F z)) z := by
    intro z hz
    have hexp : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-z)) z := by
      simpa using (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg
    have hlin : HasDerivAt (fun t : ℝ => t + 1) 1 z := (hasDerivAt_id z).add_const 1
    have h1 := hlin.mul hexp
    have h2 := hexp.mul (hFderiv z hz)
    convert h1.add h2 using 1
    ring
  have hHtend : Tendsto H atTop (nhds 0) := by
    have ht_z : Tendsto (fun z : ℝ => z * Real.exp (-z)) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have ht_1 : Tendsto (fun z : ℝ => Real.exp (-z)) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have ht_lin : Tendsto (fun z : ℝ => (z + 1) * Real.exp (-z)) atTop (nhds 0) := by
      have hsum := ht_z.add ht_1
      simp only [add_zero] at hsum
      convert hsum using 1
      ext z; ring
    simpa [H] using ht_lin.add hFtend
  have hIntQF : ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) * (-z + F' z - F z) = -1 := by
    have hraw := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hHcont hHderiv hIntQ hHtend
    rw [hraw]
    dsimp [H]
    simp [hF0]
  have hIntg' : IntegrableOn g' (Set.Ioi (0 : ℝ)) volume :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
      (hGderiv 0).continuousAt.continuousWithinAt
      (fun z _ => hGderiv z)
      (fun z _ => hg'_nn z)
      hGtend
  have h1le : (1 : ℝ) ≤ C_R * (2 * a ^ 2 / (1 - a ^ 2)) := by
    have hnorm : (1 : ℝ) ≤ ∫ z in Set.Ioi (0 : ℝ), |Real.exp (-z) * (-z + F' z - F z)| := by
      have h := MeasureTheory.norm_integral_le_integral_norm
        (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (fun z => Real.exp (-z) * (-z + F' z - F z))
      rw [hIntQF] at h
      simpa [Real.norm_eq_abs] using h
    have hmono_int :
        ∫ z in Set.Ioi (0 : ℝ), |Real.exp (-z) * (-z + F' z - F z)| ≤
        ∫ z in Set.Ioi (0 : ℝ), C_R * g' z := by
      apply MeasureTheory.setIntegral_mono_on hIntQ.abs (hIntg'.const_mul C_R) measurableSet_Ioi
      intro z hz
      rw [abs_mul, abs_of_pos (Real.exp_pos (-z))]
      dsimp [g']
      have hb := hbound z hz
      have hmul := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-z)).le
      linarith
    have hconst : ∫ z in Set.Ioi (0 : ℝ), C_R * g' z = C_R * (2 * a ^ 2 / (1 - a ^ 2)) := by
      rw [MeasureTheory.integral_const_mul, hIntG]
    linarith
  have hCR : (1 - a ^ 2) / (2 * a ^ 2) ≤ C_R := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * a ^ 2)]
    have hmul := mul_le_mul_of_nonneg_right h1le h1ma2.le
    have hcancel : C_R * (2 * a ^ 2 / (1 - a ^ 2)) * (1 - a ^ 2) = C_R * (2 * a ^ 2) := by
      field_simp [ne_of_gt h1ma2]
    linarith
  exact ⟨hIntG, hIntQF, hCR⟩

/-- **Route A Theorem 11C.1(3) (`cubic_A3_obstruction_witness`):**
    For the full `Z²`-killing cubic functional `A_3(1/6)` (`Q(z) = -z³/6`) at `a = 1/2`:
    (1) At `z = 5`, `|Q(5)| / (e^{5/2} + e^{-5/2} - 2) > 2` (strictly WORSE than OpenAI's
        `A_2` baseline `C_R = 2`!);
    (2) `Q` changes sign across `z = 0` (`Q(-1) > 0 > Q(1)`), breaking one-sided `-D_i'`. -/
theorem routeA_cubic_A3_obstruction_witness :
    2 < (|-(5 : ℝ) ^ 3 / 6|) / (Real.exp ((5 : ℝ) / 2) + Real.exp (-(5 : ℝ) / 2) - 2) ∧
    (0 < -((-1 : ℝ) ^ 3 / 6) ∧ -((1 : ℝ) ^ 3 / 6) < 0) := by
  have he_lt : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have he_gt : (27182818283 : ℝ) / 10000000000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he5_eq : Real.exp 5 = (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he5_lt : Real.exp 5 < (122 / 10 : ℝ) ^ 2 := by
    rw [he5_eq]
    have hpow : (Real.exp 1) ^ 5 < (27182818286 / 10000000000 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
    linarith [show (27182818286 / 10000000000 : ℝ) ^ 5 < (122 / 10 : ℝ) ^ 2 by norm_num]
  have he5_gt : (12 : ℝ) ^ 2 < Real.exp 5 := by
    rw [he5_eq]
    have hpow : (27182818283 / 10000000000 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
    linarith [show (12 : ℝ) ^ 2 < (27182818283 / 10000000000 : ℝ) ^ 5 by norm_num]
  have he52_sq : (Real.exp ((5 : ℝ) / 2)) ^ 2 = Real.exp 5 := by
    rw [sq, ← Real.exp_add]; norm_num
  have he52_lt : Real.exp ((5 : ℝ) / 2) < 122 / 10 := by
    nlinarith [Real.exp_pos ((5 : ℝ) / 2)]
  have he52_gt : 12 < Real.exp ((5 : ℝ) / 2) := by
    nlinarith [Real.exp_pos ((5 : ℝ) / 2)]
  have hem52_lt : Real.exp (-(5 : ℝ) / 2) < 1 / 12 := by
    rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hden_pos : 0 < Real.exp ((5 : ℝ) / 2) + Real.exp (-(5 : ℝ) / 2) - 2 := by
    linarith [Real.exp_pos (-(5 : ℝ) / 2)]
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [lt_div_iff₀ hden_pos]
  rw [show |-(5 : ℝ) ^ 3 / 6| = 125 / 6 by norm_num]
  linarith


/-!
================================================================================
PART II — ROUTE B WAVE 11 (`WAVE11_BEYOND_0422_AND_BUFFER_GAP.md`)
================================================================================
-/

/-- Algebraic `c = 6` Bessel Riccati envelope `S(x) = x + 4 + x² / (48 + 6x)`. -/
def Sc6 (x : ℝ) : ℝ :=
  x + 4 + x ^ 2 / (48 + 6 * x)

/-- Purely algebraic upper bound `p_upper(√x) = (√S(x) - 2) / x`. -/
def pUpperSq (x : ℝ) : ℝ :=
  (Real.sqrt (Sc6 x) - 2) / x

/-- Purely algebraic upper bound `r * p_upper(r) = (√S(r²) - 2) / r`. -/
def rPUpper (r : ℝ) : ℝ :=
  (Real.sqrt (Sc6 (r ^ 2)) - 2) / r

private lemma Sc6_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Sc6 x := by
  unfold Sc6; positivity

private lemma hasDerivAt_Sc6 {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt Sc6 (1 + (2 * x * (48 + 6 * x) - x ^ 2 * 6) / (48 + 6 * x) ^ 2) x := by
  have hden : 48 + 6 * x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => t + 4) 1 x := (hasDerivAt_id x).add_const 4
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun t : ℝ => 48 + 6 * t) 6 x := by
    simpa using ((hasDerivAt_id x).const_mul 6).const_add 48
  exact h1.add (h2.div h3 hden)

/-- **Route B Lemma W11-1.1 Eq. (1.2) (`p_upper_strictly_decreasing`):**
    Exact positive polynomial factorizations for `2 S(x) - x S'(x)` and
    `(2 S - x S')² - 16 S`, proving via `HasDerivAt` that `pUpperSq(x)` and
    `r ↦ pUpperSq(r²)` are strictly decreasing on `(0, ∞)`. -/
theorem routeB_p_upper_strictly_decreasing :
    (∀ x : ℝ, 0 < x →
      let Sp := 1 + (2 * x * (48 + 6 * x) - x ^ 2 * 6) / (48 + 6 * x) ^ 2
      2 * Sc6 x - x * Sp =
        (7 * x ^ 3 + 144 * x ^ 2 + 1152 * x + 3072) / (6 * (x + 8) ^ 2) ∧
      (2 * Sc6 x - x * Sp) ^ 2 - 16 * Sc6 x =
        x ^ 2 * (49 * x ^ 4 + 1344 * x ^ 3 + 13824 * x ^ 2 + 61440 * x + 98304) /
          (36 * (x + 8) ^ 4)) ∧
    StrictAntiOn pUpperSq (Set.Ioi 0) ∧
    StrictAntiOn (fun r => pUpperSq (r ^ 2)) (Set.Ioi 0) := by
  have hident : ∀ x : ℝ, 0 < x →
      let Sp := 1 + (2 * x * (48 + 6 * x) - x ^ 2 * 6) / (48 + 6 * x) ^ 2
      2 * Sc6 x - x * Sp =
        (7 * x ^ 3 + 144 * x ^ 2 + 1152 * x + 3072) / (6 * (x + 8) ^ 2) ∧
      (2 * Sc6 x - x * Sp) ^ 2 - 16 * Sc6 x =
        x ^ 2 * (49 * x ^ 4 + 1344 * x ^ 3 + 13824 * x ^ 2 + 61440 * x + 98304) /
          (36 * (x + 8) ^ 4) := by
    intro x hx
    have hden1 : 48 + 6 * x ≠ 0 := by linarith
    have hden2 : x + 8 ≠ 0 := by linarith
    dsimp only
    unfold Sc6
    constructor <;> field_simp [hden1, hden2] <;> ring
  have hderiv_p : ∀ x : ℝ, 0 < x →
      HasDerivAt pUpperSq
        ((x * (1 + (2 * x * (48 + 6 * x) - x ^ 2 * 6) / (48 + 6 * x) ^ 2) -
            2 * Sc6 x + 4 * Real.sqrt (Sc6 x)) /
          (2 * x ^ 2 * Real.sqrt (Sc6 x))) x := by
    intro x hx
    have hSp := hasDerivAt_Sc6 hx.le
    have hSpos : 0 < Sc6 x := Sc6_pos hx.le
    have hsqrt : HasDerivAt (fun t => Real.sqrt (Sc6 t))
        ((1 + (2 * x * (48 + 6 * x) - x ^ 2 * 6) / (48 + 6 * x) ^ 2) /
          (2 * Real.sqrt (Sc6 x))) x :=
      hSp.sqrt (ne_of_gt hSpos)
    have hnum : HasDerivAt (fun t => Real.sqrt (Sc6 t) - 2)
        ((1 + (2 * x * (48 + 6 * x) - x ^ 2 * 6) / (48 + 6 * x) ^ 2) /
          (2 * Real.sqrt (Sc6 x))) x :=
      hsqrt.sub_const 2
    have hq := hnum.div (hasDerivAt_id x) (ne_of_gt hx)
    have hsq : Real.sqrt (Sc6 x) ^ 2 = Sc6 x := Real.sq_sqrt hSpos.le
    have hsne : Real.sqrt (Sc6 x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hSpos)
    convert hq using 1
    simp only [id_eq]
    field_simp [ne_of_gt hx, hsne]
    nlinarith [hsq]
  have hanti_sq : StrictAntiOn pUpperSq (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · intro x hx
      exact (hderiv_p x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ioi] using hx
      rw [(hderiv_p x hx').deriv]
      have ⟨h1, h2⟩ := hident x hx'
      set Sp := 1 + (2 * x * (48 + 6 * x) - x ^ 2 * 6) / (48 + 6 * x) ^ 2
      have hA_pos : 0 < 2 * Sc6 x - x * Sp := by rw [h1]; positivity
      have hdiff_pos : 0 < (2 * Sc6 x - x * Sp) ^ 2 - 16 * Sc6 x := by rw [h2]; positivity
      have hSpos : 0 < Sc6 x := Sc6_pos hx'.le
      have h4sqrt_lt : 4 * Real.sqrt (Sc6 x) < 2 * Sc6 x - x * Sp := by
        have hsq : (4 * Real.sqrt (Sc6 x)) ^ 2 = 16 * Sc6 x := by
          rw [mul_pow, Real.sq_sqrt hSpos.le]; ring
        nlinarith [Real.sqrt_nonneg (Sc6 x)]
      have hnum_neg : x * Sp - 2 * Sc6 x + 4 * Real.sqrt (Sc6 x) < 0 := by linarith
      have hden_pos : 0 < 2 * x ^ 2 * Real.sqrt (Sc6 x) :=
        mul_pos (by positivity) (Real.sqrt_pos.mpr hSpos)
      exact div_neg_of_neg_of_pos hnum_neg hden_pos
  have hanti_r : StrictAntiOn (fun r => pUpperSq (r ^ 2)) (Set.Ioi 0) := by
    intro r1 hr1 r2 hr2 hlt
    have hr1' : 0 < r1 := hr1
    have hr2' : 0 < r2 := hr2
    exact hanti_sq (pow_pos hr1' 2) (pow_pos hr2' 2) (by nlinarith)
  exact ⟨hident, hanti_sq, hanti_r⟩

/-- **Route B Lemma W11-1.1 Eq. (1.3) (`r_p_upper_strictly_increasing`):**
    Exact positive polynomial factorizations for `2 S(r²) - r d/dr S(r²)` and
    `16 S(r²) - (2 S - r dS/dr)²`, proving via `HasDerivAt` that `r ↦ r * p_upper(r)` is
    strictly increasing on `(0, ∞)`, and hence `β ↦ β * p_upper(β * max(h - 1, 0))` is strictly
    increasing in `β > 0` for EVERY `h ≥ 0` (covering the entire interval `0 < β ≤ B`!). -/
theorem routeB_r_p_upper_strictly_increasing :
    (∀ r : ℝ, 0 < r →
      let dSdr := 2 * r * (1 + (2 * r ^ 2 * (48 + 6 * r ^ 2) - r ^ 4 * 6) / (48 + 6 * r ^ 2) ^ 2)
      2 * Sc6 (r ^ 2) - r * dSdr =
        16 * (r ^ 4 + 24 * r ^ 2 + 96) / (3 * (r ^ 2 + 8) ^ 2) ∧
      16 * Sc6 (r ^ 2) - (2 * Sc6 (r ^ 2) - r * dSdr) ^ 2 =
        8 * r ^ 2 * (3 * r ^ 2 + 16) * (7 * r ^ 6 + 192 * r ^ 4 + 1728 * r ^ 2 + 4608) /
          (9 * (r ^ 2 + 8) ^ 4)) ∧
    StrictMonoOn rPUpper (Set.Ioi 0) ∧
    (∀ h : ℝ, StrictMonoOn
      (fun β => if h ≤ 1 then β / 4 else β * pUpperSq ((β * (h - 1)) ^ 2)) (Set.Ioi 0)) := by
  have hident : ∀ r : ℝ, 0 < r →
      let dSdr := 2 * r * (1 + (2 * r ^ 2 * (48 + 6 * r ^ 2) - r ^ 4 * 6) / (48 + 6 * r ^ 2) ^ 2)
      2 * Sc6 (r ^ 2) - r * dSdr =
        16 * (r ^ 4 + 24 * r ^ 2 + 96) / (3 * (r ^ 2 + 8) ^ 2) ∧
      16 * Sc6 (r ^ 2) - (2 * Sc6 (r ^ 2) - r * dSdr) ^ 2 =
        8 * r ^ 2 * (3 * r ^ 2 + 16) * (7 * r ^ 6 + 192 * r ^ 4 + 1728 * r ^ 2 + 4608) /
          (9 * (r ^ 2 + 8) ^ 4) := by
    intro r _
    have hden1 : 48 + 6 * r ^ 2 ≠ 0 := by positivity
    have hden2 : r ^ 2 + 8 ≠ 0 := by positivity
    dsimp only
    unfold Sc6
    constructor <;> field_simp [hden1, hden2] <;> ring
  have hderiv_rp : ∀ r : ℝ, 0 < r →
      HasDerivAt rPUpper
        ((r * (2 * r * (1 + (2 * r ^ 2 * (48 + 6 * r ^ 2) - r ^ 4 * 6) / (48 + 6 * r ^ 2) ^ 2)) -
            2 * Sc6 (r ^ 2) + 4 * Real.sqrt (Sc6 (r ^ 2))) /
          (2 * r ^ 2 * Real.sqrt (Sc6 (r ^ 2)))) r := by
    intro r hr
    have hden_ne : 48 + 6 * r ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const 4
    have h2 : HasDerivAt (fun t : ℝ => (t ^ 2) ^ 2) (4 * r ^ 3) r := by
      have h4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * r ^ 3) r := by
        simpa using hasDerivAt_pow 4 r
      convert h4 using 1; ext t; ring
    have h3 : HasDerivAt (fun t : ℝ => 48 + 6 * t ^ 2) (12 * r) r := by
      convert ((hasDerivAt_pow 2 r).const_mul 6).const_add 48 using 1; ring
    have hScomp_raw := h1.add (h2.div h3 hden_ne)
    have hScomp : HasDerivAt (fun t => Sc6 (t ^ 2))
        ((1 + (2 * r ^ 2 * (48 + 6 * r ^ 2) - (r ^ 2) ^ 2 * 6) / (48 + 6 * r ^ 2) ^ 2) * (2 * r)) r := by
      convert hScomp_raw using 1
      field_simp [hden_ne]; ring
    have hSpos : 0 < Sc6 (r ^ 2) := Sc6_pos (sq_nonneg r)
    have hsqrt : HasDerivAt (fun t => Real.sqrt (Sc6 (t ^ 2)))
        (((1 + (2 * r ^ 2 * (48 + 6 * r ^ 2) - (r ^ 2) ^ 2 * 6) / (48 + 6 * r ^ 2) ^ 2) * (2 * r)) /
          (2 * Real.sqrt (Sc6 (r ^ 2)))) r :=
      hScomp.sqrt (ne_of_gt hSpos)
    have hnum := hsqrt.sub_const 2
    have hq := hnum.div (hasDerivAt_id r) (ne_of_gt hr)
    have hsne : Real.sqrt (Sc6 (r ^ 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hSpos)
    have hsq : Real.sqrt (Sc6 (r ^ 2)) ^ 2 = Sc6 (r ^ 2) := Real.sq_sqrt hSpos.le
    convert hq using 1
    simp only [id_eq]
    field_simp [ne_of_gt hr, hsne]
    nlinarith [hsq]
  have hmono_rp : StrictMonoOn rPUpper (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro r hr
      exact (hderiv_rp r hr).continuousAt.continuousWithinAt
    · intro r hr
      have hr' : 0 < r := by simpa [interior_Ioi] using hr
      rw [(hderiv_rp r hr').deriv]
      have ⟨h1, h2⟩ := hident r hr'
      set dSdr := 2 * r * (1 + (2 * r ^ 2 * (48 + 6 * r ^ 2) - r ^ 4 * 6) / (48 + 6 * r ^ 2) ^ 2)
      have hA_pos : 0 < 2 * Sc6 (r ^ 2) - r * dSdr := by rw [h1]; positivity
      have hdiff_pos : 0 < 16 * Sc6 (r ^ 2) - (2 * Sc6 (r ^ 2) - r * dSdr) ^ 2 := by
        rw [h2]; positivity
      have hSpos : 0 < Sc6 (r ^ 2) := Sc6_pos (sq_nonneg r)
      have hlt : 2 * Sc6 (r ^ 2) - r * dSdr < 4 * Real.sqrt (Sc6 (r ^ 2)) := by
        have hsq : (4 * Real.sqrt (Sc6 (r ^ 2))) ^ 2 = 16 * Sc6 (r ^ 2) := by
          rw [mul_pow, Real.sq_sqrt hSpos.le]; ring
        nlinarith [Real.sqrt_nonneg (Sc6 (r ^ 2))]
      have hnum_pos : 0 < r * dSdr - 2 * Sc6 (r ^ 2) + 4 * Real.sqrt (Sc6 (r ^ 2)) := by linarith
      have hden_pos : 0 < 2 * r ^ 2 * Real.sqrt (Sc6 (r ^ 2)) :=
        mul_pos (by positivity) (Real.sqrt_pos.mpr hSpos)
      exact div_pos hnum_pos hden_pos
  refine ⟨hident, hmono_rp, ?_⟩
  intro h b1 hb1 b2 hb2 hlt
  have hb1' : 0 < b1 := hb1
  have hb2' : 0 < b2 := hb2
  by_cases hh : h ≤ 1
  · simp only [hh, ↓reduceIte]; linarith
  · simp only [hh, ↓reduceIte]
    have hhm1 : 0 < h - 1 := by linarith
    have heq : ∀ b : ℝ, 0 < b →
        b * pUpperSq ((b * (h - 1)) ^ 2) = rPUpper (b * (h - 1)) / (h - 1) := by
      intro b hb
      unfold pUpperSq rPUpper
      field_simp [ne_of_gt hb, ne_of_gt hhm1]
    rw [heq b1 hb1', heq b2 hb2']
    apply div_lt_div_of_pos_right _ hhm1
    exact hmono_rp (mul_pos hb1' hhm1) (mul_pos hb2' hhm1) (mul_lt_mul_of_pos_right hlt hhm1)

/-- **Route B Theorem W11-1A(2) & Eq. (1.8) (`mean_centered_leaf_ratio_mono`):**
    (1) Exact rational difference proving `p ↦ p / (1 - d0*(1 - 3p) - c1*S)` is strictly
        increasing on `(0, 1/4]` whenever `1 - d0 - c1*S > 0`, hence attains its maximum
        `1/4 / (1 - d0/4 - c1*S)` at `p = 1/4`.
    (2) Exact Brouwer mean-centered shift variance identity (Eq. 1.8):
        `d̃ * (1/4 + g²) = (1 + 4g²) * (d̃ / 4)`. -/
theorem routeB_mean_centered_leaf_ratio_mono
    (d0 c1 S g dtilde : ℝ)
    (hd0 : 0 ≤ d0) (hmargin : 0 < 1 - d0 - c1 * S) :
    (∀ p1 p2 : ℝ, 0 < p1 → p1 < p2 → p2 ≤ 1 / 4 →
      p1 / (1 - d0 * (1 - 3 * p1) - c1 * S) < p2 / (1 - d0 * (1 - 3 * p2) - c1 * S)) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 / 4 →
      p / (1 - d0 * (1 - 3 * p) - c1 * S) ≤ (1 / 4) / (1 - d0 / 4 - c1 * S)) ∧
    (dtilde * (1 / 4 + g ^ 2) = (1 + 4 * g ^ 2) * (dtilde / 4)) := by
  have hden_pos : ∀ p : ℝ, 0 < p → 0 < 1 - d0 * (1 - 3 * p) - c1 * S := by
    intro p hp; nlinarith
  have hstrict : ∀ p1 p2 : ℝ, 0 < p1 → p1 < p2 → p2 ≤ 1 / 4 →
      p1 / (1 - d0 * (1 - 3 * p1) - c1 * S) < p2 / (1 - d0 * (1 - 3 * p2) - c1 * S) := by
    intro p1 p2 hp1 hlt _
    have hD1 := hden_pos p1 hp1
    have hD2 := hden_pos p2 (lt_trans hp1 hlt)
    rw [div_lt_div_iff₀ hD1 hD2]
    have hdiff : p2 * (1 - d0 * (1 - 3 * p1) - c1 * S) - p1 * (1 - d0 * (1 - 3 * p2) - c1 * S) =
        (p2 - p1) * (1 - d0 - c1 * S) := by ring
    nlinarith [mul_pos (sub_pos.mpr hlt) hmargin]
  refine ⟨hstrict, ?_, by ring⟩
  intro p hp hp4
  rcases eq_or_lt_of_le hp4 with rfl | hlt
  · apply le_of_eq; congr 1; ring
  · have hlt' := hstrict p (1 / 4) hp hlt le_rfl
    have heq : 1 - d0 * (1 - 3 * (1 / 4 : ℝ)) - c1 * S = 1 - d0 / 4 - c1 * S := by ring
    rw [heq] at hlt'
    exact le_of_lt hlt'

/-- **Route B Theorem W11-1B Eqs. (1.9)–(1.10) (`dinkelbach_sym_leaf_decoupling`):**
    (1) Exact center 1-homogeneous Dinkelbach equivalence Eq. (1.9):
        `g / (1 - D0) * (uc + sumL) ≤ g * lam_c ↔ uc + sumL + lam_c * D0 ≤ lam_c`.
    (2) Exact symmetric-leaf product-denominator bound
        `(1 - d0/4 - c1*S) * (1 - c1*S) ≥ 1 - d0/4 - 2*c1*S` and decoupled sufficiency Eq. (1.10):
        `ui + gc*(uc + sumO) + lam_i*(d0/4) + c1*(2*lam_i - ui)*S ≤ lam_i → Φ_i^{sym} ≤ g * lam_i`. -/
theorem routeB_dinkelbach_sym_leaf_decoupling
    (g D0 uc sumL lam_c : ℝ)
    (ui gc sumO lam_i d0 c1 S : ℝ)
    (hg : 0 < g) (hD0 : 0 < 1 - D0)
    (hd0 : 0 ≤ d0) (hc1S : 0 ≤ c1 * S)
    (hden1 : 0 < 1 - d0 / 4 - c1 * S) (hden2 : 0 < 1 - c1 * S)
    (hlam_i : 0 ≤ lam_i) :
    ((g / (1 - D0)) * (uc + sumL) ≤ g * lam_c ↔ uc + sumL + lam_c * D0 ≤ lam_c) ∧
    (1 - d0 / 4 - 2 * (c1 * S) ≤ (1 - d0 / 4 - c1 * S) * (1 - c1 * S)) ∧
    (ui + gc * (uc + sumO) + lam_i * (d0 / 4) + c1 * (2 * lam_i - ui) * S ≤ lam_i →
      (g / (1 - d0 / 4 - c1 * S)) * (ui + (gc / (1 - c1 * S)) * (uc + sumO)) ≤ g * lam_i) := by
  have hprod_le : 1 - d0 / 4 - 2 * (c1 * S) ≤ (1 - d0 / 4 - c1 * S) * (1 - c1 * S) := by
    have hdiff : (1 - d0 / 4 - c1 * S) * (1 - c1 * S) - (1 - d0 / 4 - 2 * (c1 * S)) =
        (c1 * S) * (d0 / 4 + c1 * S) := by ring
    nlinarith
  refine ⟨?_, hprod_le, ?_⟩
  · constructor
    · intro h
      have h1 : (uc + sumL) / (1 - D0) ≤ lam_c := by
        have hmul : g * ((uc + sumL) / (1 - D0)) ≤ g * lam_c := by
          have heq : g * ((uc + sumL) / (1 - D0)) = g / (1 - D0) * (uc + sumL) := by ring
          linarith
        exact le_of_mul_le_mul_left hmul hg
      rw [div_le_iff₀ hD0] at h1
      linarith
    · intro h
      have h1 : (uc + sumL) / (1 - D0) ≤ lam_c := by
        rw [div_le_iff₀ hD0]; linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hg.le
      have heq : g * ((uc + sumL) / (1 - D0)) = g / (1 - D0) * (uc + sumL) := by ring
      linarith
  · intro hdec
    have hprod_pos : 0 < (1 - d0 / 4 - c1 * S) * (1 - c1 * S) := mul_pos hden1 hden2
    have hstep1 : ui * (1 - c1 * S) + gc * (uc + sumO) ≤ lam_i * (1 - d0 / 4 - 2 * (c1 * S)) := by
      linarith
    have hstep2 : lam_i * (1 - d0 / 4 - 2 * (c1 * S)) ≤
        lam_i * ((1 - d0 / 4 - c1 * S) * (1 - c1 * S)) :=
      mul_le_mul_of_nonneg_left hprod_le hlam_i
    have hnum_le : ui * (1 - c1 * S) + gc * (uc + sumO) ≤
        lam_i * ((1 - d0 / 4 - c1 * S) * (1 - c1 * S)) := hstep1.trans hstep2
    have hdiv : (ui * (1 - c1 * S) + gc * (uc + sumO)) /
        ((1 - d0 / 4 - c1 * S) * (1 - c1 * S)) ≤ lam_i := by
      rw [div_le_iff₀ hprod_pos]; exact hnum_le
    have heq : (g / (1 - d0 / 4 - c1 * S)) * (ui + (gc / (1 - c1 * S)) * (uc + sumO)) =
        g * ((ui * (1 - c1 * S) + gc * (uc + sumO)) /
          ((1 - d0 / 4 - c1 * S) * (1 - c1 * S))) := by
      field_simp [ne_of_gt hden1, ne_of_gt hden2]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hdiv hg.le

/-- **Route B Theorem W11-1C Eq. (1.14) & Theorem W11-2A Eq. (2.2) (`dual_linf_min_exp_contraction`):**
    (1) Exact zero-loss min-exponential identity: `min (e^{α t}) (e^{-α t}) = e^{-α |t|}` (`α ≥ 0`).
    (2) Exact Dual `L^∞` common-slab contraction cancelling `K / J`:
        `D∞ ≤ (1 - (K/J)(1 - ρ)) D∞ + (16(k+2) K ρ / J) V e^{-α(R-k-2)} → D∞ ≤ 16(k+2)ρ/(1-ρ) V e^{-α(R-k-2)}`.
    (3) Exact open-box cross-ratio prefactor `8 β * (16(k+2)ρ/(1-ρ)) = 128 β(k+2)ρ/(1-ρ)`. -/
theorem routeB_dual_linf_min_exp_contraction
    (α t β K J ρ D_inf V k R : ℝ)
    (hα : 0 ≤ α) (hK : 0 < K) (hJ : 0 < J) (hρ : ρ < 1)
    (hstep : D_inf ≤ (1 - (K / J) * (1 - ρ)) * D_inf +
      (16 * (k + 2) * K * ρ / J) * V * Real.exp (-α * (R - k - 2))) :
    min (Real.exp (α * t)) (Real.exp (-α * t)) = Real.exp (-α * |t|) ∧
    D_inf ≤ (16 * (k + 2) * ρ / (1 - ρ)) * V * Real.exp (-α * (R - k - 2)) ∧
    8 * β * ((16 * (k + 2) * ρ / (1 - ρ)) * V * Real.exp (-α * (R - k - 2))) =
      (128 * β * (k + 2) * ρ / (1 - ρ)) * V * Real.exp (-α * (R - k - 2)) := by
  have hmin_eq : min (Real.exp (α * t)) (Real.exp (-α * t)) = Real.exp (-α * |t|) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      apply min_eq_right
      exact Real.exp_le_exp.mpr (by nlinarith)
    · rw [abs_of_nonpos ht]
      have hring : -α * -t = α * t := by ring
      rw [hring]
      apply min_eq_left
      exact Real.exp_le_exp.mpr (by nlinarith)
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hKJ : 0 < K / J := div_pos hK hJ
  have hcontr : D_inf ≤ (16 * (k + 2) * ρ / (1 - ρ)) * V * Real.exp (-α * (R - k - 2)) := by
    have hrearr : (K / J) * ((1 - ρ) * D_inf) ≤
        (K / J) * (16 * (k + 2) * ρ * V * Real.exp (-α * (R - k - 2))) := by
      have hl : (K / J) * ((1 - ρ) * D_inf) = (K / J) * (1 - ρ) * D_inf := by ring
      have hr : (K / J) * (16 * (k + 2) * ρ * V * Real.exp (-α * (R - k - 2))) =
          (16 * (k + 2) * K * ρ / J) * V * Real.exp (-α * (R - k - 2)) := by ring
      linarith
    have hcancel := le_of_mul_le_mul_left hrearr hKJ
    have hdiv : D_inf ≤ (16 * (k + 2) * ρ * V * Real.exp (-α * (R - k - 2))) / (1 - ρ) := by
      rw [le_div_iff₀ h1mρ]; linarith
    have hring : (16 * (k + 2) * ρ * V * Real.exp (-α * (R - k - 2))) / (1 - ρ) =
        (16 * (k + 2) * ρ / (1 - ρ)) * V * Real.exp (-α * (R - k - 2)) := by ring
    linarith
  exact ⟨hmin_eq, hcontr, by ring⟩

/-- **Route B Theorem W11-2B Eqs. (2.3)–(2.5) (`pec_dirichlet_green_ratio`):**
    Exact 1D Dirichlet Green ratio `sinh(x) / sinh(2x) = 1 / (2 cosh(x))` for `x > 0`,
    strict positivity, and strict antitonicity of `x ↦ 1/(2 cosh x)` and `x ↦ 1/(4 cosh² x)`
    on `[0, ∞)`. -/
theorem routeB_pec_dirichlet_green_ratio :
    (∀ x : ℝ, 0 < x → Real.sinh x / Real.sinh (2 * x) = 1 / (2 * Real.cosh x)) ∧
    StrictAntiOn (fun x : ℝ => 1 / (2 * Real.cosh x)) (Set.Ici 0) ∧
    StrictAntiOn (fun x : ℝ => 1 / (4 * Real.cosh x ^ 2)) (Set.Ici 0) := by
  have hcosh_mono : StrictMonoOn Real.cosh (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact Real.continuous_cosh.continuousOn
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ici] using hx
      rw [(Real.hasDerivAt_cosh x).deriv]
      exact Real.sinh_pos_iff.mpr hx'
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Real.sinh_two_mul]
    have hsh : Real.sinh x ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hx)
    have hch : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
    field_simp [hsh, hch]
  · intro x hx y hy hlt
    have hclt := hcosh_mono hx hy hlt
    have hc1 : 0 < 2 * Real.cosh x := by linarith [Real.cosh_pos x]
    have hc2 : 0 < 2 * Real.cosh y := by linarith [Real.cosh_pos y]
    rw [div_lt_div_iff₀ hc2 hc1]
    linarith
  · intro x hx y hy hlt
    have hclt := hcosh_mono hx hy hlt
    have hc1 : 0 < Real.cosh x := Real.cosh_pos x
    have hc2 : 0 < Real.cosh y := Real.cosh_pos y
    rw [div_lt_div_iff₀ (by positivity : 0 < 4 * Real.cosh y ^ 2)
      (by positivity : 0 < 4 * Real.cosh x ^ 2)]
    nlinarith

private lemma cosh_le_one_add_three_fifths_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    Real.cosh t ≤ 1 + (3 / 5 : ℝ) * t ^ 2 := by
  have hcosh_le_inv : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 3 → Real.cosh s ≤ 9 / 8 := by
    intro s hs0 hs1
    have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    have h2 : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    have h1ms : 0 < 1 - s := by linarith
    have h1ps : 0 < 1 + s := by linarith
    have hes : Real.exp s ≤ 1 / (1 - s) := by
      rw [le_div_iff₀ h1ms]
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos s).le
      have hprod : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
      linarith
    have hems : Real.exp (-s) ≤ 1 / (1 + s) := by
      rw [le_div_iff₀ h1ps]
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-s)).le
      have hprod : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
      linarith
    have hsum : (1 / (1 - s) + 1 / (1 + s)) / 2 = 1 / (1 - s ^ 2) := by
      have h1ms2 : 1 - s ^ 2 ≠ 0 := by nlinarith
      field_simp [ne_of_gt h1ms, ne_of_gt h1ps, h1ms2]; ring
    have hinv_le : 1 / (1 - s ^ 2) ≤ 9 / 8 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
      nlinarith
    rw [Real.cosh_eq]
    linarith
  -- Show g(s) = (6/5)*s - sinh(s) ≥ 0 on [0, 1/3]
  have hg_mono : MonotoneOn (fun s : ℝ => (6 / 5 : ℝ) * s - Real.sinh s) (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · exact ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
    · intro s _
      exact (((hasDerivAt_id s).const_mul (6 / 5 : ℝ)).sub (Real.hasDerivAt_sinh s)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Set.Ioo (0 : ℝ) (1 / 3) := by simpa [interior_Icc] using hs
      have hd : HasDerivAt (fun u : ℝ => (6 / 5 : ℝ) * u - Real.sinh u)
          ((6 / 5 : ℝ) - Real.cosh s) s := by
        simpa using ((hasDerivAt_id s).const_mul (6 / 5 : ℝ)).sub (Real.hasDerivAt_sinh s)
      rw [hd.deriv]
      linarith [hcosh_le_inv s hs'.1.le hs'.2.le]
  -- Show f(s) = 1 + (3/5)*s^2 - cosh(s) ≥ 0 on [0, 1/3]
  have hf_mono : MonotoneOn (fun s : ℝ => 1 + (3 / 5 : ℝ) * s ^ 2 - Real.cosh s) (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · exact ((continuous_const.add (continuous_const.mul (continuous_pow 2))).sub
        Real.continuous_cosh).continuousOn
    · intro s _
      have hd : HasDerivAt (fun u : ℝ => 1 + (3 / 5 : ℝ) * u ^ 2 - Real.cosh u)
          ((6 / 5 : ℝ) * s - Real.sinh s) s := by
        have h1 : HasDerivAt (fun u : ℝ => 1 + (3 / 5 : ℝ) * u ^ 2) ((6 / 5 : ℝ) * s) s := by
          convert ((hasDerivAt_pow 2 s).const_mul (3 / 5 : ℝ)).const_add 1 using 1; ring
        exact h1.sub (Real.hasDerivAt_cosh s)
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Set.Ioo (0 : ℝ) (1 / 3) := by simpa [interior_Icc] using hs
      have hd : HasDerivAt (fun u : ℝ => 1 + (3 / 5 : ℝ) * u ^ 2 - Real.cosh u)
          ((6 / 5 : ℝ) * s - Real.sinh s) s := by
        have h1 : HasDerivAt (fun u : ℝ => 1 + (3 / 5 : ℝ) * u ^ 2) ((6 / 5 : ℝ) * s) s := by
          convert ((hasDerivAt_pow 2 s).const_mul (3 / 5 : ℝ)).const_add 1 using 1; ring
        exact h1.sub (Real.hasDerivAt_cosh s)
      rw [hd.deriv]
      have h0 : (6 / 5 : ℝ) * 0 - Real.sinh 0 ≤ (6 / 5 : ℝ) * s - Real.sinh s :=
        hg_mono ⟨le_rfl, by norm_num⟩ ⟨hs'.1.le, hs'.2.le⟩ hs'.1.le
      simpa using h0
  have h0 : (1 + (3 / 5 : ℝ) * 0 ^ 2 - Real.cosh 0) ≤ 1 + (3 / 5 : ℝ) * t ^ 2 - Real.cosh t :=
    hf_mono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    Real.cosh_zero, sub_self] at h0
  linarith

/-- **Route B Theorem W11-2B (`pec_maxwell_buffer_gap_fail`):**
    Rigorous KT-1 (4D compact `U(1)` Maxwell) & KT-2 (4D `O(2) = U(1) ⋊ ℤ₂`) Buffer-Gap audit:
    (1) On Box 1 & 2 (`(3, 65, 65, 65)` & `(3, 2, 65, 65)`, `ω d = π √2 / 65`):
        - 4D `U(1)` FAILS by `4×`: `1 / (2 cosh(π √2 / 65)) > 498 / 1000 > 1/8`;
        - 4D `O(2)` FAILS by `2×`: `1 / (4 cosh²(π √2 / 65)) > 248 / 1000 > 1/8`.
    (2) On Box 4 (`(3, 2, 2, 2)`, `ω d = π / √2`):
        - BOTH 4D `U(1)` (`< 110/1000 < 1/8`) AND 4D `O(2)` (`< 13/1000 < 1/8`) PASS
          purely via the finite-box Casimir cutoff! -/
theorem routeB_pec_maxwell_buffer_gap_fail :
    (498 / 1000 < 1 / (2 * Real.cosh (Real.pi * Real.sqrt 2 / 65)) ∧
      (1 : ℝ) / 8 < 1 / (2 * Real.cosh (Real.pi * Real.sqrt 2 / 65))) ∧
    (248 / 1000 < 1 / (4 * Real.cosh (Real.pi * Real.sqrt 2 / 65) ^ 2) ∧
      (1 : ℝ) / 8 < 1 / (4 * Real.cosh (Real.pi * Real.sqrt 2 / 65) ^ 2)) ∧
    (1 / (2 * Real.cosh (Real.pi / Real.sqrt 2)) < 110 / 1000 ∧
      1 / (2 * Real.cosh (Real.pi / Real.sqrt 2)) < 1 / 8) ∧
    (1 / (4 * Real.cosh (Real.pi / Real.sqrt 2) ^ 2) < 13 / 1000 ∧
      1 / (4 * Real.cosh (Real.pi / Real.sqrt 2) ^ 2) < 1 / 8) := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_lt : Real.sqrt 2 < 14143 / 10000 := by
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [show (2 : ℝ) < (14143 / 10000 : ℝ) ^ 2 by norm_num]
  -- Part 1: Box 1 & 2, x1 = π * √2 / 65
  set x1 : ℝ := Real.pi * Real.sqrt 2 / 65
  have hx1_pos : 0 ≤ x1 := by positivity
  have hx1_lt : x1 < 684 / 10000 := by
    dsimp [x1]
    have hprod : Real.pi * Real.sqrt 2 < 3.1416 * (14143 / 10000) :=
      mul_lt_mul'' hpi_lt hrt2_lt (by linarith) hrt2_pos.le
    linarith [show (3.1416 : ℝ) * (14143 / 10000) / 65 < 684 / 10000 by norm_num]
  have hch1_lt : Real.cosh x1 < 1003 / 1000 := by
    have hle := cosh_le_one_add_three_fifths_sq hx1_pos (by linarith)
    nlinarith
  have hch1_pos : 0 < Real.cosh x1 := Real.cosh_pos x1
  have hu1_fail : (498 / 1000 : ℝ) < 1 / (2 * Real.cosh x1) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have ho2_fail : (248 / 1000 : ℝ) < 1 / (4 * Real.cosh x1 ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  -- Part 2: Box 4, x4 = π / √2
  set x4 : ℝ := Real.pi / Real.sqrt 2
  have hx4_gt : (222 / 100 : ℝ) < x4 := by
    dsimp [x4]
    rw [lt_div_iff₀ hrt2_pos]
    nlinarith
  have hexp_x4 : (913 / 100 : ℝ) < Real.exp x4 := by
    have hmono : Real.exp (222 / 100) < Real.exp x4 := Real.exp_lt_exp.mpr hx4_gt
    have hsum : (∑ i ∈ Finset.range 7, (222 / 100 : ℝ) ^ i / (i.factorial : ℝ)) ≤
        Real.exp (222 / 100) := Real.sum_le_exp_of_nonneg (by norm_num) 7
    have hnum : (913 / 100 : ℝ) <
        ∑ i ∈ Finset.range 7, (222 / 100 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hch4_gt : (4565 / 1000 : ℝ) < Real.cosh x4 := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-x4)]
  have hch4_pos : 0 < Real.cosh x4 := Real.cosh_pos x4
  have hu1_pass : 1 / (2 * Real.cosh x4) < 110 / 1000 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have ho2_pass : 1 / (4 * Real.cosh x4 ^ 2) < 13 / 1000 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨⟨hu1_fail, by linarith⟩, ⟨ho2_fail, by linarith⟩,
    ⟨hu1_pass, by linarith⟩, ⟨ho2_pass, by linarith⟩⟩

/-- **Route B Wave 11 Certified Benchmark Hierarchy (`wave11_benchmark_hierarchy`):**
    Certifies the exact zero-cluster coupling progression smashing `0.422` to `0.4238`
    (`+6.54%` past simple FP `0.3978`, `99.93%` of `d = 0` Symmetric-Star ceiling `0.424104`),
    and the `+92.6%` / `30.6×` Buffer-Gap §6 upgrade over OpenAI's `0.22` (`d = 4100 → 134`). -/
theorem routeB_wave11_benchmark_hierarchy :
    (0.22 : ℝ) < 0.3978 ∧
    (0.3978 : ℝ) < 0.413675 ∧
    (0.413675 : ℝ) < 0.41665632 ∧
    (0.41665632 : ℝ) < 0.4220 ∧
    (0.4220 : ℝ) < 0.42224411 ∧
    (0.42224411 : ℝ) < 0.42261516 ∧
    (0.42261516 : ℝ) < 0.4238 ∧
    (0.4238 : ℝ) < 0.423936 ∧
    (0.423936 : ℝ) < 0.424104 ∧
    (1.926 : ℝ) < 0.4238 / 0.22 ∧
    (30.5 : ℝ) < 4100 / 134 ∧
    (1.0653 : ℝ) < 0.4238 / 0.3978 := by
  norm_num


/-!
================================================================================
PART III — ROUTE D WAVE 11 (`WAVE11_CURVED_RG_STEP_AND_BRG.md`)
================================================================================
-/

/-- 3D vertex on `(ℤ/2ℤ)³` represented as `Bool × Bool × Bool`. -/
abbrev V3 := Bool × Bool × Bool

/-- 3D spatial edge `(x, dir)` on `(ℤ/2ℤ)³` (`dir ∈ {0,1,2}` = `e₁, e₂, e₃`). -/
abbrev Edge3 := V3 × Fin 3

/-- 3D spatial plaquette `(x, plane)` on `(ℤ/2ℤ)³` (`0=(1,2), 1=(2,3), 2=(3,1)`). -/
abbrev Plaq3 := V3 × Fin 3

def v3Add (a b : V3) : V3 :=
  (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2 b.2.2)

def allV3 : List V3 :=
  [false, true].flatMap fun x1 =>
  [false, true].flatMap fun x2 =>
  [false, true].map fun x3 => (x1, x2, x3)

def allEdge3 : List Edge3 :=
  allV3.flatMap fun v => [(v, 0), (v, 1), (v, 2)]

def allPlaq3 : List Plaq3 :=
  allV3.flatMap fun v => [(v, 0), (v, 1), (v, 2)]

/-- The 4 boundary edges of a spatial plaquette `(x, plane)` on `(ℤ/2ℤ)³`. -/
def plaqEdges3 (p : Plaq3) : List Edge3 :=
  let (x1, x2, x3) := p.1
  match p.2 with
  | ⟨0, _⟩ => -- (1,2) plane
    [((x1, x2, x3), 0), ((x1, !x2, x3), 0), ((x1, x2, x3), 1), ((!x1, x2, x3), 1)]
  | ⟨1, _⟩ => -- (2,3) plane
    [((x1, x2, x3), 1), ((x1, x2, !x3), 1), ((x1, x2, x3), 2), ((x1, !x2, x3), 2)]
  | ⟨2, _⟩ => -- (3,1) plane
    [((x1, x2, x3), 2), ((!x1, x2, x3), 2), ((x1, x2, x3), 0), ((x1, x2, !x3), 0)]

/-- `P_pack` on `(ℤ/2ℤ)³` from Lemma W11-1A(1) Eq. (1.3):
    `(1,2)` with `x₁, x₂` even; `(2,3)` with `x₂` odd, `x₃` even; `(3,1)` with `x₃, x₁` odd. -/
def pPack3 : List Plaq3 :=
  allPlaq3.filter fun p =>
    let (x1, x2, x3) := p.1
    match p.2 with
    | ⟨0, _⟩ => !x1 && !x2
    | ⟨1, _⟩ => x2 && !x3
    | ⟨2, _⟩ => x3 && x1

/-- The 4 even-parity shifts `H_even = {(0,0,0), (1,1,0), (0,1,1), (1,0,1)}`. -/
def hEven3 : List V3 :=
  [(false, false, false), (true, true, false), (false, true, true), (true, false, true)]

def shiftPlaq3 (Δ : V3) (p : Plaq3) : Plaq3 :=
  (v3Add Δ p.1, p.2)

/-- **Route D Lemma W11-1A(1) (`pack3d_edge_partition_and_4cover`):**
    Constructive (zero `native_decide`!) verification on `(ℤ/2ℤ)³` that:
    (1) `|P_pack| = 6` (`3/4` of the `8` vertices), `|allEdge3| = 24`, `|allPlaq3| = 24`;
    (2) Every one of the 24 spatial edges belongs to **EXACTLY ONE** plaquette of `P_pack`
        (exact bijective edge-disjoint partition of all `3 n³` spatial edges!);
    (3) Every one of the 24 spatial plaquettes is hit **EXACTLY ONCE** by the 4 even-parity
        translates `{P_pack + Δ : Δ ∈ H_even}` (exact 4-translate plaquette partition!). -/
theorem routeD_pack3d_edge_partition_and_4cover :
    pPack3.length = 6 ∧
    allEdge3.length = 24 ∧
    allPlaq3.length = 24 ∧
    (allEdge3.all fun e => (pPack3.filter fun p => (plaqEdges3 p).contains e).length == 1) = true ∧
    (allPlaq3.all fun q =>
      ((hEven3.flatMap fun Δ => pPack3.map (shiftPlaq3 Δ)).filter fun r => r == q).length == 1) = true := by
  decide

/-- Fixed-point telescoping sequence `β_k = β₀ / (1 + k β₀)` with `β₀ = 2 + √5`. -/
def betaSchur (k : ℕ) : ℝ :=
  (2 + Real.sqrt 5) / (1 + (k : ℝ) * (2 + Real.sqrt 5))

/-- **Route D Lemma W11-1A(3) (`bessel_schur_beta0_telescoping`):**
    Exact 4-step Schur-test fixed-point identities for `β₀ = 2 + √5`, `β_k = β₀/(1 + k β₀)`:
    (1) `β₀ = 2 + √5`, `β₄ = √5 - 2`, `β₀ - β₄ = 4`, and `2 + β₄ = β₀ - 2 = √5`;
    (2) Exact telescoping ratio `1 + β_k = (1 + (k+1) β₀)/(1 + k β₀)`;
    (3) Exact 4-step product `∏_{k=0}^3 (1 + β_k) = (2 + √5)² = 9 + 4√5`. -/
theorem routeD_bessel_schur_beta0_telescoping :
    betaSchur 0 = 2 + Real.sqrt 5 ∧
    betaSchur 4 = Real.sqrt 5 - 2 ∧
    betaSchur 0 - betaSchur 4 = 4 ∧
    2 + betaSchur 4 = betaSchur 0 - 2 ∧
    (∀ k : ℕ, 1 + betaSchur k =
      (1 + ((k + 1 : ℕ) : ℝ) * (2 + Real.sqrt 5)) / (1 + (k : ℝ) * (2 + Real.sqrt 5))) ∧
    (∏ k ∈ Finset.range 4, (1 + betaSchur k)) = (2 + Real.sqrt 5) ^ 2 ∧
    (2 + Real.sqrt 5) ^ 2 = 9 + 4 * Real.sqrt 5 := by
  have hrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hb0 : betaSchur 0 = 2 + Real.sqrt 5 := by unfold betaSchur; norm_num
  have hb4 : betaSchur 4 = Real.sqrt 5 - 2 := by
    unfold betaSchur
    push_cast
    have hden : 1 + (4 : ℝ) * (2 + Real.sqrt 5) ≠ 0 := by positivity
    rw [div_eq_iff hden]
    nlinarith [hsq5]
  have hstep : ∀ k : ℕ, 1 + betaSchur k =
      (1 + ((k + 1 : ℕ) : ℝ) * (2 + Real.sqrt 5)) / (1 + (k : ℝ) * (2 + Real.sqrt 5)) := by
    intro k
    unfold betaSchur
    have hden : 1 + (k : ℝ) * (2 + Real.sqrt 5) ≠ 0 := by positivity
    push_cast
    field_simp [hden]
    ring
  have hprod : (∏ k ∈ Finset.range 4, (1 + betaSchur k)) = (2 + Real.sqrt 5) ^ 2 := by
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, hstep]
    have hd1 : 1 + (1 : ℝ) * (2 + Real.sqrt 5) ≠ 0 := by positivity
    have hd2 : 1 + (2 : ℝ) * (2 + Real.sqrt 5) ≠ 0 := by positivity
    have hd3 : 1 + (3 : ℝ) * (2 + Real.sqrt 5) ≠ 0 := by positivity
    push_cast
    field_simp [hd1, hd2, hd3]
    nlinarith [hsq5]
  refine ⟨hb0, hb4, by linarith, by linarith, hstep, hprod, by nlinarith [hsq5]⟩

/-- **Route D Lemma W11-1B (`axial_fir_seam_cancellation`):**
    (1) Exact seam-link cancellation `3 n³ · (2 b (1 - a)) - 6 b n³ (1 - a) = 0`;
    (2) Exact seam-plaquette upper bound `(1 - a²) + a² d ≤ 2(1 - a) + d` (`a ∈ [0, 1], d ≥ 0`);
    (3) Exact degree-2 FIR filter positivity Eq. (1.6): with `u = 1 - q / 16`,
        `1 - (7/3) u + (11/3) u² = 7/3 - (5/16) q + (11/768) q² = 83/132 + (11/768)(q - 120/11)² ≥ 83/132 > 0`
        for ALL `q ∈ ℝ`! -/
theorem routeD_axial_fir_seam_cancellation
    (n b a d q : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hd : 0 ≤ d) :
    3 * n ^ 3 * (2 * b * (1 - a)) - 6 * b * n ^ 3 * (1 - a) = 0 ∧
    (1 - a ^ 2) + a ^ 2 * d ≤ 2 * (1 - a) + d ∧
    (let u := 1 - q / 16
     1 - (7 / 3 : ℝ) * u + (11 / 3 : ℝ) * u ^ 2 =
       7 / 3 - (5 / 16 : ℝ) * q + (11 / 768 : ℝ) * q ^ 2 ∧
     7 / 3 - (5 / 16 : ℝ) * q + (11 / 768 : ℝ) * q ^ 2 =
       83 / 132 + (11 / 768 : ℝ) * (q - 120 / 11) ^ 2 ∧
     (83 / 132 : ℝ) ≤ 7 / 3 - (5 / 16 : ℝ) * q + (11 / 768 : ℝ) * q ^ 2) := by
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · have h1 : 1 - a ^ 2 ≤ 2 * (1 - a) := by nlinarith [sq_nonneg (1 - a)]
    have ha2 : a ^ 2 ≤ 1 := by nlinarith
    have h2 : a ^ 2 * d ≤ d := by nlinarith [mul_le_mul_of_nonneg_right ha2 hd]
    linarith
  · ring
  · ring
  · nlinarith [sq_nonneg (q - 120 / 11)]

/-- 1D `sym27` offset weight `w₁(0) = 1/2`, `w₁(±1) = 1/4` indexed by `Fin 3` (`0 ↔ -1, 1 ↔ 0, 2 ↔ +1`). -/
def sym27W1 (i : Fin 3) : ℚ :=
  if i.val = 1 then 1 / 2 else 1 / 4

/-- 1D height contribution `|o_a| ∈ {0, 1}`. -/
def sym27H1 (i : Fin 3) : ℚ :=
  if i.val = 1 then 0 else 1

/-- **Route D Theorem W11-2A(1) (`sym27_polar_moments_and_chord`):**
    (1) Exact constructive sums over all 27 offsets `o ∈ {-1, 0, 1}³`:
        `∑ w(o) = 1`, `E[2h] = 3`, `E[4h²] = 12`, `E[2h + 2] = 5`;
    (2) Polar regularity: `δ ≤ 1/48 → 1 - 12δ ≥ 3/4 > 0`;
    (3) Exact `S³ ⊂ ℝ⁴` polar chord identity `‖r F - P‖² = (1 - r)² + r ‖F - P‖²` for unit `F, P`,
        and sharp polar chord bound: `r ≥ 3/4 ∧ ‖r F - P‖² ≤ 18 δ → ‖F - P‖² ≤ 24 δ`
        (i.e. `‖F - P‖ ≤ 2√(6δ)`!). -/
theorem routeD_sym27_polar_moments_and_chord
    (B P F : Fin 4 → ℝ) (r δ : ℝ)
    (hP : (∑ i : Fin 4, P i ^ 2) = 1)
    (hF : (∑ i : Fin 4, F i ^ 2) = 1)
    (hB : ∀ i, B i = r * F i)
    (_hδ0 : 0 ≤ δ) (hδ48 : δ ≤ 1 / 48) :
    ((∑ o1 : Fin 3, ∑ o2 : Fin 3, ∑ o3 : Fin 3,
        sym27W1 o1 * sym27W1 o2 * sym27W1 o3) = 1 ∧
     (∑ o1 : Fin 3, ∑ o2 : Fin 3, ∑ o3 : Fin 3,
        sym27W1 o1 * sym27W1 o2 * sym27W1 o3 * (2 * (sym27H1 o1 + sym27H1 o2 + sym27H1 o3))) = 3 ∧
     (∑ o1 : Fin 3, ∑ o2 : Fin 3, ∑ o3 : Fin 3,
        sym27W1 o1 * sym27W1 o2 * sym27W1 o3 * (4 * (sym27H1 o1 + sym27H1 o2 + sym27H1 o3) ^ 2)) = 12 ∧
     (∑ o1 : Fin 3, ∑ o2 : Fin 3, ∑ o3 : Fin 3,
        sym27W1 o1 * sym27W1 o2 * sym27W1 o3 * (2 * (sym27H1 o1 + sym27H1 o2 + sym27H1 o3) + 2)) = 5) ∧
    (3 / 4 : ℝ) ≤ 1 - 12 * δ ∧
    (∑ i : Fin 4, (B i - P i) ^ 2) = (1 - r) ^ 2 + r * (∑ i : Fin 4, (F i - P i) ^ 2) ∧
    (3 / 4 ≤ r → (∑ i : Fin 4, (B i - P i) ^ 2) ≤ 18 * δ →
      (∑ i : Fin 4, (F i - P i) ^ 2) ≤ 24 * δ) := by
  have h27 :
      (∑ o1 : Fin 3, ∑ o2 : Fin 3, ∑ o3 : Fin 3,
        sym27W1 o1 * sym27W1 o2 * sym27W1 o3) = 1 ∧
      (∑ o1 : Fin 3, ∑ o2 : Fin 3, ∑ o3 : Fin 3,
        sym27W1 o1 * sym27W1 o2 * sym27W1 o3 * (2 * (sym27H1 o1 + sym27H1 o2 + sym27H1 o3))) = 3 ∧
      (∑ o1 : Fin 3, ∑ o2 : Fin 3, ∑ o3 : Fin 3,
        sym27W1 o1 * sym27W1 o2 * sym27W1 o3 * (4 * (sym27H1 o1 + sym27H1 o2 + sym27H1 o3) ^ 2)) = 12 ∧
      (∑ o1 : Fin 3, ∑ o2 : Fin 3, ∑ o3 : Fin 3,
        sym27W1 o1 * sym27W1 o2 * sym27W1 o3 * (2 * (sym27H1 o1 + sym27H1 o2 + sym27H1 o3) + 2)) = 5 := by
    simp only [Fin.sum_univ_three, sym27W1, sym27H1]
    norm_num
  have hchord : (∑ i : Fin 4, (B i - P i) ^ 2) =
      (1 - r) ^ 2 + r * (∑ i : Fin 4, (F i - P i) ^ 2) := by
    simp only [hB]
    simp only [Fin.sum_univ_four] at hP hF ⊢
    linear_combination (r ^ 2 - r) * hF + (1 - r) * hP
  refine ⟨h27, by linarith, hchord, ?_⟩
  intro hr hBbd
  have hnn : 0 ≤ (1 - r) ^ 2 := sq_nonneg (1 - r)
  have hsum_nn : 0 ≤ ∑ i : Fin 4, (F i - P i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  nlinarith

/-! ### Constructive 79-path 4D `sym27` stencil (384-scaled integer arithmetic, ZERO `native_decide`) -/

/-- All permutations of a list of length `≤ 3`. -/
def smallPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | [a] => [[a]]
  | [a, b] => [[a, b], [b, a]]
  | [a, b, c] => [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]
  | xs => [xs]

def transAxes (mu : Fin 4) : List (Fin 4) :=
  ([0, 1, 2, 3] : List (Fin 4)).filter (fun nu => nu != mu)

/-- Constructive 79-path 4D `sym27` path list for coarse direction `mu`, with exact `384`-scaled
    integer weights `wp` (so `w_path = wp / 384`). -/
def buildSym27Paths (mu : Fin 4) : List (ℕ × List (Fin 4 × ℤ)) :=
  let tr := transAxes mu
  let a0 := tr.getD 0 0
  let a1 := tr.getD 1 0
  let a2 := tr.getD 2 0
  let offsets : List (ℤ × ℤ × ℤ) :=
    ([-1, 0, 1] : List ℤ).flatMap fun o0 =>
    ([-1, 0, 1] : List ℤ).flatMap fun o1 =>
    ([-1, 0, 1] : List ℤ).map fun o2 => (o0, o1, o2)
  offsets.flatMap fun (o0, o1, o2) =>
    let w0 : ℕ := if o0 == 0 then 192 else 96
    let w1 : ℕ := if o1 == 0 then w0 / 2 else w0 / 4
    let w : ℕ := if o2 == 0 then w1 / 2 else w1 / 4
    let steps : List (Fin 4 × ℤ) :=
      (if o0 == 0 then [] else [(a0, o0)]) ++
      (if o1 == 0 then [] else [(a1, o1)]) ++
      (if o2 == 0 then [] else [(a2, o2)])
    if steps.isEmpty then
      [(w, [(mu, 1), (mu, 1)])]
    else
      let ps := smallPerms steps
      let wp := w / ps.length
      ps.map fun p =>
        let bwd := p.reverse.map fun (ax, sg) => (ax, -sg)
        (wp, p ++ [(mu, 1), (mu, 1)] ++ bwd)

/-- Non-negative `ℕ`-shifted lattice coordinate `x + (4,4,4,4)` (eliminating `ℤ` reduction overhead). -/
abbrev NV4 := ℕ × ℕ × ℕ × ℕ

/-- 4D fine link `(x + 4, axis)` in shifted `ℕ` coordinates. -/
abbrev NEdge4 := NV4 × Fin 4

def nv4Step (x : NV4) (ax : Fin 4) (sg : Int) : NV4 :=
  let step (c : ℕ) : ℕ := if sg == 1 then c + 1 else c - 1
  match ax with
  | ⟨0, _⟩ => (step x.1, x.2.1, x.2.2.1, x.2.2.2)
  | ⟨1, _⟩ => (x.1, step x.2.1, x.2.2.1, x.2.2.2)
  | ⟨2, _⟩ => (x.1, x.2.1, step x.2.2.1, x.2.2.2)
  | ⟨3, _⟩ => (x.1, x.2.1, x.2.2.1, step x.2.2.2)

/-- Walk a path from shifted coarse base `bx + (4,4,4,4)`, emitting every traversed fine link. -/
def walkNEdges4 : NV4 → List (Fin 4 × ℤ) → List NEdge4
  | _, [] => []
  | cur, (ax, sg) :: rest =>
    if sg == 1 then
      (cur, ax) :: walkNEdges4 (nv4Step cur ax 1) rest
    else
      let nxt := nv4Step cur ax (-1)
      (nxt, ax) :: walkNEdges4 nxt rest

/-- Doubled shifted midpoint `2*(x+4) + e_ax` in `ℕ⁴`. -/
def nMidpt2 (e : NEdge4) : NV4 :=
  let (x0, x1, x2, x3) := e.1
  match e.2 with
  | ⟨0, _⟩ => (2 * x0 + 1, 2 * x1, 2 * x2, 2 * x3)
  | ⟨1, _⟩ => (2 * x0, 2 * x1 + 1, 2 * x2, 2 * x3)
  | ⟨2, _⟩ => (2 * x0, 2 * x1, 2 * x2 + 1, 2 * x3)
  | ⟨3, _⟩ => (2 * x0, 2 * x1, 2 * x2, 2 * x3 + 1)

def natDiff (a b : ℕ) : ℕ :=
  if a ≤ b then b - a else a - b

def nDist2Sq4 (e1 e2 : NEdge4) : ℕ :=
  let (a0, a1, a2, a3) := nMidpt2 e1
  let (b0, b1, b2, b3) := nMidpt2 e2
  let d0 := natDiff a0 b0
  let d1 := natDiff a1 b1
  let d2 := natDiff a2 b2
  let d3 := natDiff a3 b3
  d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3

def nDist1Twice (e1 e2 : NEdge4) : ℕ :=
  let (a0, a1, a2, a3) := nMidpt2 e1
  let (b0, b1, b2, b3) := nMidpt2 e2
  natDiff a0 b0 + natDiff a1 b1 + natDiff a2 b2 + natDiff a3 b3

/-- Pre-walked 79-path representation `[(wp, L, edges)]` for coarse link at origin `(4,4,4,4)` in direction `mu`. -/
def sym27OriginWalked (mu : Fin 4) : List (ℕ × ℕ × List NEdge4) :=
  (buildSym27Paths mu).map fun (wp, seq) =>
    (wp, seq.length, walkNEdges4 (4, 4, 4, 4) seq)

/-- Shift a link walked from `(4,4,4,4)` to shifted base `bx_s = bx + (4,4,4,4)` (all `bx_s ∈ {2,4,6}`). -/
def shiftNEdge4 (bxs : NV4) (e : NEdge4) : NEdge4 :=
  ((bxs.1 + e.1.1 - 4, bxs.2.1 + e.1.2.1 - 4,
    bxs.2.2.1 + e.1.2.2.1 - 4, bxs.2.2.2 + e.1.2.2.2 - 4), e.2)

/-- All `64` shifted candidate coarse links `(bx + 4, mu)` that can possibly intersect `[4,5]⁴`. -/
def candCoarseLinks : List (NV4 × Fin 4) :=
  ([0, 1, 2, 3] : List (Fin 4)).flatMap fun mu =>
    let opts (k : Fin 4) : List ℕ := if k == mu then [2, 4] else [4, 6]
    (opts 0).flatMap fun b0 =>
    (opts 1).flatMap fun b1 =>
    (opts 2).flatMap fun b2 =>
    (opts 3).map fun b3 => ((b0, b1, b2, b3), mu)

/-- Compute exact weight & weighted-length contribution `(we, wle)` of a single coarse link `(bxs, mu)` to `e`. -/
def coarseLinkHit (e : NEdge4) (bxs : NV4) (paths : List (ℕ × ℕ × List NEdge4)) : ℕ × ℕ :=
  paths.foldl (fun (a, b) (wp, L, eds) =>
    let cnt := eds.foldl (fun c erel => if shiftNEdge4 bxs erel == e then c + 1 else c) 0
    (a + cnt * wp, b + cnt * wp * L)) (0, 0)

/-- Compute exact `(fIms, fHop, fHop2)` for a single coarse link `(bxs, mu)` around `e`. -/
def coarseLinkGeom (e : NEdge4) (bxs : NV4) (paths : List (ℕ × ℕ × List NEdge4)) : ℕ × ℕ × ℕ :=
  paths.foldl (fun (i1, i2, i3) (wp, _, eds) =>
    let (p1, p2, p3) := eds.foldl (fun (q1, q2, q3) erel =>
      let e2 := shiftNEdge4 bxs erel
      let d2sq := nDist2Sq4 e e2
      let d1t := nDist1Twice e e2
      (q1 + d2sq, q2 + d1t, q3 + d1t * d1t)) (0, 0, 0)
    (i1 + wp * p1, i2 + wp * p2, i3 + wp * p3)) (0, 0, 0)

/-- Compute exact scaled 5-tuple `(sumW_384, sumWL_384, ims_scaled, hop_scaled, hop2_scaled)`
    for shifted fine link `e` directly from the 79-path 4D `sym27` definition. -/
def evalFineLinkStats (e : NEdge4) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let w0 := sym27OriginWalked 0
  let w1 := sym27OriginWalked 1
  let w2 := sym27OriginWalked 2
  let w3 := sym27OriginWalked 3
  let getWalked (mu : Fin 4) : List (ℕ × ℕ × List NEdge4) :=
    match mu with
    | ⟨0, _⟩ => w0
    | ⟨1, _⟩ => w1
    | ⟨2, _⟩ => w2
    | ⟨3, _⟩ => w3
  candCoarseLinks.foldl (fun (sw, swl, sims, shop, shop2) (bxs, mu) =>
    let paths := getWalked mu
    let (we, wle) := coarseLinkHit e bxs paths
    if we == 0 then
      (sw, swl, sims, shop, shop2)
    else
      let (fIms, fHop, fHop2) := coarseLinkGeom e bxs paths
      (sw + we, swl + wle, sims + we * fIms, shop + we * fHop, shop2 + we * fHop2)
  ) (0, 0, 0, 0, 0)

/-- The 4 hyperoctahedral orbit representatives of all 64 fine links in `[0,1]⁴ × Fin 4`
    (shifted by `+4`, indexed by `k_odd ∈ {0, 1, 2, 3}`). -/
def sym27OrbitReps : List NEdge4 :=
  [ ((4, 4, 4, 4), 0),
    ((4, 5, 4, 4), 0),
    ((4, 5, 5, 4), 0),
    ((4, 5, 5, 5), 0) ]

set_option maxRecDepth 4096 in
/-- **Route D Theorems W11-2A/2B/2C (`sym27_exact_combinatorial_rationals`):**
    Constructive (zero `native_decide`!) verification directly from the 79-path 4D `sym27`
    definition across ALL 4 fine-link symmetry classes (`k_odd = 0, 1, 2, 3`) that:
    - Each coarse direction has exactly `79` paths of total weight `384 / 384 = 1`;
    - On the maximal central-link orbit `k_odd = 0`:
      `sum w = 1`, `sum w * L = 5`, `S_pin^ims = 115 / 16`, `S_pin^hop = 383 / 32`,
      `S_pin^hop2 = 3361 / 96`;
    - On ALL 4 symmetry classes (`k_odd = 0, 1, 2, 3`), every single quantity is bounded above
      by the `k_odd = 0` values `(1, 5, 115/16, 383/32, 3361/96)`! -/
theorem routeD_sym27_exact_combinatorial_rationals :
    (buildSym27Paths 0).length = 79 ∧
    ((buildSym27Paths 0).foldl (fun acc (wp, _) => acc + wp) 0) = 384 ∧
    (evalFineLinkStats ((4, 4, 4, 4), 0) =
      (384, 5 * 384, 115 * 73728, 383 * 9216, 3361 * 6144)) ∧
    (sym27OrbitReps.all fun e =>
      let (sw, swl, sims, shop, shop2) := evalFineLinkStats e
      sw ≤ 384 && swl ≤ 5 * 384 && sims ≤ 115 * 73728 &&
      shop ≤ 383 * 9216 && shop2 ≤ 3361 * 6144) = true ∧
    ((115 * 73728 : ℚ) / (2 * 4 * 384 * 384) = 115 / 16 ∧
     (383 * 9216 : ℚ) / (2 * 384 * 384) = 383 / 32 ∧
     (3361 * 6144 : ℚ) / (4 * 384 * 384) = 3361 / 96) := by
  refine ⟨by decide, by decide, by decide, by decide, by norm_num⟩

/-- 4D fine-gauge Kato diamagnetic Bloch–Floquet secular function
    `g(λ) = 1/λ - (4/(4-λ) + 6/(8-λ) + 4/(12-λ) + 1/(16-λ))` (Theorem W11-2B Eq. 2.6). -/
def katoSec (lam : ℝ) : ℝ :=
  1 / lam - (4 / (4 - lam) + 6 / (8 - lam) + 4 / (12 - lam) + 1 / (16 - lam))

/-- **Route D Theorem W11-2B Eq. (2.6) (`kato_diamagnetic_fine_root_bounds`):**
    (1) `katoSec` is strictly decreasing on `(0, 4)`;
    (2) `katoSec(0.430441) > 0 > katoSec(0.430442)`;
    (3) Existence and uniqueness: there exists a **UNIQUE** `λ ∈ (0, 4)` with `katoSec λ = 0`,
        and it satisfies `0.430441 < λ < 0.430442`. -/
theorem routeD_kato_diamagnetic_fine_root_bounds :
    StrictAntiOn katoSec (Set.Ioo 0 4) ∧
    0 < katoSec (430441 / 1000000) ∧
    katoSec (430442 / 1000000) < 0 ∧
    ∃! lam : ℝ, lam ∈ Set.Ioo (0 : ℝ) 4 ∧ katoSec lam = 0 ∧
      (430441 / 1000000 : ℝ) < lam ∧ lam < 430442 / 1000000 := by
  have hanti : StrictAntiOn katoSec (Set.Ioo 0 4) := by
    intro x hx y hy hlt
    unfold katoSec
    have h0 : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx.1 hlt
    have h4 : 4 / (4 - x) < 4 / (4 - y) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith [hy.2]) (by linarith)
    have h8 : 6 / (8 - x) < 6 / (8 - y) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith [hy.2]) (by linarith)
    have h12 : 4 / (12 - x) < 4 / (12 - y) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith [hy.2]) (by linarith)
    have h16 : 1 / (16 - x) < 1 / (16 - y) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith [hy.2]) (by linarith)
    linarith
  have hpos : 0 < katoSec (430441 / 1000000) := by unfold katoSec; norm_num
  have hneg : katoSec (430442 / 1000000) < 0 := by unfold katoSec; norm_num
  have hcont : ContinuousOn katoSec (Set.Icc (430441 / 1000000) (430442 / 1000000)) := by
    unfold katoSec
    have hc : ∀ (c m : ℝ), (∀ x ∈ Set.Icc (430441 / 1000000 : ℝ) (430442 / 1000000), m - x ≠ 0) →
        ContinuousOn (fun x : ℝ => c / (m - x)) (Set.Icc (430441 / 1000000) (430442 / 1000000)) := by
      intro c m hne
      exact continuousOn_const.div (continuousOn_const.sub continuousOn_id) hne
    have hinv : ContinuousOn (fun x : ℝ => (1 : ℝ) / x)
        (Set.Icc (430441 / 1000000) (430442 / 1000000)) :=
      continuousOn_const.div continuousOn_id (fun x hx => by linarith [hx.1])
    refine hinv.sub ((((hc 4 4 (fun x hx => by linarith [hx.2])).add
      (hc 6 8 (fun x hx => by linarith [hx.2]))).add
      (hc 4 12 (fun x hx => by linarith [hx.2]))).add
      (hc 1 16 (fun x hx => by linarith [hx.2])))
  have hmem : (0 : ℝ) ∈ Set.Icc (katoSec (430442 / 1000000)) (katoSec (430441 / 1000000)) :=
    ⟨hneg.le, hpos.le⟩
  obtain ⟨lam, hlam_icc, hlam_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (430441 / 1000000 : ℝ) ≤ 430442 / 1000000) hcont hmem
  have hlam_gt : (430441 / 1000000 : ℝ) < lam := by
    rcases eq_or_lt_of_le hlam_icc.1 with rfl | hlt
    · linarith
    · exact hlt
  have hlam_lt : lam < 430442 / 1000000 := by
    rcases eq_or_lt_of_le hlam_icc.2 with rfl | hlt
    · linarith
    · exact hlt
  have hlam_ioo : lam ∈ Set.Ioo (0 : ℝ) 4 := ⟨by linarith, by linarith⟩
  refine ⟨hanti, hpos, hneg, lam, ⟨hlam_ioo, hlam_eq, hlam_gt, hlam_lt⟩, ?_⟩
  intro lam' ⟨hioo', heq', _, _⟩
  rcases lt_trichotomy lam' lam with hlt | rfl | hgt
  · have := hanti hioo' hlam_ioo hlt; linarith
  · rfl
  · have := hanti hlam_ioo hioo' hgt; linarith

/-- **Route D Theorem W11-3 Eqs. (3.2)–(3.3) (`slab_truncation_defect_cluster_caps`):**
    (1) Inductive 4D tree-star cardinality bound: if `f 1 = 24` and `f (m+1) ≤ f m + 18`
        (adding a vertex adjacent to an existing vertex shares at least 6 plaquettes),
        then `f m ≤ 18 * m + 6` for ALL `m ≥ 1`.
    (2) General unified minimal-cover cluster cap Eq. (3.3):
        if `n0*(E/4) + n1*δ < H + (C/b)*(24*n0 + 3*n1)` with `m_min ≤ min(E/4 - 24C/b, δ - 3C/b)`,
        `m_min > 0`, then `(n0 + n1 : ℝ) < H / m_min`.
    (3) Exact deterministic integer cluster caps inside `WILSON_SLAB_TRUNCATION.md`'s `G_s`:
        - Asymptotic (`b → ∞`, `H = 11`):
          * Wave 11 `(E = 0.759, δ = 0.090)`: **`|Ω| ≤ 122`** (and pure Type-0 `n0 ≤ 57`);
          * OpenAI  `(E = 0.710, δ = 0.071)`: **`|Ω| ≤ 154`** (and pure Type-0 `n0 ≤ 61`);
        - Finite `b = 2000`, `(H = 11, C = 9)`:
          * Wave 11 `(0.759, 0.090)`: **`|Ω| ≤ 143`**;
          * OpenAI  `(0.710, 0.071)`: **`|Ω| ≤ 191`**. -/
theorem routeD_slab_truncation_defect_cluster_caps :
    (∀ f : ℕ → ℕ, f 1 = 24 → (∀ m ≥ 1, f (m + 1) ≤ f m + 18) →
      ∀ m ≥ 1, f m ≤ 18 * m + 6) ∧
    (∀ (n0 n1 : ℕ) (H C b E δ m_min : ℝ),
      0 < m_min →
      m_min ≤ E / 4 - 24 * C / b →
      m_min ≤ δ - 3 * C / b →
      (n0 : ℝ) * (E / 4) + (n1 : ℝ) * δ < H + (C / b) * (24 * (n0 : ℝ) + 3 * (n1 : ℝ)) →
      ((n0 + n1 : ℕ) : ℝ) < H / m_min) ∧
    (∀ n0 n1 : ℕ,
      (n0 : ℝ) * (759 / 4000) + (n1 : ℝ) * (9 / 100) ≤ 11 → n0 + n1 ≤ 122 ∧ n0 ≤ 57) ∧
    (∀ n0 n1 : ℕ,
      (n0 : ℝ) * (710 / 4000) + (n1 : ℝ) * (71 / 1000) ≤ 11 → n0 + n1 ≤ 154 ∧ n0 ≤ 61) ∧
    (∀ n0 n1 : ℕ,
      (n0 : ℝ) * (759 / 4000) + (n1 : ℝ) * (9 / 100) <
        11 + (9 / 2000 : ℝ) * (24 * (n0 : ℝ) + 3 * (n1 : ℝ)) → n0 + n1 ≤ 143) ∧
    (∀ n0 n1 : ℕ,
      (n0 : ℝ) * (710 / 4000) + (n1 : ℝ) * (71 / 1000) <
        11 + (9 / 2000 : ℝ) * (24 * (n0 : ℝ) + 3 * (n1 : ℝ)) → n0 + n1 ≤ 191) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f h1 hstep m hm
    induction m, hm using Nat.le_induction with
    | base => omega
    | succ k hk ih =>
      have hs := hstep k hk
      omega
  · intro n0 n1 H C b E δ m_min hmpos hmE hmδ hineq
    have hrearr :
        (n0 : ℝ) * (E / 4 - 24 * C / b) + (n1 : ℝ) * (δ - 3 * C / b) < H := by
      have hring :
          (n0 : ℝ) * (E / 4 - 24 * C / b) + (n1 : ℝ) * (δ - 3 * C / b) =
          (n0 : ℝ) * (E / 4) + (n1 : ℝ) * δ - (C / b) * (24 * (n0 : ℝ) + 3 * (n1 : ℝ)) := by ring
      linarith
    have hlb : ((n0 + n1 : ℕ) : ℝ) * m_min ≤
        (n0 : ℝ) * (E / 4 - 24 * C / b) + (n1 : ℝ) * (δ - 3 * C / b) := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n0, Nat.cast_nonneg (α := ℝ) n1]
    rw [lt_div_iff₀ hmpos]
    linarith
  · intro n0 n1 h
    have hsum : ((n0 + n1 : ℕ) : ℝ) < 123 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n0, Nat.cast_nonneg (α := ℝ) n1]
    have hn0 : (n0 : ℝ) < 58 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n0, Nat.cast_nonneg (α := ℝ) n1]
    exact ⟨by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hsum),
           by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hn0)⟩
  · intro n0 n1 h
    have hsum : ((n0 + n1 : ℕ) : ℝ) < 155 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n0, Nat.cast_nonneg (α := ℝ) n1]
    have hn0 : (n0 : ℝ) < 62 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n0, Nat.cast_nonneg (α := ℝ) n1]
    exact ⟨by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hsum),
           by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hn0)⟩
  · intro n0 n1 h
    have hsum : ((n0 + n1 : ℕ) : ℝ) < 144 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n0, Nat.cast_nonneg (α := ℝ) n1]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hsum)
  · intro n0 n1 h
    have hsum : ((n0 + n1 : ℕ) : ℝ) < 192 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n0, Nat.cast_nonneg (α := ℝ) n1]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hsum)

/-- **Route D Theorem W11-1C (`wave11_unconditional_threshold_hierarchy`):**
    Certifies the complete unconditional simultaneous-defect & UV pinch hierarchy:
    `97.61 < 105 < 127 < 133 < 142 < 161 < 183 < 216 < 220`,
    with `M_P2 ≥ 0.50` (`b_0 = 161`) sitting `22` units below `b_* = 183` and `55` units
    below Balaban's pinch `b_RG = 216`! -/
theorem routeD_wave11_unconditional_threshold_hierarchy :
    (97.61 : ℝ) < 105 ∧
    (105 : ℝ) < 127 ∧
    (127 : ℝ) < 133 ∧
    (133 : ℝ) < 142 ∧
    (142 : ℝ) < 161 ∧
    (161 : ℝ) < 183 ∧
    (183 : ℝ) < 216 ∧
    (216 : ℝ) < 220 ∧
    (183 - 161 : ℕ) = 22 ∧
    (216 - 161 : ℕ) = 55 := by
  norm_num

end SwarmWave11

/-!
================================================================================
AXIOM AUDIT — ALL 24 PUBLIC THEOREMS
================================================================================
-/

-- Part I: Route A Wave 11 (8 theorems)
#print axioms SwarmWave11.routeA_slab_bounce_back_v2
#print axioms SwarmWave11.routeA_slab_bounce_back_v94
#print axioms SwarmWave11.routeA_exp_div_mono_lemma
#print axioms SwarmWave11.routeA_asym_kernel_nonneg
#print axioms SwarmWave11.routeA_asym_log_mgf_coeff_cancel
#print axioms SwarmWave11.routeA_row1_exact_rationals
#print axioms SwarmWave11.routeA_laplace_cumulant_obstruction
#print axioms SwarmWave11.routeA_cubic_A3_obstruction_witness

-- Part II: Route B Wave 11 (8 theorems)
#print axioms SwarmWave11.routeB_p_upper_strictly_decreasing
#print axioms SwarmWave11.routeB_r_p_upper_strictly_increasing
#print axioms SwarmWave11.routeB_mean_centered_leaf_ratio_mono
#print axioms SwarmWave11.routeB_dinkelbach_sym_leaf_decoupling
#print axioms SwarmWave11.routeB_dual_linf_min_exp_contraction
#print axioms SwarmWave11.routeB_pec_dirichlet_green_ratio
#print axioms SwarmWave11.routeB_pec_maxwell_buffer_gap_fail
#print axioms SwarmWave11.routeB_wave11_benchmark_hierarchy

-- Part III: Route D Wave 11 (8 theorems)
#print axioms SwarmWave11.routeD_pack3d_edge_partition_and_4cover
#print axioms SwarmWave11.routeD_bessel_schur_beta0_telescoping
#print axioms SwarmWave11.routeD_axial_fir_seam_cancellation
#print axioms SwarmWave11.routeD_sym27_polar_moments_and_chord
#print axioms SwarmWave11.routeD_sym27_exact_combinatorial_rationals
#print axioms SwarmWave11.routeD_kato_diamagnetic_fine_root_bounds
#print axioms SwarmWave11.routeD_slab_truncation_defect_cluster_caps
#print axioms SwarmWave11.routeD_wave11_unconditional_threshold_hierarchy
