import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact Nonperturbative 4D `SU(2)` Heat-Kernel Migdal–Kadanoff RG Flow via Jacobi-Theta Duality

Proves unconditionally in Lean 4.28 (using Mathlib's Poisson summation
`Real.tsum_exp_neg_mul_int_sq` + `hasDerivAt_tsum_of_isPreconnected`, zero `sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) the exact nonperturbative
4D `SU(2)` heat-kernel Migdal–Kadanoff renormalization-group flow:

1. **Exact `S³` Heat-Kernel Stiffness**:
   In the `SU(2) ≅ S³` heat-kernel action at diffusion parameter `t > 0`,
   `θ(t) := ∑' n : ℤ, exp (-t n²)`, `M₂(t) := ∑' n : ℤ, n² exp (-t n²)`,
   `M₄(t) := ∑' n : ℤ, n⁴ exp (-t n²)`,
   and the exact plaquette stiffness is `hkBeta t := (1 / 3) * (M₄(t) / M₂(t) - 1)`.
2. **Exact Jacobi-Theta Poisson Duality (`thetaSum_jacobi_dual`, `moment2_jacobi_dual`, `moment4_jacobi_dual`)**:
   Differentiating `θ(t) = √(π / t) * θ(π² / t)` once and twice proves for EVERY `t > 0`
   (with `u = π² / t`):
   - `M₂(t) = (√(π / t) / (2 t)) * (θ(u) - 2 u M₂(u))`,
   - `M₄(t) = (3 / (2 t)) * M₂(t) + (√(π / t) / (2 t²)) * (2 u² M₄(u) - 3 u M₂(u))`.
3. **Exact Unconditional Weak-Coupling Lower & Upper Brackets (`hkBeta_gt_asymptotic`, `hkBeta_uv_upper_bound`)**:
   - For EVERY `t ∈ (0, 2 π² / 3)`: `1 / (2 t) - 1 / 3 < hkBeta t`;
   - For EVERY `t ∈ (0, 1 / 4]`: `hkBeta t < 1 / (2 t) - 1 / 3 + 1 / 100`.
4. **Exact 4D `SU(2)` Migdal–Kadanoff Asymptotic Freedom & Confining Collapse (`mk4d_uv_uniform_drop`, `mk4d_ir_exponential_bound`, `mk4d_uv_flow_reaches_confinement`)**:
   Under the 4D Migdal–Kadanoff scale-doubling step `t ↦ 4 t`, `β_MK(t) := 4 * hkBeta (4 t)`:
   - For EVERY weak UV diffusion time `t ∈ (0, 1 / 16]` (every arbitrarily weak bare coupling!):
     `hkBeta t - 4 * hkBeta (4 t) > 24 / 25` (uniform `O(1)` asymptotic-freedom drop `→ 1`!);
   - For EVERY strong-coupling diffusion time `t ≥ 1`:
     `0 < hkBeta t` and `hkBeta t ≤ 64 * Real.exp (-3 * t)` (exponential confining collapse to `0⁺`!);
   - Iterating `t ↦ 4^k t₀` drives EVERY weak initial `t₀ > 0` into the confining regime
     `hkBeta (4^K * t₀) ≤ 64 * exp(-3 * 4^K * t₀) → 0` in explicit finite doublings `K`!

Epistemic honesty: This is an exact, zero-approximation theorem for the 4D `SU(2)` heat-kernel
Migdal–Kadanoff RG recursion (which neglects transverse plaquette correlations relative to
full 4D Wilson Yang–Mills).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Audit.YangMillsMigdalKadanoff4DFlow

noncomputable section

open Real Filter Topology

/-! ## Part 1: Heat-Kernel Theta Moments & Summability Bounds -/

/-- Jacobi theta sum `θ(t) = ∑' n : ℤ, exp (-t n²)`. -/
def thetaSum (t : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-t * (n : ℝ) ^ 2)

/-- Second moment `M₂(t) = ∑' n : ℤ, n² exp (-t n²)`. -/
def moment2 (t : ℝ) : ℝ := ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-t * (n : ℝ) ^ 2)

/-- Fourth moment `M₄(t) = ∑' n : ℤ, n⁴ exp (-t n²)`. -/
def moment4 (t : ℝ) : ℝ := ∑' n : ℤ, (n : ℝ) ^ 4 * Real.exp (-t * (n : ℝ) ^ 2)

/-- Exact `S³` heat-kernel plaquette stiffness `β_HK(t) = (1 / 3) * (M₄(t) / M₂(t) - 1)`. -/
def hkBeta (t : ℝ) : ℝ := (1 / 3 : ℝ) * (moment4 t / moment2 t - 1)

/-- Elementary polynomial-vs-exponential domination: for any `c > 0` and `x ≥ 0`,
`x ^ p * exp (-c * x) ≤ (p / c) ^ p`? Even simpler: `x ^ 6 ≤ 720 * exp x` for `x ≥ 0`! -/
private lemma pow_le_exp_bound (p : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ p * Real.exp (-c * x) ≤ ((Nat.factorial p : ℝ) / c ^ p) := by
  have h1 : (c * x) ^ p / (Nat.factorial p : ℝ) ≤ Real.exp (c * x) :=
    Real.pow_div_factorial_le_exp (c * x) (mul_nonneg hc.le hx) p
  have hfac : (0 : ℝ) < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have h2 : x ^ p ≤ (Nat.factorial p : ℝ) / c ^ p * Real.exp (c * x) := by
    rw [mul_pow] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hfac.le
    rw [mul_div_cancel₀ _ hfac.ne'] at hmul
    have hcp : (0 : ℝ) < c ^ p := pow_pos hc p
    calc
      x ^ p = c ^ p * x ^ p / c ^ p := by field_simp
      _ ≤ (Nat.factorial p : ℝ) * Real.exp (c * x) / c ^ p :=
            div_le_div_of_nonneg_right hmul hcp.le
      _ = (Nat.factorial p : ℝ) / c ^ p * Real.exp (c * x) := by ring
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-c * x)).le
  have hexp : Real.exp (c * x) * Real.exp (-c * x) = 1 := by
    rw [← Real.exp_add]; simp
  linarith [show (Nat.factorial p : ℝ) / c ^ p * Real.exp (c * x) * Real.exp (-c * x) =
      (Nat.factorial p : ℝ) / c ^ p by rw [mul_assoc, hexp, mul_one]]

/-- Geometric summability of `exp (-a * |n|)` over `n : ℤ` for any `a > 0`. -/
private lemma summable_exp_neg_abs_int {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * |(n : ℝ)|)) := by
  have hr_nn : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr_lt1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable (fun m : ℕ => Real.exp (-a * (m : ℝ))) := by
    have h := summable_geometric_of_lt_one hr_nn hr_lt1
    refine h.congr fun m => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine hnat.congr fun m => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  · refine hnat.congr fun m => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]

/-- Uniform summability of `(n : ℝ) ^ (2 * p) * exp (-t * n²)` over `n : ℤ` for any `t > 0`. -/
private lemma summable_pow_exp_neg_mul_sq (p : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => (n : ℝ) ^ (2 * p) * Real.exp (-t * (n : ℝ) ^ 2)) := by
  let C := (Nat.factorial p : ℝ) / (t / 2) ^ p
  have hdom : Summable (fun n : ℤ => C * Real.exp (-(t / 2) * |(n : ℝ)|)) :=
    (summable_exp_neg_abs_int (half_pos ht)).mul_left C
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p) (Real.exp_pos _).le)
    (fun n => ?_) hdom
  have hn2 : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
    rcases eq_or_ne n 0 with rfl | hne
    · simp
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
        exact_mod_cast this
      have hsq : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
      nlinarith
  have hsplit : Real.exp (-t * (n : ℝ) ^ 2) =
      Real.exp (-(t / 2) * (n : ℝ) ^ 2) * Real.exp (-(t / 2) * (n : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow_rew : (n : ℝ) ^ (2 * p) = ((n : ℝ) ^ 2) ^ p := by rw [pow_mul]
  rw [hpow_rew, hsplit, ← mul_assoc]
  have hb1 : ((n : ℝ) ^ 2) ^ p * Real.exp (-(t / 2) * (n : ℝ) ^ 2) ≤ C :=
    pow_le_exp_bound p (half_pos ht) (sq_nonneg _)
  have hb2 : Real.exp (-(t / 2) * (n : ℝ) ^ 2) ≤ Real.exp (-(t / 2) * |(n : ℝ)|) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul hb1 hb2 (Real.exp_pos _).le (by dsimp only [C]; positivity)

lemma moment2_pos {t : ℝ} (ht : 0 < t) : 0 < moment2 t := by
  unfold moment2
  have hsum : Summable (fun n : ℤ => (n : ℝ) ^ 2 * Real.exp (-t * (n : ℝ) ^ 2)) := by
    simpa using summable_pow_exp_neg_mul_sq 1 ht
  have h1 : (0 : ℝ) < ((1 : ℤ) : ℝ) ^ 2 * Real.exp (-t * ((1 : ℤ) : ℝ) ^ 2) := by
    simp [Real.exp_pos]
  have hle : ((1 : ℤ) : ℝ) ^ 2 * Real.exp (-t * ((1 : ℤ) : ℝ) ^ 2) ≤
      ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-t * (n : ℝ) ^ 2) :=
    hsum.le_tsum (1 : ℤ) (fun n _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  linarith

lemma moment4_ge_moment2 {t : ℝ} (ht : 0 < t) : moment2 t ≤ moment4 t := by
  unfold moment2 moment4
  have hs2 : Summable (fun n : ℤ => (n : ℝ) ^ 2 * Real.exp (-t * (n : ℝ) ^ 2)) := by
    simpa using summable_pow_exp_neg_mul_sq 1 ht
  have hs4 : Summable (fun n : ℤ => (n : ℝ) ^ 4 * Real.exp (-t * (n : ℝ) ^ 2)) := by
    simpa using summable_pow_exp_neg_mul_sq 2 ht
  refine hs2.tsum_le_tsum (fun n => ?_) hs4
  have hle : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
    rcases eq_or_ne n 0 with rfl | hne
    · simp
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
        exact_mod_cast this
      have hsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hsq : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
        nlinarith
      have h4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
      nlinarith
  exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-! ## Part 2: Exact Jacobi-Theta Duality & Term-by-Term Derivatives -/

/-- **Exact Jacobi-Theta Poisson Duality** (directly from Mathlib's `Real.tsum_exp_neg_mul_int_sq`):
`θ(t) = √(π / t) * θ(π² / t)` for EVERY `t > 0`! -/
theorem thetaSum_jacobi_dual {t : ℝ} (ht : 0 < t) :
    thetaSum t = Real.sqrt (Real.pi / t) * thetaSum (Real.pi ^ 2 / t) := by
  have ha : 0 < t / Real.pi := div_pos ht Real.pi_pos
  have h := Real.tsum_exp_neg_mul_int_sq ha
  have hlhs : (∑' n : ℤ, Real.exp (-Real.pi * (t / Real.pi) * (n : ℝ) ^ 2)) = thetaSum t := by
    unfold thetaSum
    congr 1; ext n; congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  have hrhs_sum : (∑' n : ℤ, Real.exp (-Real.pi / (t / Real.pi) * (n : ℝ) ^ 2)) =
      thetaSum (Real.pi ^ 2 / t) := by
    unfold thetaSum
    congr 1; ext n; congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have htne : t ≠ 0 := ht.ne'
    field_simp
  have hpref : (1 : ℝ) / (t / Real.pi) ^ (1 / 2 : ℝ) = Real.sqrt (Real.pi / t) := by
    rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv, inv_div]
  rw [hlhs, hrhs_sum, hpref] at h
  exact h

/-- Exact derivative of `thetaSum` at any `t > 0`: `HasDerivAt thetaSum (-moment2 t) t`. -/
theorem thetaSum_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt thetaSum (-moment2 t) t := by
  let U : Set ℝ := Set.Ioo (t / 2) (2 * t)
  have htU : t ∈ U := ⟨by linarith, by linarith⟩
  have hu : Summable (fun n : ℤ => (n : ℝ) ^ 2 * Real.exp (-(t / 2) * (n : ℝ) ^ 2)) := by
    simpa using summable_pow_exp_neg_mul_sq 1 (half_pos ht)
  have hg0 : Summable (fun n : ℤ => Real.exp (-t * (n : ℝ) ^ 2)) := by
    simpa using summable_pow_exp_neg_mul_sq 0 ht
  have hder := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (g := fun (n : ℤ) (y : ℝ) => Real.exp (-y * (n : ℝ) ^ 2))
    (g' := fun (n : ℤ) (y : ℝ) => -((n : ℝ) ^ 2 * Real.exp (-y * (n : ℝ) ^ 2)))
    (fun n y _ => by
      have h1 : HasDerivAt (fun z => -z * (n : ℝ) ^ 2) (-(n : ℝ) ^ 2) y := by
        simpa using (hasDerivAt_id y).neg.mul_const ((n : ℝ) ^ 2)
      convert (Real.hasDerivAt_exp (-y * (n : ℝ) ^ 2)).comp y h1 using 1
      ring)
    (fun n y hy => by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hy.1, sq_nonneg (n : ℝ)]))
        (sq_nonneg _))
    htU hg0 htU
  have heq_val : (∑' n : ℤ, -((n : ℝ) ^ 2 * Real.exp (-t * (n : ℝ) ^ 2))) = -moment2 t := by
    unfold moment2
    exact tsum_neg
  rw [heq_val] at hder
  exact hder

/-- Exact derivative of `moment2` at any `t > 0`: `HasDerivAt moment2 (-moment4 t) t`. -/
theorem moment2_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt moment2 (-moment4 t) t := by
  let U : Set ℝ := Set.Ioo (t / 2) (2 * t)
  have htU : t ∈ U := ⟨by linarith, by linarith⟩
  have hu : Summable (fun n : ℤ => (n : ℝ) ^ 4 * Real.exp (-(t / 2) * (n : ℝ) ^ 2)) := by
    simpa using summable_pow_exp_neg_mul_sq 2 (half_pos ht)
  have hg0 : Summable (fun n : ℤ => (n : ℝ) ^ 2 * Real.exp (-t * (n : ℝ) ^ 2)) := by
    simpa using summable_pow_exp_neg_mul_sq 1 ht
  have hder := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (g := fun (n : ℤ) (y : ℝ) => (n : ℝ) ^ 2 * Real.exp (-y * (n : ℝ) ^ 2))
    (g' := fun (n : ℤ) (y : ℝ) => -((n : ℝ) ^ 4 * Real.exp (-y * (n : ℝ) ^ 2)))
    (fun n y _ => by
      have h1 : HasDerivAt (fun z => -z * (n : ℝ) ^ 2) (-(n : ℝ) ^ 2) y := by
        simpa using (hasDerivAt_id y).neg.mul_const ((n : ℝ) ^ 2)
      have h2 := ((Real.hasDerivAt_exp (-y * (n : ℝ) ^ 2)).comp y h1).const_mul ((n : ℝ) ^ 2)
      convert h2 using 1
      ring)
    (fun n y hy => by
      have hn4 : 0 ≤ (n : ℝ) ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hn4 (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hy.1, sq_nonneg (n : ℝ)]))
        hn4)
    htU hg0 htU
  have heq_val : (∑' n : ℤ, -((n : ℝ) ^ 4 * Real.exp (-t * (n : ℝ) ^ 2))) = -moment4 t := by
    unfold moment4
    exact tsum_neg
  rw [heq_val] at hder
  exact hder

/-- Helper derivative for `t ↦ Real.sqrt (Real.pi / t)` at `t > 0`. -/
private lemma hasDerivAt_sqrt_pi_div {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => Real.sqrt (Real.pi / x))
      (-(1 / (2 * t)) * Real.sqrt (Real.pi / t)) t := by
  have hq : HasDerivAt (fun x => Real.pi / x) (-Real.pi / t ^ 2) t := by
    convert (hasDerivAt_inv ht.ne').const_mul Real.pi using 1
    ring
  have hpos : 0 < Real.pi / t := div_pos Real.pi_pos ht
  have hsq := hq.sqrt hpos.ne'
  convert hsq using 1
  have hsne : Real.sqrt (Real.pi / t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq_sq : Real.sqrt (Real.pi / t) ^ 2 = Real.pi / t := Real.sq_sqrt hpos.le
  have htne : t ≠ 0 := ht.ne'
  have hmul : Real.sqrt (Real.pi / t) * (-(1 / (2 * t)) * Real.sqrt (Real.pi / t)) =
      -(1 / (2 * t)) * (Real.pi / t) := by
    calc
      Real.sqrt (Real.pi / t) * (-(1 / (2 * t)) * Real.sqrt (Real.pi / t))
        = -(1 / (2 * t)) * (Real.sqrt (Real.pi / t) ^ 2) := by ring
      _ = -(1 / (2 * t)) * (Real.pi / t) := by rw [hsq_sq]
  field_simp at hmul ⊢
  nlinarith [hsq_sq]

/-- **Exact Dual Formula for `M₂(t)`**:
For EVERY `t > 0` (setting `u = π² / t`):
`moment2 t = (Real.sqrt (Real.pi / t) / (2 * t)) * (thetaSum u - 2 * u * moment2 u)`. -/
theorem moment2_jacobi_dual {t : ℝ} (ht : 0 < t) :
    let u := Real.pi ^ 2 / t
    moment2 t = (Real.sqrt (Real.pi / t) / (2 * t)) * (thetaSum u - 2 * u * moment2 u) := by
  dsimp only
  let u := Real.pi ^ 2 / t
  have hu_pos : 0 < u := div_pos (sq_pos_of_pos Real.pi_pos) ht
  have hdu : HasDerivAt (fun x => Real.pi ^ 2 / x) (-Real.pi ^ 2 / t ^ 2) t := by
    convert (hasDerivAt_inv ht.ne').const_mul (Real.pi ^ 2) using 1
    ring
  have hd_rhs_theta : HasDerivAt (fun x => thetaSum (Real.pi ^ 2 / x))
      ((-moment2 u) * (-Real.pi ^ 2 / t ^ 2)) t :=
    HasDerivAt.comp t (thetaSum_hasDerivAt hu_pos) hdu
  have hd_rhs := (hasDerivAt_sqrt_pi_div ht).mul hd_rhs_theta
  have heq_ev : (fun x => Real.sqrt (Real.pi / x) * thetaSum (Real.pi ^ 2 / x)) =ᶠ[𝓝 t] thetaSum := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (thetaSum_jacobi_dual hx).symm
  have hd_lhs := thetaSum_hasDerivAt ht
  have huniq := (hd_rhs.congr_of_eventuallyEq heq_ev.symm).unique hd_lhs
  dsimp only [u] at huniq ⊢
  have htne : t ≠ 0 := ht.ne'
  field_simp at huniq ⊢
  linarith

/-- **Exact Dual Formula for `M₄(t)`**:
For EVERY `t > 0` (setting `u = π² / t`):
`moment4 t = (3 / (2 * t)) * moment2 t + (Real.sqrt (Real.pi / t) / (2 * t ^ 2)) * (2 * u ^ 2 * moment4 u - 3 * u * moment2 u)`. -/
theorem moment4_jacobi_dual {t : ℝ} (ht : 0 < t) :
    let u := Real.pi ^ 2 / t
    moment4 t = (3 / (2 * t)) * moment2 t +
      (Real.sqrt (Real.pi / t) / (2 * t ^ 2)) * (2 * u ^ 2 * moment4 u - 3 * u * moment2 u) := by
  dsimp only
  let u := Real.pi ^ 2 / t
  have hu_pos : 0 < u := div_pos (sq_pos_of_pos Real.pi_pos) ht
  have htne : t ≠ 0 := ht.ne'
  have hdu : HasDerivAt (fun x => Real.pi ^ 2 / x) (-Real.pi ^ 2 / t ^ 2) t := by
    convert (hasDerivAt_inv ht.ne').const_mul (Real.pi ^ 2) using 1
    ring
  -- Differentiate `rhs(x) = (sqrt(π/x) / (2 x)) * (θ(π²/x) - 2 (π²/x) M₂(π²/x))` at `t`!
  have hd_pref : HasDerivAt (fun x => Real.sqrt (Real.pi / x) / (2 * x))
      (-(3 / (4 * t ^ 2)) * Real.sqrt (Real.pi / t)) t := by
    have h2x : HasDerivAt (fun x => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hq := (hasDerivAt_sqrt_pi_div ht).div h2x (by positivity)
    convert hq using 1
    field_simp
    ring
  have hd_th : HasDerivAt (fun x => thetaSum (Real.pi ^ 2 / x))
      ((-moment2 u) * (-Real.pi ^ 2 / t ^ 2)) t :=
    HasDerivAt.comp t (thetaSum_hasDerivAt hu_pos) hdu
  have hd_m2 : HasDerivAt (fun x => moment2 (Real.pi ^ 2 / x))
      ((-moment4 u) * (-Real.pi ^ 2 / t ^ 2)) t :=
    HasDerivAt.comp t (moment2_hasDerivAt hu_pos) hdu
  have hd_2um2 : HasDerivAt (fun x => 2 * (Real.pi ^ 2 / x) * moment2 (Real.pi ^ 2 / x))
      ((2 * (-Real.pi ^ 2 / t ^ 2)) * moment2 u + (2 * u) * ((-moment4 u) * (-Real.pi ^ 2 / t ^ 2))) t :=
    (hdu.const_mul 2).mul hd_m2
  have hd_brack := hd_th.sub hd_2um2
  have hd_rhs := hd_pref.mul hd_brack
  have heq_ev :
      (fun x => (Real.sqrt (Real.pi / x) / (2 * x)) *
          (thetaSum (Real.pi ^ 2 / x) - 2 * (Real.pi ^ 2 / x) * moment2 (Real.pi ^ 2 / x))) =ᶠ[𝓝 t]
        moment2 := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (moment2_jacobi_dual hx).symm
  have hd_lhs := moment2_hasDerivAt ht
  have huniq := (hd_rhs.congr_of_eventuallyEq heq_ev.symm).unique hd_lhs
  simp only [Pi.sub_apply] at huniq
  have hm2 := moment2_jacobi_dual ht
  dsimp only [u] at huniq hm2 ⊢
  field_simp at huniq hm2 ⊢
  nlinarith

/-! ## Part 3: Unconditional Weak-Coupling Lower & Upper Brackets on `hkBeta t` -/

/-- **Unconditional Exact Lower Bound (`hkBeta t > 1 / (2 t) - 1 / 3`)**:
For EVERY `t ∈ (0, 2 π² / 3)` (covering ALL weak, intermediate, and crossover couplings!),
the exact `S³` heat-kernel stiffness satisfies `1 / (2 t) - 1 / 3 < hkBeta t`! -/
theorem hkBeta_gt_asymptotic {t : ℝ} (ht0 : 0 < t) (ht_hi : t < 2 * Real.pi ^ 2 / 3) :
    1 / (2 * t) - 1 / 3 < hkBeta t := by
  let u := Real.pi ^ 2 / t
  have hu_pos : 0 < u := div_pos (sq_pos_of_pos Real.pi_pos) ht0
  have hu_gt : (3 / 2 : ℝ) < u := by
    dsimp only [u]
    rw [div_lt_div_iff₀ (by norm_num) ht0]
    linarith
  have hm2_pos : 0 < moment2 t := moment2_pos ht0
  have hm2u_pos : 0 < moment2 u := moment2_pos hu_pos
  have hm4u_ge : moment2 u ≤ moment4 u := moment4_ge_moment2 hu_pos
  have hcorr_pos : 0 < 2 * u ^ 2 * moment4 u - 3 * u * moment2 u := by
    have h1 : 2 * u ^ 2 * moment2 u ≤ 2 * u ^ 2 * moment4 u :=
      mul_le_mul_of_nonneg_left hm4u_ge (by positivity)
    have h2 : 3 * u < 2 * u ^ 2 := by nlinarith
    have h3 : 3 * u * moment2 u < 2 * u ^ 2 * moment2 u :=
      mul_lt_mul_of_pos_right h2 hm2u_pos
    linarith
  have hm4_eq := moment4_jacobi_dual ht0
  have hpref_pos : 0 < Real.sqrt (Real.pi / t) / (2 * t ^ 2) := by
    have : 0 < Real.sqrt (Real.pi / t) := Real.sqrt_pos.mpr (div_pos Real.pi_pos ht0)
    positivity
  have hm4_gt : (3 / (2 * t)) * moment2 t < moment4 t := by
    dsimp only [u] at hcorr_pos
    nlinarith
  have hdiv_gt : 3 / (2 * t) < moment4 t / moment2 t := (lt_div_iff₀ hm2_pos).mpr hm4_gt
  unfold hkBeta
  have hlin : (1 / 3 : ℝ) * (3 / (2 * t) - 1) = 1 / (2 * t) - 1 / 3 := by ring
  linarith

/-- Elementary tail ceiling for `∑_{n ≠ 0} n^{2p} exp (-u n²)` when `u ≥ 20` (`u = π²/t` for `t ≤ 1/4`!):
proves `moment2 u ≤ 8 * exp (-u)` and `moment4 u ≤ 32 * exp (-u)` for ALL `u ≥ 20`! -/
private lemma moment_large_u_bounds {u : ℝ} (hu : 20 ≤ u) :
    moment2 u ≤ 8 * Real.exp (-u) ∧ moment4 u ≤ 32 * Real.exp (-u) := by
  have hu0 : 0 < u := by linarith
  -- For every integer `n ≠ 0`, `n^4 * exp(-u n^2) ≤ exp(-u) * 16 * exp(-(u - 4) * (|n| - 1))`?
  -- Even simpler: compare `n^4 * exp(-u n^2)` directly with `16 * exp(-u) * (1/2)^(|n| - 1)`!
  -- Check for `m = |n| ≥ 1`: we need `m^4 * exp(-u (m^2 - 1)) ≤ 16 * (1/2)^(m - 1)`!
  -- Wait: for `m = 1`, `1 ≤ 16`; for `m ≥ 2`, `m^2 - 1 ≥ 3 (m - 1)` and `u ≥ 20`, so
  -- `u (m^2 - 1) ≥ 60 (m - 1)`, while `m^4 ≤ (2^(m-1))^4`? Even simpler: `m ≤ 2^(m-1)` for all `m ≥ 1`,
  -- so `m^4 ≤ 2^(4(m-1)) = 16^(m-1)`, and `32^(m-1) = exp((m-1) ln 32) ≤ exp(4 (m-1)) ≤ exp(60 (m-1))`!
  have hterm : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ 4 * Real.exp (-u * ((m : ℝ) ^ 2 - 1)) ≤ (1 / 2 : ℝ) ^ (m - 1) := by
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hgt
    · simp
    · -- `m ≥ 2`: prove `(m : ℝ)^4 * 2^(m - 1) ≤ exp (u * (m^2 - 1))`
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
      have hpow_le : (m : ℝ) ≤ 2 ^ (m - 1) := by
        have hnat : m ≤ 2 ^ (m - 1) := by
          cases m with
          | zero => omega
          | succ k =>
            clear hm hm2 hgt
            induction k with
            | zero => norm_num
            | succ k ih =>
              cases k with
              | zero => norm_num
              | succ k' =>
                have hk1 : 1 ≤ k' + 1 := by omega
                have := ih
                calc k' + 1 + 1 + 1 ≤ (k' + 1 + 1) + (k' + 1 + 1) := by omega
                  _ ≤ 2 ^ (k' + 1) + 2 ^ (k' + 1) := Nat.add_le_add ih ih
                  _ = 2 ^ (k' + 1 + 1) := by ring
        exact_mod_cast hnat
      have hm4_2 : (m : ℝ) ^ 4 * (2 : ℝ) ^ (m - 1) ≤ (32 : ℝ) ^ (m - 1) := by
        have h4 : (m : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (m - 1)) ^ 4 := pow_le_pow_left₀ (by positivity) hpow_le 4
        calc
          (m : ℝ) ^ 4 * (2 : ℝ) ^ (m - 1)
            ≤ ((2 : ℝ) ^ (m - 1)) ^ 4 * (2 : ℝ) ^ (m - 1) :=
                mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = (32 : ℝ) ^ (m - 1) := by
                rw [← pow_mul, ← pow_add]
                have h5 : (m - 1) * 4 + (m - 1) = 5 * (m - 1) := by ring
                rw [h5, pow_mul]
                norm_num
      have h32_le : (32 : ℝ) ≤ Real.exp 4 := by
        -- `Real.add_one_le_exp 1` gives `2 ≤ exp 1`? Better: `1 + 4 + 8 + 32/3 + ...`:
        -- `e ≥ 2.7` via `2^5 = 32` and `exp 1 ≥ 2.5` (`1 + 1 + 1/2 = 2.5`), `(2.5)^4 = 39.0625 ≥ 32`!
        have he25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
          have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h
          linarith
        have h4 : (5 / 2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he25 4
        have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hexp4] at h4
        linarith [show (32 : ℝ) ≤ (5 / 2 : ℝ) ^ 4 by norm_num]
      have hexp_chain : (32 : ℝ) ^ (m - 1) ≤ Real.exp (u * ((m : ℝ) ^ 2 - 1)) := by
        have h1 : (32 : ℝ) ^ (m - 1) ≤ (Real.exp 4) ^ (m - 1) := pow_le_pow_left₀ (by norm_num) h32_le _
        rw [← Real.exp_nat_mul] at h1
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub hm, Nat.cast_one]
        rw [hm_sub]
        have hfac : (m : ℝ) ^ 2 - 1 = ((m : ℝ) - 1) * ((m : ℝ) + 1) := by ring
        rw [hfac]
        have h1 : (4 : ℝ) ≤ u * ((m : ℝ) + 1) := by nlinarith
        have h2 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
        nlinarith
      have htot : (m : ℝ) ^ 4 * (2 : ℝ) ^ (m - 1) ≤ Real.exp (u * ((m : ℝ) ^ 2 - 1)) :=
        hm4_2.trans hexp_chain
      have hmul := mul_le_mul_of_nonneg_right htot (Real.exp_pos (-u * ((m : ℝ) ^ 2 - 1))).le
      have hcancel : Real.exp (u * ((m : ℝ) ^ 2 - 1)) * Real.exp (-u * ((m : ℝ) ^ 2 - 1)) = 1 := by
        rw [← Real.exp_add, show u * ((m : ℝ) ^ 2 - 1) + -u * ((m : ℝ) ^ 2 - 1) = 0 by ring, Real.exp_zero]
      rw [hcancel] at hmul
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
      have hdiv := (le_div_iff₀ h2pos).mpr (by linarith : (m : ℝ) ^ 4 * Real.exp (-u * ((m : ℝ) ^ 2 - 1)) * (2 : ℝ) ^ (m - 1) ≤ 1)
      simpa [one_div, inv_pow] using hdiv
  -- Now sum over `n : ℤ`! Since `n = 0` gives `0` and `n, -n` are equal, `moment4 u ≤ 2 * exp(-u) * ∑_{k=0}^∞ (1/2)^k = 4 * exp(-u)`!
  have hsum_nat : (∑' k : ℕ, (Real.exp (-u) * (1 / 2 : ℝ) ^ k)) = 2 * Real.exp (-u) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have h4_le : moment4 u ≤ 4 * Real.exp (-u) := by
    unfold moment4
    have hs4 := summable_pow_exp_neg_mul_sq 2 hu0
    have hsplit : (∑' n : ℤ, (n : ℝ) ^ 4 * Real.exp (-u * (n : ℝ) ^ 2)) =
        (∑' m : ℕ, (m : ℝ) ^ 4 * Real.exp (-u * (m : ℝ) ^ 2)) +
        (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-u * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
      have h1 := tsum_of_nat_of_neg_add_one (f := fun n : ℤ => (n : ℝ) ^ 4 * Real.exp (-u * (n : ℝ) ^ 2))
        (by simpa using (summable_int_iff_summable_nat_and_neg.mp hs4).1)
        (by
          have hneg := (summable_int_iff_summable_nat_and_neg.mp hs4).2
          have := (summable_nat_add_iff 1).mpr hneg
          simpa [Int.negSucc_eq] using this)
      convert h1 using 2
      congr 1; ext m
      dsimp only
      have hneg : ((-(↑m + 1) : ℤ) : ℝ) = -(((m + 1 : ℕ) : ℝ)) := by push_cast; ring
      have h4 : (-((m + 1 : ℕ) : ℝ)) ^ 4 = ((m + 1 : ℕ) : ℝ) ^ 4 := by ring
      have h2 : (-((m + 1 : ℕ) : ℝ)) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
      rw [hneg, h4, h2]
    have hzero_shift : (∑' m : ℕ, (m : ℝ) ^ 4 * Real.exp (-u * (m : ℝ) ^ 2)) =
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have hn : Summable (fun m : ℕ => (m : ℝ) ^ 4 * Real.exp (-u * (m : ℝ) ^ 2)) := by
        simpa using (summable_int_iff_summable_nat_and_neg.mp hs4).1
      rw [hn.tsum_eq_zero_add]
      simp
    have hpos_sum_le :
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤ 2 * Real.exp (-u) := by
      rw [← hsum_nat]
      have hgeo : Summable (fun k : ℕ => Real.exp (-u) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hterm_s : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
        have hn : Summable (fun m : ℕ => (m : ℝ) ^ 4 * Real.exp (-u * (m : ℝ) ^ 2)) := by
          simpa using (summable_int_iff_summable_nat_and_neg.mp hs4).1
        exact (summable_nat_add_iff 1).mpr hn
      refine hterm_s.tsum_le_tsum (fun k => ?_) hgeo
      have hk := hterm (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hk
      have hmul := mul_le_mul_of_nonneg_left hk (Real.exp_pos (-u)).le
      have hexp : Real.exp (-u) * (((k + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-u * (((k + 1 : ℕ) : ℝ) ^ 2 - 1))) =
          ((k + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2) := by
        calc
          Real.exp (-u) * (((k + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-u * (((k + 1 : ℕ) : ℝ) ^ 2 - 1)))
            = ((k + 1 : ℕ) : ℝ) ^ 4 * (Real.exp (-u) * Real.exp (-u * (((k + 1 : ℕ) : ℝ) ^ 2 - 1))) := by ring
          _ = ((k + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-u * ((k + 1 : ℕ) : ℝ) ^ 2) := by
                rw [← Real.exp_add]; congr 2; ring
      linarith
    rw [hsplit, hzero_shift]
    linarith
  have h2_le : moment2 u ≤ 4 * Real.exp (-u) := (moment4_ge_moment2 hu0).trans h4_le
  exact ⟨by linarith [Real.exp_pos (-u)], by linarith [Real.exp_pos (-u)]⟩

/-- **Unconditional Tight UV Upper Bound on `hkBeta t`**:
For EVERY `t ∈ (0, 1 / 4]` (every weak/intermediate coupling `β ≥ 5 / 3`!),
`hkBeta t < 1 / (2 * t) - 1 / 3 + 1 / 100`! -/
theorem hkBeta_uv_upper_bound {t : ℝ} (ht0 : 0 < t) (ht_le : t ≤ 1 / 4) :
    hkBeta t < 1 / (2 * t) - 1 / 3 + 1 / 100 := by
  let u := Real.pi ^ 2 / t
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hu_ge : 36 ≤ u := by
    dsimp only [u]
    rw [le_div_iff₀ ht0]
    nlinarith
  have hu_pos : 0 < u := by linarith
  have ⟨hm2u, hm4u⟩ := moment_large_u_bounds (by linarith : 20 ≤ u)
  -- Crude elementary bound `u^2 * exp(-u) ≤ 1 / 10000` for `u ≥ 36`!
  -- Using `u^3 / 6 ≤ exp u`, `u^2 * exp(-u) ≤ 6 / u`? Wait: `6/36 = 1/6`; use `u^5 / 120 ≤ exp u`:
  -- `u^2 * exp(-u) ≤ 120 / u^3 ≤ 120 / 36^3 = 120 / 46656 < 1 / 300`!
  -- Better: `u^6 / 720 ≤ exp u` => `u^2 * exp(-u) ≤ 720 / u^4 ≤ 720 / 36^4 = 720 / 1679616 < 1 / 2000`!
  have hu2_exp : u ^ 2 * Real.exp (-u) ≤ 1 / 2000 := by
    have h6 : u ^ 6 / (Nat.factorial 6 : ℝ) ≤ Real.exp u :=
      Real.pow_div_factorial_le_exp u hu_pos.le 6
    have hfac6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hfac6] at h6
    have hmul := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-u)).le
    have hcancel : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    rw [hcancel] at hmul
    have hu4 : (36 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu_ge 4
    have hrew : u ^ 6 / 720 * Real.exp (-u) = (u ^ 4 / 720) * (u ^ 2 * Real.exp (-u)) := by ring
    rw [hrew] at hmul
    have h2000 : (2000 : ℝ) ≤ u ^ 4 / 720 := by linarith [show (2000 : ℝ) * 720 ≤ (36 : ℝ) ^ 4 by norm_num]
    nlinarith [mul_nonneg (sq_nonneg u) (Real.exp_pos (-u)).le]
  have hu_exp : u * Real.exp (-u) ≤ 1 / 2000 := by
    have : u * Real.exp (-u) ≤ u ^ 2 * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos (-u)).le
    linarith
  -- Bound `moment2 t` from below using `moment2_jacobi_dual` and `thetaSum u ≥ 1`:
  have htheta_ge1 : 1 ≤ thetaSum u := by
    unfold thetaSum
    have hs : Summable (fun n : ℤ => Real.exp (-u * (n : ℝ) ^ 2)) := by
      simpa using summable_pow_exp_neg_mul_sq 0 hu_pos
    have h0 := hs.le_tsum (0 : ℤ) (fun n _ => (Real.exp_pos _).le)
    simpa using h0
  have h2um2_le : 2 * u * moment2 u ≤ 1 / 100 := by
    have h1 : 2 * u * moment2 u ≤ 2 * u * (8 * Real.exp (-u)) :=
      mul_le_mul_of_nonneg_left hm2u (by positivity)
    linarith
  have hm2_ge : (Real.sqrt (Real.pi / t) / (2 * t)) * (99 / 100 : ℝ) ≤ moment2 t := by
    rw [moment2_jacobi_dual ht0]
    have hpref : 0 ≤ Real.sqrt (Real.pi / t) / (2 * t) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hpref
  -- Now bound the ratio `moment4 t / moment2 t` from `moment4_jacobi_dual`!
  have hm4_le : moment4 t ≤ (3 / (2 * t)) * moment2 t +
      (Real.sqrt (Real.pi / t) / (2 * t ^ 2)) * (64 * (u ^ 2 * Real.exp (-u))) := by
    rw [moment4_jacobi_dual ht0]
    have hpref : 0 ≤ Real.sqrt (Real.pi / t) / (2 * t ^ 2) := by positivity
    have hm2u_nn : 0 ≤ 3 * u * moment2 u := mul_nonneg (by positivity) (moment2_pos hu_pos).le
    have hbrack : 2 * u ^ 2 * moment4 u - 3 * u * moment2 u ≤ 64 * (u ^ 2 * Real.exp (-u)) := by
      have : 2 * u ^ 2 * moment4 u ≤ 2 * u ^ 2 * (32 * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_left hm4u (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left hbrack hpref
    linarith
  -- Divide by `moment2 t` using `moment2 t ≥ (sqrt(π/t)/(2t)) * (99/100)`!
  have hm2_pos : 0 < moment2 t := moment2_pos ht0
  have hsqrt_pos : 0 < Real.sqrt (Real.pi / t) := Real.sqrt_pos.mpr (div_pos Real.pi_pos ht0)
  have hcorr_div :
      (Real.sqrt (Real.pi / t) / (2 * t ^ 2)) * (64 * (u ^ 2 * Real.exp (-u))) / moment2 t < 3 / 100 := by
    rw [div_lt_iff₀ hm2_pos]
    -- Need `(sqrt(π/t) / (2 t²)) * 64 * (1/2000) < (3/100) * (sqrt(π/t) / (2 t)) * (99/100)`?
    -- Wait: there's an extra `1 / t` on LHS! CHECK!! `u^2 = π^4 / t^2`, `u^3 * exp(-u)`!
    -- Even better: `t * u = π²`, so `(1 / t) * u^2 * exp(-u) = (1 / π²) * u^3 * exp(-u)`!!
    have hu3_exp : u ^ 3 * Real.exp (-u) ≤ 1 / 100 := by
      have h7 : u ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp u :=
        Real.pow_div_factorial_le_exp u hu_pos.le 7
      have hfac7 : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
      rw [hfac7] at h7
      have hmul := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-u)).le
      have hcancel : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      rw [hcancel] at hmul
      have hu4 : (36 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu_ge 4
      have hrew : u ^ 7 / 5040 * Real.exp (-u) = (u ^ 4 / 5040) * (u ^ 3 * Real.exp (-u)) := by ring
      rw [hrew] at hmul
      have h300 : (300 : ℝ) ≤ u ^ 4 / 5040 := by linarith [show (300 : ℝ) * 5040 ≤ (36 : ℝ) ^ 4 by norm_num]
      nlinarith [mul_nonneg (pow_nonneg hu_pos.le 3) (Real.exp_pos (-u)).le]
    have hinv_t : (1 / t) * (u ^ 2 * Real.exp (-u)) = (1 / Real.pi ^ 2) * (u ^ 3 * Real.exp (-u)) := by
      dsimp only [u]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have htne : t ≠ 0 := ht0.ne'
      field_simp
    have hpi2_gt9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have h1t_bound : (1 / t) * (64 * (u ^ 2 * Real.exp (-u))) ≤ 64 / 900 := by
      have h1 : (1 / t) * (64 * (u ^ 2 * Real.exp (-u))) = 64 * ((1 / Real.pi ^ 2) * (u ^ 3 * Real.exp (-u))) := by
        rw [← hinv_t]; ring
      rw [h1]
      have hinv9 : 1 / Real.pi ^ 2 ≤ 1 / 9 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos Real.pi_pos) (by norm_num)]; linarith
      have h3nn : 0 ≤ u ^ 3 * Real.exp (-u) := by positivity
      have hprod : (1 / Real.pi ^ 2) * (u ^ 3 * Real.exp (-u)) ≤ (1 / 9) * (1 / 100) :=
        mul_le_mul hinv9 hu3_exp h3nn (by norm_num)
      linarith
    -- Wait: `64 / 900 = 0.0711` > `3 / 100 = 0.03`! Use `u^3 * exp(-u) ≤ 1 / 300` (from `300 ≤ u^4/5040`!)
    -- Then `64 / 2700 = 0.0237 < 297 / 10000 = 0.0297`!!
    have hu3_exp_tight : u ^ 3 * Real.exp (-u) ≤ 1 / 300 := by
      have h7 : u ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp u :=
        Real.pow_div_factorial_le_exp u hu_pos.le 7
      have hfac7 : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
      rw [hfac7] at h7
      have hmul := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-u)).le
      have hcancel : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      rw [hcancel] at hmul
      have hu4 : (36 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu_ge 4
      have hrew : u ^ 7 / 5040 * Real.exp (-u) = (u ^ 4 / 5040) * (u ^ 3 * Real.exp (-u)) := by ring
      rw [hrew] at hmul
      have h300 : (300 : ℝ) ≤ u ^ 4 / 5040 := by linarith [show (300 : ℝ) * 5040 ≤ (36 : ℝ) ^ 4 by norm_num]
      nlinarith [mul_nonneg (pow_nonneg hu_pos.le 3) (Real.exp_pos (-u)).le]
    have h1t_tight : (1 / t) * (64 * (u ^ 2 * Real.exp (-u))) ≤ 64 / 2700 := by
      have h1 : (1 / t) * (64 * (u ^ 2 * Real.exp (-u))) = 64 * ((1 / Real.pi ^ 2) * (u ^ 3 * Real.exp (-u))) := by
        rw [← hinv_t]; ring
      rw [h1]
      have hinv9 : 1 / Real.pi ^ 2 ≤ 1 / 9 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos Real.pi_pos) (by norm_num)]; linarith
      have hprod : (1 / Real.pi ^ 2) * (u ^ 3 * Real.exp (-u)) ≤ (1 / 9) * (1 / 300) :=
        mul_le_mul hinv9 hu3_exp_tight (by positivity) (by norm_num)
      linarith
    have hpref_pos : 0 < Real.sqrt (Real.pi / t) / (2 * t) := by positivity
    have hlhs_rew : (Real.sqrt (Real.pi / t) / (2 * t ^ 2)) * (64 * (u ^ 2 * Real.exp (-u))) =
        (Real.sqrt (Real.pi / t) / (2 * t)) * ((1 / t) * (64 * (u ^ 2 * Real.exp (-u)))) := by ring
    rw [hlhs_rew]
    have hstep1 := mul_le_mul_of_nonneg_left h1t_tight hpref_pos.le
    have hstep2 : (Real.sqrt (Real.pi / t) / (2 * t)) * (64 / 2700 : ℝ) <
        (3 / 100 : ℝ) * ((Real.sqrt (Real.pi / t) / (2 * t)) * (99 / 100 : ℝ)) := by
      nlinarith
    have hstep3 : (3 / 100 : ℝ) * ((Real.sqrt (Real.pi / t) / (2 * t)) * (99 / 100 : ℝ)) ≤
        (3 / 100 : ℝ) * moment2 t := mul_le_mul_of_nonneg_left hm2_ge (by norm_num)
    linarith
  have hdiv_lt : moment4 t / moment2 t < 3 / (2 * t) + 3 / 100 := by
    have h1 := div_le_div_of_nonneg_right hm4_le hm2_pos.le
    rw [add_div, mul_div_cancel_right₀ _ hm2_pos.ne'] at h1
    linarith
  unfold hkBeta
  have hlin : (1 / 3 : ℝ) * (3 / (2 * t) + 3 / 100 - 1) = 1 / (2 * t) - 1 / 3 + 1 / 100 := by ring
  linarith

/-! ## Part 4: Exact 4D `SU(2)` Migdal–Kadanoff UV Drop & IR Exponential Confinement -/

/-- **4D `SU(2)` Migdal–Kadanoff Uniform UV Asymptotic-Freedom Drop**:
For EVERY arbitrarily weak UV diffusion time `t ∈ (0, 1 / 16]` (all weak couplings
`β_HK(t) > 23 / 3` to `+∞`), the exact 4D Migdal–Kadanoff scale-doubling step
`β_MK(t) := 4 * hkBeta (4 * t)` drops the coupling by a UNIFORM `O(1)` amount
strictly exceeding `24 / 25` (`→ 1` as `t → 0⁺`)! -/
theorem mk4d_uv_uniform_drop {t : ℝ} (ht0 : 0 < t) (ht_le : t ≤ 1 / 16) :
    (24 / 25 : ℝ) < hkBeta t - 4 * hkBeta (4 * t) := by
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hlo : 1 / (2 * t) - 1 / 3 < hkBeta t :=
    hkBeta_gt_asymptotic ht0 (by nlinarith)
  have hhi : hkBeta (4 * t) < 1 / (2 * (4 * t)) - 1 / 3 + 1 / 100 :=
    hkBeta_uv_upper_bound (by linarith) (by linarith)
  have hcancel : 4 * (1 / (2 * (4 * t))) = 1 / (2 * t) := by field_simp
  linarith

/-- **4D `SU(2)` Migdal–Kadanoff IR Strong-Coupling Exponential Confining Collapse**:
For EVERY strong-coupling diffusion time `t ≥ 1`, `hkBeta t` decays exponentially:
`0 < hkBeta t ≤ 64 * Real.exp (-3 * t)`! -/
theorem mk4d_ir_exponential_bound {t : ℝ} (ht : 1 ≤ t) :
    0 < hkBeta t ∧ hkBeta t ≤ 64 * Real.exp (-3 * t) := by
  have ht0 : 0 < t := by linarith
  have hm2_pos : 0 < moment2 t := moment2_pos ht0
  -- Lower bound `moment2 t ≥ 2 * exp(-t)` from `n = 1` and `n = -1`!
  have hm2_ge : 2 * Real.exp (-t) ≤ moment2 t := by
    unfold moment2
    have hs2 : Summable (fun n : ℤ => (n : ℝ) ^ 2 * Real.exp (-t * (n : ℝ) ^ 2)) := by
      simpa using summable_pow_exp_neg_mul_sq 1 ht0
    have hfin : ∑ n ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ), (n : ℝ) ^ 2 * Real.exp (-t * (n : ℝ) ^ 2) ≤
        ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-t * (n : ℝ) ^ 2) :=
      hs2.sum_le_tsum _ (fun n _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    simp only [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1), Int.cast_one, Int.cast_neg,
      one_pow, neg_one_sq, one_mul, mul_one] at hfin
    linarith
  -- Upper bound `moment4 t - moment2 t = ∑_{|n| ≥ 2} n²(n² - 1) exp(-t n²) ≤ 384 * exp(-4 t)`!
  -- For `m ≥ 2` and `t ≥ 1`: `m^4 * exp(-t (m^2 - 4)) ≤ 16 * (1/2)^(m - 2)`? Check:
  -- `m=2`: `16 ≤ 16`; `m=3`: `81 * exp(-5 t) ≤ 81 * exp(-5) ≤ 81 / 120 < 8`;
  -- `m ≥ 3`: `m^2 - 4 ≥ 5 (m - 2)`, `m^4 * 2^(m-2) ≤ 16 * 32^(m-2) ≤ 16 * exp(4 (m-2)) ≤ 16 * exp(5 (m-2))`!
  have hterm : ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ^ 4 * Real.exp (-t * ((m : ℝ) ^ 2 - 4)) ≤ 16 * (1 / 2 : ℝ) ^ (m - 2) := by
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hgt
    · norm_num
    · have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
      -- `m ≤ 2 * 2^(m - 2) = 2^(m - 1)` for all `m ≥ 2`
      have hpow : (m : ℝ) ≤ 2 * (2 : ℝ) ^ (m - 2) := by
        have hnat : m ≤ 2 * 2 ^ (m - 2) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
          simp only [Nat.add_sub_cancel_left]
          clear hm hm3 hgt
          induction k with
          | zero => norm_num
          | succ k ih =>
            calc 2 + (k + 1) ≤ (2 + k) + (2 + k) := by omega
              _ ≤ 2 * 2 ^ k + 2 * 2 ^ k := Nat.add_le_add ih ih
              _ = 2 * 2 ^ (k + 1) := by ring
        exact_mod_cast hnat
      have hm4_2 : (m : ℝ) ^ 4 * (2 : ℝ) ^ (m - 2) ≤ 16 * (32 : ℝ) ^ (m - 2) := by
        have h4 : (m : ℝ) ^ 4 ≤ (2 * (2 : ℝ) ^ (m - 2)) ^ 4 := pow_le_pow_left₀ (by positivity) hpow 4
        calc
          (m : ℝ) ^ 4 * (2 : ℝ) ^ (m - 2)
            ≤ (2 * (2 : ℝ) ^ (m - 2)) ^ 4 * (2 : ℝ) ^ (m - 2) :=
                mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = 16 * ((2 : ℝ) ^ 5) ^ (m - 2) := by
                rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
                have h5 : (m - 2) * 4 + (m - 2) = 5 * (m - 2) := by ring
                rw [h5, pow_mul]
                norm_num
          _ = 16 * (32 : ℝ) ^ (m - 2) := by norm_num
      have h32_le : (32 : ℝ) ≤ Real.exp 4 := by
        have he25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
          have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h
          linarith
        have h4 : (5 / 2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he25 4
        have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hexp4] at h4
        linarith [show (32 : ℝ) ≤ (5 / 2 : ℝ) ^ 4 by norm_num]
      have hexp_ge : (32 : ℝ) ^ (m - 2) ≤ Real.exp (t * ((m : ℝ) ^ 2 - 4)) := by
        have h1 : (32 : ℝ) ^ (m - 2) ≤ (Real.exp 4) ^ (m - 2) := pow_le_pow_left₀ (by norm_num) h32_le _
        rw [← Real.exp_nat_mul] at h1
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        have hsub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub hm]; norm_num
        rw [hsub]
        have hfac : (m : ℝ) ^ 2 - 4 = ((m : ℝ) - 2) * ((m : ℝ) + 2) := by ring
        rw [hfac]
        have h1 : (4 : ℝ) ≤ t * ((m : ℝ) + 2) := by nlinarith
        have h2 : (0 : ℝ) ≤ (m : ℝ) - 2 := by linarith
        nlinarith
      have htot : (m : ℝ) ^ 4 * (2 : ℝ) ^ (m - 2) ≤ 16 * Real.exp (t * ((m : ℝ) ^ 2 - 4)) :=
        hm4_2.trans (mul_le_mul_of_nonneg_left hexp_ge (by norm_num))
      have hmul := mul_le_mul_of_nonneg_right htot (Real.exp_pos (-t * ((m : ℝ) ^ 2 - 4))).le
      have hcancel : Real.exp (t * ((m : ℝ) ^ 2 - 4)) * Real.exp (-t * ((m : ℝ) ^ 2 - 4)) = 1 := by
        rw [← Real.exp_add, show t * ((m : ℝ) ^ 2 - 4) + -t * ((m : ℝ) ^ 2 - 4) = 0 by ring, Real.exp_zero]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m - 2) := by positivity
      have hstep : (m : ℝ) ^ 4 * Real.exp (-t * ((m : ℝ) ^ 2 - 4)) * (2 : ℝ) ^ (m - 2) ≤ 16 := by
        calc
          (m : ℝ) ^ 4 * Real.exp (-t * ((m : ℝ) ^ 2 - 4)) * (2 : ℝ) ^ (m - 2)
            = (m : ℝ) ^ 4 * (2 : ℝ) ^ (m - 2) * Real.exp (-t * ((m : ℝ) ^ 2 - 4)) := by ring
          _ ≤ 16 * Real.exp (t * ((m : ℝ) ^ 2 - 4)) * Real.exp (-t * ((m : ℝ) ^ 2 - 4)) := hmul
          _ = 16 := by rw [mul_assoc, hcancel, mul_one]
      have hdiv := (le_div_iff₀ h2pos).mpr hstep
      simpa [div_eq_mul_inv, inv_pow, one_div] using hdiv
  have hs2 := summable_pow_exp_neg_mul_sq 1 ht0
  have hs4 := summable_pow_exp_neg_mul_sq 2 ht0
  have hdiff_pos : 0 < moment4 t - moment2 t := by
    unfold moment4 moment2
    rw [← hs4.tsum_sub hs2]
    have hsub_s := hs4.sub hs2
    have h2 : (0 : ℝ) < (((2 : ℤ) : ℝ) ^ 4 * Real.exp (-t * ((2 : ℤ) : ℝ) ^ 2) -
        ((2 : ℤ) : ℝ) ^ 2 * Real.exp (-t * ((2 : ℤ) : ℝ) ^ 2)) := by
      have : ((2 : ℤ) : ℝ) ^ 4 * Real.exp (-t * ((2 : ℤ) : ℝ) ^ 2) -
          ((2 : ℤ) : ℝ) ^ 2 * Real.exp (-t * ((2 : ℤ) : ℝ) ^ 2) = 12 * Real.exp (-4 * t) := by
        norm_num; ring
      rw [this]; positivity
    have hnn : ∀ n : ℤ, 0 ≤ (n : ℝ) ^ 4 * Real.exp (-t * (n : ℝ) ^ 2) -
        (n : ℝ) ^ 2 * Real.exp (-t * (n : ℝ) ^ 2) := fun n => by
      rcases eq_or_ne n 0 with rfl | hne
      · simp
      · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast (Int.one_le_abs hne)
        have hsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hsq : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
          nlinarith
        have h4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
        have h42 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by nlinarith
        nlinarith [Real.exp_pos (-t * (n : ℝ) ^ 2)]
    exact lt_of_lt_of_le h2 (hsub_s.le_tsum (2 : ℤ) (fun n _ => hnn n))
  -- Upper bound `moment4 t - moment2 t ≤ 64 * exp(-4 t)` (each side `k ≥ 2` sums to `≤ 32 exp(-4t)`)
  have hdiff_le : moment4 t - moment2 t ≤ 64 * Real.exp (-4 * t) := by
    unfold moment4 moment2
    rw [← hs4.tsum_sub hs2]
    have hsub_s := hs4.sub hs2
    let f : ℤ → ℝ := fun n => (n : ℝ) ^ 4 * Real.exp (-t * (n : ℝ) ^ 2) -
      (n : ℝ) ^ 2 * Real.exp (-t * (n : ℝ) ^ 2)
    have hsplit : (∑' n : ℤ, f n) = (∑' m : ℕ, f m) + (∑' m : ℕ, f (-(m + 1 : ℤ))) := by
      have := tsum_of_nat_of_neg_add_one (f := f)
        (by simpa [f] using (summable_int_iff_summable_nat_and_neg.mp hsub_s).1)
        (by
          have hneg := (summable_int_iff_summable_nat_and_neg.mp hsub_s).2
          have := (summable_nat_add_iff 1).mpr hneg
          simpa [f, Int.negSucc_eq] using this)
      exact this
    have hfn : ∀ m : ℕ, f (-(m + 1 : ℤ)) = f (m + 1 : ℕ) := by
      intro m; dsimp only [f]
      have hneg : ((-(↑m + 1) : ℤ) : ℝ) = -(((m + 1 : ℕ) : ℤ) : ℝ) := by push_cast; ring
      have h4 : (-(((m + 1 : ℕ) : ℤ) : ℝ)) ^ 4 = (((m + 1 : ℕ) : ℤ) : ℝ) ^ 4 := by ring
      have h2 : (-(((m + 1 : ℕ) : ℤ) : ℝ)) ^ 2 = (((m + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by ring
      rw [hneg, h4, h2]
    have hnat_s : Summable (fun m : ℕ => f m) := by
      simpa [f] using (summable_int_iff_summable_nat_and_neg.mp hsub_s).1
    have hshift2 : (∑' m : ℕ, f m) = ∑' k : ℕ, f (k + 2 : ℕ) := by
      rw [hnat_s.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hnat_s).tsum_eq_zero_add]
      have hf0 : f 0 = 0 := by simp [f]
      have hf1 : f 1 = 0 := by simp [f]
      simp [hf0, hf1, add_assoc]
    have hneg_shift2 : (∑' m : ℕ, f (-(m + 1 : ℤ))) = ∑' k : ℕ, f (k + 2 : ℕ) := by
      have h1 : (∑' m : ℕ, f (-(m + 1 : ℤ))) = ∑' m : ℕ, f (m + 1 : ℕ) := by
        congr 1; ext m; exact hfn m
      rw [h1, ((summable_nat_add_iff 1).mpr hnat_s).tsum_eq_zero_add]
      have hf1 : f 1 = 0 := by simp [f]
      simp [hf1, add_assoc]
    have hsum_tail : (∑' k : ℕ, f (k + 2 : ℕ)) ≤ 32 * Real.exp (-4 * t) := by
      have hgeo_val : (∑' k : ℕ, 16 * Real.exp (-4 * t) * (1 / 2 : ℝ) ^ k) = 32 * Real.exp (-4 * t) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      rw [← hgeo_val]
      have hgeo : Summable (fun k : ℕ => 16 * Real.exp (-4 * t) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hf2_s : Summable (fun k : ℕ => f (k + 2 : ℕ)) := (summable_nat_add_iff 2).mpr hnat_s
      refine hf2_s.tsum_le_tsum (fun k => ?_) hgeo
      have hk := hterm (k + 2) (by omega)
      simp only [Nat.add_sub_cancel] at hk
      have hmul := mul_le_mul_of_nonneg_left hk (Real.exp_pos (-4 * t)).le
      have hexp : Real.exp (-4 * t) * (((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-t * (((k + 2 : ℕ) : ℝ) ^ 2 - 4))) =
          ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-t * ((k + 2 : ℕ) : ℝ) ^ 2) := by
        calc
          Real.exp (-4 * t) * (((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-t * (((k + 2 : ℕ) : ℝ) ^ 2 - 4)))
            = ((k + 2 : ℕ) : ℝ) ^ 4 * (Real.exp (-4 * t) * Real.exp (-t * (((k + 2 : ℕ) : ℝ) ^ 2 - 4))) := by ring
          _ = ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-t * ((k + 2 : ℕ) : ℝ) ^ 2) := by
                rw [← Real.exp_add]; congr 2; ring
      dsimp only [f]
      have hnn2 : 0 ≤ (((k + 2 : ℕ) : ℤ) : ℝ) ^ 2 * Real.exp (-t * (((k + 2 : ℕ) : ℤ) : ℝ) ^ 2) := by positivity
      have hcast : (((k + 2 : ℕ) : ℤ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast] at hnn2 ⊢
      linarith
    change (∑' n : ℤ, f n) ≤ 64 * Real.exp (-4 * t)
    rw [hsplit, hshift2, hneg_shift2]
    linarith
  have hpos_beta : 0 < hkBeta t := by
    unfold hkBeta
    have hgt1 : 1 < moment4 t / moment2 t := (one_lt_div hm2_pos).mpr (by linarith)
    linarith
  have hle_beta : hkBeta t ≤ 64 * Real.exp (-3 * t) := by
    unfold hkBeta
    have hrew : moment4 t / moment2 t - 1 = (moment4 t - moment2 t) / moment2 t := by
      field_simp [hm2_pos.ne']
    rw [hrew]
    have h1 : (moment4 t - moment2 t) / moment2 t ≤ (64 * Real.exp (-4 * t)) / (2 * Real.exp (-t)) :=
      div_le_div₀ (by positivity) hdiff_le (by positivity) hm2_ge
    have h2 : (64 * Real.exp (-4 * t)) / (2 * Real.exp (-t)) = 32 * Real.exp (-3 * t) := by
      have hexp : Real.exp (-4 * t) = Real.exp (-3 * t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hne : Real.exp (-t) ≠ 0 := (Real.exp_pos _).ne'
      field_simp
      ring
    linarith [Real.exp_pos (-3 * t)]
  exact ⟨hpos_beta, hle_beta⟩

/-- **Complete 4D `SU(2)` Migdal–Kadanoff UV-to-Confinement Theorem**:
Starting from ANY arbitrarily weak UV diffusion time `t₀ > 0` (arbitrarily weak bare coupling
`β₀ = hkBeta t₀ → +∞`), iterating the 4D Migdal–Kadanoff scale-doubling flow `t_k = 4^k * t₀`:
1. Drops the effective coupling by `> 24 / 25` per doubling throughout the entire UV regime
   `t_k ≤ 1 / 16`;
2. Reaches the confining regime `t_K ≥ 1` in finite explicit depth `K : ℕ`, where
   `0 < hkBeta (4 ^ K * t₀) ≤ 64 * Real.exp (-3 * (4 ^ K * t₀))` decays super-exponentially to `0⁺`! -/
theorem mk4d_uv_flow_reaches_confinement {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (∀ k : ℕ, (4 : ℝ) ^ k * t₀ ≤ 1 / 16 →
      (24 / 25 : ℝ) < hkBeta ((4 : ℝ) ^ k * t₀) - 4 * hkBeta ((4 : ℝ) ^ (k + 1) * t₀)) ∧
    (∃ K : ℕ, 1 ≤ (4 : ℝ) ^ K * t₀ ∧
      0 < hkBeta ((4 : ℝ) ^ K * t₀) ∧
      hkBeta ((4 : ℝ) ^ K * t₀) ≤ 64 * Real.exp (-3 * ((4 : ℝ) ^ K * t₀))) := by
  constructor
  · intro k hk
    have htk : 0 < (4 : ℝ) ^ k * t₀ := by positivity
    have hrew : (4 : ℝ) ^ (k + 1) * t₀ = 4 * ((4 : ℝ) ^ k * t₀) := by rw [pow_succ']; ring
    rw [hrew]
    exact mk4d_uv_uniform_drop htk hk
  · obtain ⟨K, hK⟩ := exists_nat_gt (1 / t₀)
    have h4K : ∀ n : ℕ, (n : ℝ) ≤ (4 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        push_cast
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        rw [pow_succ']
        linarith
    have hge1 : 1 ≤ (4 : ℝ) ^ K * t₀ := by
      have h1 : 1 < (K : ℝ) * t₀ := (div_lt_iff₀ ht₀).mp hK
      have h2 : (K : ℝ) * t₀ ≤ (4 : ℝ) ^ K * t₀ := mul_le_mul_of_nonneg_right (h4K K) ht₀.le
      linarith
    obtain ⟨hpos, hle⟩ := mk4d_ir_exponential_bound hge1
    exact ⟨K, hge1, hpos, hle⟩

end

end UnifiedTheory.Audit.YangMillsMigdalKadanoff4DFlow
