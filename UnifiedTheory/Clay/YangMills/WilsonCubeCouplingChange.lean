import Mathlib

/-! Finite thermal traces at two different Wilson couplings, and
the disk estimate used to test complex continuations of their cube bit. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonCubeCouplingChange

open scoped Topology
open Set Filter Asymptotics

/-- The two monotonicities for a single tilted Bessel coordinate give a
logarithmic derivative bound with no additive cost per electric link. -/
theorem bessel_ratio_log_speed (r h : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hh : h ≤ 1) (hmean : r * h ≤ 1 - r) :
    h ≤ 2 * (-Real.log r) := by
  have hlog := Real.log_le_sub_one_of_pos hr
  by_cases hhalf : r ≤ 1 / 2
  · linarith
  · have hn : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    have hscaled := mul_le_mul_of_nonneg_right (le_of_not_ge hhalf) hn
    have hpair : r * h ≤ r * (2 * (1 - r)) := by nlinarith only [hmean, hscaled]
    have hbound := (mul_le_mul_iff_right₀ hr).mp hpair
    linarith

private theorem sum_rpow_le {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (p : ℝ) (hp : 1 ≤ p) :
    ∑ i ∈ S, x i ^ p ≤ (∑ i ∈ S, x i) ^ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Real.zero_rpow (show p ≠ 0 by linarith)]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add_right ih _).trans
      (Real.add_rpow_le_rpow_add (hx i) (Finset.sum_nonneg fun j _ => hx j) hp)

/-- A common raw energy multiplier pays a separate vacuum price at the
new coupling. All excited levels, including repeated ones, are retained. -/
theorem thermal_tail_at_changed_coupling {ι : Type*} (S : Finset ι)
    (E G : ι → ℝ) (E₀ G₀ n u : ℝ) (hn : 0 < n) (hu : 1 ≤ 2 * u)
    (hraw : ∀ i ∈ S, u * E i ≤ G i) :
    (∑ i ∈ S, Real.exp (-(2 * n) * (G i - G₀))) ≤
      Real.exp (2 * n * (G₀ - u * E₀)) *
        (∑ i ∈ S, Real.exp (-n * (E i - E₀))) ^ (2 * u) := by
  let factor := Real.exp (2 * n * (G₀ - u * E₀))
  let x := fun i => Real.exp (-n * (E i - E₀))
  have point (i : ι) (hi : i ∈ S) :
      Real.exp (-(2 * n) * (G i - G₀)) ≤ factor * (x i) ^ (2 * u) := by
    dsimp [factor, x]
    rw [← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left (hraw i hi) hn.le]
  change _ ≤ factor * (∑ i ∈ S, x i) ^ (2 * u)
  calc
    _ ≤ ∑ i ∈ S, factor * (x i) ^ (2 * u) := Finset.sum_le_sum point
    _ = factor * ∑ i ∈ S, (x i) ^ (2 * u) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_rpow_le S x (fun i => (Real.exp_pos _).le)
      _ hu) (Real.exp_pos _).le

/-- A bounded analytic disk lift with a zero of order k+1 controls
its leading coefficient by the conformal radius. The Wilson coefficient
is computed from the first gauge-invariant spin networks separately. -/
theorem disk_coefficient_budget (f : ℂ → ℂ) (R M c : ℝ) (k : ℕ)
    (hR : 0 < R) (hf : f 0 = 0)
    (hd : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hm : MapsTo f (Metric.ball 0 R) (Metric.closedBall (0 : ℂ) M))
    (horder : f =o[𝓝 0] (fun z : ℂ => ‖z‖ ^ k))
    (hlead : Tendsto (fun r : ℝ => ‖f (r : ℂ)‖ / r ^ (k + 1))
      (𝓝[>] 0) (𝓝 c)) : c * R ^ (k + 1) ≤ M := by
  have hmaps : MapsTo f (Metric.ball 0 R) (Metric.closedBall (f 0) M) := by simpa [hf]
  have hzero : (f · - f 0) =o[𝓝 (0 : ℂ)] (fun z => ‖z - 0‖ ^ k) := by simpa [hf]
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖f (r : ℂ)‖ / r ^ (k + 1) ≤ M / R ^ (k + 1) := by
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Ioi 0)
      (a := (0 : ℝ))) (Iio_mem_nhds hR)] with r hr hrR
    have hrpos : 0 < r := hr
    have hnorm : ‖(r : ℂ)‖ = r := by simp [Complex.norm_real, abs_of_pos hrpos]
    have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, hnorm]
      exact hrR
    have hschwarz := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hmaps hzero hz
    rw [hf, dist_zero_right, dist_zero_right, hnorm, div_pow] at hschwarz
    apply (div_le_iff₀ (pow_pos hrpos _)).mpr
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hschwarz
  exact (le_div_iff₀ (pow_pos hR _)).mp (le_of_tendsto hlead hh)

/-- The extra gauge sector contributes a fixed physical cube excess whenever
its per-cell excitation probability is negligible on the entire cube. -/
theorem three_form_cube_limit {ι : Type*} {l : Filter ι} (u : ι → ℝ) (V : ι → ℕ)
    (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    (hV : Tendsto (fun i => (V i : ℝ) * (1 - u i)) l (𝓝 0)) :
    Tendsto (fun i => Real.log (1 + u i ^ V i) -
        Real.log (1 + (u i ^ V i) ^ 16) / 16) l (𝓝 (15 / 16 * Real.log 2)) := by
  have hlow : Tendsto (fun i => (1 : ℝ) - (V i : ℝ) * (1 - u i)) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := l)).sub hV
  have hp : Tendsto (fun i => u i ^ V i) l (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    · intro i
      have hb := one_add_mul_le_pow (a := u i - 1) (by linarith [hu i]) (V i)
      rw [show 1 + (u i - 1) = u i by ring] at hb
      linarith only [hb]
    · exact fun i => pow_le_one₀ (hu i) (hu1 i)
  have hlog {y : ι → ℝ} (hy : Tendsto y l (𝓝 1)) :
      Tendsto (fun i => Real.log (1 + y i)) l (𝓝 (Real.log 2)) := by
    have hs := (tendsto_const_nhds (x := (1 : ℝ)) (f := l)).add hy
    exact (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp
      (by convert hs using 1; norm_num)
  have hp16 : Tendsto (fun i => (u i ^ V i) ^ 16) l (𝓝 1) := by simpa using hp.pow 16
  convert (hlog hp).sub ((hlog hp16).div_const 16) using 1
  ring_nf

end UnifiedTheory.Clay.YangMills.WilsonCubeCouplingChange
