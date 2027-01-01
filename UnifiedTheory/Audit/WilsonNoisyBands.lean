/-
  Finite estimates from WILSON_BINARY_POSTERIOR.md and WILSON_NOISY_BANDS.md.
  Includes scalar deductions for the first binary loops and dilute information.
  The probability models, spectral bounds and transfer limits are mathematical inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonNoisyBands
open Real Finset

/-- The mean shifts for a binary observation relative to the old posterior mean. -/
theorem bit_shift (m x c : ℝ) :
    (m + (m*x+c)/2) - m*(1+x/2) = c/2 ∧
    (m - (m*x+c)/2) - m*(1-x/2) = -c/2 := by
  constructor <;> ring

theorem bit_gain {x : ℝ} (c : ℝ) (hx : -1 ≤ x) (hu : x ≤ 1) :
    ((2+x)/4)*(c/(2+x))^2 + ((2-x)/4)*(-c/(2-x))^2 = c^2/(4-x^2) := by
  have a : 0 < 2+x := by linarith
  have b : 0 < 2-x := by linarith
  rw [show (4:ℝ)-x^2 = (2+x)*(2-x) by ring]
  field_simp
  ring

theorem gain_sum {ι : Type*} (s : Finset ι) (m c : ι → ℝ)
    (h : ∀ i ∈ s, (m i)^2 ≤ 1) :
    ∑ i ∈ s, (c i)^2/(4-(m i)^2) ≤ (∑ i ∈ s, (c i)^2)/3 := by
  rw [div_eq_mul_inv (∑ i ∈ s, (c i)^2), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith [h i hi])

/-- Use the direction of the weighted covariance vector in the variational estimate. -/
theorem spectral_step {w v L : ℝ} (hv : 0 ≤ v)
    (hpos : 0 ≤ L) (h : w^2 ≤ v*(L*w)) : w ≤ L*v := by
  by_contra! hn
  have hw := lt_of_le_of_lt (mul_nonneg hpos hv) hn
  nlinarith only [h, mul_pos hw (sub_pos.mpr hn)]

theorem tail_test {ι : Type*} (s : Finset ι) (p w l : ι → ℝ) (a : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    ∑ i ∈ s, p i*w i*l i ≤ a*(∑ i ∈ s, p i*w i) +
          ∑ i ∈ s, p i*max (l i-a) 0 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨u, v⟩ := hw i hi
  have h := hp i hi
  by_cases b : l i ≤ a
  · rw [max_eq_right (sub_nonpos.mpr b)]
    nlinarith only [mul_le_mul_of_nonneg_left b (mul_nonneg h u)]
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge b))]
    nlinarith only [mul_nonneg (mul_nonneg h (sub_nonneg.mpr v))
      (sub_nonneg.mpr (le_of_not_ge b))]

theorem tail_absorb {e v a h w : ℝ} (he : 0 < e) (hv : e ≤ v)
    (hh : 0 ≤ h) (hw : w ≤ a*v + h) : w ≤ (a+h/e)*v := by
  rw [add_mul, div_mul_eq_mul_div]
  exact hw.trans (add_le_add le_rfl ((le_div_iff₀ he).mpr (by nlinarith)))

theorem gain_to_retention {d L w v : ℝ} (hd : 0 < d) (hw : w ≤ L*v) :
    (1-L/d)*v ≤ v-w/d := by
  rw [sub_mul, one_mul, div_mul_eq_mul_div]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hw hd.le) _

/-- A small variance may stop the iteration. The error is charged just once. -/
theorem retention (M : ℕ) (v a : ℕ → ℝ) (e : ℝ)
    (hv : ∀ i, 0 ≤ v i) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (step : ∀ i, e ≤ v i → a i*v i ≤ v (i+1)) :
    (∏ i ∈ range M, a i)*v 0 ≤ max (v M) e := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, mul_comm _ (a n), mul_assoc]
    apply (mul_le_mul_of_nonneg_left ih (ha n).1).trans
    by_cases h : e ≤ v n
    · rw [max_eq_left h]
      exact (step n h).trans (le_max_left _ _)
    · have h' := le_of_not_ge h
      rw [max_eq_right h']
      have m := mul_le_mul_of_nonneg_right (ha n).2 ((hv n).trans h')
      rw [one_mul] at m
      exact m.trans (le_max_right _ _)

theorem retention_error {z v e a : ℝ} (h : z ≤ max v e) (he : 0 ≤ e)
    (hv : 0 ≤ v) (hu : v ≤ a) : z ≤ a+e := by
  exact h.trans (max_le (by linarith) (by linarith))

theorem charge_one {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1/12) :
    -log (1-q) ≤ 12/11*q := by
  have h : 0 < 1-q := by linarith
  have h1 := one_sub_inv_le_log_of_pos h
  have h2 : (1-q)⁻¹ ≤ 1+12/11*q := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith only [mul_nonneg hq (sub_nonneg.mpr hu)]
  linarith

theorem charge_sum (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1/12) :
    -log (∏ i ∈ s, (1-a i)) ≤ 12/11 * ∑ i ∈ s, a i := by
  rw [Real.log_prod (by
    intro i hi
    linarith [(ha i hi).2]), ← Finset.sum_neg_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => charge_one (ha i hi).1 (ha i hi).2

/-- Scalar arithmetic of the comparison with the update form. -/
theorem band_form {V E a e s t : ℝ} (ha : 0 < a)
    (h : a*V ≤ t+e) (ht : t ≤ E+s) :
    a*(V-(e+s)/a) ≤ E := by
  rw [mul_sub, mul_div_cancel₀ _ ha.ne']
  linarith

theorem operator_allowance {F delta L : ℝ} (h : F ≤ (11/2-delta)*L) :
    4/11*F ≤ (2-4/11*delta)*L := by linarith

theorem operator_cost {x y : ℝ} (h : x ≤ y / 3) : 12/11*x ≤ 4/11*y := by
  linarith

theorem pair_oscillation {u b : ℝ} (hu : 0 ≤ u) (ht : u ≤ 4)
    (hb : 0 ≤ b) : 4*b*(6*(u/4)+(u/4)^2) ≤ 7*b*u := by
  nlinarith only [mul_nonneg (mul_nonneg hb hu) (sub_nonneg.mpr ht)]

theorem clean_face {b : ℝ} (hb : 0 ≤ b) :
    7*b*(1/(512*(1+b))) ≤ 7/512 := by
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  linarith

theorem presence_bound {a : ℝ} : 1-exp (-a) ≤ a := by
  linarith [Real.add_one_le_exp (-a)]

theorem sample_rate {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    x/2 ≤ 1-exp (-x) := by
  have e : exp (-x) * (x+1) ≤ 1 := by
    rw [exp_neg]
    exact (inv_mul_le_iff₀ (exp_pos x)).mpr (by simpa using add_one_le_exp x)
  have m : 0 < x+1 := by linarith
  apply le_of_mul_le_mul_right _ m
  nlinarith only [e, mul_nonneg hx (sub_nonneg.mpr hu)]

theorem sample_exponent {u : ℝ} (hu : 0 < u) : (8192/u)*(u/256) = 32 := by
  field_simp
  ring

theorem star_charge {p : ℝ} (hp : p ≤ 1/1000000) :
    18*(7/512 : ℝ)+19*18*p ≤ 1/4 := by linarith

theorem reach_sum {m : ℕ} : (1/4:ℝ)^m = (1/2:ℝ)^(2*m) := by
  rw [pow_mul]
  norm_num

theorem terminal_error {k z : ℝ} (hz : 0 ≤ z) :
    4*(k+1)*((k-1)*z) ≤ 4*k^2*z := by
  linarith

theorem heat_rate {u k a : ℝ} (hk : 0 < k) (hu : 0 < u)
    (hr : 256*u^2/k^2 ≤ a) : u ≤ a*(k^2/(256*u)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have h := (div_le_iff₀ (pow_pos hk 2)).mp hr
  nlinarith

theorem early_gauge {r j : ℝ} (hr : 4 ≤ r)
    (h : j ≤ r^3/4) : 8*(4*j/(16*r^4)) ≤ 1/(2*r) := by
  have h0 : 0 < r := by linarith
  field_simp
  nlinarith

theorem forest_floor {v y t : ℝ} (hv : 0 ≤ v) (ht : t ≤ 1/8)
    (hy : (1-t)*v ≤ y) : 7/8*v ≤ y := by nlinarith

/-- The volume, coordinate and likelihood factors of an isolated square. -/
theorem square_coefficient : (1/2:ℝ)^4 * (1/4:ℝ)^3 = 1/1024 := by norm_num

theorem square_count : (6/4:ℝ) * (1/4:ℝ)^4 = 3/512 := by norm_num

theorem variance_constant : (15/16:ℝ) - (3/4:ℝ)^2 = 3/8 := by norm_num

theorem information_coefficient :
    (3/512:ℝ) * ((1/1024:ℝ)^2/(2*(1-(1/1024:ℝ)^2))) * (3/8) =
    9/(8192*(2^20-1)) := by norm_num

/-- A comparison on two independent observations of the same orbit. -/
theorem orbit_repetition {z h v c : ℝ}
    (hc : z^2 ≤ v*h) (hi : h^2 ≤ c) :
    z^4 ≤ v^2*c := by
  calc
    z^4 = (z^2)^2 := by ring
    _ ≤ (v*h)^2 := pow_le_pow_left₀ (sq_nonneg z) hc 2
    _ = v^2*h^2 := mul_pow v h 2
    _ ≤ v^2*c := mul_le_mul_of_nonneg_left hi (sq_nonneg v)

theorem initial_loss {v w z t : ℝ} (h : w = v-z) (hz : z ≤ t) :
    v-t ≤ w := by linarith

theorem early_error_transfer {g v b w z t : ℝ} (hg : 0 < g)
    (h : g*(v-t) ≤ max w z) (hw : 0 ≤ w) (hz : 0 ≤ z) (hb : w ≤ b) :
    g*(v-(t+z/g)) ≤ b := by
  rw [← sub_sub, mul_sub g (v-t), mul_div_cancel₀ _ hg.ne']
  have k := retention_error h hz hw hb
  linarith

/-- If the two distant signs agree, their final unexplained variance is small. -/
theorem sign_tail {v g t p z : ℝ} (h : g*v ≤ max p t) (hu : p ≤ t)
    (hz : z ≤ g) (hv : 0 ≤ v) : z*v ≤ t := by
  rw [max_eq_right hu] at h
  exact (mul_le_mul_of_nonneg_right hz hv).trans h

theorem four_positions {j : ℝ} (hj : 4 ≤ j) :
    (3/32)*j^4 ≤ j*(j-1)*(j-2)*(j-3) := by
  have h0 : 0 ≤ j := by linarith
  have h1 : (3/4)*j ≤ j-1 := by linarith
  have h2 : (1/2)*j ≤ j-2 := by linarith
  have h3 : (1/4)*j ≤ j-3 := by linarith
  calc
    (3/32)*j^4 = j*(3/4*j)*(1/2*j)*(1/4*j) := by ring
    _ ≤ j*(j-1)*(j-2)*(j-3) := by
      have k := mul_le_mul_of_nonneg_left h1 h0
      have k' := mul_le_mul k h2 (by positivity) (mul_nonneg h0 (by linarith))
      exact mul_le_mul k' h3 (by positivity)
        (mul_nonneg (mul_nonneg h0 (by linarith)) (by linarith))

theorem rotation_average {a s b : ℝ}
    (hs : |s| ≤ a^2/2) (hb : |b| ≤ a^2) :
    (s+b)^2 ≤ 4*a^4 := by
  have h : |s+b| ≤ 2*a^2 :=
    (abs_add_le s b).trans (by nlinarith [sq_nonneg a])
  have p := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at p
  nlinarith only [p]

theorem large_chord {a : ℝ} (ha : 1 ≤ a) : a ≤ 4*a^4 := by
  have h2 : 1 ≤ a^2 := one_le_pow₀ ha
  nlinarith only [h2, sq_nonneg (a^2-1), ha, sq_nonneg (a-1)]

theorem projection_gap {m x y : ℝ} (hm : 0 < m) (hx : x ≤ 1/2/m)
    (hy : 3/4/m ≤ y) : (1/4/m)^2 ≤ (y-x)^2 := by
  have h : 1/4/m ≤ y-x := by
    have he : 3/4/m = 1/4/m + 1/2/m := by ring
    linarith
  exact pow_le_pow_left₀ (by positivity) h 2

theorem small_probe_range {x : ℝ} (h : x ≤ 1/64) :
    4*3*x ≤ 1/4 := by linarith

theorem dilute_information_scale {j r : ℝ} (hr : 0 < r) :
    r^4*(j/r^4)^4 = (j/r^3)^4 := by
  field_simp

end UnifiedTheory.Audit.WilsonNoisyBands
