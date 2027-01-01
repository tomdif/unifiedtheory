/-
Finite steps of WILSON_BAND_RIGIDITY.md. The analytic extraction of
the Stieltjes measures is outside this module.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset

namespace UnifiedTheory.Audit.WilsonBandRigidity

theorem stieltjes_monotone {h u w z : ℝ} (hu : 0 ≤ u) (hw : u ≤ w)
    (hz : 0 < z) (hh : h ≤ z) :
    (u + h) / (z + u) ≤ (w + h) / (z + w) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hh)]

theorem rigidity_identity {z : ℝ} (S : ℝ) (hz : 0 < z) :
    (z - S) ^ 2 / z = z - 2 * S + S ^ 2 / z := by
  field_simp
  ring

theorem rigidity_budget {A C S H : ℝ} (hA : A ≤ C * S) (hH : S * H = C) :
    A - 2 * S * C + S ^ 2 * H ≤ 0 := by
  linarith [congrArg (fun x : ℝ => S * x) hH]

theorem atom_support {ι : Type*} (s : Finset ι) (z m : ι → ℝ)
    (S : ℝ) (hz : ∀ i ∈ s, 0 < z i) (hm : ∀ i ∈ s, 0 ≤ m i)
    (budget : ∑ i ∈ s, m i * ((z i - S) ^ 2 / z i) ≤ 0)
    {j : ι} (hj : j ∈ s) (hp : 0 < m j) : z j = S := by
  by_contra hne
  have hs : 0 < (z j - S) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hpos := mul_pos hp (div_pos hs (hz j hj))
  have hle : m j * ((z j - S) ^ 2 / z j) ≤
      ∑ i ∈ s, m i * ((z i - S) ^ 2 / z i) :=
    single_le_sum (f := fun i => m i * ((z i - S) ^ 2 / z i))
      (fun i hi => mul_nonneg (hm i hi) (div_nonneg (sq_nonneg _) (hz i hi).le)) hj
  exact (not_lt_of_ge (hle.trans budget)) hpos

theorem mixed_weight {x u v a b : ℝ} (hx : x ^ 2 ≤ u * v)
    (hu : u ≤ a) (hv : v ≤ b) (hv0 : 0 ≤ v) (ha : 0 ≤ a) :
    x ^ 2 ≤ a * b := hx.trans (mul_le_mul hu hv hv0 ha)

end UnifiedTheory.Audit.WilsonBandRigidity
