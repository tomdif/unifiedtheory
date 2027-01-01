/-
Scalar steps in WILSON_MK_COMPARISON.md and WILSON_MK_STRONG.md.
The Wilson estimates providing the inputs and the interval replays are separate.
-/
import UnifiedTheory.Audit.Wilson820Replay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonMkStrong
open Real Set

/-- Nonlinear influence term in the one-staple comparison. -/
theorem variance_envelope {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1 / 4) :
    √(p * (1 - 3 * p)) ≤ 1 / 2 - p := by
  have h : 0 ≤ p * (1 - 3 * p) := mul_nonneg hp (by linarith)
  have ht : 0 ≤ 1 / 2 - p := by linarith
  apply le_of_sq_le_sq _ ht
  rw [Real.sq_sqrt h]
  nlinarith [sq_nonneg (2 * p - 1 / 2)]

theorem one_staple {p M : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1 / 4) (hm : 0 ≤ M) (u : ℝ) :
    u * p + M * √(p * (1 - 3 * p)) ≤ (max u M + M) / 4 := by
  have h₁ := mul_le_mul_of_nonneg_left (variance_envelope hp hq) hm
  have h₂ := mul_le_mul_of_nonneg_right (le_max_left u M) hp
  have h₃ := mul_nonneg (sub_nonneg.mpr (le_max_right u M)) (sub_nonneg.mpr hq)
  linarith

/-- At most four incidences per full plaquette, with the effective count of (9). -/
theorem free_side_average {m h k H F : ℝ} (hm : 0 < m) (hh : h ≤ H) (hk : k ≤ h)
    (hf : k * m ≤ 4 * F) :
    (h + 2 * k) / 3 ≤ min H ((H + 8 * F / m) / 3) := by
  have hk' : 2 * k ≤ 8 * F / m := (le_div_iff₀ hm).mpr (by linarith)
  exact le_min (by linarith) (by linarith)

/-- Final rational evaluation of the four sector trace and operator majorants. -/
theorem sector_sum :
    (134425440 * 13041699^3 + 3 * 40745375 * 8413935^3 +
      3 * 24571256 * 6309856^3 + 19555716 * 5521002^3 : ℝ) /
      109551078^4 ≤ 272716 / 100000000 := by
  norm_num

/-- The derivative bound is needed only above the floor. -/
theorem last_crossing {a b M floor rate : ℝ} {f d : ℝ → ℝ} (hab : a ≤ b)
    (hr : 0 ≤ rate) (hfloor : floor ≤ M) (ha : f a ≤ M)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, floor ≤ f x → HasDerivAt f (d x) x ∧ d x ≤ rate) :
    f b ≤ M + rate * (b - a) := by
  by_cases he : f b ≤ M
  · exact he.trans (le_add_of_nonneg_right (mul_nonneg hr (sub_nonneg.mpr hab)))
  have hs : IsCompact (Icc a b ∩ f ⁻¹' Iic M) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨l, hl, hmax⟩ := hs.exists_isGreatest ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hla : a ≤ l := hl.1.1
  have hfl : f l ≤ M := hl.2
  have hlb : l < b := lt_of_le_of_ne hl.1.2 (fun h => he (h ▸ hfl))
  have hgood : ∀ x ∈ Ioo l b, HasDerivAt f (d x) x ∧ d x ≤ rate := by
    intro x hx
    have hax := hla.trans_lt hx.1
    apply hd x ⟨hax, hx.2⟩
    apply hfloor.trans
    exact le_of_not_ge fun hx' => hx.1.not_ge (hmax ⟨⟨hax.le, hx.2.le⟩, hx'⟩)
  obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope f d hlb
    (hc.mono (Icc_subset_Icc hla le_rfl)) (fun y hy => (hgood y hy).1)
  have hb := (div_le_iff₀ (sub_pos.mpr hlb)).mp (hslope ▸ (hgood x hx).2 :
    (f b - f l) / (b - l) ≤ rate)
  linarith [mul_le_mul_of_nonneg_left hla hr]

theorem log_continuation {b : ℝ} {U d : ℝ → ℝ} (hb : 41 / 50 ≤ b)
    (ha : U (41 / 50) ≤ 272716 / 100000000)
    (hp : ∀ x ∈ Icc (41 / 50) b, 0 < U x)
    (hc : ContinuousOn (fun x => log (U x)) (Icc (41 / 50) b))
    (hd : ∀ x ∈ Ioo (41 / 50) b, 27 / 10000 ≤ U x →
      HasDerivAt (fun t => log (U t)) (d x) x ∧ d x ≤ 463) :
    U b ≤ (272716 / 100000000) * exp (463 * (b - 41 / 50)) := by
  have h₀ := hp _ ⟨le_rfl, hb⟩
  have h₁ := hp _ ⟨hb, le_rfl⟩
  have h := last_crossing (f := fun x => log (U x)) (d := d)
    (floor := log (27 / 10000)) (M := log (272716 / 100000000))
    hb (show (0 : ℝ) ≤ 463 by norm_num)
    (log_le_log (by norm_num) (by norm_num)) (log_le_log h₀ ha) hc
    (fun x hx ht => hd x hx ((log_le_log_iff (by norm_num)
      (hp x ⟨hx.1.le, hx.2.le⟩)).mp ht))
  have he := exp_le_exp.mpr h
  rwa [exp_log h₁, exp_add, exp_log (by norm_num : (0 : ℝ) < 272716 / 100000000)] at he

theorem final_clock :
    (1303046 : ℝ) / 100000000 ≤ 2645950425 / 100000000 / 1800 - (3003 / 1000) / 1799 ∧
    (15 : ℝ) < 1800 * (1303046 / 100000000) := by norm_num

end UnifiedTheory.Audit.WilsonMkStrong
