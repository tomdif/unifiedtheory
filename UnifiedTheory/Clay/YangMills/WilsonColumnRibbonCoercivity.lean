/-
Scalar coercivity for two column rotations compared through a Wilson
ribbon. A and B are squared lengths of their imaginary components.
The probability and physical transfer estimates are separate inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonColumnRibbonCoercivity

/-- A ribbon contraction and two small strip prices force both rotations
toward the same component of the center. -/
theorem small_strip_prices (z w A B d cross u : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hz : z ^ 2 + A = 1) (hw : w ^ 2 + B = 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1 / 2)
    (hcross : 2 * cross ≤ d * (A + B))
    (hprice : 1 - z * w - cross ≤ 4 * u) (hu : u < 1 / 8) :
    (1 - d) * (A + B) ≤ 8 * u ∧ A + B ≤ 16 * u ∧ 0 < z * w := by
  have hmain : (1 - d) * (A + B) ≤ 8 * u := by
    nlinarith [sq_nonneg (z - w)]
  have hsum : 0 ≤ A + B := by positivity
  have hsmall : A + B ≤ 16 * u := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') hsum]
  have htwo : A + B ≤ 2 := by nlinarith [sq_nonneg z, sq_nonneg w]
  have hc : cross ≤ 1 / 2 := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr htwo)]
  exact ⟨hmain, hsmall, by nlinarith⟩

/-- A bound on a product of endpoint moduli on a failed window and
on their squared difference bounds both squared endpoint weights. -/
theorem failed_endpoint_weight (a b c v : ℝ)
    (hab : a * b ≤ c) (hdiff : (a - b) ^ 2 ≤ v) :
    a ^ 2 + b ^ 2 ≤ 2 * c + v := by
  nlinarith

/-- The variance loss on the accepted part and the endpoint norm on
the discarded part combine without a dimension or amplitude factor. -/
theorem observation_norm_deficit (retained good bad increment pair ρ : ℝ)
    (hgood : 0 ≤ good) (hρ : ρ ≤ 1 / 2)
    (hsplit : 1 - retained = good + bad)
    (hinc : (1 - ρ) * good ≤ increment)
    (hbad : bad ≤ 2 * pair + increment) :
    1 - retained ≤ 3 * increment + 2 * pair := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hρ) hgood]

end UnifiedTheory.Clay.YangMills.WilsonColumnRibbonCoercivity
