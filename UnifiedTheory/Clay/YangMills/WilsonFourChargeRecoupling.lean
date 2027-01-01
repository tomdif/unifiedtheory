import Mathlib.Tactic

/-! Four fundamental SU(2) colors on a square. The alternating two-color
tensor is unnormalized. All finite tensor contractions are over integers. -/

namespace UnifiedTheory.Clay.YangMills.WilsonFourChargeRecoupling

abbrev Colors := Bool × Bool × Bool × Bool

def epsilon : Bool → Bool → ℤ
  | false, true => 1
  | true, false => -1
  | _, _ => 0

def edges (x : Colors) : ℤ := epsilon x.1 x.2.1 * epsilon x.2.2.1 x.2.2.2

def diagonals (x : Colors) : ℤ := epsilon x.1 x.2.2.1 * epsilon x.2.1 x.2.2.2

def other (x : Colors) : ℤ := 2 * edges x - diagonals x

def pairing (v w : Colors → ℤ) : ℤ := ∑ x, v x * w x

/-- The normalized edge source has squared weights 1/4 and 3/4 in the
orthogonal diagonal-pair channels. The denominators are products of
the actual squared norms of the source and each channel. -/
theorem square_channel_weights :
    pairing diagonals other = 0 ∧
    pairing edges edges = 4 ∧ pairing diagonals diagonals = 4 ∧ pairing other other = 12 ∧
    4 * pairing edges diagonals ^ 2 = pairing edges edges * pairing diagonals diagonals ∧
    4 * pairing edges other ^ 2 = 3 * pairing edges edges * pairing other other := by
  decide

/-- After division by the independent-dipole mean, the connected
response has an exact positive factorization for x = exp(2 h u). -/
theorem square_connected_factorization {x : ℝ} (hx : 0 < x) :
    (1 / x ^ 3 + 3 * x) / 4 - 1 =
      (x - 1) ^ 2 * (3 * x ^ 2 + 2 * x + 1) / (4 * x ^ 3) := by
  field_simp
  ring

theorem square_connected_positive {h u : ℝ} (hh : 0 < h) (hu : 0 < u) :
    0 < Real.exp (-u) * ((Real.exp (-6*h*u) + 3 * Real.exp (2*h*u)) / 4 - 1) := by
  let x := Real.exp (2*h*u)
  have hx : 1 < x := Real.one_lt_exp_iff.mpr (by positivity)
  have hrewrite : Real.exp (-6*h*u) = 1 / x ^ 3 := by
    change Real.exp (-6*h*u) = 1 / Real.exp (2*h*u) ^ 3
    rw [show -6*h*u = -(3 * (2*h*u)) by ring, Real.exp_neg]
    rw [show (3 : ℝ) * (2*h*u) = (2*h*u) + (2*h*u) + (2*h*u) by ring]
    simp only [Real.exp_add, one_div]
    ring
  rw [hrewrite]
  change 0 < Real.exp (-u) * ((1 / x ^ 3 + 3 * x) / 4 - 1)
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  rw [square_connected_factorization hx0]
  have hdiff : 0 < x - 1 := sub_pos.mpr hx
  positivity

end UnifiedTheory.Clay.YangMills.WilsonFourChargeRecoupling
