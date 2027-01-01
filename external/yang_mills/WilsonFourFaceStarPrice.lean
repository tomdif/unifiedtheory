import Mathlib.Tactic

/-! Exact arithmetic for the compact four-face Cartan trial. The moments
are those of 2 - 2 cos(k) on one momentum circle. Binomial convolution
forms moments of the sum on the four independent circles. -/

namespace WilsonFourFaceStarPrice

private def binom (n k : Nat) : Nat :=
  n.factorial / (k.factorial * (n - k).factorial)

private def axisMoments (offset : Nat) : List Nat :=
  (List.range 14).map fun j => binom (2 * (j + offset)) (j + offset)

private def combine (u v : List Nat) : List Nat :=
  (List.range 14).map fun j =>
    ((List.range (j + 1)).map fun k =>
      binom j k * u[k]! * v[j - k]!).sum

private def fourAxisMoments : List Nat :=
  let m := axisMoments 0
  let m1 := axisMoments 1
  let plain := combine m m
  let equalIndices := combine (combine (axisMoments 2) m) plain
  let unequalIndices := combine (combine m1 m1) plain
  List.zipWith (fun x y => 2*x + 4*y) equalIndices unequalIndices

private def stencilNumerator : Int :=
  let m := fourAxisMoments
  ((List.range 14).map fun j =>
    ((-1 : Int)^j) * (binom 14 (j+1) : Int) * (m[j]! : Int) * 16^(13-j)).sum

/-- Fourteen terms of the finite Laplacian stencil, with denominator 16^14. -/
theorem compact_stencil_moment :
    stencilNumerator * 8796093022208 = 27523629727977 * (16 : Int)^14 := by
  decide

/-- Rational action upper bound on the four strictly negative faces and
the quadratic comparison on all remaining faces. -/
theorem strict_trial_margin :
    4 * (1 + 1 / 10000 : ℚ) +
      (11 / 7 + 1 / 10000 : ℚ)^2 *
        (16 / (27523629727977 / 8796093022208 : ℚ) - 4) / 2
      < 672 / 125 := by norm_num

theorem perimeter_margin :
    (672 / 125 : ℚ) < 269 / 50 ∧
    (269 / 50 : ℚ) < 6 * (31415 / 10000 : ℚ)^2 / 11 := by norm_num

/-- The paired spatial cuts have the same adjoints. These margins also
account for the finite spatial and temporal truncations of their fill. -/
theorem matched_fill_margin :
    let p : ℚ := 333 / 106
    let P : ℚ := 355 / 113
    let bound := 4 + 7 * P^2 / 48 - (8*p/27)^4 / 12 + (8*P/27)^6 / 360
    let spatialTail := (P/2)^2 * (4/5) / (3*700)
    let temporalTail := (P/2)^2 / 2 * (2/3 + 1/2100) *
      4 * (1/9)^7 / (1 + 1/9)
    bound + spatialTail + temporalTail < 269/50 ∧
      (269/50 : ℚ) < 6 * p^2 / 11 := by norm_num

end WilsonFourFaceStarPrice
