import Mathlib

/-! Exact overlap sums for the four-dimensional weighted Wilson box.
The even side length is `2*n`. The stochastic gap of the pinned box is
an independent analytical input. -/

namespace UnifiedTheory.Clay.YangMills.WilsonPinnedBoxThreshold

open scoped BigOperators

/-- The sum of the four-dimensional volumes of the nested support cubes. -/
def cubeSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (2 * ((i : ℝ) + 1))^4

/-- The overlap deficit with its twelve axial and three diagonal neighbors. -/
def deficitSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,
    (18 * (2 * ((i : ℝ) + 1))^3 - 3 * (2 * ((i : ℝ) + 1))^2)

theorem cube_sum_formula (n : ℕ) :
    15 * cubeSum n =
      8 * n * (n+1 : ℝ) * (2*n+1) * (3*(n:ℝ)^2+3*n-1) := by
  induction n with
  | zero => simp [cubeSum]
  | succ n ih =>
    simp only [cubeSum, Finset.sum_range_succ, Nat.cast_succ] at *
    linarith only [ih, show
      15 * (2*((n:ℝ)+1))^4 =
        8*(n+1)*(n+1+1)*(2*(n+1)+1)*(3*(n+1)^2+3*(n+1)-1) -
        8*n*(n+1)*(2*n+1)*(3*n^2+3*n-1) by ring]

theorem deficit_sum_formula (n : ℕ) :
    deficitSum n = 2 * n * (n+1 : ℝ) * (18*(n:ℝ)^2+16*n-1) := by
  induction n with
  | zero => simp [deficitSum]
  | succ n ih =>
    simp only [deficitSum, Finset.sum_range_succ, Nat.cast_succ] at *
    rw [ih]
    ring

/-- The finite scaled local threshold is strictly below its limit 45/2.
Denominators are cleared; the scaled threshold is 2*n*deficitSum/cubeSum. -/
theorem scaled_threshold_lt (n : ℕ) (hn : 0 < n) :
    4 * n * deficitSum n < 45 * cubeSum n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 45 * cubeSum n - 4*n*deficitSum n =
      8*n*(n+1 : ℝ)*(11*(n:ℝ)^2+4*n-3) := by
    rw [deficit_sum_formula]
    linarith only [cube_sum_formula n, show
      3*(8*(n:ℝ)*(n+1)*(2*n+1)*(3*n^2+3*n-1)) -
      4*n*(2*n*(n+1)*(18*n^2+16*n-1)) =
      8*n*(n+1)*(11*n^2+4*n-3) by ring]
  have hq : 0 < 11*(n:ℝ)^2+4*n-3 := by nlinarith [sq_nonneg (n:ℝ)]
  have hpos : 0 < 8*(n:ℝ)*(n+1)*(11*(n:ℝ)^2+4*n-3) := by positivity
  linarith

/-- Four times the reflected overlap deficit before the common box scaling. -/
def reflectedDeficit (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,
    (4 * (2 * ((i : ℝ) + 1))^3 + 5 * (2 * ((i : ℝ) + 1))^2)

theorem reflected_deficit_formula (n : ℕ) :
    3 * reflectedDeficit n =
      2 * n * (n+1 : ℝ) * (12*(n:ℝ)^2+22*n+5) := by
  induction n with
  | zero => simp [reflectedDeficit]
  | succ n ih =>
    simp only [reflectedDeficit, Finset.sum_range_succ, Nat.cast_succ] at *
    linarith only [ih, show
      3*(4*(2*((n:ℝ)+1))^3+5*(2*(n+1))^2) =
      2*(n+1)*(n+1+1)*(12*(n+1)^2+22*(n+1)+5) -
      2*n*(n+1)*(12*n^2+22*n+5) by ring]

/-- The scaled threshold after averaging all sixteen choices of box axes. -/
theorem reflected_threshold_formula (n : ℕ) (hn : 0 < n) :
    (2*n : ℝ) * reflectedDeficit n / (4 * cubeSum n) =
      5*n*(12*(n:ℝ)^2+22*n+5) /
        (8*(2*n+1)*(3*(n:ℝ)^2+3*n-1)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < 3*(n:ℝ)^2+3*n-1 := by nlinarith [sq_nonneg (n:ℝ)]
  have hc := cube_sum_formula n
  have hcpos : 0 < cubeSum n := by
    have : 0 < 8*(n:ℝ)*(n+1)*(2*n+1)*(3*n^2+3*n-1) := by positivity
    linarith
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  have hr := reflected_deficit_formula n
  linear_combination
    (16/3*(n:ℝ)*(2*n+1)*(3*n^2+3*n-1))*hr -
    (4/3*(n:ℝ)*(12*n^2+22*n+5))*hc

end UnifiedTheory.Clay.YangMills.WilsonPinnedBoxThreshold
