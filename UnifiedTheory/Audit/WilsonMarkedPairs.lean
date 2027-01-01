/-
Scalar parts of WILSON_MARKED_PAIRS.md and WILSON_VISIT_BOUND.md.
The Wilson feature, correlation, walk count and interval inputs are external.
-/
import UnifiedTheory.Audit.WilsonStarReturns

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonMarkedPairs

/-- The sign-sensitive bound after removing a common projection. -/
theorem signed_pair {z C X A S : ℝ}
    (neg : -C * (S - A) ≤ X - A) (pos : X - A ≤ C * (S - A)) :
    (z + C * |z|) * A - C * |z| * S ≤ z * X := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_left neg h]
  · rw [abs_of_nonpos h]
    linarith only [mul_le_mul_of_nonpos_left pos h]

/-- Count a continuation at each endpoint of an occupied edge. -/
theorem corner_sum {δ c d s s₀ : ℝ} (hs : s₀ ≤ s)
    (touch : 2 * (1 - δ) ≤ 2 * (1 - s) + 4 * (1 - c) + 4 * (1 - d)) :
    c + d ≤ 2 - s₀ / 2 + δ / 2 := by
  linarith

/-- Replace the two corner costs at a total slope of at most two. -/
theorem cover_by_diagonal {δ c d a b pc pd pa pb K : ℝ}
    (dc : pc - pa ≤ 2 * (c - a)) (dd : pd - pb ≤ 2 * (d - b))
    (decrease : c - a + (d - b) ≤ δ / 2) (test : pa + pb ≤ K) :
    pc + pd - δ ≤ K := by
  linarith

theorem shift_credit {d a C α s : ℝ}
    (h : α * s ≤ α * a + (d - a) + C * |d - a|) :
    0 ≤ α * (a - s) + (d - s - (a - s)) + C * |d - s - (a - s)| := by
  rw [show d - s - (a - s) = d - a by ring]
  linarith

theorem shift_cost (K s μ : ℝ) :
    K - 4 * (1 - μ) * s + s = K - (3 - 4 * μ) * s := by ring

/-- Replace the path classification by a combination of two counts. -/
theorem loop_majorant {F P d t z : ℝ} (hz : z ≤ t)
    (hd : 0 ≤ d) (hF : P ≤ F) (price : (F - P) * t ≤ d * (1 - t)) :
    F * z ≤ (P - d) * z + d := by
  have h : 0 ≤ F - P + d := by linarith
  linarith only [price, mul_le_mul_of_nonneg_left hz h]

/-- A one-step affine upper bound on the branch where a site was already seen. -/
theorem seen_branch {hit fresh correction ρ exact : ℝ}
    (hρ : 0 ≤ ρ) (bound : exact ≤ hit)
    (price : ρ * hit - fresh ≤ correction) :
    ρ * exact ≤ fresh + correction := by
  linarith only [price, mul_le_mul_of_nonneg_left bound hρ]

theorem degree_charge (n h : ℝ) : n ≤ h + max (n - h) 0 := by
  linarith only [le_max_left (n - h) (0 : ℝ)]

theorem tail_charge {n h : ℝ} (n0 : 0 ≤ n) (h1 : h ≤ 13) :
    181 + max (n - h) 0 ≤ 194 + n - h := by
  rcases le_total (n - h) 0 with h|h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- All four per-sector bounds, including their winding multiplicities. -/
def fourth (neutral : ℝ) : ℝ :=
  (neutral * 12264018 ^ 3 + 3 * 32639283 * 8215959 ^ 3 +
   3 * 17119117 * 6125286 ^ 3 + 13035366 * 4286636 ^ 3) / 109551078 ^ 4

theorem endpoint_sum : fourth 126598498 ≤ 208739 / 10 ^ 8 := by
  norm_num [fourth]

theorem interval_sum : fourth 142439772 ≤ 229026 / 10 ^ 8 := by
  norm_num [fourth]

theorem last_rate :
    (2232607 / 10 ^ 8 : ℝ) ≤ (4319160916 / 10 ^ 8) / 1800 - (3003 / 1000) / 1799 ∧
    (15 : ℝ) < 1800 * (2232607 / 10 ^ 8) := by
  norm_num

end UnifiedTheory.Audit.WilsonMarkedPairs

