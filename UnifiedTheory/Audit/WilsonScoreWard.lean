/-
Finite deductions for WILSON_SCORE_WARD.md. The differentiation on SU(2),
degree computation, spectral representations and analytic integration
are not formalized in this module.
-/
import UnifiedTheory.Audit.WilsonMasked

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonScoreWard

/-- Every current entering a distinct intermediate vertex must leave by
the remaining edges. A remaining edge is counted at most twice. -/
theorem two_stars {ι κ : Type*} (s : Finset ι) (r : Finset κ)
    (w : ι → ℝ) (z : κ → ℝ) (a : ι → κ → ℝ) {t : ℝ}
    (endpoints : 2 * t ≤ ∑ i ∈ s, w i)
    (balance : ∀ i ∈ s, w i ≤ ∑ j ∈ r, a i j)
    (twice : ∀ j ∈ r, ∑ i ∈ s, a i j ≤ 2 * z j) :
    3 * t ≤ (∑ i ∈ s, w i) + ∑ j ∈ r, z j := by
  have h := Finset.sum_le_sum balance
  rw [Finset.sum_comm] at h
  have k := Finset.sum_le_sum twice
  rw [← Finset.mul_sum] at k
  linarith

/-- Test both source and target in the same scalar dual direction. -/
theorem skew_pair {p q x y : ℝ} (hp : |x + y| ≤ p) (hq : |x - y| ≤ q) :
    2 * max |x| |y| ≤ p + q := by
  obtain ⟨p₁,p₂⟩ := abs_le.mp hp
  obtain ⟨q₁,q₂⟩ := abs_le.mp hq
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h]
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy]; linarith
    · rw [abs_of_nonpos hy]; linarith
  · rw [max_eq_left h]
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; linarith
    · rw [abs_of_nonpos hx]; linarith

/-- Signed correction for a length-three wrapping axis. -/
theorem triangle_correction (h j : ℝ) :
    3 * h - j ≤ 2 * |j| + 3 * |h - j| := by
  linarith [le_abs_self j, le_abs_self (h - j)]

/-- Add the four coordinate Rayleigh tests. -/
theorem centered_coordinates {ι : Type*} (s : Finset ι) (v d : ι → ℝ)
    (l : ℝ) (var : ∑ i ∈ s, v i = 1) (trace : ∑ i ∈ s, d i = 3)
    (poincare : ∀ i ∈ s, l * v i ≤ d i) : l ≤ 3 := by
  have h := Finset.sum_le_sum poincare
  rwa [← Finset.mul_sum, var, mul_one, trace] at h

/-- Nonfixed edges are indexed by their pairs. Fixed contributions are even. -/
theorem degree_contradiction {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (x : ι → ℤ) (y : κ → ℤ) (h : ∀ i ∈ s, Even (x i))
    (odd : Odd ((∑ i ∈ s, x i) + ∑ j ∈ t, (y j + y j))) : False := by
  classical
  have a : Even (∑ i ∈ s, x i) := by
    clear odd
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i r hi ih =>
      rw [Finset.sum_insert hi]
      exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
  have b : Even (∑ j ∈ t, (y j + y j)) := by
    rw [Finset.sum_add_distrib]
    exact ⟨_, rfl⟩
  obtain ⟨u,hu⟩ := a.add b
  obtain ⟨v,hv⟩ := odd
  omega

/-- The two skew corrections give the trace estimate in the frame along g. -/
theorem trace_bound {a v x y z : ℝ}
    (h₁ : x^2 ≤ a^2) (h₂ : y^2 + v ≤ a^2) (h₃ : z^2 + v ≤ a^2) :
    (-(x + y + z) / 2)^2 ≤ (3 * a / 2)^2 - 3 / 2 * v := by
  nlinarith [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)]

/-- Pointwise inverse comparison with D = 8 - 2.371. -/
theorem inverse_bound (V v : ℝ) (hv : 0 ≤ v) (ha : v ≤ (79/100 : ℝ)^2)
    (ht : V^2 ≤ (237/200 : ℝ)^2 - 3/2*v) :
    1 / (5629/1000 + V + v/4) ≤
      (5629/1000 - V - 37/100*v) / ((5629/1000 : ℝ)^2 - (237/200 : ℝ)^2) := by
  have hV : V ≤ 237/200 := by nlinarith
  have hl : -(237/200) ≤ V := by nlinarith
  have hp : 0 < 5629/1000 + V + v/4 := by linarith
  rw [div_le_div_iff₀ hp (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hV hv, mul_le_mul_of_nonneg_left ha hv]

/-- The latitude integrand is largest at the left end. Here r = a m(t)
and c = cot(t). -/
theorem latitude {p r c : ℝ} (hp : -r ≤ p) (hc : 2 * (37/100) * r ≤ c) :
    -p*c - 37/100*p^2 ≤ r*c - 37/100*r^2 := by
  have h : 0 ≤ c + 37/100 * (p-r) := by linarith
  nlinarith [mul_nonneg (show 0 ≤ p+r by linarith) h]

/-- Strict margin for the harmonic compression. -/
theorem compression (p : ℝ) (h : 314/100 ≤ p) :
    19/10000 < (5629/1000 : ℝ)^2 - (237/200 : ℝ)^2 -
      5 * (5629/1000 + 2*(79/100)/p - 37/100*(79/100)^2*(p^2/48+1/8)) := by
  have h1 := div_le_div_of_nonneg_left (show 0 ≤ (2 : ℝ)*(79/100) by norm_num)
    (show 0 < (314/100 : ℝ) by norm_num) h
  nlinarith [sq_nonneg (p-314/100)]

/-- Cauchy-Schwarz applied with the inverse bound to the harmonic pairing. -/
theorem rank_four {x q c : ℝ} (hx : 0 ≤ x)
    (cs : q^2 ≤ x*c) (hc : 5*c ≤ 1) : 5*q^2 ≤ x := by
  nlinarith [mul_le_mul_of_nonneg_left hc hx]

/-- Weighted mixed-orientation terms after symmetrization. -/
theorem symmetric_cost {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (p^2 + q^2) / (2*p*q) - 1 = (p-q)^2 / (2*p*q) := by
  field_simp
  ring

/-- The added error is quadratic in the ratio difference. -/
theorem signed_defect {g r w δ : ℝ} (hr : 0 < r) (hw : w < δ)
    (h : δ*r^2 ≤ g*r + w*r^2) : r ≤ g/(δ-w) := by
  rw [le_div_iff₀ (sub_pos.mpr hw)]
  apply le_of_mul_le_mul_right _ hr
  nlinarith

end UnifiedTheory.Audit.WilsonScoreWard
