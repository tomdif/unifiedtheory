/-
Some parts of WILSON_CENTER_SLOW.md. The Wilson kernel identities, spectral
decomposition, geometric construction and passage to limits are external.
-/
import UnifiedTheory.Audit.WilsonSymBeta
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonCenterSlow

/-- Tangency for an even period. The decorated transfer may have
negative eigenvalues. -/
theorem even_tangent {n : ℕ} (hn : Even n) (x y : ℝ) :
    (n : ℝ) * y ^ (n - 1) * (x - y) ≤ x ^ n - y ^ n := by
  rcases lt_trichotomy y x with h|h|h
  · have p := (hn.convexOn_pow (𝕜 := ℝ)).le_slope_of_hasDerivAt
      (Set.mem_univ _) (Set.mem_univ _) h (hasDerivAt_pow n y)
    rw [slope_def_field] at p
    exact (le_div_iff₀ (sub_pos.mpr h)).mp p
  · subst x
    simp
  · have p := (hn.convexOn_pow (𝕜 := ℝ)).slope_le_of_hasDerivAt
      (Set.mem_univ _) (Set.mem_univ _) h (hasDerivAt_pow n y)
    rw [slope_def_field] at p
    have q := (div_le_iff₀ (sub_pos.mpr h)).mp p
    linarith

/-- The spectral sum in (6), before division by the neutral trace. -/
theorem transfer_sum {ι : Type*} {n : ℕ} (hn : Even n) (hn' : 1 ≤ n)
    (s : Finset ι) (w x y : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * (y i ^ n - x i ^ n)) ≤
    (n : ℝ) * ∑ i ∈ s, w i * (y i ^ n - x i * y i ^ (n - 1)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := even_tangent hn (x i) (y i)
  have e : y i ^ n = y i ^ (n - 1) * y i := by
    rw [← pow_succ, Nat.sub_add_cancel hn']
  rw [← mul_assoc, mul_comm (n : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  rw [e] at h ⊢
  linarith

/-- The real Fourier kernel tested at a single frequency, including
the two trigonometric features. -/
theorem fourier_square {ι : Type*} (s : Finset ι) (u a : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, u i * u j * Real.cos (a i - a j) := by
  have e : (∑ i ∈ s, ∑ j ∈ s, u i * u j * Real.cos (a i - a j)) =
      (∑ i ∈ s, u i * Real.cos (a i)) ^ 2 +
      (∑ i ∈ s, u i * Real.sin (a i)) ^ 2 := by
    rw [sq, sq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.cos_sub]
    ring
  rw [e]
  positivity

/-- Quadratic estimate for the transported increment after (13). -/
theorem transported {d a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (cross : d ^ 2 ≤ a ^ 2 + d * e) : d ≤ a + e := by
  by_contra! h
  have hd : 0 < d := by linarith
  nlinarith [mul_lt_mul_of_pos_left h hd, mul_le_mul_of_nonneg_right
    (show a ≤ d by linarith) ha]

/-- A primitive of the square in the commutator proof, for s = 2(k+1). -/
def primitive (k : ℕ) (c x : ℝ) : ℝ :=
    ((k : ℝ) + 1)^2 * x^(2*k+1)
    - (2*c*(2*(k : ℝ)+1)) * x^(k+1) + ((2*(k : ℝ)+1)*c^2) * x

theorem primitive_mono (k : ℕ) (c : ℝ) : Monotone (primitive k c) := by
  refine monotone_of_hasDerivAt_nonneg
    (f' := fun x => (2*(k : ℝ)+1) * (((k : ℝ)+1)*x^k-c)^2) ?_ ?_
  · intro x
    have h := ((((hasDerivAt_pow (2*k+1) x).const_mul (((k : ℝ)+1)^2)).sub
      ((hasDerivAt_pow (k+1) x).const_mul (2*c*(2*(k : ℝ)+1)))).add
      ((hasDerivAt_id' x).const_mul ((2*(k : ℝ)+1)*c^2)))
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat, mul_comm 2 k, pow_mul] at h
    convert h using 1
    · unfold primitive
      rw [mul_comm 2 k]
      rfl
    · ring
  · intro x
    simp only [Pi.zero_apply]
    positivity

/-- Sharp scalar commutator inequality in §8 for any even time.
All real spectral inputs work. -/
theorem power_commutator (k : ℕ) (x y : ℝ) :
    (2*(k : ℝ)+1) * (x^(k+1) - y^(k+1))^2 ≤
    ((k : ℝ)+1)^2 * (x-y) * (x^(2*k+1)-y^(2*k+1)) := by
  by_cases h : x = y
  · simp [h]
  let c := (x^(k+1) - y^(k+1)) / (x-y)
  have hc : c * (x-y) = x^(k+1)-y^(k+1) := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  have t : 0 ≤ (x-y) * (primitive k c x - primitive k c y) := by
    rcases le_total x y with a|a
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a)
        (sub_nonpos.mpr (primitive_mono k c a))
    · exact mul_nonneg (sub_nonneg.mpr a)
        (sub_nonneg.mpr (primitive_mono k c a))
  unfold primitive at t
  have eq : (x-y) * (primitive k c x - primitive k c y) =
      ((k : ℝ)+1)^2 * (x-y) * (x^(2*k+1)-y^(2*k+1))
      - (2*(k : ℝ)+1) * (x^(k+1)-y^(k+1))^2
      + (2*(k : ℝ)+1) * (c*(x-y)-(x^(k+1)-y^(k+1)))^2 := by
    unfold primitive
    ring
  rw [hc, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at eq
  unfold primitive at eq
  rw [eq] at t
  exact sub_nonneg.mp t

/-- The odd-sector cost of a single twist. -/
theorem twist_ratio {E O : ℝ} (hs : 0 < E + O) (h : E ≤ 4 * O) :
    (E - O) / (E + O) ≤ 3 / 5 := by
  rw [div_le_div_iff₀ hs (by norm_num : (0 : ℝ) < 5)]
  linarith

/-- Passing one-step control through the time power. -/
theorem survival {r δ : ℝ} (t : ℕ) (hr : 0 ≤ r) (hd : 1 - r ≤ δ) :
    1 - (t : ℝ) * δ ≤ r ^ t := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ r-1 by linarith) t
  rw [show (1 : ℝ) + (r - 1) = r by ring] at h
  linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) t)]

/-- From eight sector witnesses to the log trace defect. -/
theorem log_defect (v : ℕ) (hv : 1 ≤ v) {z w δ : ℝ}
    (hw : 0 < w) (hwz : w ≤ z) (hδ : δ < 1)
    (hmass : 8 * (1-δ) ≤ z) :
    ((v : ℝ)-1) * Real.log (8 * (1-δ)) ≤
      (v : ℝ) * Real.log z - Real.log w := by
  have p : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have q : 0 < 8 * (1 - δ) := by linarith
  have h := mul_le_mul_of_nonneg_left (Real.log_le_log q hmass) (sub_nonneg.mpr p)
  linarith [Real.log_le_log hw hwz]

/-- A scalar version of the local variance cancellation used in (12).
The same identity applies componentwise to real inner products. -/
theorem two_means {ι : Type*} (s : Finset ι) (w x y : ι → ℝ)
    {a b : ℝ} (hw : ∑ i ∈ s, w i = 1)
    (hx : ∑ i ∈ s, w i * x i = a) (hy : ∑ i ∈ s, w i * y i = b) :
    (∑ i ∈ s, w i * (x i - a) * (y i - b)) =
      (∑ i ∈ s, w i * x i * y i) - a*b := by
  have h (i : ι) : w i * (x i - a) * (y i - b) =
      w i * x i * y i - w i * x i * b - a * (w i * y i) + w i * (a*b) := by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hx, hy, hw]
  ring

end UnifiedTheory.Audit.WilsonCenterSlow

