import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite inequalities for projected thermal tests and invariant orbit counts.
The transfer, integral kernels, chessboard estimates, spectral extraction
and asymptotic counting arguments are separate mathematical inputs.
-/
namespace UnifiedTheory.Audit.WilsonOrbitRanks

theorem gram_square (r a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : r^2 ≤ a^2*b^2) : r ≤ a*b := by
  by_contra! hh
  have h1 : 0 < r-a*b := by linarith
  have h2 : 0 < r+a*b := by linarith [mul_nonneg ha hb]
  nlinarith [mul_pos h1 h2]

theorem positive_reference (r a b x y : ℝ) (hr : r ≤ a*b) (hx : |x| ≤ y) :
    |(a*b-r)*x| ≤ (a*b-r)*y := by
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr)]
  exact mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr)

theorem reference_sum {ι : Type} [Fintype ι] (a b r x y : ι → ℝ)
    (hr : ∀ i, r i ≤ a i * b i) (hx : ∀ i, |x i| ≤ y i) :
    |∑ i, (a i*b i-r i)*x i| ≤ ∑ i, (a i*b i-r i)*y i :=
  le_trans (Finset.abs_sum_le_sum_abs _ _)
    (Finset.sum_le_sum fun i _ => positive_reference _ _ _ _ _ (hr i) (hx i))

theorem spectral_sum {ι : Type} [Fintype ι] (w u x : ι → ℝ)
    (hw : ∀ i, u i ≤ w i) (hx : ∀ i, |x i| ≤ 1) :
    |∑ i, (w i-u i)*x i| ≤ (∑ i, w i)-(∑ i, u i) := by
  rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  have h := sub_nonneg.mpr (hw i)
  rw [abs_mul, abs_of_nonneg h]
  simpa using mul_le_mul_of_nonneg_left (hx i) h

theorem diagonal_slab (a b c r s : ℝ)
    (h : |a-b| ≤ r) (k : |b-c| ≤ s) : |a-c| ≤ r+s := by
  rw [show a-c = (a-b)+(b-c) by ring]
  exact le_trans (abs_add_le _ _) (add_le_add h k)

theorem aligned_slab (a b p : ℝ) (hp : p ≤ 1) (ha : |a| ≤ 1)
    (h : |b-p*a| ≤ 1-p) : |b-a| ≤ 2*(1-p) := by
  have g : |p*a-a| ≤ 1-p := by
    rw [show p*a-a = -((1-p)*a) by ring, abs_neg, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hp)]
    simpa using mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp)
  rw [two_mul]
  exact diagonal_slab _ _ _ _ _ h g

theorem vacuum_overlap (e p d : ℝ)
    (he : e < 1) (h : (1-e)*(1-p^2) ≤ d) :
    1-p^2 ≤ d/(1-e) := by
  apply (le_div_iff₀ (sub_pos.mpr he)).mpr
  rw [mul_comm]
  exact h

theorem thermal_change (t r c x : ℝ) (hc : 0 ≤ c)
    (ht : 0 < t) (hr : r ≤ t/2) (h : (t-r)*x ≤ c) :
    x ≤ 2*c/t := by
  apply (le_div_iff₀ ht).mpr
  by_cases h0 : 0 ≤ x
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr) h0]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h0) ht.le]

theorem retained_count (A B D s c : ℝ) 
    (h : c ≤ A) (k : A-B ≤ s*D) (d : s*D ≤ c/2) :
    c/2 ≤ B := by
  linarith

theorem positive_square_sum {ι : Type} [Fintype ι] (p : ι → ℝ) (c : ℝ) :
    2*c*(∑ i, p i) ≤ (∑ i, (p i)^2) + (Fintype.card ι : ℝ)*c^2 := by
  have h : 0 ≤ ∑ i, (p i-c)^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  simp_rw [show ∀ a : ℝ, (a-c)^2 = a^2 - 2*c*a + c^2 by intro a; ring] at h
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

theorem finite_rank_square {ι : Type} [Fintype ι] (p : ι → ℝ) :
    (∑ i, p i)^2 ≤ (Fintype.card ι : ℝ)*(∑ i, (p i)^2) := by
  let m : ℝ := Fintype.card ι
  let u := ∑ i, p i
  have hm : 0 ≤ m := Nat.cast_nonneg _
  by_cases h : m = 0
  · change (Fintype.card ι : ℝ) = 0 at h
    have hc : Fintype.card ι = 0 := by exact_mod_cast h
    letI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc
    simp
  · have h1 := positive_square_sum p (u/m)
    have h2 := mul_le_mul_of_nonneg_left h1 hm
    change m*(2*(u/m)*u) ≤ m*((∑ i, (p i)^2)+m*(u/m)^2) at h2
    have he : m*(u/m) = u := mul_div_cancel₀ u h
    have h3 : m*(2*(u/m)*u) = 2*u^2 := by
      rw [show m*(2*(u/m)*u) = 2*(m*(u/m))*u by ring, he]
      ring
    have h4 : m*(m*(u/m)^2) = u^2 := by
      rw [show m*(m*(u/m)^2) = (m*(u/m))^2 by ring, he]
    rw [h3, mul_add, h4] at h2
    change u^2 ≤ m*(∑ i, (p i)^2)
    linarith

theorem cauchy_orbit (m t k V a b : ℝ)
    (hm : 0 ≤ m) (hV : 0 < V) (ha : 0 ≤ a) (h : a*V ≤ t)
    (h2 : t^2 ≤ m*k) (h3 : k ≤ b*V) : a^2 * V ≤ m*b := by
  have hn := mul_nonneg ha hV.le
  have h4 := mul_le_mul_of_nonneg_left h3 hm
  have h5 := mul_self_le_mul_self hn h
  apply le_of_mul_le_mul_right _ hV
  nlinarith

theorem filter_mass (total loss kept : ℝ) (h : total-loss ≤ kept)
    (k : loss ≤ total/2) : total/2 ≤ kept := by linarith

theorem projection_weight (n r B W : ℝ) (hr : 0 < r)
    (h : n ≤ r*B) (hb : B ≤ W) : n/r ≤ W := by
  apply (div_le_iff₀ hr).mpr
  rw [mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left hb hr.le)

theorem two_alignment (a b x y h : ℤ)
    (k : x = h-b) (l : y = h-a) :
    x-a = h-a-b ∧ y-b = h-a-b := by
  constructor <;> linarith

theorem triangle_offsets (a b c d h r : ℝ)
    (h1 : |a-h-c| ≤ r) (h2 : |b-h-d| ≤ r) :
    |(a-b)-(c-d)| ≤ 2*r := by
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

theorem doubled_loss (r p : ℝ) (hr : r^6 = p) :
    r^4 * r^2 = p := by rw [← pow_add]; exact hr

theorem group_size : (8:ℕ)*48=384 := by decide

end UnifiedTheory.Audit.WilsonOrbitRanks
