import WilsonClock

/-!
From ordinary partition sums on a common finite positive spectrum to
the square roots of the three thermal probability vectors. No Perron
normalization or bound on the number of states is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonClock
open WilsonThreeReadings
open scoped BigOperators

variable {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ)

def Z (n : ℕ) := ∑ i, x i^n
def root (n : ℕ) := Real.sqrt (Z x n)
def halfLaw (k : ℕ) (j : I) := x j^k / root x (2*k)
def thermal (P : ℕ) (j : I) := Real.sqrt (x j^P / Z x P)
def overlap (P k : ℕ) := Z x P / (root x (2*k) * root x (2*(P-k)))
def affinity (k : ℕ) := Z x (2*k+1) / (root x (2*k) * root x (2*k+2))
def tuned (k : ℕ) (j : I) := x j * root x (2*k) / root x (2*k+2)

variable (hx : ∀ i, 0 < x i)
include hx

theorem Z_pos (n : ℕ) : 0 < Z x n :=
  Finset.sum_pos (fun i _ => pow_pos (hx i) _) Finset.univ_nonempty

theorem root_pos (n : ℕ) : 0 < root x n := Real.sqrt_pos.mpr (Z_pos x hx n)

theorem thermal_sq (P : ℕ) (j : I) : thermal x P j ^ 2 = x j ^ P / Z x P :=
  Real.sq_sqrt (div_pos (pow_pos (hx j) _) (Z_pos x hx P)).le

theorem halfLaw_sq (k : ℕ) : ∑ j, halfLaw x k j^2 = 1 := by
  have h := Z_pos x hx (2*k)
  simp only [halfLaw, div_pow, root, Real.sq_sqrt h.le, ← Finset.sum_div, ← pow_mul]
  rw [Nat.mul_comm k 2]
  exact div_self h.ne'

theorem midpoint (P k : ℕ) (hk : k ≤ P) (j : I) :
    overlap x P k * thermal x P j^2 = halfLaw x k j * halfLaw x (P-k) j := by
  rw [thermal_sq x hx, overlap, halfLaw, halfLaw, div_mul_div_comm, div_mul_div_comm,
    ← pow_add, Nat.add_sub_of_le hk]
  have hp := (Z_pos x hx P).ne'
  field_simp

theorem short_sum (k : ℕ) :
    (∑ j, (halfLaw x k j * |1 - tuned x k j|)^2) = 2 * (1-affinity x k) := by
  have h (j : I) : (halfLaw x k j * |1-tuned x k j|)^2 =
      halfLaw x k j ^ 2 + halfLaw x (k+1) j ^ 2 -
        2 * (x j ^ (2*k+1) / (root x (2*k) * root x (2*k+2))) := by
    have ht := (root_pos x hx (2*k)).ne'
    have hu := (root_pos x hx (2*k+2)).ne'
    rw [mul_pow, sq_abs, halfLaw, halfLaw, tuned, show 2*(k+1) = 2*k+2 by omega,
      pow_succ (x j) k, pow_succ (x j) (2*k),
      show x j ^ (2*k) = (x j^k)^2 by rw [← pow_mul, Nat.mul_comm]]
    field_simp
    ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, halfLaw_sq x hx,
    halfLaw_sq x hx, ← Finset.mul_sum, ← Finset.sum_div]
  unfold affinity Z
  ring

theorem halfLaw_ratio {q : ℝ} (hq : 0 < q) (k : ℕ) (i j : I)
    (h : q < x i / x j) :
    halfLaw x k j ≤ (q^k)⁻¹ * halfLaw x k i := by
  rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos hq _), halfLaw, halfLaw, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (root_pos x hx _).le
  rw [mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (mul_pos hq (hx j)).le ((lt_div_iff₀ (hx j)).mp h).le _

/-- Construct the scalar data used by clock_bound. Only the two marked
norm estimates remain to be supplied here. -/
def partitionClock (hx : ∀ i, 0 < x i) (P k : ℕ) (hk : k ≤ P) {q : ℝ} (hq : 0 < q)
    (K : I → I → ℝ) (hK : ∀ i j, 0 ≤ K i j) (B : ℝ)
    (hr : Real.sqrt (∑ i, (∑ j, K i j)^2) ≤ B)
    (hc : Real.sqrt (∑ j, (∑ i, K i j)^2) ≤ B) : Clock I q where
  p := thermal x P
  w := halfLaw x k
  v := halfLaw x (P-k)
  y := tuned x k
  K := K
  r := fun i j => x i / x j
  f := overlap x P k
  c := (q^k)⁻¹
  B := B
  H := Real.sqrt (2*(1-affinity x k))
  hp _ := Real.sqrt_nonneg _
  hw j := (div_pos (pow_pos (hx j) _) (root_pos x hx _)).le
  hv j := (div_pos (pow_pos (hx j) _) (root_pos x hx _)).le
  hK := hK
  hr i j := (div_pos (hx i) (hx j)).le
  hf := div_pos (Z_pos x hx _) (mul_pos (root_pos x hx _) (root_pos x hx _))
  hc := (inv_pos.mpr (pow_pos hq k)).le
  mid := midpoint x hx P k hk
  fit i j := by
    have h := (hx j).ne'
    unfold tuned
    field_simp
  ratio i j h _ := halfLaw_ratio x hx hq k i j h
  source := by rw [halfLaw_sq x hx, Real.sqrt_one]
  short := by rw [short_sum x hx]
  rows := hr
  cols := hc

end UnifiedTheory.Clay.YangMills.WilsonClock
end
