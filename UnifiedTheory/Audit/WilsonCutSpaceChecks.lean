/-
Finite and ordered-operator steps for Wilson cut compactness.
The history, kernel-limit and measure-theoretic inputs remain analytic.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Topology.DenseEmbedding
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset

namespace UnifiedTheory.Audit.WilsonCutSpaceChecks

theorem half_root (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x-y)^2 ≤ |x^2-y^2| := by
  rcases le_total x y with h|h
  · nlinarith [neg_le_abs (x^2-y^2), mul_nonneg hx (sub_nonneg.mpr h)]
  · nlinarith [le_abs_self (x^2-y^2), mul_nonneg hy (sub_nonneg.mpr h)]

theorem spectral_head (r a h : ℝ) (ht : 1-h ≤ 1/2) (hh : h ≤ r*a) :
    1 ≤ 2*r*a := by linarith

theorem bernoulli_disagreement (u v : ℝ) (hv : 0 ≤ v)
    (hv' : v ≤ 1) :
    2*u*(1-u) ≤ 2*(u*(1-v)+v*(1-u)) := by
  nlinarith [sq_nonneg (u-v),mul_nonneg hv (sub_nonneg.mpr hv')]

theorem frame_identity (a b c : ℝ) (h : a^2+b^2+c^2=1) :
    a^2+b^2 ≤ 1 := by nlinarith [sq_nonneg c]

theorem partition_reduction {ι : Type*} (S : Finset ι) (z : ι → ℝ) (u d e : ℝ)
    (h : u ≤ 4*e + ∑ i ∈ S, |z i|) (hc : ∀ i ∈ S, |z i| ≤ d) :
    u ≤ 4*e + S.card * d := by
  have a := Finset.sum_le_sum hc
  simp only [Finset.sum_const, nsmul_eq_mul] at a
  exact h.trans (add_le_add_right a _)

theorem positivity_persists (x y : ℝ) (h : y ≤ x) (hp : 0 < y) :
    0 < x := hp.trans_le h

theorem ground_strict (p n cross : ℝ) (h : 0 < cross) :
    p+n-2*cross < p+n+2*cross := by linarith

theorem no_singular_defect (x y : ℝ) (hn : 0 ≤ x) (h : x ≤ y) (hp : x*y=y^2) :
    x = y := by
  by_cases hy : y=0
  · linarith
  · apply mul_right_cancel₀ hy
    nlinarith

/-- Equality of the product of the two apparent short kernels with the
true product forces the first short kernel to be complete. The order on
the maps is positivity preservation on the cone, not quadratic form order. -/
theorem cancel_dense_positive_factor
    {E : Type*} [AddCommGroup E] [PartialOrder E] [TopologicalSpace E] [T2Space E]
    (A T B U : E →+ E)
    (hcA : Continuous A) (hcT : Continuous T) (hd : DenseRange U)
    (hspan : ∀ x : E, ∃ y z, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z)
    (hmono : Monotone A) (hpos : ∀ x : E, 0 ≤ x → 0 ≤ U x)
    (hA : ∀ x : E, 0 ≤ x → A x ≤ T x)
    (hB : ∀ x : E, 0 ≤ x → B x ≤ U x)
    (hp : ∀ x : E, 0 ≤ x → A (B x) = T (U x)) :
    (A : E → E) = (T : E → E) := by
  have heq : ∀ x : E, 0 ≤ x → A (U x) = T (U x) := by
    intro x hx
    exact le_antisymm (hA _ (hpos x hx)) ((hp x hx).symm.le.trans (hmono (hB x hx)))
  apply hd.equalizer hcA hcT
  funext x
  change A (U x) = T (U x)
  obtain ⟨y,z,hy,hz,h⟩ := hspan x
  rw [h, map_sub, map_sub, map_sub, heq y hy, heq z hz]

/-- The same argument in the presence of nonzero ordered defects. -/
theorem cone_error {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
    (A T B U : E → E) (x : E) (hmono : Monotone A)
    (h : B x ≤ U x) (ht : A (U x) ≤ T (U x)) :
    0 ≤ T (U x) - A (U x) ∧ T (U x) - A (U x) ≤ T (U x) - A (B x) :=
  ⟨sub_nonneg.mpr ht, sub_le_sub_left (hmono h) _⟩

theorem full_row_overlap (x z : ℝ) (hz : 0 < z) (hx : x^2=z) : x ≠ 0 := by
  intro he
  rw [he] at hx
  nlinarith

theorem joint_to_independent (w u d a m : ℝ)
    (hp : d*(u-a) ≤ w) (he : w ≤ m) :
    d*u ≤ d*a + m := by linarith

theorem posterior_deficit (a b : ℝ) :
    2*a^2*b^2 ≤ a*b*(a^2+b^2) ∨ a*b < 0 := by
  rcases lt_or_ge (a*b) 0 with q|q
  · exact Or.inr q
  · exact Or.inl (by nlinarith [mul_nonneg q (sq_nonneg (a-b))])

theorem heat_lost_mass (x e t q : ℝ) (ht : 0 < t) (he : e ≤ q)
    (h : (1-x)*t ≤ e) : 1-q/t ≤ x := by
  have v : 1-x ≤ q/t := (le_div_iff₀ ht).mpr (h.trans he)
  linarith

theorem conditional_gap (g m a l : ℝ) (hg : 0 < g)
    (h : m ≤ l/g+a) : g*(m-a) ≤ l := by
  have v := (le_div_iff₀ hg).mp (show m-a ≤ l/g by linarith)
  nlinarith

theorem coarse_and_fine (gamma beta m y l a e : ℝ)
    (hg : 0 ≤ gamma) (hm : gamma*(m-e) ≤ l) (hb : beta*(y-a) ≤ m) :
    gamma*(beta*(y-a)-e) ≤ l := by
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hb e) hg).trans hm

theorem good_defect_exponent :
    (1:ℝ)/80 < 127/(128*32)-1/64 ∧ (1:ℝ)/32-2/128=1/64 := by norm_num

theorem posterior_projection (x d : ℝ) (hx : (1-d)/16 ≤ x)
    (hd : d ≤ 1/100) : 1/17 < x := by linarith

end UnifiedTheory.Audit.WilsonCutSpaceChecks
