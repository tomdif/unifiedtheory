/-
  Deductions for WILSON_ORBIT_PATCH.md.  The lattice estimates and conditional
  distributions are analytic inputs.  This file also checks the scalar
  passage to a continuous tilt with zero signed mean.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonOrbitPatch
open Finset Real

theorem patch_count (L : ℝ) :
    (2*(L+1)^3+6*(L+1)^2)-(2*L^3+6*L^2) = 6*L^2+18*L+8 := by ring

theorem volume_ratio {x L : ℝ} (h : x < 2*(L+1)^3 + 6*(L+1)^2) :
    x/2 - 6*L^2-9*L-4 < L^3 := by linarith

theorem exterior_density {m n s j d : ℝ} (hd : 4*m < d)
    (hj : j=s*d) (hn : n ≤ s) (hs : 0 ≤ s) (hm : 1 ≤ m) :
    s ≤ (j-3*(m-1)*n)/(d-4*m) := by
  rw [le_div_iff₀ (sub_pos.mpr hd)]
  nlinarith only [hj, hs, mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hn),
      mul_nonneg (sub_nonneg.mpr hm) hs]

theorem layer_vote {x y z N β : ℝ} (hN : 0 < N) (hb : β ≤ 1/16)
    (hx : x ≤ β*N) (hy : y ≤ β*N) (hz : z ≤ N/4) :
    x+y+z < N/2 := by
  linarith only [hx, hy, hz, hN, mul_le_mul_of_nonneg_right hb hN.le]

theorem layer_average {x y β δ : ℝ} (hb : β ≤ δ/8) (hd : 0 ≤ δ)
    (hx : x ≤ 2*β) (hy : y ≤ δ/2) :
    1-δ ≤ 1-x-y := by linarith

theorem anchor_weight {ι : Type*} (s : Finset ι)
    (p err : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ p i)
    (h1 : ∑ i ∈ s, p i = 1) {a : ℝ} (he : ∑ i ∈ s, p i*err i ≤ a) :
    ∃ i ∈ s, err i ≤ a := by
  by_contra! hn
  have hex : ∃ i ∈ s, p i ≠ 0 := by
    by_contra! hc
    have hz := Finset.sum_eq_zero hc
    linarith
  obtain ⟨i, hi, hne⟩ := hex
  have hlt : ∑ j ∈ s, p j*a < ∑ j ∈ s, p j*err j := by
    apply Finset.sum_lt_sum
    · intro j hj
      exact mul_le_mul_of_nonneg_left (hn j hj).le (h j hj)
    · exact ⟨i,hi,mul_lt_mul_of_pos_left (hn i hi) (lt_of_le_of_ne (h i hi) (Ne.symm hne))⟩
  rw [← Finset.sum_mul, h1, one_mul] at hlt
  exact (not_lt_of_ge he) hlt

theorem path_error (x y : ℝ) : (x-y)^2 = x^2 - 2*x*y + y^2 := by ring

theorem linear_recovery {a x e : ℝ} (ha : 0 < a) (h : a*x ≤ e*x+e)
    (hx : 0 ≤ x) (he : e ≤ a/2) : x ≤ 2*e/a := by
  rw [le_div_iff₀ ha]
  linarith only [h, mul_le_mul_of_nonneg_right he hx]

theorem mass_after_tilt {c p q x z : ℝ} (hc : 0 < c)
    (hp : 0 ≤ p) (hz : 0 < z)
    (h1 : q*z ≤ c*x*p) (h2 : x ≤ c*z) : q ≤ c^2*p := by
  apply (mul_le_mul_iff_left₀ hz).mp
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc.le hp)
  linarith only [h1,h3]

theorem opposite_tilts {ι : Type*} [Fintype ι] (flip : Equiv.Perm ι)
    (p w v f : ι → ℝ) (hp : ∀ i, p (flip i) = p i)
    (hw : ∀ i, v (flip i) = w i) (hf : ∀ i, f (flip i) = -f i) :
    (∑ i, p i*v i*f i)/(∑ i, p i*v i) =
      -((∑ i, p i*w i*f i)/(∑ i, p i*w i)) := by
  have e := Equiv.sum_comp flip (fun i => p i*v i*f i)
  have h := Equiv.sum_comp flip (fun i => p i*v i)
  simp only [hp, hw, hf, mul_neg, Finset.sum_neg_distrib] at e h
  rw [← e, ← h, neg_div]

/-- Parameterize a semicircle by the unit interval. -/
theorem signed_zero (g : ℝ → ℝ) (hc : ContinuousOn g (Set.Icc 0 1))
    (hg : g 1 = -g 0) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, g u = 0 := by
  rcases le_total (g 0) 0 with h | h
  · exact intermediate_value_Icc zero_le_one hc
      (show (0:ℝ) ∈ Set.Icc (g 0) (g 1) from ⟨h,by linarith⟩)
  · exact intermediate_value_Icc' zero_le_one hc
      (show (0:ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨by linarith,h⟩)

theorem centered_rounding {ι : Type*} (s : Finset ι) (p f R : ι → ℝ)
    (r : ℝ) (hf : ∑ i ∈ s, p i*f i = 0) :
    ∑ i ∈ s, p i*f i*R i = ∑ i ∈ s, p i*f i*(R i-r) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hf, zero_mul, sub_zero]

theorem cosine_score {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    (1+x/2)/(2+x) - (1-x/2)/(2-x) = 0 := by
  have l : 0 < 2+x := by linarith
  have u : 0 < 2-x := by linarith
  field_simp
  ring

theorem cap_curvature {x a : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1)
    (ha : 0 ≤ a) : a/9 ≤ a/(2+x)^2 ∧ a/(2+x)^2 ≤ a := by
  have h : 0 < 2+x := by linarith
  have l : 1 ≤ (2+x)^2 := by nlinarith
  have u : (2+x)^2 ≤ 9 := by nlinarith
  constructor
  · exact div_le_div_of_nonneg_left ha (pow_pos h 2) u
  · rw [div_le_iff₀ (pow_pos h 2)]
    linarith only [mul_le_mul_of_nonneg_left l ha]

theorem projection_loss {v m w e δ : ℝ} (hv : (1-δ)^2 ≤ v)
    (he : e ≤ δ^2) (hw : v-m-e ≤ w) :
    1-2*δ-m ≤ w := by nlinarith only [hv,he,hw]

theorem area_cost {t α η : ℝ} (ht : 0 < t) (ha : 0 < α)
    (he : 0 < η) :
    (1-η)*α/t * (t*(1+η/2)) < α := by
  field_simp
  nlinarith only [he, sq_nonneg η]

theorem coefficient (δ η : ℝ) (hd : 0 ≤ δ) (he : 0 ≤ η) :
    1-η-2*δ ≤ (1-η)*(1-2*δ) := by nlinarith

theorem one_coordinate {x : ℝ} (h : |x| ≤ 2) : x^2 ≤ 2*|x| := by
  have hh := mul_le_mul_of_nonneg_right h (abs_nonneg x)
  rwa [← sq, sq_abs] at hh

theorem same_record_constants :
    (1-1/2:ℝ)*132/2 = 33 ∧ (4:ℝ)*16*2 = 128 ∧
    (4:ℤ)-219+132 = -83 ∧ (4:ℤ)-219+40 = -175 := by norm_num

end UnifiedTheory.Audit.WilsonOrbitPatch
