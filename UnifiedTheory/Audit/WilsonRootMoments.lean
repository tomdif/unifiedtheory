/-
Finite algebra in WILSON_ROOT_MOMENTS.md and WILSON_TUBE_POWER.md.
This file proves an arbitrary-order cancellation and compares the kernels
for a positive real measure. Complex continuation, the measure formula,
the pressure bounds and the Wilson spectral hypotheses remain analytic inputs.
-/
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Div

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonRootMoments

/-- Divided difference at the points in the list and one evaluation point.
The recursion consumes a fixed point in the list at each step. -/
def diff : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | y :: l, f, x => diff l (fun t => (f t - f y) / (t-y)) x

theorem diff_congr {l : List ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (h : ∀ t ∈ x :: l, f t = g t) : diff l f x = diff l g x := by
  induction l generalizing f g with
  | nil => exact h x (by simp)
  | cons y l ih =>
    simp only [diff]
    apply ih
    intro t ht
    rw [h y (by simp), h t (by simp at ht ⊢; tauto)]

theorem diff_add (l : List ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    diff l (fun t => f t + g t) x = diff l f x + diff l g x := by
  induction l generalizing f g with
  | nil => rfl
  | cons y l ih =>
    simp only [diff]
    rw [← ih]
    apply diff_congr
    intro t _
    ring

theorem diff_zero (l : List ℝ) (x : ℝ) : diff l (fun _ => 0) x = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih => simpa [diff] using ih

open Polynomial in
theorem poly_difference (p : ℝ[X]) {t y : ℝ} (ht : t ≠ y) :
    (p.eval t - p.eval y) / (t-y) = (p /ₘ (X-C y)).eval t := by
  have h := modByMonic_add_div p (monic_X_sub_C y)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  have hh := congrArg (fun q : ℝ[X] => q.eval t) h
  simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X] at hh
  rw [div_eq_iff (sub_ne_zero.mpr ht)]
  linarith

open Polynomial in
/-- Every list length, including the fixed large odd orders in the proof. -/
theorem polynomial_cancellation {l : List ℝ} {x : ℝ} (p : ℝ[X])
    (hd : (x :: l).Nodup) (hp : p.natDegree < l.length) :
    diff l (fun t => p.eval t) x = 0 := by
  induction l generalizing p with
  | nil => simp at hp
  | cons y l ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd
    simp only [List.length_cons] at hp
    simp only [diff]
    by_cases hz : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hz]
      simp [diff_zero]
    · refine (diff_congr (g := fun t => (p /ₘ (X-C y)).eval t) ?_).trans ?_
      · intro t ht
        apply poly_difference
        intro h
        subst t
        simp at ht
        rcases ht with h|h
        · exact hd.1.1 h.symm
        · exact hd.2.1 h
      · apply ih
        · exact List.nodup_cons.mpr ⟨hd.1.2, hd.2.2⟩
        · rw [natDegree_divByMonic p (monic_X_sub_C y), natDegree_X_sub_C]
          omega

/-- A scalar coefficient is retained for the induction. -/
theorem cauchy_difference {l : List ℝ} {x ξ : ℝ} (a : ℝ)
    (hd : (x :: l).Nodup) (hne : ∀ t ∈ x :: l, ξ ≠ t) :
    diff l (fun t => a/(ξ-t)) x =
      a / ((ξ-x) * (l.map (fun t => ξ-t)).prod) := by
  induction l generalizing a with
  | nil => simp [diff]
  | cons y l ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd
    have hy : ξ ≠ y := hne y (by simp)
    have h' : ∀ t ∈ x :: l, ξ ≠ t := by
      intro t ht
      exact hne t (by simp at ht ⊢; tauto)
    simp only [diff, List.map_cons, List.prod_cons]
    refine (diff_congr (g := fun t => (a/(ξ-y))/(ξ-t)) ?_).trans ?_
    · intro t ht
      have hty : t ≠ y := by
        intro h
        subst t
        simp at ht
        rcases ht with h|h
        · exact hd.1.1 h.symm
        · exact hd.2.1 h
      have h1 := sub_ne_zero.mpr (h' t ht)
      have h2 := sub_ne_zero.mpr hy
      have h3 := sub_ne_zero.mpr hty
      field_simp
      ring
    · rw [ih _ (List.nodup_cons.mpr ⟨hd.1.2, hd.2.2⟩) h']
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem right_product {l : List ℝ} {ξ : ℝ} (ha : ∀ t ∈ l, t < ξ) :
    0 < (l.map (fun t => ξ-t)).prod := by
  apply List.prod_pos
  intro a h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  exact sub_pos.mpr (ha t ht)

theorem left_product {l : List ℝ} {ξ : ℝ}
    (ho : Odd l.length) (ha : ∀ t ∈ l, ξ < t) :
    (l.map (fun t => ξ-t)).prod < 0 := by
  have hp : 0 < (l.map (fun t => t-ξ)).prod := by
    apply List.prod_pos
    intro a h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    exact sub_pos.mpr (ha t ht)
  have h := List.prod_map_neg (l.map (fun t => t-ξ))
  rw [List.length_map, ho.neg_one_pow, neg_one_mul] at h
  simp only [List.map_map, Function.comp_def, neg_sub] at h
  rw [h]
  exact neg_neg_of_pos hp

/-- On the left ray both denominators are positive, because the common
product has odd length. The loss is controlled by the node ratio. -/
theorem left_kernel {u v ξ k : ℝ} (hξ : ξ ≤ 0) (hu : 0 < u)
    (hv : u ≤ v) (hk : k < 0) :
    0 ≤ 1/((ξ-u)*k) ∧
      1/((ξ-u)*k) ≤ v/u * (1/((ξ-v)*k)) := by
  have ha := mul_pos_of_neg_of_neg (by linarith : ξ-u < 0) hk
  have hb := mul_pos_of_neg_of_neg (by linarith : ξ-v < 0) hk
  refine ⟨(one_div_pos.mpr ha).le, ?_⟩
  rw [div_mul_div_comm, div_le_div_iff₀ ha (mul_pos hu hb)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (mul_nonneg_of_nonpos_of_nonpos hξ hk.le)]

theorem right_kernel {u v ξ k : ℝ} (hu : 0 < u)
    (hv : u ≤ v) (hξ : v < ξ) (hk : 0 < k) :
    0 ≤ 1/((ξ-u)*k) ∧
      1/((ξ-u)*k) ≤ v/u * (1/((ξ-v)*k)) := by
  have ha := mul_pos (sub_pos.mpr (hv.trans_lt hξ)) hk
  have hb := mul_pos (sub_pos.mpr hξ) hk
  refine ⟨(one_div_pos.mpr ha).le, ?_⟩
  calc 1/((ξ-u)*k) ≤ 1/((ξ-v)*k) :=
         one_div_le_one_div_of_le hb (mul_le_mul_of_nonneg_right (by linarith) hk.le)
    _ ≤ _ := le_mul_of_one_le_left (one_div_pos.mpr hb).le ((one_le_div hu).mpr hv)

/-- The pointwise odd-order comparison used before integration in (6). -/
theorem kernel_comparison {l : List ℝ} {u v ξ : ℝ}
    (ho : Odd l.length) (hu : 0 < u) (hv : u ≤ v)
    (hL : (u :: l).Nodup) (hR : (v :: l).Nodup)
    (hx : (ξ ≤ 0 ∧ ∀ t ∈ l, 0 < t) ∨ (v < ξ ∧ ∀ t ∈ l, t < ξ)) :
    0 ≤ diff l (fun t => 1/(ξ-t)) u ∧
      diff l (fun t => 1/(ξ-t)) u ≤ v/u * diff l (fun t => 1/(ξ-t)) v := by
  have hne : ∀ t ∈ l, ξ ≠ t := by
    intro t ht
    rcases hx with ⟨hzero, h⟩|⟨_,h⟩
    · exact (hzero.trans_lt (h t ht)).ne
    · exact (h t ht).ne'
  have hnex : ∀ x : ℝ, u ≤ x → x ≤ v → ∀ t ∈ x :: l, ξ ≠ t := by
    intro x h1 h2 t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · rcases hx with ⟨hzero,_⟩|⟨hbig,_⟩
      · exact (hzero.trans_lt (hu.trans_le h1)).ne
      · exact (h2.trans_lt hbig).ne'
    · exact hne t ht
  rw [cauchy_difference _ hL (hnex u le_rfl hv),
    cauchy_difference _ hR (hnex v hv le_rfl)]
  rcases hx with ⟨hzero,h⟩|⟨hbig,h⟩
  · exact left_kernel hzero hu hv (left_product ho (fun t ht => hzero.trans_lt (h t ht)))
  · exact right_kernel hu hv hbig (right_product h)


theorem transition_floor {M R eps h Z : ℝ} (hm : 0 < M)
    (hr : 0 < R) (he : 0 < eps)
    (hv : eps - M*(R*(eps/(2*M*R))) ≤ h)
    (hz : (eps/(2*M*R))*h ≤ Z) : eps^2 ≤ 4*M*R*Z := by
  have heq : M*(R*(eps/(2*M*R))) = eps/2 := by field_simp
  have h1 := mul_le_mul_of_nonneg_left (show eps/2 ≤ h by linarith)
    (by positivity : 0 ≤ eps/(2*M*R))
  have h2 := h1.trans hz
  field_simp at h2
  linarith

/-- Young's inequality in the form used to absorb the deformation error. -/
theorem absorb_error {z c δ u : ℝ} (hz : 0 ≤ z) (h : z ≤ u + c*δ*Real.sqrt z) :
    z ≤ 2*u + (c*δ)^2 := by
  nlinarith [sq_nonneg (Real.sqrt z - c*δ), Real.sq_sqrt hz]

theorem sector_exponent {ν p : ℝ}
    (h : p*(1/5+ν/2) < 1/10+ν/2) :
    0 < (1/10+ν/2)*(1-p)-p/10 := by linarith

theorem large_drift (ν : ℝ) :
    1 + 3*(1/10+ν/2) - 2*(13/20+ν) = -ν/2 := by ring

theorem local_drift (ν : ℝ) :
    1 - 3/10 + 2*(ν/4) - 2*(13/20+ν) = -3/5-3*ν/2 := by ring

theorem deformation_gain {ν : ℝ} (h : 0 < ν) :
    (3/2)*(-3/5-3*ν/2) < -(1-1/10) := by linarith

theorem tail_gain {ν n : ℝ} (h : 0 < ν) (hn : 1 < (n-1)*ν/4) :
    (-3/5-3*ν/2)+(1-n)*ν/4 < -(1-1/10) := by linarith

theorem pressure_power {k : ℝ} (h : k < 46/13) :
    (k-2)*(13/20) < 1 := by linarith

theorem gap_power {a : ℝ} (ha : 0 ≤ a) (h : a < 10/23) :
    2 ≤ 2/(1-a) ∧ 2/(1-a) < 46/13 := by
  have h1 : 0 < 1-a := by linarith
  rw [le_div_iff₀ h1, div_lt_iff₀ h1]
  constructor <;> linarith

theorem three_sevenths : (3:ℝ)/7 < 10/23 ∧
    2/(1-(3:ℝ)/7) = 7/2 ∧ ((7:ℝ)/2-2)*(13/20+1/100) < 1 := by
  norm_num

end UnifiedTheory.Audit.WilsonRootMoments
