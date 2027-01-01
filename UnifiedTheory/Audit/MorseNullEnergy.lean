/-
MORSE_NULL_ENERGY.md.  The Ricci formula, reduction to ray data,
four-volume estimates and handle input are external to this audit.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.MorseNullEnergy
open Set

/-- Select the time axis and the least steep transverse axis of opposite sign.
No ordering of the eigenvalues is assumed. -/
theorem axis_choice (s : Fin 4 → ℝ) (hz : ∀ i, s i ≠ 0)
    (hn : ∃ i, s i < 0) (hp : ∃ i, 0 < s i) :
    ∃ i j, i ≠ j ∧ s j / s i ≤ -1 ∧
      ∀ k, 1 ≤ s k / s i ∨ s k / s i ≤ s j / s i := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun i => |s i|) Finset.univ_nonempty
  let v := fun j => s j / s i
  have habs (k) : 1 ≤ |v k| := by
    dsimp [v]
    rw [abs_div]
    exact (one_le_div (abs_pos.mpr (hz i))).mpr (hi k (Finset.mem_univ k))
  let U := Finset.univ.filter (fun k => v k < 0)
  have hu : U.Nonempty := by
    rcases lt_or_gt_of_ne (hz i) with ht | ht
    · obtain ⟨k,hk⟩ := hp
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, div_neg_of_pos_of_neg hk ht⟩⟩
    · obtain ⟨k,hk⟩ := hn
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, div_neg_of_neg_of_pos hk ht⟩⟩
  obtain ⟨j, hj, hm⟩ := U.exists_max_image v hu
  have hneg : v j < 0 := (Finset.mem_filter.mp hj).2
  refine ⟨i, j, ?_, ?_, ?_⟩
  · rintro rfl
    norm_num [v, hz] at hneg
  · have h := habs j
    rw [abs_of_neg hneg] at h
    change v j ≤ -1
    linarith
  · intro k
    rcases lt_or_ge (v k) 0 with hk | hk
    · exact Or.inr (hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
    · exact Or.inl ((abs_of_nonneg hk) ▸ habs k : 1 ≤ v k)

def Q (b d : ℝ) := b * d + b - d^2 + d
def sectionTerm (C b d : ℝ) := -b^2 + Q b d + (Q b d + 2) / C

theorem section_bound {C b d : ℝ} (hc : 0 < C) (hb : b ≤ -1)
    (hd : 1 ≤ d ∨ d ≤ b) : sectionTerm C b d ≤ -3 := by
  have hq : Q b d ≤ -2 := by
    unfold Q
    rcases hd with h | h
    · nlinarith only [h, hb, sq_nonneg (d-1),
        mul_nonpos_of_nonpos_of_nonneg (show b+1 ≤ 0 by linarith) (show 0 ≤ d by linarith)]
    · nlinarith only [h, hb, mul_nonpos_of_nonpos_of_nonneg
        (show d ≤ 0 by linarith) (show 0 ≤ b-d by linarith)]
  have ht := div_nonpos_of_nonpos_of_nonneg (show Q b d + 2 ≤ 0 by linarith) hc.le
  unfold sectionTerm
  nlinarith only [hq, ht, hb, sq_nonneg (b+1)]

theorem axis_sum {C b d e : ℝ} (hc : 0 < C) (hb : b ≤ -1)
    (hd : 1 ≤ d ∨ d ≤ b) (he : 1 ≤ e ∨ e ≤ b) :
    sectionTerm C b d + sectionTerm C b e ≤ -6 := by
  linarith only [section_bound hc hb hd, section_bound hc hb he]

theorem equal_magnitudes (C : ℝ) (d : ℝ) (hd : d = 1 ∨ d = -1) :
    sectionTerm C (-1) d = -3 := by
  rcases hd with rfl | rfl <;> norm_num [sectionTerm, Q]

theorem einstein_residual {kappa t r : ℝ} (hk : 0 < kappa) (ht : 0 ≤ t) (hr : r < 0) :
    r - kappa * t ≤ r ∧ r ≠ kappa * t :=
  ⟨sub_le_self _ (mul_nonneg hk.le ht), ne_of_lt (lt_of_lt_of_le hr (mul_nonneg hk.le ht))⟩

/-- The static ansatz solves the trace-reversed scalar components in 16πG=1 units. -/
theorem static_components (L q : ℝ) :
    (0 = -L + q^2/2 ∧ 2 = L) ↔ (L = 2 ∧ (q = 2 ∨ q = -2)) := by
  constructor
  · rintro ⟨h, rfl⟩
    have hp : (q-2)*(q+2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with hp | hp
    · exact ⟨rfl, Or.inl (by linarith)⟩
    · exact ⟨rfl, Or.inr (by linarith)⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num


/-- One-dimensional maximum principle. If (a² z')' is nonnegative,
z has no value strictly above both endpoints. -/
theorem ray_max {l t r : ℝ} {z F a : ℝ → ℝ} (lt : l < t) (tr : t < r)
    (zc : ContinuousOn z (Icc l r))
    (ap : ∀ x ∈ Ioo l r, 0 < a x)
    (zd : ∀ x ∈ Ioo l r, HasDerivAt z (F x / a x^2) x)
    (fm : MonotoneOn F (Ioo l r)) :
    z t ≤ max (z l) (z r) := by
  by_contra! h
  obtain ⟨u, hu, eu⟩ := exists_hasDerivAt_eq_slope z (fun x => F x / a x^2) lt
    (zc.mono (Icc_subset_Icc le_rfl tr.le))
    (fun x hx => zd x ⟨hx.1, hx.2.trans tr⟩)
  obtain ⟨v, hv, ev⟩ := exists_hasDerivAt_eq_slope z (fun x => F x / a x^2) tr
    (zc.mono (Icc_subset_Icc lt.le le_rfl))
    (fun x hx => zd x ⟨lt.trans hx.1, hx.2⟩)
  have lu : u ∈ Ioo l r := ⟨hu.1,hu.2.trans tr⟩
  have rv : v ∈ Ioo l r := ⟨lt.trans hv.1,hv.2⟩
  have um : 0 < F u := by
    have H := div_pos (sub_pos.mpr (lt_of_le_of_lt (le_max_left _ _) h)) (sub_pos.mpr lt)
    rw [← eu] at H
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos (ap u lu))).mp H
  have vm : F v < 0 := by
    have H := div_neg_of_neg_of_pos
      (sub_neg.mpr (lt_of_le_of_lt (le_max_right _ _) h)) (sub_pos.mpr tr)
    rw [← ev] at H
    exact lt_of_not_ge (fun hh => (not_le_of_gt H) (div_nonneg hh (sq_nonneg _)))
  exact (not_lt_of_ge (fm lu rv (hu.2.trans hv.1).le)) (vm.trans um)

/-- a = sqrt(transverse area density), w = inverse conformal factor.
The final argument is obtained from null convergence and nonnegative shear squared.
No condition on the missing point is imposed. -/
theorem focusing {l t r : ℝ} (lt : l < t) (tr : t < r)
    (a w da dw dda ddw : ℝ → ℝ)
    (ap : ∀ x ∈ Icc l r, 0 < a x)
    (ha : ∀ x ∈ Icc l r, HasDerivAt a (da x) x)
    (hw : ∀ x ∈ Icc l r, HasDerivAt w (dw x) x)
    (ha2 : ∀ x ∈ Icc l r, HasDerivAt da (dda x) x)
    (hw2 : ∀ x ∈ Icc l r, HasDerivAt dw (ddw x) x)
    (hn : ∀ x ∈ Ioo l r, 0 ≤ a x * ddw x - w x * dda x) :
    w t / a t ≤ max (w l / a l) (w r / a r) := by
  let F := fun x => dw x * a x - w x * da x
  have df (x) (hx : x ∈ Icc l r) :
      HasDerivAt F (a x * ddw x - w x * dda x) x := by
    convert ((hw2 x hx).mul (ha x hx)).sub ((hw x hx).mul (ha2 x hx)) using 1
    ring
  have hfm : MonotoneOn F (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
    · exact fun x hx => (df x hx).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x hx => (df x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(df x (Ioo_subset_Icc_self hx)).deriv]
      exact hn x hx
  apply ray_max (z := w / a) (a := a) (F := F) lt tr
  · exact fun x hx => ((hw x hx).div (ha x hx) (ap x hx).ne').continuousAt.continuousWithinAt
  · exact fun x hx => ap x (Ioo_subset_Icc_self hx)
  · intro x hx
    have hi := Ioo_subset_Icc_self hx
    exact (hw x hi).div (ha x hi) (ap x hi).ne'
  · exact hfm.mono Ioo_subset_Icc_self

/-- Pointwise bound before integration over a thin bundle of rays. -/
theorem density_cost {a u m W : ℝ} (hu : 0 < u) (hm : 0 < m)
    (hs : m ≤ W * a) (hB : a^2 ≤ u) :
    m^4 / u ≤ W^4 * a^2 := by
  have h := pow_le_pow_left₀ hm.le hs 4
  apply (div_le_iff₀ hu).mpr
  calc
    m^4 ≤ (W*a)^4 := h
    _ = W^4 * a^2 * a^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)

/-- A finite budget cannot pay a fixed strictly positive cost on arbitrarily many shells. -/
theorem finite_shell_budget (B c : ℝ) (hc : 0 < c) :
    ∃ n : ℕ, B < n * c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (B / c)
  exact ⟨n,(div_lt_iff₀ hc).mp hn⟩

/-- The angular polynomial in the four centered eigenvalues. -/
def quartic (a b d e : ℝ) :=
  26/45 * (a^2+b^2+d^2+e^2)^2 + 8/15 * (a^4+b^4+d^4+e^4)

theorem fourth_tangent (x y : ℝ) : y^4 + 4*y^3*(x-y) ≤ x^4 := by
  have h : 0 ≤ (x-y)^2 * ((x+y)^2 + 2*y^2) := by positivity
  linarith only [h]

/-- Average the last three centered eigenvalues. -/
theorem equalize_three (a b d e y : ℝ) (hy : b + d + e = 3*y) :
    quartic a y y y ≤ quartic a b d e := by
  have h2 : a^2+y^2+y^2+y^2 ≤ a^2+b^2+d^2+e^2 := by
    linarith only [congrArg (fun z => y*z) hy, sq_nonneg (b-y), sq_nonneg (d-y), sq_nonneg (e-y)]
  have h4 : a^4+y^4+y^4+y^4 ≤ a^4+b^4+d^4+e^4 := by
    linarith only [congrArg (fun z => y^3*z) hy, fourth_tangent b y,
      fourth_tangent d y, fourth_tangent e y]
  unfold quartic
  linarith only [pow_le_pow_left₀ (by positivity) h2 2, h4]

theorem three_product {b d e : ℝ} (hb : 0 < b) (hd : 0 < d) (he : 0 < e) :
    b*d*e ≤ ((b+d+e)/3)^3 := by
  have h : 0 ≤ (b-d)^2*(b+d+7*e)+(d-e)^2*(d+e+7*b)+(e-b)^2*(e+b+7*d) := by positivity
  linarith only [h]

/-- The angular cost divided by the absolute determinant at index one.
Sign reversal gives the same statement at index three. -/
theorem odd_index_cost {x b d e : ℝ} (hx : 0 < x) (hb : 0 < b)
    (hd : 0 < d) (he : 0 < e) :
    let m := (-x+b+d+e)/4
    128/27 ≤ quartic (-x-m) (b-m) (d-m) (e-m) / (x*(b*d*e)) := by
  intro m
  let y := (b+d+e)/3
  have hy : 0 < y := by unfold y; positivity
  have h1 : 0 ≤ (3*x-y)^2*(3*x^2+14*x*y+27*y^2) := by positivity
  have hprod : b*d*e ≤ y^3 := three_product hb hd he
  have h2 : quartic (-x-m) (y-m) (y-m) (y-m) = (x+y)^4/2 := by
    unfold quartic m y
    ring
  apply (le_div_iff₀ (by positivity : 0 < x*(b*d*e))).mpr
  calc
    _ ≤ 128/27*(x*y^3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hx.le)
      (by norm_num)
    _ ≤ (x+y)^4/2 := by linarith only [h1]
    _ = _ := h2.symm
    _ ≤ _ := equalize_three _ _ _ _ _ (by unfold y; ring)

theorem two_index_cost {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    512/45 ≤ (32/45*(x+y)^4)/(x^2*y^2) := by
  apply (le_div_iff₀ (by positivity : 0 < x^2*y^2)).mpr
  have h : 0 ≤ (x-y)^2*(x^2+6*x*y+y^2) := by positivity
  linarith only [h]

theorem cone_width_floor {c : ℝ} (hc : 0 < c) :
    16/(3*Real.sqrt 3) ≤ (1+c^2)^2/c^3 := by
  have h : 0 ≤ (c^2-3)^2*(27*c^4+14*c^2+3) := by positivity
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hw : (16*c^3)^2 ≤ ((1+c^2)^2*(3*Real.sqrt 3))^2 := by
    rw [mul_pow ((1+c^2)^2), mul_pow (3:ℝ), h3]
    linarith only [h]
  apply (div_le_div_iff₀ (by positivity : 0 < 3*Real.sqrt 3) (by positivity : 0 < c^3)).mpr
  exact le_of_sq_le_sq hw (by positivity)

theorem two_product {a b : ℝ} : a*b ≤ ((a+b)/2)^2 := by
  linarith only [sq_nonneg (a-b)]

theorem equalize_two (a b d e : ℝ) :
    quartic ((a+b)/2) ((a+b)/2) d e ≤ quartic a b d e := by
  have h2 : ((a+b)/2)^2+((a+b)/2)^2+d^2+e^2 ≤ a^2+b^2+d^2+e^2 := by
    linarith only [sq_nonneg (a-b)]
  have h4 : ((a+b)/2)^4+((a+b)/2)^4+d^4+e^4 ≤ a^4+b^4+d^4+e^4 := by
    linarith only [fourth_tangent a ((a+b)/2), fourth_tangent b ((a+b)/2)]
  unfold quartic
  linarith only [pow_le_pow_left₀ (by positivity) h2 2, h4]

theorem middle_cost {a b d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e) :
    let m := (-a-b+d+e)/4
    512/45 ≤ quartic (-a-m) (-b-m) (d-m) (e-m) / (a*b*(d*e)) := by
  intro m
  let x := (a+b)/2
  let y := (d+e)/2
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hp : a*b*(d*e) ≤ x^2*y^2 :=
    mul_le_mul two_product two_product (by positivity) (by positivity)
  have hq := equalize_two (-a-m) (-b-m) (d-m) (e-m)
  have hr := equalize_two (d-m) (e-m) ((-a-m+(-b-m))/2) ((-a-m+(-b-m))/2)
  apply (le_div_iff₀ (by positivity : 0 < a*b*(d*e))).mpr
  calc
    _ ≤ 512/45*(x^2*y^2) := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ ≤ 32/45*(x+y)^4 := (le_div_iff₀ (by positivity : 0 < x^2*y^2)).mp (two_index_cost hx hy)
    _ = quartic ((d-m+(e-m))/2) ((d-m+(e-m))/2) ((-a-m+(-b-m))/2) ((-a-m+(-b-m))/2) := by
      unfold quartic m x y
      ring
    _ ≤ _ := hr
    _ = quartic ((-a-m+(-b-m))/2) ((-a-m+(-b-m))/2) (d-m) (e-m) := by
      unfold quartic
      ring
    _ ≤ _ := hq

/-- The handle-reduction facts are hypotheses. Counts exclude the two caps. -/
theorem forced_counts (n₀ n₁ n₂ n₃ n₄ : ℕ)
    (hχ : n₀ + n₂ + n₄ = n₁ + n₃)
    (hin : n₀ + 1 ≤ n₁) (hout : n₄ + 1 ≤ n₃) :
    2 ≤ n₂ ∧ 2 ≤ n₁ + n₃ := by
  constructor <;> omega

theorem handle_cost {k₁ k₂ : ℝ} (hp : 0 < k₁) (hq : 0 < k₂)
    (n₀ n₁ n₂ n₃ n₄ : ℕ) (hχ : n₀ + n₂ + n₄ = n₁ + n₃)
    (hin : n₀ + 1 ≤ n₁) (hout : n₄ + 1 ≤ n₃) :
    2 * (k₁ + k₂) ≤ (↑n₁ + ↑n₃) * k₁ + ↑n₂ * k₂ := by
  obtain ⟨h₂,h₁⟩ := forced_counts n₀ n₁ n₂ n₃ n₄ hχ hin hout
  have h2 : (2 : ℝ) ≤ ↑n₂ := by exact_mod_cast h₂
  have h1 : (2 : ℝ) ≤ ↑n₁ + ↑n₃ := by exact_mod_cast h₁
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hp.le) (mul_le_mul_of_nonneg_right h2 hq.le)

end UnifiedTheory.Audit.MorseNullEnergy
