/-
Scalar estimates for WILSON_STAR_GAP.md. The Wilson conditional-law
bounds, comparison graph and assignment of the column weights are inputs.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonStarGap

def loss (B : ℝ) : ℝ := 25 * B ^ 4 / (12 * (8 + 16 * B ^ 2))

def centerFactor (q : ℕ) (d : ℝ) : ℝ := 1 / (1 - (q : ℝ) * d / 4)

def penalty (B : ℝ) : ℝ := (B / 4) ^ 2 - loss B / 4

section Variance

variable {q : ℕ} {d B A V : ℝ}

theorem loss_nonneg (B : ℝ) : 0 ≤ loss B := by
  unfold loss
  positivity

theorem loss_small (hB : 0 ≤ B) (hcap : B ≤ 421 / 1000) : loss B ≤ 1 / 100 := by
  unfold loss
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [pow_le_pow_left₀ hB hcap 4, sq_nonneg B]

theorem six_leaves (hq : q ≤ 6) (hd : 0 ≤ d) (hc : d ≤ 1 / 100) :
    0 ≤ (q : ℝ) * d ∧ (q : ℝ) * d < 1 := by
  have hq' : (q : ℝ) ≤ 6 := by exact_mod_cast hq
  exact ⟨by positivity, (mul_le_mul hq' hc hd (by norm_num)).trans_lt (by norm_num)⟩

theorem denominator_pos (hA : 0 ≤ A) (h : 0 ≤ (q : ℝ) * d)
    (hs : (q : ℝ) * d < 1) : 0 < 1 - (q : ℝ) * d * (1 - 3 * A) := by
  linarith only [hs, mul_nonneg h hA]

theorem centerFactor_pos (hs : (q : ℝ) * d < 1) : 0 < centerFactor q d :=
  div_pos (by norm_num) (by linarith)

theorem variance_feedback (hA : 0 ≤ A) (h : 0 ≤ (q : ℝ) * d)
    (hs : (q : ℝ) * d < 1) (hv : V ≤ A + (q : ℝ) * d * (1 - 3 * A) * V) :
    V ≤ A / (1 - (q : ℝ) * d * (1 - 3 * A)) := by
  rw [le_div_iff₀ (denominator_pos hA h hs)]
  linarith only [hv]

/-- The comparison reduces to (1 - q*d) * (1/4 - A) ≥ 0. -/
theorem variance_cap (hA : 0 ≤ A) (ha : A ≤ 1 / 4) (h : 0 ≤ (q : ℝ) * d)
    (hs : (q : ℝ) * d < 1) :
    A / (1 - (q : ℝ) * d * (1 - 3 * A)) ≤ (1 / 4) / (1 - (q : ℝ) * d / 4) := by
  rw [div_le_div_iff₀ (denominator_pos hA h hs) (by linarith)]
  linarith only [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr ha)]

theorem center_variance (hA : 0 ≤ A) (ha : A ≤ 1 / 4) (hq : q ≤ 6)
    (hd : 0 ≤ d) (hc : d ≤ 1 / 100)
    (hv : V ≤ A + (q : ℝ) * d * (1 - 3 * A) * V) :
    V ≤ centerFactor q d / 4 := by
  obtain ⟨h, hs⟩ := six_leaves hq hd hc
  refine (variance_feedback hA h hs hv).trans ((variance_cap hA ha h hs).trans_eq ?_)
  unfold centerFactor
  ring

/-- Cauchy-Schwarz on variances. Equal upper bounds are a special case. -/
theorem covariance_product {C X Y a b : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ha : X ≤ a) (hb : Y ≤ b) (hcs : C ^ 2 ≤ X * Y) :
    |C| ≤ Real.sqrt (a * b) :=
  (Real.le_sqrt (abs_nonneg _) (mul_nonneg (hx.trans ha) (hy.trans hb))).mpr
    (by rw [sq_abs]; exact hcs.trans (mul_le_mul ha hb hy (hx.trans ha)))

theorem covariance_cap {C X Y M : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ha : X ≤ M) (hb : Y ≤ M) (hcs : C ^ 2 ≤ X * Y) : |C| ≤ M := by
  apply (sq_le_sq₀ (abs_nonneg _) (hx.trans ha)).mp
  rw [sq_abs, sq M]
  exact hcs.trans (mul_le_mul ha hb hy (hx.trans ha))

end Variance

section Star

/-- Summation of the leaf equations includes the case q = 0. -/
theorem sum_leaves {q : ℕ} (v T : Fin q → ℝ) {g vc : ℝ}
    (hleaf : ∀ i, v i = g * (vc + T i)) :
    (∑ i, v i) = g * ((q : ℝ) * vc + ∑ i, T i) := by
  simp_rw [hleaf]
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Elimination of the center factor changes only the diagonal coefficient. -/
theorem star_equivalence {q : ℕ} (v T : Fin q → ℝ) {g d vc H : ℝ}
    (hs : (q : ℝ) * d < 1) (hleaf : ∀ i, v i = g * (vc + T i)) :
    vc = centerFactor q d * g * (H + g * ∑ i, T i) ↔
      (1 + (q : ℝ) * (g ^ 2 - d / 4)) * vc = g * (H + ∑ i, v i) := by
  have hden : 0 < 1 - (q : ℝ) * d / 4 := by linarith
  rw [centerFactor, one_div, mul_assoc, ← div_eq_inv_mul, eq_div_iff hden.ne',
    sum_leaves v T hleaf]
  constructor <;> intro h <;> linarith only [h]

theorem penalty_formula (B : ℝ) :
    penalty B = B ^ 2 * (24 + 23 * B ^ 2) / (48 * (8 + 16 * B ^ 2)) := by
  unfold penalty loss
  have hp : 0 < 8 + 16 * B ^ 2 := by positivity
  field_simp
  ring

theorem penalty_pos {B : ℝ} (hb : B ≠ 0) : 0 < penalty B := by
  rw [penalty_formula]
  positivity

theorem penalty_421 : 19 / 2000 < penalty (421 / 1000) := by
  norm_num [penalty, loss]

theorem center_421 {q : ℕ} (v T : Fin q → ℝ) {vc H : ℝ} (hq : q ≤ 6)
    (hleaf : ∀ i, v i = (421 / 4000 : ℝ) * (vc + T i)) :
    vc = centerFactor q (loss (421 / 1000)) * (421 / 4000) * (H + 421 / 4000 * ∑ i, T i) ↔
      (1 + (q : ℝ) * penalty (421 / 1000)) * vc = (421 / 4000) * (H + ∑ i, v i) := by
  have hs := (six_leaves hq (loss_nonneg (421 / 1000)) (loss_small (by norm_num) le_rfl)).2
  rw [star_equivalence v T hs hleaf]
  norm_num [penalty]

end Star

section Contraction

/-- Six entries with bounded changes of weight give the column bound. -/
theorem six_column {ι : Type*} (s : Finset ι) (w t : ι → ℝ) {g α w₀ : ℝ}
    (hcard : s.card ≤ 6) (hw : 0 ≤ w₀) (hg : 0 ≤ g)
    (hwt : ∀ i ∈ s, w i ≤ Real.exp α * w₀)
    (ht : ∀ i ∈ s, |t i| ≤ g) :
    (∑ i ∈ s, w i * |t i|) ≤ (6 * g * Real.exp α) * w₀ := by
  calc
    _ ≤ ∑ _i ∈ s, Real.exp α * w₀ * g := sum_le_sum fun i hi =>
      mul_le_mul (hwt i hi) (ht i hi) (abs_nonneg _) (by positivity)
    _ = (s.card : ℝ) * (Real.exp α * w₀ * g) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 6 * (Real.exp α * w₀ * g) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

theorem weighted_contraction {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (M : ι → ι → ℝ) (x : ι → ℝ) {r : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hcol : ∀ j ∈ s, (∑ i ∈ s, w i * |M i j|) ≤ r * w j) :
    (∑ i ∈ s, w i * |∑ j ∈ s, M i j * x j|) ≤ r * ∑ j ∈ s, w j * |x j| := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, w i * |M i j * x j| := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hw i hi)
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun j hj => ?_
      simp only [abs_mul, ← mul_assoc, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (hcol j hj) (abs_nonneg _)

/-- Geometric tail starting at degree N. -/
theorem geometric_tail {r : ℝ} (hr : 0 ≤ r) (hs : r < 1) (N : ℕ) :
    HasSum (fun j : ℕ => r ^ (N + j)) (r ^ N / (1 - r)) := by
  simp_rw [pow_add, div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one hr hs).mul_left _

theorem iterated_tail (a : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) (hs : r < 1)
    (ha : ∀ n, 0 ≤ a n) (hstep : ∀ n, a (n + 1) ≤ r * a n) (N : ℕ) :
    Summable (fun j => a (N + j)) ∧
      (∑' j, a (N + j)) ≤ a 0 * (r ^ N / (1 - r)) := by
  have hpow : ∀ n : ℕ, a n ≤ a 0 * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine (hstep n).trans ((mul_le_mul_of_nonneg_left ih hr).trans_eq ?_)
      ring
  have ht := (geometric_tail hr hs N).mul_left (a 0)
  have hsum := Summable.of_nonneg_of_le (fun j => ha (N + j)) (fun j => hpow (N + j)) ht.summable
  exact ⟨hsum, (hsum.tsum_le_tsum (fun j => hpow (N + j)) ht.summable).trans_eq ht.tsum_eq⟩

/-- One explicit range of exponential weights at and below B = 0.421. -/
theorem rate_421 {B α : ℝ} (hB : 0 ≤ B) (hc : B ≤ 421 / 1000) (hα : α ≤ 1 / 3) :
    0 ≤ 6 * (B / 4) * Real.exp α ∧ 6 * (B / 4) * Real.exp α < 1 := by
  have he := Real.add_one_le_exp (-α)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos α)] at he
  have hcap : Real.exp α ≤ 3 / 2 := by
    linarith only [he, mul_le_mul_of_nonneg_right hα (Real.exp_pos α).le]
  refine ⟨by positivity, ?_⟩
  have hg : 6 * (B / 4) ≤ 6 * ((421 / 1000 : ℝ) / 4) := by linarith
  exact (mul_le_mul hg hcap (Real.exp_pos α).le (by norm_num)).trans_lt (by norm_num)

/-- Bound the tail of the actual weighted column iterates. -/
theorem weighted_tail {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (M : ι → ι → ℝ) (x : ℕ → ι → ℝ) {r : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hcol : ∀ j ∈ s, (∑ i ∈ s, w i * |M i j|) ≤ r * w j)
    (hstep : ∀ n, ∀ i ∈ s, x (n + 1) i = ∑ j ∈ s, M i j * x n j)
    (hr : 0 ≤ r) (hs : r < 1) (N : ℕ) :
    (∑' k : ℕ, ∑ i ∈ s, w i * |x (N + k) i|) ≤
      (∑ i ∈ s, w i * |x 0 i|) * (r ^ N / (1 - r)) := by
  let a := fun n => ∑ i ∈ s, w i * |x n i|
  have ha : ∀ n, 0 ≤ a n :=
    fun n => sum_nonneg fun i hi => mul_nonneg (hw i hi) (abs_nonneg _)
  have h : ∀ n, a (n + 1) ≤ r * a n := by
    intro n
    refine le_of_eq_of_le ?_ (weighted_contraction s w M (x n) hw hcol)
    exact sum_congr rfl fun i hi => by rw [hstep n i hi]
  exact (iterated_tail a hr hs ha h N).2

end Contraction

section SharpLoss

def ratio (B : ℝ) : ℝ := 10 * B ^ 2 / (8 + 26 * B ^ 2)

def sharpLoss (B : ℝ) : ℝ :=
  25 * B ^ 4 / (12 * (8 + 26 * B ^ 2)) * (1 + ratio B / (3 * (1 - ratio B)))

def sharpPenalty (B : ℝ) : ℝ := (B / 4) ^ 2 - sharpLoss B / 4

theorem ratio_bounds (B : ℝ) : 0 ≤ ratio B ∧ ratio B < 1 := by
  unfold ratio
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  linarith only [sq_nonneg B]

theorem ratio_422 {B : ℝ} (hB : 0 ≤ B) (hc : B ≤ 422 / 1000) :
    ratio B ≤ 1 / 7 := by
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [pow_le_pow_left₀ hB hc 2]

/-- The correction removes a fraction 2 t / 3 of the previous loss. -/
theorem sharp_loss_factor (B : ℝ) : sharpLoss B = loss B * (1 - 2 * ratio B / 3) := by
  have hp : 0 < 8 + 26 * B ^ 2 := by positivity
  have hm : 0 < 8 + 16 * B ^ 2 := by positivity
  have hratio : 1 - ratio B = (8 + 16 * B ^ 2) / (8 + 26 * B ^ 2) := by
    unfold ratio
    field_simp
    ring
  unfold sharpLoss loss
  rw [hratio]
  unfold ratio
  field_simp
  ring

theorem sharp_loss_bounds (B : ℝ) : 0 ≤ sharpLoss B ∧ sharpLoss B ≤ loss B := by
  rw [sharp_loss_factor]
  obtain ⟨ht, hs⟩ := ratio_bounds B
  exact ⟨mul_nonneg (loss_nonneg B) (by linarith),
    mul_le_of_le_one_right (loss_nonneg B) (by linarith)⟩

theorem sharp_penalty_pos {B : ℝ} (hb : B ≠ 0) : 0 < sharpPenalty B := by
  have hp := penalty_pos hb
  unfold penalty at hp
  unfold sharpPenalty
  linarith only [hp, (sharp_loss_bounds B).2]

theorem loss_422 : sharpLoss (422 / 1000) < 1 / 100 := by
  norm_num [sharpLoss, ratio]

theorem penalty_422 : 9750 / 1000000 < sharpPenalty (422 / 1000) := by
  norm_num [sharpPenalty, sharpLoss, ratio]

theorem center_422 {q : ℕ} (v T : Fin q → ℝ) {vc H : ℝ} (hq : q ≤ 6)
    (hleaf : ∀ i, v i = (422 / 4000 : ℝ) * (vc + T i)) :
    vc = centerFactor q (sharpLoss (422 / 1000)) * (422 / 4000) *
      (H + 422 / 4000 * ∑ i, T i) ↔
      (1 + (q : ℝ) * sharpPenalty (422 / 1000)) * vc = (422 / 4000) * (H + ∑ i, v i) := by
  have hs := (six_leaves hq (sharp_loss_bounds _).1 loss_422.le).2
  rw [star_equivalence v T hs hleaf]
  norm_num [sharpPenalty]

theorem rate_422 {B α : ℝ} (hB : 0 ≤ B) (hc : B ≤ 422 / 1000) (hα : α ≤ 1 / 3) :
    0 ≤ 6 * (B / 4) * Real.exp α ∧ 6 * (B / 4) * Real.exp α < 1 := by
  have he := Real.add_one_le_exp (-α)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos α)] at he
  have hcap : Real.exp α ≤ 3 / 2 := by
    linarith only [he, mul_le_mul_of_nonneg_right hα (Real.exp_pos α).le]
  refine ⟨by positivity, ?_⟩
  have hg : 6 * (B / 4) ≤ 6 * ((422 / 1000 : ℝ) / 4) := by linarith
  exact (mul_le_mul hg hcap (Real.exp_pos α).le (by norm_num)).trans_lt (by norm_num)

end SharpLoss

section Riccati

/-- Use x = r² as the independent variable. -/
def S (x : ℝ) : ℝ := x + 4 + x ^ 2 / (48 + 6 * x)

def slope (x : ℝ) : ℝ :=
  1 + (2 * x * (48 + 6 * x) - x ^ 2 * 6) / (48 + 6 * x) ^ 2

theorem S_derivative {x : ℝ} (hx : 0 ≤ x) : HasDerivAt S (slope x) x := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hden : HasDerivAt (fun t : ℝ => 48 + 6 * t) 6 x := by
    simpa using ((hasDerivAt_id' x).const_mul (6 : ℝ)).const_add (48 : ℝ)
  exact ((hasDerivAt_id' x).add_const (4 : ℝ)).add (hsq.fun_div hden (by positivity))

theorem riccati_factor {x : ℝ} (hx : 0 ≤ x) :
    4 * (S x - x) ^ 2 * S x - (4 * S x - 2 * x * slope x) ^ 2 =
      x ^ 4 * (x + 6) * (7 * x ^ 2 + 128 * x + 768) / (54 * (x + 8) ^ 4) := by
  have h : 0 < x + 8 := by positivity
  unfold S slope
  rw [show 48 + 6 * x = 6 * (x + 8) by ring]
  field_simp
  ring

theorem riccati_pos {x : ℝ} (hx : 0 < x) :
    0 < 4 * (S x - x) ^ 2 * S x - (4 * S x - 2 * x * slope x) ^ 2 := by
  rw [riccati_factor hx.le]
  positivity

/-- The strict upper comparison for w(x) = sqrt(S(x)) - 2. -/
theorem riccati_barrier {x : ℝ} (hx : 0 < x) :
    let w := fun t : ℝ => Real.sqrt (S t) - 2
    x - w x ^ 2 - 2 * w x < 2 * x * deriv w x := by
  intro w
  have hs : 0 < S x := by unfold S; positivity
  have hy : 0 < S x - x := by
    unfold S
    rw [add_assoc, add_sub_cancel_left]
    positivity
  have hroot := Real.sqrt_pos.mpr hs
  have hsq := Real.sq_sqrt hs.le
  have haux : 4 * S x - 2 * x * slope x < 2 * (S x - x) * Real.sqrt (S x) := by
    have hlt : (4 * S x - 2 * x * slope x) ^ 2 <
        (2 * (S x - x) * Real.sqrt (S x)) ^ 2 := by
      rw [mul_pow, mul_pow, hsq]
      linarith only [riccati_pos hx]
    by_contra! h
    exact hlt.not_ge (pow_le_pow_left₀ (by positivity) h 2)
  have hw : deriv w x = slope x / (2 * Real.sqrt (S x)) :=
    (((S_derivative hx.le).sqrt hs.ne').sub_const 2).deriv
  have hwq : w x ^ 2 + 2 * w x = S x - 2 * Real.sqrt (S x) := by
    unfold w
    linarith only [hsq]
  rw [sub_sub, hwq, hw, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  linarith only [hsq, haux]

end Riccati

section RegularSolutions
open Set Filter
open scoped Topology

/-- A maximum of the difference, including the right endpoint, can be tested
    using slopes from the left. No differentiability at zero is required. -/
theorem compare_from_zero {u v : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hc : ContinuousOn (fun t => u t - v t) (Icc 0 X))
    (h0 : u 0 ≤ v 0)
    (hd : ∀ t ∈ Ioc 0 X, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ v t)
    (hstep : ∀ t ∈ Ioc 0 X, v t < u t → deriv u t < deriv v t) :
    u X ≤ v X := by
  by_contra! hn
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hX.le) hc
  have htx : u X - v X ≤ u t - v t := hm (right_mem_Icc.mpr hX.le)
  have hpos : v t < u t := by linarith
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact hpos.not_ge h0)
  have hmem : t ∈ Ioc 0 X := ⟨ht0, ht.2⟩
  obtain ⟨hu, hv⟩ := hd t hmem
  have hdif := hu.hasDerivAt.sub hv.hasDerivAt
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hdif).mono_left (nhdsLT_le_nhdsNE t)
  have hnn : 0 ≤ deriv u t - deriv v t := by
    apply ge_of_tendsto hsl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht0)]
      with s hs hs0
    have hst : s < t := hs
    have hs' : s ∈ Icc 0 X := ⟨(show 0 < s from hs0).le, hst.le.trans ht.2⟩
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm hs')) (sub_nonpos.mpr hst.le)
  exact (hstep t hmem hpos).not_ge (sub_nonneg.mp hnn)

/-- Global upper comparison for the regular solution, with x the squared tilt. -/
theorem riccati_solution_upper {u : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hc : ContinuousOn u (Icc 0 X)) (h0 : u 0 = 0)
    (hd : ∀ t ∈ Ioc 0 X, DifferentiableAt ℝ u t)
    (heq : ∀ t ∈ Ioc 0 X, 2 * t * deriv u t = t - u t ^ 2 - 2 * u t) :
    u X ≤ Real.sqrt (S X) - 2 := by
  let v : ℝ → ℝ := fun x => Real.sqrt (S x) - 2
  have hv : ∀ t ∈ Icc 0 X, DifferentiableAt ℝ v t := by
    intro t ht
    have hp : 0 < S t := by
      have := ht.1
      unfold S
      positivity
    exact (((S_derivative ht.1).sqrt hp.ne').sub_const 2).differentiableAt
  refine compare_from_zero (v := v) hX (hc.sub fun t ht =>
    (hv t ht).continuousAt.continuousWithinAt) ?_ (fun t ht =>
      ⟨hd t ht, hv t ⟨ht.1.le, ht.2⟩⟩) ?_
  · norm_num [v, S, h0]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  · intro t ht hlt
    have ht0 := ht.1
    have hS : 2 ^ 2 ≤ S t := by
      unfold S
      linarith only [ht0, show 0 ≤ t ^ 2 / (48 + 6 * t) by positivity]
    have hpos : 0 ≤ v t := sub_nonneg.mpr (Real.le_sqrt_of_sq_le hS)
    have hbar : t - v t ^ 2 - 2 * v t < 2 * t * deriv v t := riccati_barrier ht0
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * t by positivity)
    linarith only [heq t ht, hbar, hlt, pow_le_pow_left₀ hpos hlt.le 2]

/-- An elementary companion subsolution controls the other side. -/
theorem riccati_solution_lower {u : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hc : ContinuousOn u (Icc 0 X)) (h0 : u 0 = 0)
    (hn : ∀ t ∈ Ioc 0 X, 0 ≤ u t)
    (hd : ∀ t ∈ Ioc 0 X, DifferentiableAt ℝ u t)
    (heq : ∀ t ∈ Ioc 0 X, 2 * t * deriv u t = t - u t ^ 2 - 2 * u t) :
    Real.sqrt (X + 4) - 2 ≤ u X := by
  let w : ℝ → ℝ := fun t => Real.sqrt (t + 4) - 2
  have hw : ∀ t ∈ Icc 0 X, HasDerivAt w (1 / (2 * Real.sqrt (t + 4))) t := by
    intro t ht
    have ht0 := ht.1
    exact (((hasDerivAt_id' t).add_const 4).sqrt (by positivity)).sub_const 2
  refine compare_from_zero (u := w) hX (ContinuousOn.sub
    (fun t ht => (hw t ht).continuousAt.continuousWithinAt) hc) ?_
    (fun t ht => ⟨(hw t ⟨ht.1.le, ht.2⟩).differentiableAt, hd t ht⟩) ?_
  · have hh := Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
    norm_num at hh
    norm_num [w, h0, hh]
  · intro t ht hlt
    have ht0 := ht.1
    have hpos : 0 < Real.sqrt (t + 4) := by positivity
    have hsq := Real.sq_sqrt (show 0 ≤ t + 4 by positivity)
    have hs : 0 < (Real.sqrt (t + 4) - 2) ^ 2 := sq_pos_of_pos ((hn t ht).trans_lt hlt)
    have hbar : 2 * t * deriv w t < t - w t ^ 2 - 2 * w t := by
      rw [(hw t ⟨ht.1.le, ht.2⟩).deriv, ← mul_div_assoc]
      have hval : t - w t ^ 2 - 2 * w t = 2 * Real.sqrt (t + 4) - 4 := by
        unfold w
        linarith only [hsq]
      rw [hval, div_lt_iff₀ (by positivity)]
      linarith only [hs, hsq]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * t by positivity)
    linarith only [heq t ht, hbar, hlt, pow_le_pow_left₀ (hn t ht) hlt.le 2]

/-- For p(x) = Z'(√x)/(√x Z(√x)), the log-partition curvature in the
    radial variable r is -2 p'(r²). The equation and regularity are inputs. -/
theorem riccati_curvature {p : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hc : ContinuousOn p (Icc 0 X))
    (hn : ∀ t ∈ Ioc 0 X, 0 ≤ p t)
    (hd : ∀ t ∈ Ioc 0 X, DifferentiableAt ℝ p t)
    (heq : ∀ t ∈ Ioc 0 X, 2 * t * deriv p t = 1 - 4 * p t - t * p t ^ 2) :
    0 ≤ -2 * deriv p X ∧ -2 * deriv p X ≤ 1 / (48 + 6 * X) := by
  let u : ℝ → ℝ := fun t => t * p t
  have hu : ContinuousOn u (Icc 0 X) := continuousOn_id.mul hc
  have hu0 : u 0 = 0 := by simp [u]
  have hn' : ∀ t ∈ Ioc 0 X, 0 ≤ u t := fun t ht => mul_nonneg ht.1.le (hn t ht)
  have hd' : ∀ t ∈ Ioc 0 X, DifferentiableAt ℝ u t :=
    fun t ht => (hasDerivAt_id' t).differentiableAt.mul (hd t ht)
  have heq' : ∀ t ∈ Ioc 0 X, 2 * t * deriv u t = t - u t ^ 2 - 2 * u t := by
    intro t ht
    have hh : HasDerivAt u (1 * p t + t * deriv p t) t :=
      (hasDerivAt_id' t).mul (hd t ht).hasDerivAt
    rw [hh.deriv]
    unfold u
    linarith only [congrArg (fun a => t * a) (heq t ht)]
  have hupp := riccati_solution_upper hX hu hu0 hd' heq'
  have hlow := riccati_solution_lower hX hu hu0 hn' hd' heq'
  have hxx : X ∈ Ioc 0 X := ⟨hX, le_rfl⟩
  have hid : X ^ 2 * (-2 * deriv p X) = (u X + 2) ^ 2 - X - 4 := by
    unfold u
    linarith only [congrArg (fun a => X * a) (heq X hxx)]
  have hpos : (0 : ℝ) < X ^ 2 := by positivity
  constructor
  · have h := pow_le_pow_left₀ (Real.sqrt_nonneg (X + 4)) (sub_le_iff_le_add.mp hlow) 2
    rw [Real.sq_sqrt (by positivity)] at h
    exact nonneg_of_mul_nonneg_right (show 0 ≤ X ^ 2 * (-2 * deriv p X) by
      rw [hid]; linarith only [h]) hpos
  · have h := pow_le_pow_left₀ (show 0 ≤ u X + 2 by linarith [hn' X hxx])
      (le_sub_iff_add_le.mp hupp) 2
    rw [Real.sq_sqrt (by unfold S; positivity)] at h
    apply le_of_mul_le_mul_left _ hpos
    rw [hid, ← mul_div_assoc, mul_one]
    unfold S at h
    linarith only [h]

end RegularSolutions
end UnifiedTheory.Audit.WilsonStarGap
