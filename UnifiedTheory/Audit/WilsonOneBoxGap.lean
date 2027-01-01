/-
One box implies a gap in every larger volume: complete proof of the finite-size
criterion (WILSON_SPARSE_PURITY.md, section 2) for any isotropic lattice system
whose torus partition function is a power sum of nonnegative transfer eigenvalues.

Inputs: axis exchange symmetry and the trace formula (fields of `IsoTorus`), and
one scalar inequality on one box. Nothing else is assumed.
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option linter.style.whitespace false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open Real

/-! ### Tangent lines of powers -/

lemma tangent_ge {r a b : ℝ} (hr : 1 ≤ r) (ha : 0 < a) (hb : 0 ≤ b) :
    a ^ r + r * a ^ (r - 1) * (b - a) ≤ b ^ r := by
  have h := one_add_mul_self_le_rpow_one_add (s := b / a - 1)
    (by have := div_nonneg hb ha.le; linarith) hr
  rw [add_sub_cancel, div_rpow hb ha.le, le_div_iff₀ (rpow_pos_of_pos ha r)] at h
  rw [rpow_sub_one ha.ne']
  calc _ = (1 + r * (b / a - 1)) * a ^ r := by field_simp
    _ ≤ _ := h

lemma tangent_le {r a b : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : 0 < a) (hb : 0 ≤ b) :
    b ^ r ≤ a ^ r + r * a ^ (r - 1) * (b - a) := by
  have h := rpow_one_add_le_one_add_mul_self (s := b / a - 1)
    (by have := div_nonneg hb ha.le; linarith) hr hr'
  rw [add_sub_cancel, div_rpow hb ha.le, div_le_iff₀ (rpow_pos_of_pos ha r)] at h
  rw [rpow_sub_one ha.ne']
  calc _ ≤ (1 + r * (b / a - 1)) * a ^ r := h
    _ = _ := by field_simp

lemma mul_rpow_pred {u r : ℝ} (hu : 0 ≤ u) (hr : 1 ≤ r) : u ^ r = u * u ^ (r - 1) := by
  rcases hu.eq_or_lt with rfl | h
  · rw [zero_mul, zero_rpow (by linarith)]
  · rw [rpow_sub_one h.ne']; field_simp

/-! ### Comparing a probability list with a two-point list -/

section lists
variable {ι : Type*} {p : ι → ℝ}

lemma le_one_of_list (h0 : ∀ i, 0 ≤ p i) (h1 : HasSum p 1) (i : ι) : p i ≤ 1 :=
  le_hasSum h1 i (fun j _ => h0 j)

lemma summable_pow (h0 : ∀ i, 0 ≤ p i) (h1 : HasSum p 1) {r : ℝ} (hr : 1 ≤ r) :
    Summable (fun i => p i ^ r) := by
  refine Summable.of_nonneg_of_le (fun i => rpow_nonneg (h0 i) r) (fun i => ?_) h1.summable
  simpa using rpow_le_rpow_of_exponent_ge' (h0 i) (le_one_of_list h0 h1 i) zero_le_one hr

lemma tsum_pow_le_one (h0 : ∀ i, 0 ≤ p i) (h1 : HasSum p 1) {r : ℝ} (hr : 1 ≤ r) :
    ∑' i, p i ^ r ≤ 1 := by
  rw [← h1.tsum_eq]
  refine (summable_pow h0 h1 hr).tsum_le_tsum (fun i => ?_) h1.summable
  simpa using rpow_le_rpow_of_exponent_ge' (h0 i) (le_one_of_list h0 h1 i) zero_le_one hr

/-- Enough purity forces one atom of mass at least `1-c`. -/
lemma big_atom (h0 : ∀ i, 0 ≤ p i) (h1 : HasSum p 1) {c s : ℝ} (hc' : c < 1/2)
    (hs : HasSum (fun i => p i ^ 2) s) (h : (1 - c)^2 + c^2 ≤ s) : ∃ i, 1 - c ≤ p i := by
  classical
  have hhalf : ∃ i, 1/2 < p i := by
    by_contra hn
    push_neg at hn
    have : s ≤ 1/2 * 1 := hasSum_le (fun i => by nlinarith [h0 i, hn i]) hs (h1.mul_left (1/2))
    nlinarith [sq_pos_of_pos (show 0 < 1/2 - c by linarith)]
  obtain ⟨k, hk⟩ := hhalf
  refine ⟨k, ?_⟩
  have hoff : ∀ i, i ≠ k → p i ≤ 1 - p k := fun i hi => by
    have := sum_le_hasSum {i, k} (fun j _ => h0 j) h1
    rw [Finset.sum_pair hi] at this; linarith
  have hb := (h1.mul_left (1 - p k)).add (hasSum_ite_eq k (p k ^ 2 - (1 - p k) * p k))
  have : s ≤ (1 - p k) * 1 + (p k ^ 2 - (1 - p k) * p k) := by
    refine hasSum_le (fun i => ?_) hs hb
    by_cases hi : i = k
    · subst hi; simp
    · simp only [hi, if_false, add_zero]; nlinarith [h0 i, hoff i hi]
  by_contra hlt
  push_neg at hlt
  nlinarith [mul_pos (show 0 < 1 - c - p k by linarith) (show 0 < p k - c by linarith)]

/-- Order at least two: the two-point list with no more purity has the smaller moment. -/
lemma moment_ge (h0 : ∀ i, 0 ≤ p i) (h1 : HasSum p 1) {c s r : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (hs : HasSum (fun i => p i ^ 2) s) (h : (1 - c)^2 + c^2 ≤ s) (hr : 2 ≤ r) :
    (1 - c) ^ r + c ^ r ≤ ∑' i, p i ^ r := by
  classical
  obtain ⟨k, hk⟩ := big_atom h0 h1 hc' hs h
  set q := r - 1 with hq
  have hq1 : 1 ≤ q := by linarith
  set B := q * c ^ (q - 1) with hB
  have hB0 : 0 ≤ B := by positivity
  have hpc : 0 < 1 - c := by linarith
  have htan : ∀ u, 0 ≤ u → c ^ q + B * (u - c) ≤ u ^ q := fun u hu => tangent_ge hq1 hc hu
  have hmono : (1 - c) ^ q + B * (p k - (1 - c)) ≤ p k ^ q := by
    refine le_trans ?_ (tangent_ge hq1 hpc (h0 k))
    have : B ≤ q * (1 - c) ^ (q - 1) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow hc.le (by linarith) (by linarith)) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ p k - (1 - c) by linarith)]
  set F := p k * (p k ^ q - (c ^ q + B * (p k - c))) with hF
  have hlow := ((h1.mul_left (c ^ q - B * c)).add (hs.mul_left B)).add (hasSum_ite_eq k F)
  have hle : (c ^ q - B * c) * 1 + B * s + F ≤ ∑' i, p i ^ r := by
    refine hasSum_le (fun i => ?_) hlow (summable_pow h0 h1 (by linarith)).hasSum
    rw [mul_rpow_pred (h0 i) (by linarith : (1:ℝ) ≤ r), ← hq]
    by_cases hi : i = k
    · subst hi; simp only [if_true, hF]; nlinarith
    · simp only [hi, if_false, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (htan (p i) (h0 i)) (h0 i)]
  refine le_trans ?_ hle
  rw [mul_rpow_pred hpc.le (by linarith : (1:ℝ) ≤ r), mul_rpow_pred hc.le (by linarith : (1:ℝ) ≤ r),
    ← hq]
  have hphi : 0 ≤ (1 - c) ^ q - (c ^ q + B * ((1 - c) - c)) := by linarith [htan (1 - c) hpc.le]
  have hF' : (1 - c) * ((1 - c) ^ q - (c ^ q + B * ((1 - c) - c))) ≤ F := by
    rw [hF]
    exact mul_le_mul hk (by linarith) hphi (h0 k)
  nlinarith [mul_le_mul_of_nonneg_left h hB0]

/-- Order between one and two: at equal purity the two-point list has the larger moment. -/
lemma moment_le (h0 : ∀ i, 0 ≤ p i) (h1 : HasSum p 1) {c r : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (hs : HasSum (fun i => p i ^ 2) ((1 - c)^2 + c^2)) (hr : 1 ≤ r) (hr' : r ≤ 2) :
    ∑' i, p i ^ r ≤ (1 - c) ^ r + c ^ r := by
  classical
  obtain ⟨k, hk⟩ := big_atom h0 h1 hc' hs le_rfl
  set q := r - 1 with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set B := q * c ^ (q - 1) with hB
  have hpc : 0 < 1 - c := by linarith
  have htan : ∀ u, 0 ≤ u → u ^ q ≤ c ^ q + B * (u - c) := fun u hu => tangent_le hq0 hq1 hc hu
  have hmono : p k ^ q ≤ (1 - c) ^ q + B * (p k - (1 - c)) := by
    refine (tangent_le hq0 hq1 hpc (h0 k)).trans ?_
    have : q * (1 - c) ^ (q - 1) ≤ B :=
      mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos hc (by linarith) (by linarith)) hq0
    nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ p k - (1 - c) by linarith)]
  set F := p k * (p k ^ q - (c ^ q + B * (p k - c))) with hF
  have hup := ((h1.mul_left (c ^ q - B * c)).add (hs.mul_left B)).add (hasSum_ite_eq k F)
  have hle : ∑' i, p i ^ r ≤ (c ^ q - B * c) * 1 + B * ((1 - c)^2 + c^2) + F := by
    refine hasSum_le (fun i => ?_) (summable_pow h0 h1 hr).hasSum hup
    rw [mul_rpow_pred (h0 i) hr, ← hq]
    by_cases hi : i = k
    · subst hi; simp only [if_true, hF]; nlinarith
    · simp only [hi, if_false, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (htan (p i) (h0 i)) (h0 i)]
  refine hle.trans ?_
  rw [mul_rpow_pred hpc.le hr, mul_rpow_pred hc.le hr, ← hq]
  have hphi : (1 - c) ^ q - (c ^ q + B * ((1 - c) - c)) ≤ 0 := by linarith [htan (1 - c) hpc.le]
  have hF' : F ≤ (1 - c) * ((1 - c) ^ q - (c ^ q + B * ((1 - c) - c))) := by
    rw [hF]
    have a1 : p k ^ q - (c ^ q + B * (p k - c)) ≤ (1 - c) ^ q - (c ^ q + B * ((1 - c) - c)) := by
      linarith
    nlinarith [mul_le_mul_of_nonneg_left a1 (h0 k),
      mul_le_mul_of_nonneg_right hk (neg_nonneg.mpr hphi)]
  nlinarith

end lists

/-! ### The two-point purity `(1+w^2)/(1+w)^2`, `w = exp(-x)` -/

/-- Purity of the two-point list with odds `exp(-x)`. -/
def g (x : ℝ) : ℝ := (1 + exp (-x) ^ 2) / (1 + exp (-x)) ^ 2

/-- Mass of the small atom. -/
def small (x : ℝ) : ℝ := exp (-x) / (1 + exp (-x))

lemma small_pos (x : ℝ) : 0 < small x := by unfold small; positivity

lemma one_sub_small (x : ℝ) : 1 - small x = 1 / (1 + exp (-x)) := by
  unfold small; field_simp; ring

lemma small_lt {x : ℝ} (hx : 0 < x) : small x < 1/2 := by
  have : exp (-x) < 1 := by simpa using hx
  unfold small; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

lemma g_eq (x : ℝ) : (1 - small x)^2 + small x ^2 = g x := by
  rw [one_sub_small]; unfold small g; field_simp

lemma ratio_anti {u w : ℝ} (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ 1) :
    (1 + w^2) / (1 + w)^2 ≤ (1 + u^2) / (1 + u)^2 := by
  have hw0 : 0 ≤ w := hu.trans huw
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 + u^2) * (1 + w)^2 - (1 + w^2) * (1 + u)^2 = 2 * (w - u) * (1 - u * w) := by ring
  nlinarith [mul_nonneg (sub_nonneg.mpr huw) (show 0 ≤ 1 - u * w by nlinarith)]

lemma g_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : g x ≤ g y :=
  ratio_anti (exp_pos _).le (exp_le_exp.mpr (by linarith)) (by simpa using hx)

lemma g_le_one (x : ℝ) : g x ≤ 1 := by
  unfold g; rw [div_le_one (by positivity)]; nlinarith [exp_pos (-x)]

lemma g_pos (x : ℝ) : 0 < g x := by unfold g; positivity

/-- Polynomial core of the side cost. -/
lemma side_poly {w y e : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1/20000) (hy : 0 ≤ y)
    (hwy : y * w ≤ 1/2000) (he : 0 ≤ e) (he' : e ≤ 1/1000) :
    (1 + (w * (1 + 1001/1000 * e))^2) / (1 + w * (1 + 1001/1000 * e))^2 ≤
      (1 + w^2 * (1 - 2 * e * y)) / ((1 + w)^2 * (1 + 2 * e * w)) := by
  have hew : 0 ≤ e * w := mul_nonneg he hw0.le
  obtain ⟨q, hq⟩ : ∃ q, q = w * (1 + 1001/1000 * e) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have q1 : q ≤ 1/10000 := by rw [hq]; nlinarith
  rw [← hq, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (1 + w^2 * (1 - 2 * e * y)) * (1 + q)^2
      - (1 + q^2) * ((1 + w)^2 * (1 + 2 * e * w))
      = 2 * (e * w) * (1001/1000 * (1 - w * q)
          - y * w * (1 + q)^2 - (1 + q^2) * (1 + w)^2) := by
    rw [hq]; ring
  have a2 : w * q ≤ 1/100000 := by nlinarith
  have a3 : (1 + q)^2 ≤ 1001/1000 := by nlinarith
  have a4 : q^2 ≤ 1/100000 := by nlinarith
  have a5 : (1 + w)^2 ≤ 1 + 11/100000 := by nlinarith
  have a6 : y * w * (1 + q)^2 ≤ 1/2000 * (1001/1000) :=
    mul_le_mul hwy a3 (sq_nonneg _) (by norm_num)
  have a7 : (1 + q^2) * (1 + w)^2 ≤ (1 + 1/100000) * (1 + 11/100000) :=
    mul_le_mul (by linarith) a5 (sq_nonneg _) (by norm_num)
  have a8 : 0 ≤ 1001/1000 * (1 - w * q) - y * w * (1 + q)^2 - (1 + q^2) * (1 + w)^2 := by
    norm_num at a6 a7 ⊢; linarith
  have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hew) a8
  linarith

/-- The one numerical inequality: enlarging a side by the factor `1+e` costs at most
`1.001 e` in the exponent. -/
lemma side_cost {y e : ℝ} (hy : 10 ≤ y) (he : 0 ≤ e) (he' : e ≤ 1/1000) :
    g (y - 1001/1000 * e) ≤
      (1 - small y) ^ (2 * (1 + e)) + small y ^ (2 * (1 + e)) := by
  set w := exp (-y) with hw
  have hw0 : 0 < w := exp_pos _
  have h10 : (20000:ℝ) ≤ exp 10 := by
    have h1 : (2.7:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    have : exp 10 = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
    rw [this]
    calc (20000:ℝ) ≤ 2.7 ^ 10 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 10
  have hey : 20000 * (y - 9) ≤ exp y := by
    have : exp y = exp 10 * exp (y - 10) := by rw [← exp_add]; ring_nf
    rw [this]
    have h2 := add_one_le_exp (y - 10)
    nlinarith [exp_pos (y - 10)]
  have hwe : w * exp y = 1 := by rw [hw, ← exp_add]; simp
  have hw1 : w ≤ 1/20000 := by nlinarith
  have hwy : y * w ≤ 1/2000 := by nlinarith
  set E := 1 + 1001/1000 * e with hE
  have hE1 : 1 ≤ E := by rw [hE]; linarith
  have hE2 : E ≤ 2 := by rw [hE]; linarith
  have hexp : w * E ≤ exp (-(y - 1001/1000 * e)) := by
    have : exp (-(y - 1001/1000 * e)) = w * exp (1001/1000 * e) := by
      rw [hw, ← exp_add]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_left (by rw [hE]; linarith [add_one_le_exp (1001/1000 * e)]) hw0.le
  have hle1 : exp (-(y - 1001/1000 * e)) ≤ 1 := by
    rw [exp_le_one_iff]; linarith
  have step1 : g (y - 1001/1000 * e) ≤ (1 + (w*E)^2) / (1 + w*E)^2 :=
    ratio_anti (by positivity) hexp hle1
  refine step1.trans ?_
  have hD : w^2 * (1 - 2 * e * y) ≤ w ^ (2 * (1 + e)) := by
    have : w ^ (2 * (1 + e)) = w^2 * exp (-(2 * e * y)) := by
      rw [hw, ← exp_mul, ← exp_nat_mul, ← exp_add]; push_cast; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(2*e*y))]) (by positivity)
  have hP : (1 + w) ^ (2 * (1 + e)) ≤ (1 + w)^2 * (1 + 2 * e * w) := by
    have : (1 + w) ^ (2 * (1 + e)) = (1 + w)^2 * (1 + w) ^ (2 * e) := by
      rw [show 2 * (1 + e) = (2:ℕ) + 2 * e by push_cast; ring, rpow_add (by positivity),
        rpow_natCast]
    rw [this]
    exact mul_le_mul_of_nonneg_left
      (rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith)) (by positivity)
  have hrhs : (1 - small y) ^ (2 * (1 + e)) + small y ^ (2 * (1 + e))
      = (1 + w ^ (2 * (1 + e))) / (1 + w) ^ (2 * (1 + e)) := by
    rw [one_sub_small]; unfold small; rw [← hw, div_rpow (by norm_num) (by positivity),
      div_rpow hw0.le (by positivity), one_rpow, add_div]
  rw [hrhs]
  have hpoly := side_poly hw0 hw1 (by linarith) hwy he he'
  have hden : 0 < (1 + w) ^ (2 * (1 + e)) := rpow_pos_of_pos (by linarith) _
  exact hpoly.trans (div_le_div₀ (by linarith [rpow_nonneg hw0.le (2 * (1 + e))])
    (by linarith) hden hP)

/-! ### Purity after raising the clock -/

lemma clock_purity {ι : Type*} {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : HasSum p 1) {x s v : ℝ}
    (hx : 0 < x) (hs : HasSum (fun i => p i ^ 2) s) (h : g x ≤ s) (hv : 1 ≤ v) (hv' : v ≤ 2) :
    g (v * x) * (∑' i, p i ^ v) ^ 2 ≤ ∑' i, p i ^ (2 * v) := by
  have hv0 : 0 < v := by linarith
  have hSv0 : 0 ≤ ∑' i, p i ^ v := tsum_nonneg fun i => rpow_nonneg (h0 i) v
  have hSv1 := tsum_pow_le_one h0 h1 hv
  have hs1 : s ≤ 1 := hasSum_le (fun i => by nlinarith [h0 i, le_one_of_list h0 h1 i]) hs h1
  have hsm := small_pos x
  have hsm' := small_lt hx
  have hgs : 1/2 < g x := by rw [← g_eq]; nlinarith [sq_pos_of_pos (sub_pos.mpr hsm')]
  -- matched small atom
  set d := √(2 * s - 1) with hd
  have hd2 : d ^ 2 = 2 * s - 1 := sq_sqrt (by linarith)
  have hd0 : 0 < d := sqrt_pos.mpr (by linarith)
  have hd1 : d ≤ 1 := by nlinarith
  set c := (1 - d) / 2 with hc
  have hcs : (1 - c)^2 + c^2 = s := by rw [hc]; nlinarith
  have hchalf : c < 1/2 := by rw [hc]; linarith
  rcases (show 0 ≤ c by rw [hc]; linarith).eq_or_lt with hc0 | hc0
  · obtain ⟨k, hk⟩ := big_atom h0 h1 hchalf hs hcs.le
    rw [← hc0, sub_zero] at hk
    have hk1 : p k = 1 := le_antisymm (le_one_of_list h0 h1 k) hk
    have : (1:ℝ) ≤ ∑' i, p i ^ (2 * v) := by
      have := (summable_pow h0 h1 (by linarith : (1:ℝ) ≤ 2 * v)).le_tsum k
        (fun i _ => rpow_nonneg (h0 i) _)
      simpa [hk1] using this
    refine le_trans ?_ this
    nlinarith [g_le_one (v * x), g_pos (v * x), pow_le_one₀ hSv0 hSv1 (n := 2),
      sq_nonneg (∑' i, p i ^ v)]
  · have hge := moment_ge h0 h1 hc0 hchalf hs hcs.le (by linarith : 2 ≤ 2 * v)
    have hle := moment_le h0 h1 hc0 hchalf (hcs ▸ hs) hv hv'
    have hpc : 0 < 1 - c := by linarith
    have hcsm : c ≤ small x := by
      by_contra hlt
      push_neg at hlt
      have := g_eq x
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1 - c - small x by linarith)]
    set P := (1 - c) ^ v with hP
    set C := c ^ v with hC
    have hP0 : 0 < P := rpow_pos_of_pos hpc v
    have hC0 : 0 < C := rpow_pos_of_pos hc0 v
    have e1 : (1 - c) ^ (2 * v) = P ^ 2 := by
      rw [hP, mul_comm, rpow_mul hpc.le]; norm_cast
    have e2 : c ^ (2 * v) = C ^ 2 := by
      rw [hC, mul_comm, rpow_mul hc0.le]; norm_cast
    have hodds : C / P ≤ exp (-(v * x)) := by
      rw [hC, hP, ← div_rpow hc0.le hpc.le]
      have : c / (1 - c) ≤ exp (-x) := by
        rw [div_le_iff₀ hpc]
        have h3 : small x = exp (-x) * (1 - small x) := by rw [one_sub_small]; unfold small; ring
        nlinarith [exp_pos (-x)]
      calc _ ≤ exp (-x) ^ v := rpow_le_rpow (by positivity) this hv0.le
        _ = _ := by rw [← exp_mul]; ring_nf
    have hg : g (v * x) ≤ (P^2 + C^2) / (P + C)^2 := by
      have := ratio_anti (u := C / P) (by positivity) hodds
        (by rw [exp_le_one_iff]; nlinarith)
      refine this.trans (le_of_eq ?_)
      field_simp
    rw [le_div_iff₀ (by positivity)] at hg
    calc _ ≤ g (v * x) * (P + C)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSv0 hle 2) (g_pos _).le
      _ ≤ P^2 + C^2 := hg
      _ ≤ _ := by rw [← e1, ← e2]; exact hge

/-! ### Isotropic positive lattice systems on four-tori -/

/-- The torus partition function `Z t a b c`, symmetric under exchange of axes, with the
trace formula for a transfer operator with nonnegative eigenvalues `lam a b c`
(listed with multiplicity). Only sides at least three are constrained. -/
structure IsoTorus where
  Z : ℕ → ℕ → ℕ → ℕ → ℝ
  idx : ℕ → ℕ → ℕ → Type
  lam : ∀ a b c, idx a b c → ℝ
  swap_time : ∀ t a b c, Z t a b c = Z a t b c
  swap_ab : ∀ t a b c, Z t a b c = Z t b a c
  swap_bc : ∀ t a b c, Z t a b c = Z t a c b
  pos : ∀ t a b c, 3 ≤ t → 3 ≤ a → 3 ≤ b → 3 ≤ c → 0 < Z t a b c
  lam_nonneg : ∀ a b c i, 0 ≤ lam a b c i
  trace : ∀ t a b c, 3 ≤ t → 3 ≤ a → 3 ≤ b → 3 ≤ c →
    HasSum (fun i => lam a b c i ^ t) (Z t a b c)

namespace IsoTorus
variable (S : IsoTorus)

/-- Thermal purity at clock `t` is at least that of a two-level system with odds `exp(-x)`. The
unknown vacuum energy cancels. -/
def Good (t a b c : ℕ) (x : ℝ) : Prop := g x * S.Z t a b c ^ 2 ≤ S.Z (2 * t) a b c

variable {S}

lemma Good.weaken {t a b c : ℕ} {x y : ℝ} (h : S.Good t a b c x) (hy : 0 ≤ y) (hyx : y ≤ x) :
    S.Good t a b c y :=
  (mul_le_mul_of_nonneg_right (g_mono hy hyx) (sq_nonneg _)).trans h

/-- thermal weights -/
def wt (S : IsoTorus) (t a b c : ℕ) (i : S.idx a b c) : ℝ := S.lam a b c i ^ t / S.Z t a b c

section
variable {t a b c : ℕ} (ht : 3 ≤ t) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
include ht ha hb hc

lemma wt_nonneg (i : S.idx a b c) : 0 ≤ wt S t a b c i :=
  div_nonneg (pow_nonneg (S.lam_nonneg _ _ _ _) _) (S.pos t a b c ht ha hb hc).le

lemma wt_sum : HasSum (wt S t a b c) 1 := by
  have := (S.trace t a b c ht ha hb hc).div_const (S.Z t a b c)
  rwa [div_self (S.pos t a b c ht ha hb hc).ne'] at this

/-- Moments of the weights are partition functions at later clocks. -/
lemma wt_moment {m : ℕ} (hm : 3 ≤ m) {r : ℝ} (hr : (t:ℝ) * r = m) :
    ∑' i, wt S t a b c i ^ r = S.Z m a b c / S.Z t a b c ^ r := by
  have hZ := S.pos t a b c ht ha hb hc
  rw [← ((S.trace m a b c hm ha hb hc).div_const (S.Z t a b c ^ r)).tsum_eq]
  refine tsum_congr fun i => ?_
  have hl := S.lam_nonneg a b c i
  rw [wt, div_rpow (pow_nonneg hl t) hZ.le, ← rpow_natCast, ← rpow_mul hl, hr, rpow_natCast]

lemma wt_sq : HasSum (fun i => wt S t a b c i ^ 2) (S.Z (2*t) a b c / S.Z t a b c ^ 2) := by
  have := (S.trace (2*t) a b c (by omega) ha hb hc).div_const (S.Z t a b c ^ 2)
  simpa only [wt, div_pow, ← pow_mul, mul_comm t 2] using this

lemma good_iff {x : ℝ} : S.Good t a b c x ↔ g x ≤ S.Z (2*t) a b c / S.Z t a b c ^ 2 := by
  rw [Good, le_div_iff₀ (pow_pos (S.pos t a b c ht ha hb hc) 2)]

/-- A power sum grows at most like the corresponding power. -/
lemma Z_le_rpow {m : ℕ} (hm : t ≤ m) :
    S.Z m a b c ≤ S.Z t a b c ^ ((m:ℝ) / t) := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hr : (1:ℝ) ≤ (m:ℝ) / t := by rw [one_le_div ht0]; exact_mod_cast hm
  have h := tsum_pow_le_one (wt_nonneg (S := S) ht ha hb hc) (wt_sum ht ha hb hc) hr
  rwa [wt_moment ht ha hb hc (by omega : 3 ≤ m) (by field_simp),
    div_le_one (rpow_pos_of_pos (S.pos t a b c ht ha hb hc) _)] at h

/-- Raising the clock. -/
lemma Good.clock {x : ℝ} (h : S.Good t a b c x) (hx : 0 < x) {m : ℕ} (hm : t ≤ m)
    (hm' : m ≤ 2 * t) : S.Good m a b c ((m:ℝ) / t * x) := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have h1 : (1:ℝ) ≤ (m:ℝ) / t := by rw [one_le_div ht0]; exact_mod_cast hm
  have h2 : (m:ℝ) / t ≤ 2 := by rw [div_le_iff₀ ht0]; exact_mod_cast hm'
  have key := clock_purity (wt_nonneg (S := S) ht ha hb hc) (wt_sum ht ha hb hc) hx
    (wt_sq ht ha hb hc) ((good_iff ht ha hb hc).mp h) h1 h2
  have hZ := S.pos t a b c ht ha hb hc
  rw [wt_moment ht ha hb hc (by omega : 3 ≤ m) (by field_simp),
    wt_moment ht ha hb hc (by omega : 3 ≤ 2 * m) (by push_cast; field_simp)] at key
  have e : S.Z t a b c ^ (2 * ((m:ℝ) / t)) = (S.Z t a b c ^ ((m:ℝ) / t)) ^ 2 := by
    rw [mul_comm, rpow_mul hZ.le]; norm_cast
  have hp : 0 < S.Z t a b c ^ ((m:ℝ) / t) := rpow_pos_of_pos hZ _
  rw [e, div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right (pow_pos hp 2)] at key
  exact key

/-- Smallness on one box isolates one eigenvalue. -/
lemma Good.isolated {x : ℝ} (h : S.Good t a b c x) (hx : 0 < x) :
    ∃ k, 0 < S.lam a b c k ∧
      ∀ i, i ≠ k → S.lam a b c i ≤ exp (-(x / t)) * S.lam a b c k := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hZ := S.pos t a b c ht ha hb hc
  have hn := wt_nonneg (S := S) ht ha hb hc
  have h1 := wt_sum (S := S) ht ha hb hc
  obtain ⟨k, hk⟩ := big_atom hn h1 (small_lt hx) (wt_sq ht ha hb hc)
    (by rw [g_eq]; exact (good_iff ht ha hb hc).mp h)
  have hk0 : 0 < wt S t a b c k := by linarith [small_lt hx]
  refine ⟨k, ?_, fun i hi => ?_⟩
  · refine (S.lam_nonneg a b c k).lt_of_ne fun h0 => ?_
    rw [wt, ← h0, zero_pow (by omega), zero_div] at hk0
    exact lt_irrefl _ hk0
  · classical
    have h2 := sum_le_hasSum {i, k} (fun j _ => hn j) h1
    rw [Finset.sum_pair hi] at h2
    have h3 : small x = exp (-x) * (1 - small x) := by rw [one_sub_small]; unfold small; ring
    have h4 : wt S t a b c i ≤ exp (-x) * wt S t a b c k := by nlinarith [exp_pos (-x)]
    rw [wt, wt, ← mul_div_assoc, div_le_div_iff_of_pos_right hZ] at h4
    refine le_of_pow_le_pow_left₀ (n := t) (by omega)
      (mul_nonneg (exp_pos _).le (S.lam_nonneg _ _ _ _)) ?_
    rw [mul_pow, ← exp_nat_mul]
    convert h4 using 3
    field_simp

end

/-- Enlarging one side from `2t` by at most two sites, at fixed clock. -/
lemma Good.side {t b c m : ℕ} {y : ℝ} (ht : 1000 ≤ t) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (h : S.Good t (2*t) b c y) (hy : 10 ≤ y) (hm : 2 * t ≤ m) (hm' : m ≤ 2 * t + 2) :
    S.Good t m b c (y - 1001/1000 * (1 / t)) := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have htR : (1000:ℝ) ≤ t := by exact_mod_cast ht
  have hinv : (1:ℝ) / t ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) htR
  set e : ℝ := (m:ℝ) / (2 * t) - 1 with he
  have hmR : (2:ℝ) * t ≤ m := by exact_mod_cast hm
  have hmR' : (m:ℝ) ≤ 2 * t + 2 := by exact_mod_cast hm'
  have he0 : 0 ≤ e := by
    rw [he, sub_nonneg, one_le_div (by positivity)]; exact hmR
  have he1 : e ≤ 1 / t := by
    rw [he, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    have : (1 / (t:ℝ) + 1) * (2 * t) = 2 * t + 2 := by field_simp; ring
    linarith
  have h2t : 3 ≤ 2 * t := by omega
  have ht3 : 3 ≤ t := by omega
  have hm3 : 3 ≤ m := by omega
  have hZ := S.pos t (2*t) b c ht3 h2t hb hc
  -- the new trace at clock `t`
  have up : S.Z t m b c ≤ S.Z t (2*t) b c ^ (1 + e) := by
    rw [S.swap_time t m, S.swap_time t (2*t)]
    have := Z_le_rpow (S := S) h2t ht3 hb hc hm
    rwa [show ((m:ℝ) / ((2*t : ℕ):ℝ)) = 1 + e by rw [he]; push_cast; ring] at this
  -- the new trace at clock `2t` is the old trace at clock `m`
  have hmom := moment_ge (wt_nonneg (S := S) ht3 h2t hb hc) (wt_sum ht3 h2t hb hc)
    (small_pos y) (small_lt (by linarith)) (wt_sq ht3 h2t hb hc)
    (by rw [g_eq]; exact (good_iff ht3 h2t hb hc).mp h) (by linarith : 2 ≤ 2 * (1 + e))
  rw [wt_moment ht3 h2t hb hc hm3 (by rw [he]; field_simp; ring)] at hmom
  have hcost := (side_cost hy he0 (he1.trans hinv)).trans hmom
  have epow : S.Z t (2*t) b c ^ (2 * (1 + e)) = (S.Z t (2*t) b c ^ (1 + e)) ^ 2 := by
    rw [mul_comm (2:ℝ) (1 + e), rpow_mul hZ.le]; norm_cast
  rw [epow, le_div_iff₀ (by positivity)] at hcost
  have hnew : S.Good t m b c (y - 1001/1000 * e) := by
    unfold Good
    rw [S.swap_time (2*t) m]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (S.pos t m b c ht3 hm3 hb hc).le up 2) (g_pos _).le).trans hcost
  exact hnew.weaken (by linarith) (by linarith)

lemma Good.perm₁ {t a b c : ℕ} {x : ℝ} (h : S.Good t a b c x) : S.Good t b a c x := by
  unfold Good at *; rwa [S.swap_ab t b a, S.swap_ab (2*t) b a]

lemma Good.perm₂ {t a b c : ℕ} {x : ℝ} (h : S.Good t a b c x) : S.Good t a c b x := by
  unfold Good at *; rwa [S.swap_bc t a c, S.swap_bc (2*t) a c]

/-- Enlarging all three sides of the cube `2t`. -/
lemma Good.cube {t m : ℕ} {y : ℝ} (ht : 1000 ≤ t) (h : S.Good t (2*t) (2*t) (2*t) y)
    (hy : 11 ≤ y) (hm : 2 * t ≤ m) (hm' : m ≤ 2 * t + 2) :
    S.Good t m m m (y - 3003/1000 * (1 / t)) := by
  have htR : (1000:ℝ) ≤ t := by exact_mod_cast ht
  have hinv : (1:ℝ) / t ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) htR
  have hinv0 : (0:ℝ) ≤ 1 / t := by positivity
  have h2t : 3 ≤ 2 * t := by omega
  have hm3 : 3 ≤ m := by omega
  have h1 := h.side ht h2t h2t (by linarith) hm hm'
  have h2 := h1.perm₁.side ht hm3 h2t (by linarith) hm hm'
  have h3 := (h2.perm₂.perm₁).side ht hm3 hm3 (by linarith) hm hm'
  exact h3.weaken (by linarith) (by linarith)

/-- The rate, up to the constant `3.01`, never deteriorates. -/
theorem propagate {t : ℕ} {x : ℝ} (ht : 1000 ≤ t) (hx : 11 ≤ x)
    (h : S.Good t (2*t) (2*t) (2*t) x) (n : ℕ) :
    S.Good (t+n) (2*(t+n)) (2*(t+n)) (2*(t+n))
      (301/100 + ((t+n : ℕ):ℝ) * ((x - 301/100) / t)) := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  set k := (x - 301/100) / t with hk
  have hk0 : 0 ≤ k := div_nonneg (by linarith) ht0.le
  have htk : (t:ℝ) * k = x - 301/100 := by rw [hk]; field_simp
  induction n with
  | zero => simpa [htk] using h
  | succ n ih =>
    set u := t + n with hu
    have hu1 : 1000 ≤ u := by omega
    have huR : (1000:ℝ) ≤ u := by exact_mod_cast hu1
    have hu0 : (0:ℝ) < u := by linarith
    have hinv : (1:ℝ) / u ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) huR
    have hinv0 : (0:ℝ) < 1 / u := by positivity
    have hge : x - 301/100 ≤ (u:ℝ) * k := by
      rw [← htk]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t ≤ u)) hk0
    have h1 := ih.cube hu1 (by linarith) (m := 2 * (u + 1)) (by omega) (by omega)
    have h2 := h1.clock (by omega) (by omega) (by omega) (by omega) (by linarith)
      (m := u + 1) (by omega) (by omega)
    refine h2.weaken (by positivity) ?_
    have e1 : (((u + 1 : ℕ):ℝ)) / u = 1 + 1 / u := by push_cast; field_simp
    have e2 : (1 / (u:ℝ)) * u = 1 := by field_simp
    have e3 : 1 / (u:ℝ) * ((u:ℝ) * k) = k := by rw [← mul_assoc, e2, one_mul]
    have e4 : ((t + (n + 1) : ℕ):ℝ) = u + 1 := by rw [hu]; push_cast; ring
    rw [e1, e4]
    have e5 := mul_le_mul_of_nonneg_left hinv hinv0.le
    linarith

/-- **One box suffices.** If on the single torus `t × (2t)³` and its time double
`2 log Z(t) - log Z(2t) ≤ 2 log(1+e⁻ˣ) - log(1+e⁻²ˣ)` with `x ≥ 11`, `t ≥ 1000`
(written multiplicatively in `Good`), then on **every** spatial cube of side `L ≥ 2t` the
transfer operator has a simple top eigenvalue, and all other eigenvalues are smaller by at
least the factor `exp(-(x-3.01)/t)`. -/
theorem one_box_gap {t : ℕ} {x : ℝ} (ht : 1000 ≤ t) (hx : 11 ≤ x)
    (h : S.Good t (2*t) (2*t) (2*t) x) (L : ℕ) (hL : 2 * t ≤ L) :
    ∃ k, 0 < S.lam L L L k ∧ ∀ i, i ≠ k →
      S.lam L L L i ≤ exp (-((x - 301/100) / t)) * S.lam L L L k := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  set k := (x - 301/100) / t with hk
  have hk0 : 0 ≤ k := div_nonneg (by linarith) ht0.le
  have htk : (t:ℝ) * k = x - 301/100 := by rw [hk]; field_simp
  have hp := propagate ht hx h (L / 2 - t)
  rw [show t + (L / 2 - t) = L / 2 by omega, ← hk] at hp
  set u := L / 2 with hu
  have hu1 : 1000 ≤ u := by omega
  have huR : (1000:ℝ) ≤ u := by exact_mod_cast hu1
  have hu0 : (0:ℝ) < u := by linarith
  have hinv : (1:ℝ) / u ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) huR
  have hge : x - 301/100 ≤ (u:ℝ) * k := by
    rw [← htk]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t ≤ u)) hk0
  have hc := hp.cube hu1 (by linarith) (m := L) (by omega) (by omega)
  obtain ⟨j, hj, hi⟩ := hc.isolated (by omega) (by omega) (by omega) (by omega) (by linarith)
  refine ⟨j, hj, fun i hij => (hi i hij).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg ?_)) hj.le
  rw [le_div_iff₀ hu0]
  linarith

/-- **Uniform physical gap.** Along any family of systems (couplings `n`) with lattice spacings
`a n > 0`, one good box per coupling of bounded physical size `a n * t n ≤ R` gives a gap
at least `(x-3.01)/R` in physical units, uniformly in the coupling and in the volume. -/
theorem uniform_physical_gap (S : ℕ → IsoTorus) (a : ℕ → ℝ) (t : ℕ → ℕ) {x R : ℝ}
    (ha : ∀ n, 0 < a n) (ht : ∀ n, 1000 ≤ t n) (hR : ∀ n, a n * t n ≤ R) (hx : 11 ≤ x)
    (h : ∀ n, (S n).Good (t n) (2 * t n) (2 * t n) (2 * t n) x) :
    ∀ n L, 2 * t n ≤ L → ∃ k, 0 < (S n).lam L L L k ∧ ∀ i, i ≠ k →
      (S n).lam L L L i ≤ exp (-(a n * ((x - 301/100) / R))) * (S n).lam L L L k := by
  intro n L hL
  obtain ⟨k, hk, hi⟩ := one_box_gap (ht n) hx (h n) L hL
  refine ⟨k, hk, fun i hik => (hi i hik).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg ?_)) hk.le)⟩
  have ht0 : (0:ℝ) < t n := by exact_mod_cast (by have := ht n; omega : 0 < t n)
  have hR0 : 0 < R := lt_of_lt_of_le (mul_pos (ha n) ht0) (hR n)
  rw [← mul_div_assoc, div_le_div_iff₀ hR0 ht0]
  nlinarith [mul_le_mul_of_nonneg_right (hR n) (show 0 ≤ x - 301/100 by linarith)]

end IsoTorus
end UnifiedTheory.Audit.WilsonOneBoxGap

#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.IsoTorus.one_box_gap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.IsoTorus.uniform_physical_gap
