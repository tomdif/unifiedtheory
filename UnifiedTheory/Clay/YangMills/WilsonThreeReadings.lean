import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
A test using three uncentered Euclidean correlations. The single time
operator can have an arbitrary fixed space. A uniform decrease for each
member of a total family at arbitrarily late triples suffices. The rate
must be common to the family. No Yang--Mills estimates are supplied here.
-/
set_option autoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonThreeReadings
noncomputable section
open Filter
open scoped Topology

/-- Difference of two raw readings, insensitive to an additive constant. -/
def changeAt (c : ℕ → ℝ) (n : ℕ) := c n - c (n+1)

def Late (c : ℕ → ℝ) (q : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, changeAt c (n+1) ≤ q * changeAt c n

/-- If the scaled differences ever start to increase they keep increasing. -/
theorem monotone_slope (f : ℕ → ℝ) (hc : ∀ n, 2*f (n+1) ≤ f n + f (n+2)) :
    Monotone (fun n => f (n+1) - f n) := by
  apply monotone_nat_of_le_succ
  intro n
  dsimp
  linarith [hc n]

theorem step_of_bounded (f : ℕ → ℝ) (hc : ∀ n, 2*f (n+1) ≤ f n + f (n+2))
    (hb : ∃ B : ℝ, ∀ n, f n ≤ B) : f 1 ≤ f 0 := by
  by_contra! h
  have hd : 0 < f 1 - f 0 := sub_pos.mpr h
  have he (n : ℕ) : f 0 + n * (f 1 - f 0) ≤ f n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ht := monotone_slope f hc (Nat.zero_le n)
      dsimp at ht
      rw [Nat.cast_succ, add_mul]
      linarith
  obtain ⟨B,hB⟩ := hb
  obtain ⟨n,hn⟩ := exists_nat_gt ((B - f 0) / (f 1 - f 0))
  linarith only [he n, hB n, (div_lt_iff₀ hd).mp hn]

/-- A bound for three readings passes to a fixed limiting triple even when
the comparison holds only cofinally at each precision. -/
theorem late_of_limit {ι : Type*} {l : Filter ι} {C : ι → ℕ → ℝ}
    {c : ℕ → ℝ} {q : ℝ} (hc : ∀ n, Tendsto (fun j => C j n) l (𝓝 (c n)))
    (ht : ∀ N : ℕ, ∃ n ≥ N, ∀ ε : ℝ, 0 < ε → ∃ᶠ j in l,
      changeAt (C j) (n+1) ≤ q * changeAt (C j) n + ε) : Late c q := by
  intro N
  obtain ⟨n,hn,h⟩ := ht N
  refine ⟨n,hn,le_of_forall_pos_le_add fun ε hε => ?_⟩
  exact le_of_tendsto_of_tendsto_of_frequently ((hc (n+1)).sub (hc (n+2)))
    ((((hc n).sub (hc (n+1))).const_mul q).add_const ε) (h ε hε)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H)

def raw (x : H) (n : ℕ) := ‖(T^n) x‖^2
def loss (x : H) : ℝ := ‖x‖^2 - ‖T x‖^2
def scaled (q : ℝ) (x : H) (n : ℕ) := loss T ((T^n) x) / q^n

theorem raw_change (x : H) (n : ℕ) :
    changeAt (raw T x) n = loss T ((T^n) x) := by
  simp only [changeAt, raw, loss, pow_succ', ContinuousLinearMap.mul_apply]

variable (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (ht : ∀ x, ‖T x‖ ≤ ‖x‖)

include hs in
theorem square_formula (x : H) {q : ℝ} (hq : 0 < q) :
    ‖T (T x) - (q : ℂ) • x‖^2 =
      ‖T (T x)‖^2 - 2*q*‖T x‖^2 + q^2*‖x‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, hs (T x) x, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq, mul_pow]
  have h : (inner ℂ (T x) (T x)).re = ‖T x‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (T x)).symm
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, h]
  ring

include ht in
theorem loss_nonneg (x : H) : 0 ≤ loss T x :=
  sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (ht x) 2)

include hs ht in
theorem convex_loss (x : H) {q : ℝ} (hq : 0 < q) :
    2*q*loss T (T x) ≤ q^2 * loss T x + loss T (T (T x)) := by
  have h := loss_nonneg T ht (T (T x) - (q : ℂ) • x)
  rw [loss, map_sub, map_smul, square_formula T hs x hq, square_formula T hs (T x) hq] at h
  simp only [loss]
  linarith only [h]

include hs ht in
theorem convex_scaled (x : H) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    2 * scaled T q x (n+1) ≤ scaled T q x n + scaled T q x (n+2) := by
  have h := convex_loss T hs ht ((T^n) x) hq
  unfold scaled
  rw [pow_succ' T (n+1), pow_succ' T n, pow_succ q (n+1), pow_succ q n]
  simp only [ContinuousLinearMap.mul_apply]
  field_simp
  linarith only [h]

def Controlled (q : ℝ) (x : H) : Prop := ∃ B : ℝ, ∀ n, scaled T q x n ≤ B

include hs ht in
theorem controlled_of_late (x : H) {q : ℝ} (hq : 0 < q)
    (hl : Late (raw T x) q) : Controlled T q x := by
  have hstep (n : ℕ) : scaled T q x (n+1) ≤ scaled T q x n := by
    obtain ⟨k,hk,he⟩ := hl n
    rw [raw_change, raw_change] at he
    have hsk : scaled T q x (k+1) ≤ scaled T q x k := by
      unfold scaled
      rw [pow_succ q, ← div_div, div_le_iff₀ hq]
      exact (div_le_div_of_nonneg_right he (pow_nonneg hq.le k)).trans_eq (by ring)
    have h := monotone_slope _ (convex_scaled T hs ht x hq) hk
    dsimp at h
    linarith
  exact ⟨scaled T q x 0, fun n => antitone_nat_of_succ_le hstep (Nat.zero_le n)⟩

include ht in
theorem loss_add (x y : H) : loss T (x+y) ≤ 2*(loss T x + loss T y) := by
  have hz := loss_nonneg T ht (x-y)
  simp only [loss, map_sub, map_add, sq] at hz ⊢
  linarith only [hz, parallelogram_law_with_norm ℂ x y,
    parallelogram_law_with_norm ℂ (T x) (T y)]

include ht in
theorem controlled_add (x y : H) {q : ℝ} (hq : 0 < q)
    (hx : Controlled T q x) (hy : Controlled T q y) : Controlled T q (x+y) := by
  obtain ⟨A,hA⟩ := hx
  obtain ⟨B,hB⟩ := hy
  refine ⟨2*(A+B), fun n => ?_⟩
  unfold scaled
  rw [map_add]
  refine (div_le_div_of_nonneg_right (loss_add T ht _ _) (pow_nonneg hq.le n)).trans ?_
  rw [mul_div_assoc, add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add (hA n) (hB n)) (by norm_num)

theorem controlled_smul (a : ℂ) (x : H) {q : ℝ}
    (hx : Controlled T q x) : Controlled T q (a • x) := by
  obtain ⟨A,hA⟩ := hx
  refine ⟨‖a‖^2 * A, fun n => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hA n) (sq_nonneg _))
  simp only [scaled, loss, map_smul, norm_smul, mul_pow]
  exact le_of_eq (by ring)

include hs ht in
theorem loss_step {ι : Type*} (v : ι → H)
    (hd : Dense (Submodule.span ℂ (Set.range v) : Set H))
    {q : ℝ} (hq : 0 < q) (hl : ∀ i, Late (raw T (v i)) q) (x : H) :
    loss T (T x) ≤ q * loss T x := by
  have hc : IsClosed {z : H | loss T (T z) ≤ q * loss T z} := by
    unfold loss
    exact isClosed_le (((T.continuous.norm).pow 2).sub
      ((T.continuous.comp T.continuous).norm.pow 2))
      (continuous_const.mul ((continuous_norm.pow 2).sub (T.continuous.norm.pow 2)))
  apply hc.closure_subset_iff.mpr ?_ (hd x)
  intro y hy
  have hb : Controlled T q y := by
    change y ∈ Submodule.span ℂ (Set.range v) at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact controlled_of_late T hs ht _ hq (hl i)
    | zero => exact ⟨0, fun n => by simp [scaled, loss]⟩
    | add z w _ _ hz hw => exact controlled_add T ht _ _ hq hz hw
    | smul a z _ hz => exact controlled_smul T a z hz
  have h0 := step_of_bounded _ (convex_scaled T hs ht y hq) hb
  simp only [scaled, pow_one, pow_zero, ContinuousLinearMap.one_apply, div_one] at h0
  exact ((div_le_iff₀ hq).mp h0).trans_eq (mul_comm _ _)

/-- No assertion on how many time-fixed vectors exist. -/
def OffFixed (q : ℝ) : Prop :=
  ∀ x : H, (∀ u : H, T (T u) = u → inner ℂ u x = 0) → ‖T x‖^2 ≤ q * ‖x‖^2

include hs in
theorem difference_norm (x : H) :
    ‖x - T (T x)‖^2 = loss T x - loss T (T x) := by
  rw [norm_sub_sq (𝕜 := ℂ), ← hs x (T x), ← norm_sq_eq_re_inner]
  simp only [loss]
  ring

include hs ht in
/-- For R = T² the nonnegative error in the range estimate is the
loss of (R - q)x. This avoids any assumption about convergence to a
particular ground vector. -/
theorem range_step {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hl : ∀ x, loss T (T x) ≤ q * loss T x) (x : H) :
    ‖T (x - T (T x))‖^2 ≤ q * ‖x - T (T x)‖^2 := by
  rw [map_sub, difference_norm T hs (T x), difference_norm T hs x]
  have hu := mul_le_mul_of_nonneg_left (hl x) (sub_nonneg.mpr hq')
  linarith only [hu, convex_loss T hs ht x hq]

include hs ht in
theorem offFixed_of_step [CompleteSpace H] {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hl : ∀ x, loss T (T x) ≤ q * loss T x) : OffFixed T q := by
  intro x hx
  let B : H →ₗ[ℂ] H := LinearMap.id - T.toLinearMap.comp T.toLinearMap
  have hm : x ∈ closure (B.range : Set H) := by
    change x ∈ B.range.topologicalClosure
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro u hu
    apply hx
    suffices hz : u - T (T u) = 0 from (sub_eq_zero.mp hz).symm
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have he (v : H) : inner ℂ v (u - T (T u)) = 0 := by
      rw [inner_sub_right, ← hs, ← hs, ← inner_sub_left]
      exact (Submodule.mem_orthogonal B.range u).mp hu (B v) ⟨v,rfl⟩
    exact he _
  have hc : IsClosed {z : H | ‖T z‖^2 ≤ q*‖z‖^2} :=
    isClosed_le (T.continuous.norm.pow 2) (continuous_const.mul (continuous_norm.pow 2))
  apply hc.closure_subset_iff.mpr ?_ hm
  rintro _ ⟨y, rfl⟩
  exact range_step T hs ht hq hq' hl y

include hs ht in
theorem offFixed_of_triples [CompleteSpace H] {ι : Type*} (v : ι → H)
    (hd : Dense (Submodule.span ℂ (Set.range v) : Set H))
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (hl : ∀ i, Late (raw T (v i)) q) :
    OffFixed T q :=
  offFixed_of_step T hs ht hq hq'.le (loss_step T hs ht v hd hq hl)

include hs in
theorem fixed_add (x u : H) (hu : T (T u) = u) : loss T (u+x) = loss T x := by
  have h : ‖T u‖^2 = ‖u‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hs, hu, ← norm_sq_eq_re_inner]
  rw [loss, map_add, norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ),
    ← hs (T u) x, hu, h, loss]
  ring

include hs in
theorem step_of_offFixed [CompleteSpace H] {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hh : OffFixed T q) (x : H) : loss T (T x) ≤ q * loss T x := by
  let B : H →L[ℂ] H := T.comp T - ContinuousLinearMap.id ℂ H
  let K := B.ker
  have hc : IsClosed (K : Set H) := B.isClosed_ker
  letI : CompleteSpace K := hc.completeSpace_coe
  obtain ⟨u,hu,y,hy,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) x
  have hfix : T (T u) = u := sub_eq_zero.mp (show T (T u) - u = 0 from hu)
  have hy' : ‖T y‖^2 ≤ q * ‖y‖^2 := hh y fun w hw =>
    (Submodule.mem_orthogonal K y).mp hy w (show T (T w) - w = 0 from sub_eq_zero.mpr hw)
  rw [map_add, fixed_add T hs _ u hfix, fixed_add T hs _ (T u) (congrArg T hfix)]
  have he := sq_nonneg ‖T (T y) - (q : ℂ) • y‖
  rw [square_formula T hs y hq] at he
  simp only [loss]
  linarith only [he, mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr hq')]

include hs ht in
theorem triples_iff [CompleteSpace H] {ι : Type*} (v : ι → H)
    (hd : Dense (Submodule.span ℂ (Set.range v) : Set H))
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    (∀ i, Late (raw T (v i)) q) ↔ OffFixed T q := by
  refine ⟨offFixed_of_triples T hs ht v hd hq hq', ?_⟩
  intro hh i n
  refine ⟨n, le_rfl, ?_⟩
  rw [raw_change, raw_change, pow_succ' T n, ContinuousLinearMap.mul_apply]
  exact step_of_offFixed T hs hq hq'.le hh _

include hs ht in
/-- The strict reverse test eventually holds at every late triple for
one fixed probe whenever the uniform estimate fails. -/
theorem obstruction [CompleteSpace H] {ι : Type*} (v : ι → H)
    (hd : Dense (Submodule.span ℂ (Set.range v) : Set H))
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (h : ¬OffFixed T q) :
    ∃ i N, ∀ n ≥ N, q * changeAt (raw T (v i)) n < changeAt (raw T (v i)) (n+1) := by
  have hn := mt (offFixed_of_triples T hs ht v hd hq hq') h
  unfold Late at hn
  push Not at hn
  exact hn

/-- An ordered regulator limit at each fixed time. The successful
clock is chosen before asking for arbitrarily small error. -/
def RegulatorTest {κ ι : Type*} (l : Filter κ) (C : ι → κ → ℕ → ℝ) (q : ℝ) : Prop :=
  ∀ i N, ∃ n ≥ N, ∀ ε : ℝ, 0 < ε → ∃ᶠ j in l,
    changeAt (C i j) (n+1) ≤ q * changeAt (C i j) n + ε

include hs ht in
theorem regulator_iff [CompleteSpace H] {ι κ : Type*} {l : Filter κ} [l.NeBot]
    {C : ι → κ → ℕ → ℝ} (v : ι → H)
    (hd : Dense (Submodule.span ℂ (Set.range v) : Set H))
    (hc : ∀ i n, Tendsto (fun j => C i j n) l (𝓝 (raw T (v i) n)))
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    RegulatorTest l C q ↔ OffFixed T q := by
  rw [← triples_iff T hs ht v hd hq hq']
  refine ⟨fun h i => late_of_limit (hc i) (h i), ?_⟩
  intro h i N
  obtain ⟨n, hn, he⟩ := h i N
  refine ⟨n, hn, fun ε hε => ?_⟩
  have hlim := ((hc i (n+1)).sub (hc i (n+2))).sub
    (((hc i n).sub (hc i (n+1))).const_mul q)
  have hh := hlim.eventually (gt_mem_nhds ((sub_nonpos.mpr he).trans_lt hε))
  apply Eventually.frequently
  filter_upwards [hh] with j hj
  unfold changeAt
  linarith only [hj]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (S : K →L[ℂ] K)

/-- Only three uncentered moments are required to carry the estimate
to another representation. The simultaneous approximation is for a
dense set of vectors, including combinations in the target space. -/
def MatchesThree : Prop :=
  Dense {x : K | ∃ y : ℕ → H, ∀ n : ℕ, n ≤ 2 →
    Tendsto (fun j => raw T (y j) n) atTop (𝓝 (raw S x n))}

theorem transport {q : ℝ} (h : MatchesThree T S)
    (hl : ∀ y, loss T (T y) ≤ q * loss T y) (x : K) :
    loss S (S x) ≤ q * loss S x := by
  have hc : IsClosed {z : K | loss S (S z) ≤ q * loss S z} := by
    unfold loss
    exact isClosed_le (((S.continuous.norm).pow 2).sub
      ((S.continuous.comp S.continuous).norm.pow 2))
      (continuous_const.mul ((continuous_norm.pow 2).sub (S.continuous.norm.pow 2)))
  apply hc.closure_subset_iff.mpr ?_ (h x)
  rintro z ⟨y,hy⟩
  have he : changeAt (raw S z) 1 ≤ q * changeAt (raw S z) 0 := by
    refine le_of_tendsto_of_tendsto ((hy 1 (by decide)).sub (hy 2 (by decide)))
      (((hy 0 (by decide)).sub (hy 1 (by decide))).const_mul q)
      (Eventually.of_forall fun j => ?_)
    change changeAt (raw T (y j)) 1 ≤ q * changeAt (raw T (y j)) 0
    rw [raw_change, raw_change, pow_one, pow_zero, ContinuousLinearMap.one_apply]
    exact hl (y j)
  rw [raw_change, raw_change, pow_one, pow_zero, ContinuousLinearMap.one_apply] at he
  exact he

include hs ht in
theorem selected [CompleteSpace K] {ι κ : Type*} {l : Filter κ}
    {C : ι → κ → ℕ → ℝ} (v : ι → H)
    (hd : Dense (Submodule.span ℂ (Set.range v) : Set H))
    (hc : ∀ i n, Tendsto (fun j => C i j n) l (𝓝 (raw T (v i) n)))
    (hS : ∀ x y, inner ℂ (S x) y = inner ℂ x (S y))
    (hS' : ∀ x, ‖S x‖ ≤ ‖x‖) (hmatch : MatchesThree T S)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (h : RegulatorTest l C q) :
    OffFixed S q :=
  offFixed_of_step S hS hS' hq hq'.le (transport T S hmatch
    (loss_step T hs ht v hd hq fun i => late_of_limit (hc i) (h i)))

theorem vacuum_bound (hsym : ∀ x y, inner ℂ (S x) y = inner ℂ x (S y)) {q : ℝ} (h : OffFixed S q) (Ω : K)
    (hΩ : ∀ u, S (S u) = u → ∃ a : ℂ, u = a • Ω)
    (x : K) (hx : inner ℂ Ω x = 0) :
    (inner ℂ x (S (S x))).re ≤ q * ‖x‖^2 := by
  have h' := h x (by
    intro u hu
    obtain ⟨a,rfl⟩ := hΩ u hu
    rw [inner_smul_left, hx, mul_zero])
  rw [← hsym x (S x)]
  exact (show (inner ℂ (S x) (S x)).re = ‖S x‖^2 from
    (norm_sq_eq_re_inner (𝕜 := ℂ) (S x)).symm).le.trans h'

include hs ht in
/-- With S a half-unit heat step and a simple fixed space, exclude every
nonzero vacuum-orthogonal packet with a strictly higher one-unit return. -/
theorem excludes_packet [CompleteSpace K] {ι κ : Type*} {l : Filter κ}
    {C : ι → κ → ℕ → ℝ} (v : ι → H)
    (hd : Dense (Submodule.span ℂ (Set.range v) : Set H))
    (hc : ∀ i n, Tendsto (fun j => C i j n) l (𝓝 (raw T (v i) n)))
    (hS : ∀ x y, inner ℂ (S x) y = inner ℂ x (S y))
    (hS' : ∀ x, ‖S x‖ ≤ ‖x‖) (hmatch : MatchesThree T S)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (h : RegulatorTest l C q)
    (Ω : K) (hΩ : ∀ u, S (S u) = u → ∃ a : ℂ, u = a • Ω)
    {b : ℝ} (hb : q < b) (x : K) (hx : inner ℂ Ω x = 0)
    (hret : b * ‖x‖^2 ≤ (inner ℂ x (S (S x))).re) : x = 0 := by
  have hh := selected T hs ht S v hd hc hS hS' hmatch hq hq' h
  by_contra hn
  exact (mul_lt_mul_of_pos_right hb (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge
    (hret.trans (vacuum_bound S hS hh Ω hΩ x hx))

/-- Raw thermal readings as a finite positive sum of ratios. A term may
grow with time, for example when it comes from the reverse transition. -/
def mix {α : Type*} (s : Finset α) (w r : α → ℝ) (n : ℕ) :=
  ∑ a ∈ s, w a * r a ^ n

theorem mix_identity {α : Type*} (s : Finset α) (w r : α → ℝ) (n : ℕ) (q : ℝ) :
    changeAt (mix s w r) (n+1) - q * changeAt (mix s w r) n =
      ∑ a ∈ s, w a * r a^n * (1 - r a) * (r a - q) := by
  simp only [changeAt, mix, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ, pow_succ]
  ring

/-- Only ratios strictly between q and 1 can increase the defect. -/
theorem band_upper {α : Type*} (s : Finset α) (w r : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hr : ∀ a ∈ s, 0 ≤ r a)
    (n : ℕ) {q : ℝ} (hq : q < 1) :
    changeAt (mix s w r) (n+1) - q * changeAt (mix s w r) n ≤
      ∑ a ∈ s, if q < r a ∧ r a < 1 then
        w a * r a^n * (1-r a) * (r a-q) else 0 := by
  rw [mix_identity]
  refine Finset.sum_le_sum fun i hi => ?_
  have h0 := mul_nonneg (hw i hi) (pow_nonneg (hr i hi) n)
  split_ifs with h
  · exact le_rfl
  by_cases he : q < r i
  · have hg : 1 ≤ r i := le_of_not_gt fun h' => h ⟨he,h'⟩
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr hg)) (sub_nonneg.mpr he.le)
  · have hh := le_of_not_gt he
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg h0 (sub_nonneg.mpr (hh.trans hq.le))) (sub_nonpos.mpr hh)

/-- Finitely many ratios suffice at each requested precision. The number
can depend on the probe, the cutoff and the chosen time. -/
structure ListAt (c : ℕ → ℝ) (q δ : ℝ) (n : ℕ) where
  count : ℕ
  w : Fin count → ℝ
  r : Fin count → ℝ
  hw : ∀ i, 0 ≤ w i
  hr : ∀ i, 0 ≤ r i
  fit : ∀ t, n ≤ t → t ≤ n+2 → |c t - mix Finset.univ w r t| ≤ δ
  band : (∑ i, if q < r i ∧ r i < 1 then
    w i * r i^n * (1-r i) * (r i-q) else 0) ≤ δ

theorem compare_list {c : ℕ → ℝ} {q δ : ℝ} {n : ℕ}
    (hq : 0 < q) (hq' : q < 1) (hδ : 0 < δ) (A : ListAt c q δ n) :
    changeAt c (n+1) ≤ q * changeAt c n + 5*δ := by
  have he := (band_upper Finset.univ A.w A.r (fun i _ => A.hw i)
    (fun i _ => A.hr i) n hq').trans A.band
  have h0 := (abs_le.mp (A.fit n le_rfl (by omega))).1
  have h1 := (abs_le.mp (A.fit (n+1) (by omega) (by omega))).2
  have h2 := (abs_le.mp (A.fit (n+2) (by omega) le_rfl)).1
  unfold changeAt at he ⊢
  linarith only [he, h1, h2, mul_le_mul_of_nonneg_left h0 hq.le,
    mul_le_mul_of_nonneg_left h1 hq.le, mul_le_of_le_one_left hδ.le hq'.le]

theorem regulator_of_lists {ι κ : Type*} {l : Filter κ} {C : ι → κ → ℕ → ℝ}
    {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (h : ∀ i N, ∃ n ≥ N, ∀ δ : ℝ, 0 < δ → ∃ᶠ j in l, Nonempty (ListAt (C i j) q δ n)) :
    RegulatorTest l C q := by
  intro i N
  obtain ⟨n,hn,ha⟩ := h i N
  refine ⟨n, hn, fun ε hε => ?_⟩
  have he : 0 < ε/5 := by positivity
  refine (ha _ he).mono ?_
  rintro j ⟨A⟩
  exact (compare_list hq hq' he A).trans_eq (by ring)

end
end UnifiedTheory.Clay.YangMills.WilsonThreeReadings
