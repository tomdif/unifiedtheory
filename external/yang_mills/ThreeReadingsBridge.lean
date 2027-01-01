import YM.Ground.Compress
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Three-reading spectral-gap transfer bridge for the October 2026 YM construction

Ports the uncentered three-reading criterion (`WilsonThreeReadings.lean`) directly onto
the pinned Lean 4.32.0 `YM` submission (`YM.Ground.Compress`, `YM.Phase.Mixture`),
establishing:

1. **Exact polarized clock-shift identities** on the unselected chamber `V` and every
   selected phase chamber `Y` receiving a character `χ = R.character i`:
   - `X_travel`: `X P (travel v t) = (V.flow.E t).comp (X P v)`.
   - `b_val`: `(b P t v w).val = ((V.flow.E t).comp (X P v)).adjoint.comp ((V.flow.E t).comp (X P w))`.
   - `b_char`: `R.character i (b P t v w) = inner ℂ (Y.flow.E t (Y.GNS.plant v)) (Y.flow.E t (Y.GNS.plant w))`.
   - `B_val` & `B_char`: finite linear combinations `c : Future L timeAxis →₀ ℂ` produce
     compressed algebra elements `B P c j ∈ P.algebra` with
     `inner ℂ g ((B P c j).val g) = ‖(T ^ j) (U c g)‖²` and
     `R.character i (B P c j) = ‖(T' ^ j) (Y.GNS.stems c)‖²`.
2. **Character positivity on the closed unital *-subalgebra `P.algebra`**:
   any self-adjoint `A ∈ P.algebra` with nonnegative quadratic form on `V.D` satisfies
   `0 ≤ (R.character i A).re` (proved directly via Neumann-series invertibility in the
   closed subalgebra, without extra spectral-theory axioms).
3. **Full three-reading transfer theorem (`selected_phase_heat_contraction`)**:
   if the unselected chamber's raw three-reading difference satisfies the uniform late
   drop `RegulatorTest` with common `q ∈ (0, 1)` on the dense plant family `V.GNS.plant`,
   then **every** selected phase chamber `Y` with `Y.UniqueHeat` satisfies the one-time
   vacuum-orthogonal heat contraction `(inner ℂ x (Y.flow.E 1 x)).re ≤ q * ‖x‖²` — the
   exact input consumed by `ExternalHeatGap.no_low_energy_of_heat_bound`.

No analytic Wilson bound is assumed or proved here; this file certifies the complete
algebraic and operator-theoretic bridge under Lean 4.32.0 with standard axioms only.
-/

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Clay.YangMills.ThreeReadingsBridge

open YM YM.Table YM.Word YM.OS YM.OS.Ground Filter Set
open scoped Topology BigOperators NNReal InnerProductSpace ComplexOrder ComplexConjugate

/-! ## Section 1: Ported three-reading criterion (from WilsonThreeReadings.lean) -/

section AbstractThreeReadings

def changeAt (c : ℕ → ℝ) (n : ℕ) : ℝ := c n - c (n + 1)

def Late (c : ℕ → ℝ) (q : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, changeAt c (n + 1) ≤ q * changeAt c n

theorem monotone_slope (f : ℕ → ℝ) (hc : ∀ n, 2 * f (n + 1) ≤ f n + f (n + 2)) :
    Monotone (fun n => f (n + 1) - f n) := by
  apply monotone_nat_of_le_succ
  intro n
  linarith [hc n]

theorem step_of_bounded (f : ℕ → ℝ) (hc : ∀ n, 2 * f (n + 1) ≤ f n + f (n + 2))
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
  obtain ⟨B, hB⟩ := hb
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - f 0) / (f 1 - f 0))
  linarith only [he n, hB n, (div_lt_iff₀ hd).mp hn]

theorem late_of_limit {ι : Type*} {l : Filter ι} {C : ι → ℕ → ℝ}
    {c : ℕ → ℝ} {q : ℝ} (hc : ∀ n, Tendsto (fun j => C j n) l (𝓝 (c n)))
    (ht : ∀ N : ℕ, ∃ n ≥ N, ∀ ε : ℝ, 0 < ε → ∃ᶠ j in l,
      changeAt (C j) (n + 1) ≤ q * changeAt (C j) n + ε) : Late c q := by
  intro N
  obtain ⟨n, hn, h⟩ := ht N
  refine ⟨n, hn, le_of_forall_pos_le_add fun ε hε => ?_⟩
  exact le_of_tendsto_of_tendsto_of_frequently ((hc (n + 1)).sub (hc (n + 2)))
    ((((hc n).sub (hc (n + 1))).const_mul q).add_const ε) (h ε hε)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (T : H →L[ℂ] H)

def raw (x : H) (n : ℕ) : ℝ := ‖(T ^ n) x‖ ^ 2
def loss (x : H) : ℝ := ‖x‖ ^ 2 - ‖T x‖ ^ 2
def scaled (q : ℝ) (x : H) (n : ℕ) : ℝ := loss T ((T ^ n) x) / q ^ n

theorem raw_change (x : H) (n : ℕ) :
    changeAt (raw T x) n = loss T ((T ^ n) x) := by
  simp only [changeAt, raw, loss, pow_succ']
  rfl

variable (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
  (ht : ∀ x, ‖T x‖ ≤ ‖x‖)

include hs in
theorem square_formula (x : H) {q : ℝ} (hq : 0 < q) :
    ‖T (T x) - (q : ℂ) • x‖ ^ 2 =
      ‖T (T x)‖ ^ 2 - 2 * q * ‖T x‖ ^ 2 + q ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, hs (T x) x, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq, mul_pow]
  have h : (inner ℂ (T x) (T x)).re = ‖T x‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (T x)).symm
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, h]
  ring

include ht in
theorem loss_nonneg (x : H) : 0 ≤ loss T x :=
  sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (ht x) 2)

include hs ht in
theorem convex_loss (x : H) {q : ℝ} (hq : 0 < q) :
    2 * q * loss T (T x) ≤ q ^ 2 * loss T x + loss T (T (T x)) := by
  have h := loss_nonneg T ht (T (T x) - (q : ℂ) • x)
  rw [loss, map_sub, map_smul, square_formula T hs x hq, square_formula T hs (T x) hq] at h
  simp only [loss]
  linarith only [h]

include hs ht in
theorem convex_scaled (x : H) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    2 * scaled T q x (n + 1) ≤ scaled T q x n + scaled T q x (n + 2) := by
  have h := convex_loss T hs ht ((T ^ n) x) hq
  unfold scaled
  rw [pow_succ' T (n + 1), pow_succ' T n, pow_succ q (n + 1), pow_succ q n]
  change 2 * (loss T (T ((T ^ n) x)) / (q ^ n * q)) ≤
    loss T ((T ^ n) x) / q ^ n + loss T (T (T ((T ^ n) x))) / (q ^ n * q * q)
  field_simp
  linarith only [h]

def Controlled (q : ℝ) (x : H) : Prop := ∃ B : ℝ, ∀ n, scaled T q x n ≤ B

include hs ht in
theorem controlled_of_late (x : H) {q : ℝ} (hq : 0 < q)
    (hl : Late (raw T x) q) : Controlled T q x := by
  have hstep (n : ℕ) : scaled T q x (n + 1) ≤ scaled T q x n := by
    obtain ⟨k, hk, he⟩ := hl n
    rw [raw_change, raw_change] at he
    have hsk : scaled T q x (k + 1) ≤ scaled T q x k := by
      unfold scaled
      rw [pow_succ q, ← div_div, div_le_iff₀ hq]
      exact (div_le_div_of_nonneg_right he (pow_nonneg hq.le k)).trans_eq (by ring)
    have h := monotone_slope _ (convex_scaled T hs ht x hq) hk
    dsimp at h
    linarith
  exact ⟨scaled T q x 0, fun n => antitone_nat_of_succ_le hstep (Nat.zero_le n)⟩

include ht in
theorem loss_add (x y : H) : loss T (x + y) ≤ 2 * (loss T x + loss T y) := by
  have hz := loss_nonneg T ht (x - y)
  simp only [loss, map_sub, map_add, sq] at hz ⊢
  linarith only [hz, parallelogram_law_with_norm ℂ x y,
    parallelogram_law_with_norm ℂ (T x) (T y)]

include ht in
theorem controlled_add (x y : H) {q : ℝ} (hq : 0 < q)
    (hx : Controlled T q x) (hy : Controlled T q y) : Controlled T q (x + y) := by
  obtain ⟨A, hA⟩ := hx
  obtain ⟨B, hB⟩ := hy
  refine ⟨2 * (A + B), fun n => ?_⟩
  unfold scaled
  rw [map_add]
  refine (div_le_div_of_nonneg_right (loss_add T ht _ _) (pow_nonneg hq.le n)).trans ?_
  rw [mul_div_assoc, add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add (hA n) (hB n)) (by norm_num)

theorem controlled_smul (a : ℂ) (x : H) {q : ℝ}
    (hx : Controlled T q x) : Controlled T q (a • x) := by
  obtain ⟨A, hA⟩ := hx
  refine ⟨‖a‖ ^ 2 * A, fun n => ?_⟩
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
      obtain ⟨i, rfl⟩ := hz
      exact controlled_of_late T hs ht _ hq (hl i)
    | zero => exact ⟨0, fun n => by simp [scaled, loss]⟩
    | add z w _ _ hz hw => exact controlled_add T ht _ _ hq hz hw
    | smul a z _ hz => exact controlled_smul T a z hz
  have h0 := step_of_bounded _ (convex_scaled T hs ht y hq) hb
  simp only [scaled, pow_one, pow_zero, div_one] at h0
  change loss T (T y) / q ≤ loss T y at h0
  exact ((div_le_iff₀ hq).mp h0).trans_eq (mul_comm _ _)

def OffFixed (q : ℝ) : Prop :=
  ∀ x : H, (∀ u : H, T (T u) = u → inner ℂ u x = 0) → ‖T x‖ ^ 2 ≤ q * ‖x‖ ^ 2

include hs in
theorem difference_norm (x : H) :
    ‖x - T (T x)‖ ^ 2 = loss T x - loss T (T x) := by
  rw [norm_sub_sq (𝕜 := ℂ), ← hs x (T x), ← norm_sq_eq_re_inner]
  simp only [loss]
  ring

include hs ht in
theorem range_step {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hl : ∀ x, loss T (T x) ≤ q * loss T x) (x : H) :
    ‖T (x - T (T x))‖ ^ 2 ≤ q * ‖x - T (T x)‖ ^ 2 := by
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
      exact (Submodule.mem_orthogonal B.range u).mp hu (B v) ⟨v, rfl⟩
    exact he _
  have hc : IsClosed {z : H | ‖T z‖ ^ 2 ≤ q * ‖z‖ ^ 2} :=
    isClosed_le (T.continuous.norm.pow 2) (continuous_const.mul (continuous_norm.pow 2))
  apply hc.closure_subset_iff.mpr ?_ hm
  rintro _ ⟨y, rfl⟩
  exact range_step T hs ht hq hq' hl y

def RegulatorTest {κ ι : Type*} (l : Filter κ) (C : ι → κ → ℕ → ℝ) (q : ℝ) : Prop :=
  ∀ i N, ∃ n ≥ N, ∀ ε : ℝ, 0 < ε → ∃ᶠ j in l,
    changeAt (C i j) (n + 1) ≤ q * changeAt (C i j) n + ε

theorem vacuum_bound (hsym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    {q : ℝ} (h : OffFixed T q) (Ω : H)
    (hΩ : ∀ u, T (T u) = u → ∃ a : ℂ, u = a • Ω)
    (x : H) (hx : inner ℂ Ω x = 0) :
    (inner ℂ x (T (T x))).re ≤ q * ‖x‖ ^ 2 := by
  have h' := h x (by
    intro u hu
    obtain ⟨a, rfl⟩ := hΩ u hu
    rw [inner_smul_left, hx, mul_zero])
  rw [← hsym x (T x)]
  exact (show (inner ℂ (T x) (T x)).re = ‖T x‖ ^ 2 from
    (norm_sq_eq_re_inner (𝕜 := ℂ) (T x)).symm).le.trans h'

end AbstractThreeReadings

/-! ## Section 2: Character positivity on a closed unital *-subalgebra of `Op(D)` -/

section CharacterPositivity

/-- Any unital *-homomorphism `χ : A →⋆ₐ[ℂ] ℂ` from a closed unital *-subalgebra
`A ⊆ (D →L[ℂ] D)` is contractive: `‖χ x‖ ≤ ‖x‖`. Proof uses Neumann-series
invertibility directly inside the closed subalgebra `A`. -/
theorem starAlgHom_norm_le {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [CompleteSpace D] {A : StarSubalgebra ℂ (D →L[ℂ] D)} (hA : IsClosed (A : Set (D →L[ℂ] D)))
    (χ : A →⋆ₐ[ℂ] ℂ) (x : A) : ‖χ x‖ ≤ ‖x‖ := by
  letI : CompleteSpace A := hA.completeSpace_coe
  by_contra! hlt
  have hpos : 0 < ‖χ x‖ := (norm_nonneg x).trans_lt hlt
  have hne : χ x ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
  set y : A := (χ x)⁻¹ • x
  have hy : ‖y‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_iff₀ hpos).mpr (by simpa using hlt)
  have hu : IsUnit (1 - y) := isUnit_one_sub_of_norm_lt_one hy
  have hunit : IsUnit (χ (1 - y)) := hu.map χ.toRingHom
  have hzero : χ (1 - y) = 0 := by
    simp [y, map_sub, map_one, map_smul, inv_mul_cancel₀ hne]
  rw [hzero] at hunit
  exact not_isUnit_zero hunit

/-- If a self-adjoint operator `T` on a Hilbert space satisfies `0 ≤ ⟨x, T x⟩ ≤ R ‖x‖²`
for all `x`, then `‖T‖ ≤ R`. -/
theorem opNorm_le_of_nonneg_le {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [CompleteSpace D] {T : D →L[ℂ] D} (hs : T.adjoint = T) {R : ℝ} (hR : 0 ≤ R)
    (hlo : ∀ x : D, 0 ≤ (inner ℂ x (T x)).re)
    (hhi : ∀ x : D, (inner ℂ x (T x)).re ≤ R * ‖x‖ ^ 2) :
    ‖T‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_bound T hR
  intro x
  by_cases hx : T x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg hR (norm_nonneg x)
  have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hx
  have hsym (u v : D) : inner ℂ (T u) v = inner ℂ u (T v) := by
    conv_lhs => rw [← hs]
    exact ContinuousLinearMap.adjoint_inner_left T v u
  have hpsd_cs (u v : D) :
      ((inner ℂ u (T v)).re) ^ 2 ≤ (inner ℂ u (T u)).re * (inner ℂ v (T v)).re := by
    have hquad (t : ℝ) :
        0 ≤ (inner ℂ u (T u)).re + 2 * t * (inner ℂ u (T v)).re +
          t ^ 2 * (inner ℂ v (T v)).re := by
      have h0 := hlo (u + (t : ℂ) • v)
      have hexp : (inner ℂ (u + (t : ℂ) • v) (T (u + (t : ℂ) • v))).re =
          (inner ℂ u (T u)).re + 2 * t * (inner ℂ u (T v)).re +
            t ^ 2 * (inner ℂ v (T v)).re := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        have hcross : inner ℂ v (T u) = (starRingEnd ℂ) (inner ℂ u (T v)) := by
          rw [← hsym, inner_conj_symm]
        rw [hcross]
        simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      linarith
    by_cases hv : (inner ℂ v (T v)).re = 0
    · have hlin (t : ℝ) : 0 ≤ (inner ℂ u (T u)).re + 2 * t * (inner ℂ u (T v)).re := by
        simpa [hv] using hquad t
      have hzero : (inner ℂ u (T v)).re = 0 := by
        by_contra hne
        have hbad := hlin (-((inner ℂ u (T u)).re + 1) / (2 * (inner ℂ u (T v)).re))
        have hcalc : (inner ℂ u (T u)).re +
            2 * (-((inner ℂ u (T u)).re + 1) / (2 * (inner ℂ u (T v)).re)) *
              (inner ℂ u (T v)).re = -1 := by
          field_simp
          ring
        linarith
      rw [hzero, hv]; norm_num
    · have hvpos : 0 < (inner ℂ v (T v)).re := lt_of_le_of_ne (hlo v) (Ne.symm hv)
      have hmin := hquad (-(inner ℂ u (T v)).re / (inner ℂ v (T v)).re)
      have hmul := mul_nonneg hmin hvpos.le
      have halg : ((inner ℂ u (T u)).re +
          2 * (-(inner ℂ u (T v)).re / (inner ℂ v (T v)).re) * (inner ℂ u (T v)).re +
          (-(inner ℂ u (T v)).re / (inner ℂ v (T v)).re) ^ 2 * (inner ℂ v (T v)).re) *
          (inner ℂ v (T v)).re =
          (inner ℂ u (T u)).re * (inner ℂ v (T v)).re - ((inner ℂ u (T v)).re) ^ 2 := by
        field_simp
        ring
      linarith
  have hcs := hpsd_cs x (T x)
  have hre : (inner ℂ x (T (T x))).re = ‖T x‖ ^ 2 := by
    rw [← hsym]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (T x)).symm
  rw [hre] at hcs
  have hprod : (‖T x‖ ^ 2) ^ 2 ≤ (R * ‖x‖ ^ 2) * (R * ‖T x‖ ^ 2) :=
    hcs.trans (mul_le_mul (hhi x) (hhi (T x)) (hlo (T x)) (mul_nonneg hR (sq_nonneg _)))
  have hsq : ‖T x‖ ^ 2 ≤ (R * ‖x‖) ^ 2 := by
    nlinarith [sq_pos_of_pos hTx_pos]
  nlinarith [hTx_pos, mul_nonneg hR (norm_nonneg x)]

/-- Character positivity: if `A ∈ P.algebra` is self-adjoint and satisfies
`0 ≤ (inner ℂ g (A.val g)).re` for every `g : D`, then `(χ A).im = 0` and
`0 ≤ (χ A).re`. -/
theorem character_re_nonneg {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [CompleteSpace D] {A_alg : StarSubalgebra ℂ (D →L[ℂ] D)}
    (hA : IsClosed (A_alg : Set (D →L[ℂ] D))) (χ : A_alg →⋆ₐ[ℂ] ℂ)
    (a : A_alg) (hsa : star a = a)
    (hpos : ∀ g : D, 0 ≤ (inner ℂ g (a.val g)).re) :
    (χ a).im = 0 ∧ 0 ≤ (χ a).re := by
  have him : (χ a).im = 0 := by
    have h1 : star (χ a) = χ a := by rw [← map_star, hsa]
    have h2 := congrArg Complex.im h1
    simp only [Complex.star_def, Complex.conj_im] at h2
    linarith
  refine ⟨him, ?_⟩
  set R : ℝ := ‖a.val‖ + 1
  have hR : 0 ≤ R := by positivity
  let d : A_alg := (R : ℂ) • 1 - a
  have hdsym : d.val.adjoint = d.val := by
    have hstar : star d = d := by
      simp only [d, star_sub, star_smul, star_one, Complex.star_def, Complex.conj_ofReal, hsa]
    exact congrArg Subtype.val hstar
  have hd_lo (g : D) : 0 ≤ (inner ℂ g (d.val g)).re := by
    have hval : d.val g = (R : ℂ) • g - a.val g := rfl
    rw [hval, inner_sub_right, inner_smul_right, Complex.sub_re]
    have hre1 : ((R : ℂ) * inner ℂ g g).re = R * ‖g‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [pow_two]
    have hre2 : (inner ℂ g (a.val g)).re ≤ ‖a.val‖ * ‖g‖ ^ 2 := by
      calc (inner ℂ g (a.val g)).re
          ≤ ‖inner ℂ g (a.val g)‖ := Complex.re_le_norm _
        _ ≤ ‖g‖ * ‖a.val g‖ := norm_inner_le_norm _ _
        _ ≤ ‖g‖ * (‖a.val‖ * ‖g‖) := mul_le_mul_of_nonneg_left (a.val.le_opNorm g) (norm_nonneg g)
        _ = ‖a.val‖ * ‖g‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖g‖]
  have hd_hi (g : D) : (inner ℂ g (d.val g)).re ≤ R * ‖g‖ ^ 2 := by
    have hval : d.val g = (R : ℂ) • g - a.val g := rfl
    rw [hval, inner_sub_right, inner_smul_right, Complex.sub_re]
    have hre1 : ((R : ℂ) * inner ℂ g g).re = R * ‖g‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [pow_two]
    linarith [hpos g]
  have hnorm : ‖d‖ ≤ R := opNorm_le_of_nonneg_le hdsym hR hd_lo hd_hi
  have hχ : ‖χ d‖ ≤ R := (starAlgHom_norm_le hA χ d).trans hnorm
  have hχd : (χ d).re = R - (χ a).re := by
    have hmap : χ d = (R : ℂ) - χ a := by
      change χ ((R : ℂ) • 1 - a) = (R : ℂ) - χ a
      rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one]
    rw [hmap, Complex.sub_re, Complex.ofReal_re]
  have hle : R - (χ a).re ≤ R := by
    calc R - (χ a).re = (χ d).re := hχd.symm
      _ ≤ ‖χ d‖ := Complex.re_le_norm _
      _ ≤ R := hχ
  linarith

end CharacterPositivity

/-! ## Section 3: Exact polarized three-reading identities on `YM.OS.Ground` -/

section PolarizedMoments

variable {G : Gauge} {L : Register G} {S : Table L}
variable {V : Chamber S timeAxis} (P : Spread V)

/-- Exact time-shift rewrite for the ground-to-Hilbert word map `X P v`:
`X P (travel v t) = E_V(t) ∘ X P v`, including `t = 0`. -/
theorem X_travel (v : Future L timeAxis) (t : ℝ≥0) :
    X P (travel v t) = (V.flow.E t).comp (X P v) := by
  obtain ⟨d, hd⟩ := future_reach v
  have ht : Slab timeAxis (t + d) (travel v t).val := fills hd t
  rw [standing P (travel v t) ht, standing P v hd]
  change (P.place (t + d) (raised timeAxis t v.val)).comp V.D.subtypeL = _
  rw [crossing P hd t, ContinuousLinearMap.comp_assoc]

/-- Polarized compressed pair element `b_t(v, w) ∈ P.algebra` for future words `v, w`
at Euclidean time shift `t ≥ 0`. -/
def bElem (t : ℝ≥0) (v w : Future L timeAxis) : P.algebra :=
  M P _ (twoSides (travel v t).property (travel w t).property)

/-- Operator realization on `V.D`:
`b_t(v, w).val = (E_V(t) X_v)^* (E_V(t) X_w)`. -/
theorem bElem_val (H : S.Hierarchy) (hs : Steady V)
    (t : ℝ≥0) (v w : Future L timeAxis) :
    (bElem P t v w).val =
      ((V.flow.E t).comp (X P v)).adjoint.comp ((V.flow.E t).comp (X P w)) := by
  unfold bElem
  rw [slim P H hs (travel v t) (travel w t), X_travel P v t, X_travel P w t]

/-- Character evaluation on a receiving target chamber `Y`:
`χ(b_t(v, w)) = ⟨E_Y(t) y_v, E_Y(t) y_w⟩`. -/
theorem bElem_char {R : P.Resolution} {T_tab : Table L} {i : R.X}
    (hrec : R.receives T_tab i) (Y : Chamber T_tab timeAxis)
    (t : ℝ≥0) (v w : Future L timeAxis) :
    R.character i (bElem P t v w) =
      inner ℂ (Y.flow.E t (Y.GNS.plant v)) (Y.flow.E t (Y.GNS.plant w)) := by
  unfold bElem M
  set w' := reflect (travel v t).val timeAxis ++ (travel w t).val
  have hdist : distinct w' := twoSides (travel v t).property (travel w t).property
  have hspec := Spread.Resolution.place_exists hdist
  have hch := (hrec w' hdist hspec.choose hspec.choose_spec.choose hspec.choose_spec.choose_spec).symm
  rw [hch]
  change T_tab.gram timeAxis (travel v t).val (travel w t).val = _
  rw [← Y.GNS.measure (travel v t) (travel w t), Y.atBirth t v, Y.atBirth t w]

/-- Semigroup iteration identity: `(E(1/2))^j = E(j/2)` for every `j : ℕ`. -/
theorem flow_half_pow {S₀ : Table L} (C : Chamber S₀ timeAxis) (j : ℕ) :
    (C.flow.E (1 / 2 : ℝ≥0)) ^ j = C.flow.E ((j : ℝ≥0) * (1 / 2 : ℝ≥0)) := by
  induction j with
  | zero =>
    simp [C.flow.eZero]
    rfl
  | succ j ih =>
    rw [pow_succ', ih]
    have hmul : (((j + 1 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0)) = (1 / 2 : ℝ≥0) + (j : ℝ≥0) * (1 / 2 : ℝ≥0) := by
      push_cast
      ring
    rw [hmul, C.flow.time]
    rfl

/-- Ground-to-Hilbert finite linear combination `U c = ∑ c_v X_v : V.D →L[ℂ] V.H`. -/
def combOp (c : Future L timeAxis →₀ ℂ) : V.D →L[ℂ] V.H :=
  ∑ v ∈ c.support, c v • X P v

/-- Polarized compressed moment element `B_j(c) ∈ P.algebra` at clock `t = j / 2`. -/
def momentElem (c : Future L timeAxis →₀ ℂ) (j : ℕ) : P.algebra :=
  ∑ v ∈ c.support, ∑ w ∈ c.support, (star (c v) * c w) • bElem P ((j : ℝ≥0) * (1 / 2 : ℝ≥0)) v w

/-- Quadratic form of `B_j(c)` on every ground vector `g : V.D` is the exact
uncentered three-reading moment `‖T^j (U c g)‖²` for `T = E_V(1/2)`. -/
theorem momentElem_inner (H : S.Hierarchy) (hs : Steady V)
    (c : Future L timeAxis →₀ ℂ) (j : ℕ) (g : V.D) :
    inner ℂ g ((momentElem P c j).val g) =
      ((‖((V.flow.E (1 / 2 : ℝ≥0)) ^ j) (combOp P c g)‖ ^ 2 : ℝ) : ℂ) := by
  set t : ℝ≥0 := (j : ℝ≥0) * (1 / 2 : ℝ≥0)
  have hpow : ((V.flow.E (1 / 2 : ℝ≥0)) ^ j) = V.flow.E t := flow_half_pow V j
  rw [hpow]
  have hsq : ((‖V.flow.E t (combOp P c g)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (V.flow.E t (combOp P c g)) (V.flow.E t (combOp P c g)) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    push_cast
    rfl
  rw [hsq]
  unfold momentElem combOp
  have hval : (∑ v ∈ c.support, ∑ w ∈ c.support, (star (c v) * c w) • bElem P t v w).val g =
      ∑ v ∈ c.support, ∑ w ∈ c.support, (star (c v) * c w) • ((bElem P t v w).val g) := by
    simp
  rw [hval, inner_sum]
  have hcomb : V.flow.E t ((∑ v ∈ c.support, c v • X P v) g) =
      ∑ v ∈ c.support, c v • (V.flow.E t (X P v g)) := by
    simp [map_sum, map_smul]
  rw [hcomb, sum_inner]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [inner_smul_right, inner_smul_left, inner_smul_right, bElem_val P H hs t v w]
  change (star (c v) * c w) * inner ℂ g ((V.flow.E t |>.comp (X P v)).adjoint
      (V.flow.E t (X P w g))) = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [ContinuousLinearMap.comp_apply, starRingEnd_apply]
  ring

/-- `B_j(c)` is self-adjoint in `P.algebra`. -/
theorem momentElem_selfAdjoint (H : S.Hierarchy) (hs : Steady V)
    (c : Future L timeAxis →₀ ℂ) (j : ℕ) :
    star (momentElem P c j) = momentElem P c j := by
  apply Subtype.ext
  change (momentElem P c j).val.adjoint = (momentElem P c j).val
  have hinner (g : V.D) :
      inner ℂ ((momentElem P c j).val.adjoint g) g = inner ℂ ((momentElem P c j).val g) g := by
    rw [ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm ((momentElem P c j).val g) g,
      momentElem_inner P H hs c j g]
    simp
  have hlin : (momentElem P c j).val.adjoint.toLinearMap = (momentElem P c j).val.toLinearMap :=
    (ext_inner_map _ _).mp hinner
  exact ContinuousLinearMap.ext fun g => LinearMap.congr_fun hlin g

/-- Character evaluation of `B_j(c)` gives the exact target uncentered moment
`‖(T')^j y‖²` for `T' = E_Y(1/2)` and `y = Y.GNS.stems c`. -/
theorem momentElem_char {R : P.Resolution} {T_tab : Table L} {i : R.X}
    (hrec : R.receives T_tab i) (Y : Chamber T_tab timeAxis)
    (c : Future L timeAxis →₀ ℂ) (j : ℕ) :
    R.character i (momentElem P c j) =
      ((‖((Y.flow.E (1 / 2 : ℝ≥0)) ^ j) (Y.GNS.stems c)‖ ^ 2 : ℝ) : ℂ) := by
  set t : ℝ≥0 := (j : ℝ≥0) * (1 / 2 : ℝ≥0)
  have hpow : ((Y.flow.E (1 / 2 : ℝ≥0)) ^ j) = Y.flow.E t := flow_half_pow Y j
  rw [hpow]
  have hsq : ((‖Y.flow.E t (Y.GNS.stems c)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (Y.flow.E t (Y.GNS.stems c)) (Y.flow.E t (Y.GNS.stems c)) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    push_cast
    rfl
  rw [hsq]
  unfold momentElem
  rw [map_sum]
  have hstems : Y.flow.E t (Y.GNS.stems c) =
      ∑ v ∈ c.support, c v • Y.flow.E t (Y.GNS.plant v) := by
    change Y.flow.E t (Finsupp.linearCombination ℂ Y.GNS.plant c) = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul]
  rw [hstems, sum_inner]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, bElem_char P hrec Y t v w, inner_smul_left, inner_smul_right]
  simp only [smul_eq_mul, starRingEnd_apply]
  ring

/-! ## Section 4: Transfer from unselected chamber to selected phase contraction -/

/-- Any fixed point of `E_Y(1)` lies in the ground space `Y.D` (via `Y.flow.emerges`
along natural-number steps). -/
theorem fixed_one_mem_ground {S₀ : Table L} (Y : Chamber S₀ timeAxis)
    {u : Y.H} (hu : Y.flow.E 1 u = u) : u ∈ Y.D := by
  have hnat (n : ℕ) : Y.flow.E (n : ℝ≥0) u = u := by
    induction n with
    | zero => simp [Y.flow.eZero]
    | succ n ih =>
      rw [Nat.cast_succ, add_comm, Y.flow.time, ContinuousLinearMap.comp_apply, ih, hu]
  have hlim : Tendsto (fun n : ℕ => Y.flow.E (n : ℝ≥0) u) atTop (𝓝 (Y.flow.orth u)) :=
    (Y.flow.emerges u).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have heq : Y.flow.orth u = u :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hnat n).symm)
  exact Y.D.starProjection_eq_self_iff.mp heq

/-- **Main Bridge Theorem (Three Readings → Selected Phase Contraction)**:
Suppose on the unselected chamber `V` (`T = E_V(1/2)`), a regulator family `C`
converges to the raw plant moments `‖T^n (V.GNS.plant v)‖²` and obeys `RegulatorTest l C q`
for a common `q ∈ (0, 1)`. Then for **every** receiving phase chamber `Y` (`T' = E_Y(1/2)`):
1. `loss T' (T' x) ≤ q * loss T' x` for every `x : Y.H`.
2. `OffFixed T' q` holds on `Y.H`.
3. Whenever `Y.UniqueHeat`, every `x : Y.H` orthogonal to `Y.omega` satisfies
   `(inner ℂ x (Y.flow.E 1 x)).re ≤ q * ‖x‖²`. -/
theorem selected_phase_heat_contraction
    {R : P.Resolution} {T_tab : Table L} {i : R.X}
    (H : S.Hierarchy) (hs : Steady V) (hrec : R.receives T_tab i)
    (Y : Chamber T_tab timeAxis)
    {κ : Type*} {l : Filter κ} {C : Future L timeAxis → κ → ℕ → ℝ}
    (hc : ∀ v n, Tendsto (fun j => C v j n) l
      (𝓝 (raw (V.flow.E (1 / 2 : ℝ≥0)) (V.GNS.plant v) n)))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hreg : RegulatorTest l C q) :
    (∀ x : Y.H, loss (Y.flow.E (1 / 2 : ℝ≥0)) (Y.flow.E (1 / 2 : ℝ≥0) x) ≤
      q * loss (Y.flow.E (1 / 2 : ℝ≥0)) x) ∧
    OffFixed (Y.flow.E (1 / 2 : ℝ≥0)) q ∧
    (Y.UniqueHeat → ∀ x : Y.H, inner ℂ Y.omega x = 0 →
      (inner ℂ x (Y.flow.E 1 x)).re ≤ q * ‖x‖ ^ 2) := by
  set T := V.flow.E (1 / 2 : ℝ≥0)
  set T' := Y.flow.E (1 / 2 : ℝ≥0)
  have hTsym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y) := V.flow.swing (1 / 2 : ℝ≥0)
  have hTcnt : ∀ x, ‖T x‖ ≤ ‖x‖ := fun x =>
    (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (V.flow.shrinks _))
  have hT'sym : ∀ x y, inner ℂ (T' x) y = inner ℂ x (T' y) := Y.flow.swing (1 / 2 : ℝ≥0)
  have hT'cnt : ∀ x, ‖T' x‖ ≤ ‖x‖ := fun x =>
    (T'.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (Y.flow.shrinks _))
  -- Step 1: Source loss inequality on all of V.H from RegulatorTest
  have hV_loss : ∀ z : V.H, loss T (T z) ≤ q * loss T z :=
    loss_step T hTsym hTcnt V.GNS.plant V.GNS.dense hq0
      (fun v => late_of_limit (hc v) (hreg v))
  -- Step 2: Transfer to dense stems of Y via character positivity on P.algebra
  have hY_stems (c : Future L timeAxis →₀ ℂ) :
      loss T' (T' (Y.GNS.stems c)) ≤ q * loss T' (Y.GNS.stems c) := by
    let A : P.algebra := (q : ℂ) • momentElem P c 0 -
      ((1 + q : ℝ) : ℂ) • momentElem P c 1 + momentElem P c 2
    have hAsa : star A = A := by
      simp only [A, star_add, star_sub, star_smul, Complex.star_def, Complex.conj_ofReal,
        momentElem_selfAdjoint P H hs]
    have hApos (g : V.D) : 0 ≤ (inner ℂ g (A.val g)).re := by
      have h0 := momentElem_inner P H hs c 0 g
      have h1 := momentElem_inner P H hs c 1 g
      have h2 := momentElem_inner P H hs c 2 g
      have hval : A.val g = (q : ℂ) • (momentElem P c 0).val g -
          ((1 + q : ℝ) : ℂ) • (momentElem P c 1).val g + (momentElem P c 2).val g := rfl
      rw [hval, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        h0, h1, h2]
      have hloss := hV_loss (combOp P c g)
      unfold loss at hloss
      have hT0 : (T ^ 0) (combOp P c g) = combOp P c g := rfl
      have hT1 : (T ^ 1) (combOp P c g) = T (combOp P c g) := by simp
      have hT2 : (T ^ 2) (combOp P c g) = T (T (combOp P c g)) := by rw [pow_two]; rfl
      change 0 ≤ ((q : ℂ) * ((‖(T ^ 0) (combOp P c g)‖ ^ 2 : ℝ) : ℂ) -
          ((1 + q : ℝ) : ℂ) * ((‖(T ^ 1) (combOp P c g)‖ ^ 2 : ℝ) : ℂ) +
          ((‖(T ^ 2) (combOp P c g)‖ ^ 2 : ℝ) : ℂ)).re
      rw [hT0, hT1, hT2]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add,
        Complex.ofReal_re]
      linarith
    have hcl : IsClosed (P.algebra : Set V.VacuumOp) := isClosed_closure
    have hχpos := (character_re_nonneg hcl (R.character i) A hAsa hApos).2
    have hχA : R.character i A =
        (q : ℂ) * ((‖(T' ^ 0) (Y.GNS.stems c)‖ ^ 2 : ℝ) : ℂ) -
        ((1 + q : ℝ) : ℂ) * ((‖(T' ^ 1) (Y.GNS.stems c)‖ ^ 2 : ℝ) : ℂ) +
        ((‖(T' ^ 2) (Y.GNS.stems c)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [A, map_add, map_sub, map_smul, smul_eq_mul, momentElem_char P hrec Y]
      rfl
    rw [hχA] at hχpos
    have hT'0 : (T' ^ 0) (Y.GNS.stems c) = Y.GNS.stems c := rfl
    have hT'1 : (T' ^ 1) (Y.GNS.stems c) = T' (Y.GNS.stems c) := by simp
    have hT'2 : (T' ^ 2) (Y.GNS.stems c) = T' (T' (Y.GNS.stems c)) := by rw [pow_two]; rfl
    rw [hT'0, hT'1, hT'2] at hχpos
    unfold loss
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      Complex.ofReal_re] at hχpos
    linarith
  -- Step 3: Extend from dense stems to all of Y.H by continuity
  have hY_loss : ∀ x : Y.H, loss T' (T' x) ≤ q * loss T' x := by
    have hc_set : IsClosed {z : Y.H | loss T' (T' z) ≤ q * loss T' z} := by
      unfold loss
      exact isClosed_le (((T'.continuous.norm).pow 2).sub
        ((T'.continuous.comp T'.continuous).norm.pow 2))
        (continuous_const.mul ((continuous_norm.pow 2).sub (T'.continuous.norm.pow 2)))
    intro x
    apply hc_set.closure_subset_iff.mpr ?_ (Y.GNS.whole x)
    rintro _ ⟨c, rfl⟩
    exact hY_stems c
  -- Step 4: OffFixed and UniqueHeat contraction at t = 1
  have hoff : OffFixed T' q := offFixed_of_step T' hT'sym hT'cnt hq0 hq1.le hY_loss
  refine ⟨hY_loss, hoff, fun huniq x hx => ?_⟩
  have hcomp : T'.comp T' = Y.flow.E 1 := by
    rw [← Y.flow.time (1 / 2 : ℝ≥0) (1 / 2 : ℝ≥0)]
    have hhalf : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 := by norm_num
    rw [hhalf]
  have hΩ : ∀ u : Y.H, T' (T' u) = u → ∃ a : ℂ, u = a • Y.omega := by
    intro u hu
    have hu1 : Y.flow.E 1 u = u := by
      rw [← hcomp]
      exact hu
    obtain ⟨a, ha⟩ := huniq ⟨u, fixed_one_mem_ground Y hu1⟩
    exact ⟨a, (congrArg Subtype.val ha).symm⟩
  have hvb := vacuum_bound T' hT'sym hoff Y.omega hΩ x hx
  have hE1 : Y.flow.E 1 x = T' (T' x) := by
    rw [← hcomp]; rfl
  rwa [hE1]

end PolarizedMoments

end UnifiedTheory.Clay.YangMills.ThreeReadingsBridge
