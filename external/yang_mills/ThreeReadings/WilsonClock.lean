import WilsonThreeReadings

/-!
A dimension-free defect bound from three thermal probability vectors.
Only row and column second moments at the measurement clock are used.
All statements in this module are finite. The analytic estimates needed
for a Wilson trajectory are separate.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonClock
open WilsonThreeReadings
open scoped BigOperators

/-- All ratios outside (q,1) are discarded before any absolute values.
The relation u = r*y is the only use of the fitted energy scale. -/
theorem edge {a b v f y u d c r q l : ℝ} (n : ℕ)
    (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hf : 0 < f) (hl : 0 < l) (hq : 0 < q)
    (hmid : f * a^2 = b * v) (hfit : u = r*y)
    (hlo : q < r) (hhi : r < 1) (hrel : b ≤ c*d) :
    2 * l * f * (a * r^n * (1-r) * (r-q)) ≤
      l^2 * f * v + b * |1-y| + c * (d * |1-u|) := by
  let z := r^n * (1-r) * (r-q)
  have hr := hq.trans hlo
  have hz : 0 ≤ z := mul_nonneg (mul_nonneg (pow_nonneg hr.le _)
    (sub_nonneg.mpr hhi.le)) (sub_nonneg.mpr hlo.le)
  have h1 : z ≤ 1-r := by
    rw [show z = r^n * (r-q) * (1-r) from by unfold z; ring]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hhi.le)
      (mul_le_one₀ (pow_le_one₀ hr.le hhi.le) (sub_nonneg.mpr hlo.le) (by linarith))
  have h2 : z^2 ≤ 1-r := by
    have hi : z ≤ 1 := by linarith
    rw [sq]
    exact (mul_le_of_le_one_right hz hi).trans h1
  have h3 : 1-r ≤ |1-y| + |1-u| := by
    have ht := mul_le_mul_of_nonneg_left (le_abs_self (y-1)) hr.le
    rw [abs_sub_comm y] at ht
    have hh := mul_le_of_le_one_left (abs_nonneg (1-y)) hhi.le
    rw [hfit]
    linarith [le_abs_self (1-r*y)]
  have h4 : 2 * l * f * a * z ≤ l^2 * f * v + b * z^2 := by
    have he : (2 * l * f * a * z)^2 = 4 * (l^2 * f * v) * (b * z^2) := by
      linarith only [congrArg (fun x => 4 * l^2 * f * z^2 * x) hmid]
    have hp : 0 ≤ l^2 * f * v + b * z^2 := by positivity
    nlinarith only [he, hp, sq_nonneg (l^2 * f * v - b * z^2)]
  calc
    _ = 2 * l * f * a * z := by unfold z; ring
    _ ≤ l^2 * f * v + b * z^2 := h4
    _ ≤ l^2 * f * v + b * (|1-y| + |1-u|) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (h2.trans h3) hb)
    _ ≤ _ := by
      rw [mul_add, ← add_assoc, ← mul_assoc c]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hrel (abs_nonneg _))

variable {I : Type*} [Fintype I]

/-- p, w and v are square roots of probabilities at P, t and 2P-t.
K is the marked matrix with the square root of p's probability included.
A bound by B on each of the two Euclidean norms of the marginals suffices. -/
structure Clock (I : Type*) [Fintype I] (q : ℝ) where
  p : I → ℝ
  w : I → ℝ
  v : I → ℝ
  y : I → ℝ
  K : I → I → ℝ
  r : I → I → ℝ
  f : ℝ
  c : ℝ
  B : ℝ
  H : ℝ
  hp : ∀ j, 0 ≤ p j
  hw : ∀ j, 0 ≤ w j
  hv : ∀ j, 0 ≤ v j
  hK : ∀ i j, 0 ≤ K i j
  hr : ∀ i j, 0 ≤ r i j
  hf : 0 < f
  hc : 0 ≤ c
  mid : ∀ j, f * p j^2 = w j * v j
  fit : ∀ i j, y i = r i j * y j
  ratio : ∀ i j, q < r i j → r i j < 1 → w j ≤ c * w i
  source : Real.sqrt (∑ j, v j ^ 2) ≤ 1
  short : Real.sqrt (∑ j, (w j * |1-y j|)^2) ≤ H
  rows : Real.sqrt (∑ i, (∑ j, K i j)^2) ≤ B
  cols : Real.sqrt (∑ j, (∑ i, K i j)^2) ≤ B

variable {q : ℝ} (A : Clock I q)

def weight (a : I × I) := A.p a.2 * A.K a.1 a.2
def stepRatio (a : I × I) := A.r a.1 a.2
def g (j : I) := A.w j * |1-A.y j|

theorem marginals {b : ℝ} (u : I → ℝ) (hu : Real.sqrt (∑ i, u i^2) ≤ b) :
    (∑ i, ∑ j, u j * A.K i j) ≤ b * A.B ∧
    (∑ i, ∑ j, u i * A.K i j) ≤ b * A.B := by
  have hb := (Real.sqrt_nonneg _).trans hu
  constructor
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (Real.sum_mul_le_sqrt_mul_sqrt _ u (fun j => ∑ i, A.K i j)).trans
      (mul_le_mul hu A.cols (Real.sqrt_nonneg _) hb)
  · simp_rw [← Finset.mul_sum]
    exact (Real.sum_mul_le_sqrt_mul_sqrt _ u (fun i => ∑ j, A.K i j)).trans
      (mul_le_mul hu A.rows (Real.sqrt_nonneg _) hb)

theorem clock_bound (hq : 0 < q) {u : ℝ} (hl : 0 < u)
    (h : (1+A.c)*A.H ≤ u^2*A.f) (n : ℕ) :
    (∑ a : I × I, if q < stepRatio A a ∧ stepRatio A a < 1 then
      weight A a * stepRatio A a^n * (1-stepRatio A a) * (stepRatio A a-q) else 0)
      ≤ u * A.B := by
  have hf := A.hf
  have hc := A.hc
  have hg (i) : 0 ≤ g A i := mul_nonneg (A.hw i) (abs_nonneg _)
  have hb := (Real.sqrt_nonneg _).trans A.cols
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * u * A.f)
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, (u^2 * A.f * (A.v j * A.K i j) +
          g A j * A.K i j + A.c * (g A i * A.K i j)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hk := A.hK i j
      have hv := A.hv j
      have hgi := hg i
      have hgj := hg j
      simp only [stepRatio, weight]
      split_ifs with hz
      · have he := mul_le_mul_of_nonneg_right (edge n (A.hw j) hv hf hl hq
          (A.mid j) (A.fit i j) hz.1 hz.2 (A.ratio i j hz.1 hz.2)) hk
        unfold g
        linarith only [he]
      · rw [mul_zero]
        positivity
    _ ≤ u^2*A.f * (1*A.B) + A.H*A.B + A.c*(A.H*A.B) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h₁ := (marginals A A.v A.source).1
      have h₂ := marginals A (g A) A.short
      have hrow := h₂.2
      simp_rw [← Finset.mul_sum] at hrow
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂.1)
        (mul_le_mul_of_nonneg_left hrow hc)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h hb]

/-- A finite approximation at one tolerance. The scalar test bounds only
the mismatch between thermal probabilities and the two marked norms. -/
structure Witness (c : ℕ → ℝ) (q δ : ℝ) (n : ℕ) where
  size : ℕ
  data : Clock (Fin size) q
  u : ℝ
  pos : 0 < u
  price : (1+data.c)*data.H ≤ u^2*data.f
  budget : u * data.B ≤ δ
  approx : ∀ t, n ≤ t → t ≤ n+2 →
    |c t - mix Finset.univ (weight data) (stepRatio data) t| ≤ δ

theorem fixed_three {c : ℕ → ℝ} {δ : ℝ} {n : ℕ} (W : Witness c q δ n)
    (hq : 0 < q) (hu : q < 1) :
    changeAt c (n+1) ≤ q * changeAt c n + 5 * δ := by
  have hw (a) (_ : a ∈ Finset.univ) : 0 ≤ weight W.data a :=
    mul_nonneg (W.data.hp _) (W.data.hK _ _)
  have he := (band_upper Finset.univ (weight W.data) (stepRatio W.data)
    hw (fun i _ => W.data.hr _ _) n hu).trans
      ((clock_bound W.data hq W.pos W.price n).trans W.budget)
  have h0 := (abs_le.mp (W.approx n le_rfl (by omega))).1
  have h1 := (abs_le.mp (W.approx (n+1) (by omega) (by omega))).2
  have h2 := (abs_le.mp (W.approx (n+2) (by omega) le_rfl)).1
  have hd := (abs_nonneg _).trans (W.approx n le_rfl (by omega))
  unfold changeAt at he ⊢
  linarith only [he, h1, h2, mul_le_mul_of_nonneg_left h0 hq.le,
    mul_le_mul_of_nonneg_left h1 hq.le, mul_le_of_le_one_left hd hu.le]

def OnClocks {ι κ : Type*} (l : Filter κ) (C : ι → κ → ℕ → ℝ) (q : ℝ) :=
  ∀ i N, ∃ n ≥ N, ∀ δ : ℝ, 0 < δ → ∃ᶠ j in l, Nonempty (Witness (C i j) q δ n)

theorem regulator {ι κ : Type*} {l : Filter κ} {C : ι → κ → ℕ → ℝ}
    (hq : 0 < q) (hu : q < 1) (h : OnClocks l C q) : RegulatorTest l C q := by
  intro i N
  obtain ⟨n,hn,he⟩ := h i N
  refine ⟨n,hn,fun ε hε => ?_⟩
  refine (he (ε/5) (by positivity)).mono ?_
  rintro j ⟨W⟩
  exact (fixed_three W hq hu).trans_eq (by ring)

end UnifiedTheory.Clay.YangMills.WilsonClock
end
