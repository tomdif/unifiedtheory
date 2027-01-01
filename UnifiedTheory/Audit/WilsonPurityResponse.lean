/-
Finite scalar estimates from WILSON_PURITY_RESPONSE.md §§1–4.
The Wilson trace identities, calculus, transcendental enclosures and
the bound on the physical response are separate analytic inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonPurityResponse

/-- Projection onto the complement of a unit vector. -/
theorem projected_norm {ι : Type*} (s : Finset ι) (u w : ι → ℝ) {a : ℝ}
    (hu : ∑ i ∈ s, u i ^ 2 = 1) (ha : ∑ i ∈ s, w i * u i = a) :
    (∑ i ∈ s, (w i - a * u i) ^ 2) = (∑ i ∈ s, w i ^ 2) - a ^ 2 := by
  calc
    _ = (∑ i ∈ s, w i ^ 2) - 2 * a * (∑ i ∈ s, w i * u i) +
        a ^ 2 * (∑ i ∈ s, u i ^ 2) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [hu, ha]; ring

/-- A finite-coordinate version of the two Hilbert–Schmidt pairings. -/
theorem projected_cauchy {ι : Type*} (s : Finset ι) (u v w : ι → ℝ) {a : ℝ}
    (hu : ∑ i ∈ s, u i ^ 2 = 1) (ha : ∑ i ∈ s, w i * u i = a)
    (hv : ∑ i ∈ s, v i * u i = 0) :
    (∑ i ∈ s, v i * w i) ^ 2 ≤
      (∑ i ∈ s, v i ^ 2) * ((∑ i ∈ s, w i ^ 2) - a ^ 2) := by
  have hp : (∑ i ∈ s, v i * (w i - a * u i)) = ∑ i ∈ s, v i * w i := by
    calc
      _ = (∑ i ∈ s, v i * w i) - a * (∑ i ∈ s, v i * u i) := by
        simp only [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        ring
      _ = _ := by rw [hv, mul_zero, sub_zero]
  have hc := sum_mul_sq_le_sq_mul_sq s v (fun i => w i - a * u i)
  rw [hp, projected_norm s u w hu ha] at hc
  exact hc

/-- With zᵢ = λᵢⁿ, B is the positive square root of Z(2n). -/
theorem third_power {ι : Type*} (s : Finset ι) (z : ι → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (h : ∑ i ∈ s, z i ^ 2 = B ^ 2) :
    (∑ i ∈ s, z i ^ 3) ≤ B ^ 3 := by
  calc
    _ ≤ ∑ i ∈ s, B * z i ^ 2 := by
      refine sum_le_sum fun i hi => ?_
      have ht : z i ^ 2 ≤ B ^ 2 := by
        rw [← h]
        exact single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _) hi
      have hz : z i ≤ B := by nlinarith
      rw [show z i ^ 3 = z i * z i ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
    _ = _ := by rw [← mul_sum, h]; ring

theorem moment_ratio {A B Z : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (hz : Z ≤ B ^ 3) :
    A * Z / (B ^ 2) ^ 2 - 1 ≤ A / B - 1 := by
  have h := mul_le_mul_of_nonneg_left hz ha
  field_simp
  linarith only [h]

/-- The squared version of (2), with A / B = exp(R/2). -/
theorem purity_response {n C A B Z μ ν r : ℝ}
    (hc : 0 ≤ C) (ha : 0 ≤ A) (hb : 0 < B) (hz : Z ≤ B ^ 3)
    (hv : (ν - μ) ^ 2 ≤ C * (A * Z / (B ^ 2) ^ 2 - 1))
    (hr : r = 2 * n * (μ - ν)) :
    r ^ 2 ≤ 4 * n ^ 2 * C * (A / B - 1) := by
  have h := hv.trans (mul_le_mul_of_nonneg_left (moment_ratio ha hb hz) hc)
  rw [hr]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ n ^ 2 by positivity)]

theorem angle_response {n C h r : ℝ} (hh : 0 < h)
    (hr : r ^ 2 ≤ 4 * n ^ 2 * C * h ^ 2) :
    (r / (2 * h)) ^ 2 ≤ n ^ 2 * C := by
  field_simp
  linarith only [hr]

/-- With a = √p and d the difference of the two logarithmic slopes. -/
theorem perron_response {n p a d C r : ℝ}
    (ha : a ^ 2 = p) (hv : (a * d) ^ 2 ≤ C * (1 - p))
    (hr : r = n * p * d) :
    r ^ 2 ≤ n ^ 2 * p * (1 - p) * C := by
  have hp : 0 ≤ p := ha ▸ sq_nonneg a
  rw [mul_pow, ha] at hv
  rw [hr]
  linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg n) hp)]

theorem excitation_weight {p c : ℝ} (hc : 0 < c) (hp : c ^ 2 ≤ p) :
    1 / p - 1 ≤ (1 - c ^ 2) / c ^ 2 := by
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  field_simp
  linarith only [hp]

/-- The scalar cosine comparison uses the degree-six lower polynomial. -/
def cosLower (x : ℝ) : ℝ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720

theorem purity_threshold {p c x a : ℝ} (hx : 0 ≤ cosLower x)
    (hc : cosLower x ≤ c) (hp : c ^ 4 ≤ p) (ha : a < cosLower x ^ 4) :
    a < p :=
  ha.trans_le ((pow_le_pow_left₀ hx hc 4).trans hp)

theorem threshold_rows :
    (0 < cosLower (14 / 200) ∧ 99 / 100 < cosLower (14 / 200) ^ 4) ∧
    (0 < cosLower (31 / 200) ∧ 95 / 100 < cosLower (31 / 200) ^ 4) ∧
    (0 < cosLower (36 / 200) ∧ 93692 / 100000 < cosLower (36 / 200) ^ 4) := by
  norm_num [cosLower]

theorem physical_floor {D n U a : ℝ} (hD : 0 < D) (hn : 0 < n)
    (hu : 0 < U) (ha : 0 ≤ a) (h : n / D ≤ U) :
    a / U ≤ D * (a / n) := by
  rw [div_le_iff₀ hD] at h
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h ha]

/-- One enlargement by two ticks at the fixed aspect in §3. -/
theorem tick_step {n : ℝ} (hn : 10000 ≤ n) :
    0 < 2 / n ∧ 2 / n ≤ 1 / 5000 ∧ (n + 2) / n = 1 + 2 / n := by
  have hp : 0 < n := by linarith
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_, ?_⟩
  · linarith
  · field_simp

theorem cubic_secant {v v₀ : ℝ} (hv : 1 ≤ v) (h₀ : v ≤ v₀) :
    v ^ 3 - 1 ≤ 3 * v₀ ^ 2 * (v - 1) := by
  have h₂ := pow_le_pow_left₀ (show 0 ≤ v by linarith) h₀ 2
  have hc : v ^ 2 + v + 1 ≤ 3 * v₀ ^ 2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hv)]

/-- The enlarged intermediate cost fits below the displaced threshold.
The lower bound on Gd is the integrated derivative estimate of §3. -/
theorem intermediate_cost {v v₀ G H H₀ Gd f g : ℝ}
    (hv : 1 ≤ v) (h₀ : v ≤ v₀) (hp : 0 ≤ G + H)
    (hh : H ≤ H₀) (hgap : 3 * v₀ ^ 2 * (G + H₀) ≤ 8 * (f - g))
    (hd : 8 * (v - 1) * (f - g) ≤ Gd - G) :
    v ^ 3 * G + (v ^ 3 - 1) * H ≤ Gd := by
  have h₁ := mul_le_mul_of_nonneg_right (cubic_secant hv h₀) hp
  have h₂ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 3 * v₀ ^ 2 * (v - 1) from
    mul_nonneg (by positivity) (sub_nonneg.mpr hv))
  have h₃ := mul_le_mul_of_nonneg_right hgap (sub_nonneg.mpr hv)
  linarith only [h₁, h₂, h₃, hd]

/-- Rational endpoint enclosures suffice for the intermediate cost check. -/
theorem intermediate_margin {G H₀ f g : ℝ}
    (hg : G ≤ 994 / 100000) (hh : H₀ ≤ 29 / 100000)
    (hf : 496 / 100000 ≤ f) (hl : g ≤ 25 / 1000000) :
    3 * (1 + 1 / 5000) ^ 2 * (G + H₀) < 8 * (f - g) := by
  linarith

theorem enlargement_at_one (Yt Yx H : ℝ) :
    2 * (1 : ℝ) ^ 3 * Yt - 1 ^ 4 * Yx + (1 ^ 4 - 1) * H = 2 * Yt - Yx := by
  ring

/-- Bound the expression for F' at fixed d. Inputs A and f correspond
to Y(ut) and f(ut) while B and g denote Y(t) and f(vt). -/
theorem spatial_derivative {u v x A B f g Yx H : ℝ}
    (hu : 1 ≤ u) (hv : u ≤ v) (hx : 0 ≤ x) (ha : A ≤ B) (hb : 0 ≤ B)
    (hf : g ≤ f) (hg : 0 ≤ g) (hy : 0 ≤ Yx) (hh : 0 ≤ H) :
    6 * u ^ 2 * A - x * u ^ 3 * f - 4 * u ^ 3 * Yx + 4 * u ^ 3 * H ≤
      -(x * g + 4 * Yx - 6 * v ^ 2 * B - 4 * v ^ 3 * H) := by
  have hp : 0 ≤ u := by linarith
  have hu₃ : 1 ≤ u ^ 3 := by simpa using pow_le_pow_left₀ zero_le_one hu 3
  have h₁ := mul_le_mul_of_nonneg_left ha (sq_nonneg u)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hv 2) hb
  have h₃ := mul_le_mul_of_nonneg_left hf (mul_nonneg hx (pow_nonneg hp 3))
  have h₄ := mul_le_mul_of_nonneg_right hu₃ (mul_nonneg hx hg)
  have h₅ := mul_le_mul_of_nonneg_right hu₃ hy
  have h₆ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hv 3) hh
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

theorem spatial_drop {G S ε F R : ℝ}
    (hF : F - G ≤ -S * ε) (hR : R ≤ F) :
    R ≤ G - S * ε := by linarith

/-- Endpoint inputs are outward rounded values for f(v₀t), Y(x),
Y(t), H(x-d₀), respectively. -/
theorem spatial_margin {A B C H : ℝ}
    (ha : 496156 / 100000000 ≤ A) (hb : 2491 / 100000000 ≤ B)
    (hc : C ≤ 497918 / 100000000) (hh : H ≤ 28945 / 100000000) :
    2164 / 100000 < 53 / 5 * A + 4 * B -
      6 * (1 + 1 / 5000) ^ 2 * C - 4 * (1 + 1 / 5000) ^ 3 * H := by
  linarith

theorem response_margin {S χ : ℝ} (hs : 2164 / 100000 < S)
    (hχ : 0 < χ) (hu : χ ≤ 14113 / 100000) :
    1533 / 10000 < S / χ := by
  rw [lt_div_iff₀ hχ]
  linarith

/-- Upper clipping and lower clipping both preserve monotonicity. -/
def clip (lo hi y : ℝ) : ℝ := min hi (max lo y)

theorem clip_mono (lo hi : ℝ) {x y : ℝ} (h : x ≤ y) :
    clip lo hi x ≤ clip lo hi y :=
  min_le_min le_rfl (max_le_max le_rfl h)

theorem clip_crossing {G a b w : ℝ} (hw : 0 ≤ w) (ha : a ≤ G - w) (hb : G ≤ b) :
    clip (G - w) G b - clip (G - w) G a = w := by
  unfold clip
  have ht : G - w ≤ G := by linarith
  rw [max_eq_left ha, min_eq_right ht, max_eq_right (ht.trans hb), min_eq_left hb]
  ring

/-- M is the band measure, A the integrated positive response there,
and Δ the length of the available coupling interval. -/
theorem band_crossing {G a b S ε A U M Δ : ℝ}
    (hs : 0 < S) (he : 0 < ε) (hu : 0 < U)
    (ha : a ≤ G - S * ε) (hb : G ≤ b)
    (hc : clip (G - S * ε) G b - clip (G - S * ε) G a ≤ A)
    (hupp : A ≤ U * M) (hm : M ≤ Δ) :
    0 < M ∧ S * ε / U ≤ Δ := by
  rw [clip_crossing (mul_pos hs he).le ha hb] at hc
  constructor
  · by_contra! h
    exact (mul_pos hs he).not_ge (hc.trans (hupp.trans (mul_nonpos_of_nonneg_of_nonpos hu.le h)))
  · rw [div_le_iff₀ hu, mul_comm Δ]
    exact hc.trans (hupp.trans (mul_le_mul_of_nonneg_left hm hu.le))

/-- Loss from using the capped logarithmic increment. -/
theorem capped_step {S s U d ε δ Δ : ℝ}
    (hs : 0 ≤ s) (hS : 0 < S) (hu : 0 < U)
    (hd : 0 ≤ d) (he : d ≤ ε) (hδ : 0 ≤ δ)
    (hr : 1 - δ ≤ s / S) (hΔ : s * ε / U ≤ Δ) :
    d * min 1 (S / U) - d * δ ≤ Δ := by
  let r := min 1 (S / U)
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hr₂ : r ≤ S / U := min_le_right _ _
  have hr₀ : 0 ≤ r := le_min zero_le_one (by positivity)
  calc
    _ ≤ d * ((1 - δ) * r) := by
      linarith only [mul_le_mul_of_nonneg_left hr₁ (mul_nonneg hd hδ)]
    _ ≤ d * (s / S * r) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr hr₀) hd
    _ ≤ d * (s / S * (S / U)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hr₂ (by positivity)) hd
    _ = s * d / U := by field_simp
    _ ≤ s * ε / U := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hs) hu.le
    _ ≤ Δ := hΔ

/-- Convert the squared derivative estimate on the band to a positive-part
bound. Here A is m times the square root of the covariance. -/
theorem band_derivative {r A χ T : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ χ)
    (ht : 4 * (T - 1) ≤ χ ^ 2) (hr : r ^ 2 ≤ 4 * A ^ 2 * (T - 1)) :
    max 0 r ≤ χ * A := by
  have h₁ : r ^ 2 ≤ (χ * A) ^ 2 := by
    linarith only [hr, mul_le_mul_of_nonneg_right ht (sq_nonneg A)]
  have h₂ := mul_nonneg hc ha
  exact max_le h₂ (by nlinarith)

/-- The logarithmic mesh is bounded by 2/n. The loss d K/n is no
larger than a difference of two successive reciprocal potentials. -/
theorem reciprocal_error {n K d : ℝ} (hn : 2 ≤ n) (hk : 0 ≤ K) (hd : d ≤ 2 / n) :
    d * (K / n) ≤ 2 * K / n - 2 * K / (n + 2) := by
  have hp : 0 < n := by linarith
  calc
    _ ≤ (2 / n) * (K / n) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ ≤ _ := by
      field_simp
      linarith only [mul_nonneg hk (sub_nonneg.mpr hn)]

theorem crossing_step {n S s U d ε K B B' : ℝ}
    (hn : 2 ≤ n) (hk : 0 ≤ K) (hs : 0 ≤ s) (hS : 0 < S) (hu : 0 < U)
    (hd : 0 ≤ d) (he : d ≤ ε) (hm : d ≤ 2 / n)
    (hr : 1 - K / n ≤ s / S) (hΔ : s * ε / U ≤ B' - B) :
    d * min 1 (S / U) ≤ (B' - 2 * K / (n + 2)) - (B - 2 * K / n) := by
  have hp : 0 < n := by linarith
  have hc := capped_step hs hS hu hd he (show 0 ≤ K / n by positivity) hr hΔ
  linarith only [hc, reciprocal_error hn hk hm]

/-- Sum over successive even sizes using the index of the step. -/
theorem crossing_sum (B n t : ℕ → ℝ) (K : ℝ) (N : ℕ)
    (h : ∀ i ∈ range N,
      t i ≤ (B (i + 1) - 2 * K / n (i + 1)) - (B i - 2 * K / n i)) :
    B 0 + (∑ i ∈ range N, t i) - 2 * K / n 0 + 2 * K / n N ≤ B N := by
  have ht := sum_le_sum h
  rw [sum_range_sub (fun i => B i - 2 * K / n i)] at ht
  linarith only [ht]

/-- The finite form of (6) with the explicit total error 2 K / n₀.
The input on s i / S is the relative rate of convergence of Sₙ. -/
theorem crossing_telescope (B n s U d : ℕ → ℝ) {S K : ℝ} (N : ℕ)
    (hS : 0 < S) (hk : 0 ≤ K) (hn : ∀ i, 2 ≤ n i)
    (hn' : ∀ i, n (i + 1) = n i + 2)
    (hs : ∀ i ∈ range N, 0 ≤ s i)
    (hu : ∀ i ∈ range N, 0 < U i)
    (hd : ∀ i ∈ range N, 0 ≤ d i ∧ d i ≤ 2 / n i)
    (hr : ∀ i ∈ range N, 1 - K / n i ≤ s i / S)
    (hΔ : ∀ i ∈ range N, s i * (2 / n i) / U i ≤ B (i + 1) - B i) :
    B 0 + (∑ i ∈ range N, d i * min 1 (S / U i)) - 2 * K / n 0 ≤ B N := by
  have ht := crossing_sum B n (fun i => d i * min 1 (S / U i)) K N (by
    intro i hi
    rw [hn' i]
    exact crossing_step (hn i) hk (hs i hi) hS (hu i hi) (hd i hi).1 (hd i hi).2
      (hd i hi).2 (hr i hi) (hΔ i hi))
  have hp : 0 < n N := by linarith only [hn N]
  exact (le_add_of_nonneg_right (show 0 ≤ 2 * K / n N by positivity)).trans ht

/-- Explicit rate for the relative-error input in the telescope. In the
notes f,g,Y,H,H' denote f(t),f(vt),Y(t),H(x),H(x-d). The bounds for
f-g and H'-H use the derivatives of the binary functions. -/
theorem margin_error {v f g Y H H' S s : ℝ}
    (hv : 1 ≤ v) (h₀ : v ≤ 5001 / 5000)
    (hf : f - g ≤ (53 / 10) * (5 / 1000) * (v - 1))
    (hy : Y ≤ 5 / 1000) (hh : H' ≤ 29 / 100000)
    (hd : H' - H ≤ 8 * (53 / 5) * (25 / 1000000) * (v - 1))
    (hs : S - s = (53 / 5) * (f - g) + 6 * (v ^ 2 - 1) * Y +
      4 * (v ^ 3 * H' - H)) :
    S - s ≤ 353 / 1000 * (v - 1) := by
  have h₂ : 0 ≤ v ^ 2 - 1 := by nlinarith
  have h₃ : 0 ≤ v ^ 3 - 1 := by
    have ht : 1 ≤ v ^ 3 := by simpa using pow_le_pow_left₀ zero_le_one hv 3
    exact sub_nonneg.mpr ht
  have ha : v ^ 2 - 1 ≤ (5001 / 5000 + 1) * (v - 1) := by
    linarith only [mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hv)]
  have hb := cubic_secant hv h₀
  linarith only [hs, hf, hd, mul_le_mul_of_nonneg_left hy h₂,
    mul_le_mul_of_nonneg_left hh h₃, ha, hb, hv]

theorem relative_margin {n S s : ℝ} (hn : 0 < n)
    (hS : 2164 / 100000 < S) (hs : S - s ≤ 353 / 1000 * (2 / n)) :
    1 - 33 / n ≤ s / S := by
  have hp : 0 < S := by linarith
  rw [le_div_iff₀ hp]
  field_simp at hs ⊢
  linarith only [hs, hS]

/-! ## Disjoint open bands and the finite energy test (§7)

Index i represents size n₀ + 2i. Step i ends at size n₀ + 2(i+1).
The spatial implication is evaluated at a single common coupling. -/

def InBand (G : ℝ) (R w : ℕ → ℝ) (i : ℕ) : Prop :=
  G - w i < R (i + 1) ∧ R (i + 1) < G

/-- Success at one size propagates through the finite list. -/
theorem propagate_success {G : ℝ} {N i j : ℕ} {R w : ℕ → ℝ}
    (hw : ∀ k < N, 0 ≤ w k)
    (hstep : ∀ k < N, R k ≤ G → R (k + 1) ≤ G - w k)
    (hs : R i ≤ G) (hij : i ≤ j) (hj : j ≤ N) :
    R j ≤ G := by
  induction j, hij using Nat.le_induction with
  | base => exact hs
  | succ j _ ih =>
    exact (hstep j hj (ih (by omega))).trans (sub_le_self G (hw j hj))

/-- A later band is impossible, even if the earlier cost just meets G. -/
theorem exclude_later_band {G : ℝ} {N i j : ℕ} {R w : ℕ → ℝ}
    (hw : ∀ k < N, 0 ≤ w k)
    (hstep : ∀ k < N, R k ≤ G → R (k + 1) ≤ G - w k)
    (hi : R (i + 1) ≤ G) (hij : i < j) (hj : j < N) :
    ¬ InBand G R w j := by
  have h := propagate_success hw hstep hi hij hj.le
  exact fun hband => hband.1.not_ge (hstep j hj h)

theorem disjoint_bands {G : ℝ} {N i j : ℕ} {R w : ℕ → ℝ}
    (hw : ∀ k < N, 0 ≤ w k)
    (hstep : ∀ k < N, R k ≤ G → R (k + 1) ≤ G - w k)
    (hi : i < N) (hj : j < N)
    (ha : InBand G R w i) (hb : InBand G R w j) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (exclude_later_band hw hstep ha.2.le h hj hb).elim
  · exact h
  · exact (exclude_later_band hw hstep hb.2.le h hi ha).elim

/-- The square of the response on the disjoint union has no cross terms. -/
theorem band_square {G : ℝ} {N : ℕ} {R w : ℕ → ℝ}
    (hw : ∀ k < N, 0 ≤ w k)
    (hstep : ∀ k < N, R k ≤ G → R (k + 1) ≤ G - w k)
    (W : ℕ → ℝ) (hsupp : ∀ i < N, W i ≠ 0 → InBand G R w i) :
    (∑ i ∈ range N, W i) ^ 2 = ∑ i ∈ range N, W i ^ 2 := by
  classical
  by_cases h : ∃ k ∈ range N, W k ≠ 0
  · obtain ⟨k, hk, hne⟩ := h
    have hz : ∀ i ∈ range N, i ≠ k → W i = 0 := by
      intro i hi hne'
      by_contra hi'
      exact hne' (disjoint_bands hw hstep (mem_range.mp hi) (mem_range.mp hk)
        (hsupp i (mem_range.mp hi) hi') (hsupp k (mem_range.mp hk) hne))
    rw [sum_eq_single_of_mem k hk hz]
    symm
    exact sum_eq_single_of_mem k hk (fun i hi hik => by rw [hz i hi hik]; norm_num)
  · have hzero : ∀ i ∈ range N, W i = 0 := fun i hi => by
      by_contra hne
      exact h ⟨i, hi, hne⟩
    rw [sum_eq_zero hzero, sum_eq_zero (f := fun i => W i ^ 2)
      (fun i hi => by simp [hzero i hi])]
    norm_num

/-- Failure at size N saturates every summand in the signed primitive (13). -/
theorem saturated_response {G : ℝ} {N : ℕ} {R w : ℕ → ℝ}
    (hw : ∀ k < N, 0 ≤ w k)
    (hstep : ∀ k < N, R k ≤ G → R (k + 1) ≤ G - w k)
    (hbad : G < R N) :
    (∑ i ∈ range N, clip 0 (w i) (R (i + 1) - G + w i)) =
      ∑ i ∈ range N, w i := by
  refine sum_congr rfl fun i hi => ?_
  have h : G < R (i + 1) := by
    by_contra! hle
    exact hbad.not_ge (propagate_success hw hstep hle (mem_range.mp hi) le_rfl)
  unfold clip
  exact min_eq_left ((show w i ≤ R (i + 1) - G + w i by linarith).trans
    (le_max_right 0 _))

/-- One width estimate from the relative lower bound for Sₙ. -/
theorem width_step {n S s d : ℝ} (hn : 2 ≤ n) (hs : 0 ≤ s) (hS : 0 < S)
    (hd : 0 ≤ d) (hd' : d ≤ 2 / n) (hr : 1 - 33 / n ≤ s / S) :
    d * (1 - 33 / n) ≤ (2 * s / n) / S := by
  calc
    _ ≤ d * (s / S) := mul_le_mul_of_nonneg_left hr hd
    _ ≤ 2 / n * (s / S) := mul_le_mul_of_nonneg_right hd' (by positivity)
    _ = _ := by
      have hp : 0 < n := by linarith
      field_simp

/-- Here L i is the logarithm of n i. Only its finite increments enter. -/
theorem width_telescope {N : ℕ} (L n w : ℕ → ℝ) {S : ℝ}
    (hn : ∀ i, 2 ≤ n i) (hn' : ∀ i, n (i + 1) = n i + 2)
    (hd : ∀ i < N, L (i + 1) - L i ≤ 2 / n i)
    (hw : ∀ i < N, (L (i + 1) - L i) * (1 - 33 / n i) ≤ w i / S) :
    L N - L 0 - 66 / n 0 ≤ (∑ i ∈ range N, w i) / S := by
  have hsum := sum_le_sum (s := range N) (f := fun i => L (i + 1) - L i)
    (g := fun i => w i / S + ((-(66 / n (i + 1))) - (-(66 / n i)))) (by
      intro i hi
      have hl := hd i (mem_range.mp hi)
      have he := reciprocal_error (hn i) (by norm_num : (0 : ℝ) ≤ 33) hl
      dsimp only
      rw [hn' i]
      norm_num at he
      linarith only [he, hw i (mem_range.mp hi)])
  have hdiv : (∑ i ∈ range N, w i / S) = (∑ i ∈ range N, w i) / S := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sum_range_sub, sum_add_distrib, sum_range_sub (fun i => -(66 / n i)), hdiv] at hsum
  have hpos : 0 < n N := by linarith only [hn N]
  linarith only [hsum, show 0 ≤ 66 / n N by positivity]

/-- The finite weighted Cauchy inequality underlying the last part of (14). -/
theorem energy_cauchy {ι : Type*} (s : Finset ι) (p W : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i * W i) ^ 2 ≤ (∑ i ∈ s, p i) * ∑ i ∈ s, p i * W i ^ 2 := by
  refine sum_sq_le_sum_mul_sum_of_sq_eq_mul s hp
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)) ?_
  intro i _
  ring

/-- B denotes the logarithmic bracket in (14), A the signed integrated
response, W the integrated envelope and E its integrated square. -/
theorem energy_lower {B S χ A W E b : ℝ} (hB : 0 ≤ B) (hs : 0 < S) (hc : 0 < χ)
    (hA : B ≤ A / S) (hw : A ≤ χ * W) (he : W ^ 2 ≤ b * E) :
    (S / χ) ^ 2 * B ^ 2 ≤ b * E := by
  have h : S / χ * B ≤ W := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    rw [le_div_iff₀ hs] at hA
    linarith only [hA, hw]
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans he

/-- The strict response threshold (15). The clipped integral identity
(13) and integral Cauchy bound are hypotheses, with the latter allowed
to use any upper bound on the active energy. -/
theorem finite_energy_test {N : ℕ} (L n R w : ℕ → ℝ) {G S χ A W E b : ℝ}
    (hw : ∀ i < N, 0 ≤ w i)
    (hstep : ∀ i < N, R i ≤ G → R (i + 1) ≤ G - w i)
    (hn : ∀ i, 2 ≤ n i) (hn' : ∀ i, n (i + 1) = n i + 2)
    (hd : ∀ i < N, L (i + 1) - L i ≤ 2 / n i)
    (hwidth : ∀ i < N, (L (i + 1) - L i) * (1 - 33 / n i) ≤ w i / S)
    (hs : 0 < S) (hc : 0 < χ) (hB : 0 < L N - L 0 - 66 / n 0)
    (hid : A = ∑ i ∈ range N, clip 0 (w i) (R (i + 1) - G + w i))
    (hupper : A ≤ χ * W) (he : W ^ 2 ≤ b * E)
    (hsmall : b * E < (S / χ) ^ 2 * (L N - L 0 - 66 / n 0) ^ 2) :
    R N ≤ G := by
  by_contra! hbad
  rw [saturated_response hw hstep hbad] at hid
  have hl : L N - L 0 - 66 / n 0 ≤ A / S := by
    rw [hid]
    exact width_telescope L n w hn hn' hd hwidth
  exact hsmall.not_ge (energy_lower hB.le hs hc hl hupper he)

end UnifiedTheory.Audit.WilsonPurityResponse
