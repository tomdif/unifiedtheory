/-
  LayerA/AbelianCurvatureHeatTransport.lean — axial reconstruction and the
  abelian transport bound, equations (19)–(20) of
  ABELIAN_CURVATURE_HEAT_LIMIT.md, at one fixed time.

  Inputs (hypotheses, supplied elsewhere for the heat model):
  * a continuum curvature `f` that is continuous and `L`-Lipschitz in each
    variable (the positive-time smoothing bound (12));
  * lattice curvature values `fn a j` within `E` of `f (a h) (j h)` (the nodal
    bound (17)).

  Proved here:
  * `axialPotential` is the unique `a_y` with `∂_x a_y = f`, `a_y(0, y) = 0`;
  * `phase_error`: the lattice phase `h² Σ_{a<i} fn a j` of a vertical link
    differs from the continuum phase `∫∫ f` over the same edge strip by at most
    `i h (h E + 2 L h²)`;
  * `wilson_path_error`: for any word of `m` vertical links inside `n h ≤ 1`,
    with arbitrary orientations and repetitions, the lattice and continuum
    U(1) transports differ by at most `(m h)(E + 2 L h)`.

  The constant `2 L` is cruder than the `L` of (20), which uses the exact
  `h²/2` cell integrals. Horizontal links are trivial in axial gauge. This is
  the U(1) model only.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace UnifiedTheory.LayerA.AbelianCurvatureHeatTransport

open MeasureTheory intervalIntegral Finset

/-- Continuity plus a Lipschitz bound in each variable. -/
structure Regular (f : ℝ → ℝ → ℝ) (L : ℝ) : Prop where
  cont : Continuous (Function.uncurry f)
  lipX : ∀ s s' y, |f s y - f s' y| ≤ L * |s - s'|
  lipY : ∀ s y y', |f s y - f s y'| ≤ L * |y - y'|

theorem Regular.nonneg {f : ℝ → ℝ → ℝ} {L : ℝ} (hf : Regular f L) : 0 ≤ L := by
  have := hf.lipX 1 0 0
  simp only [sub_zero, abs_one, mul_one] at this
  exact (abs_nonneg _).trans this

theorem Regular.cont2 {f : ℝ → ℝ → ℝ} {L : ℝ} (hf : Regular f L) {α : Type*}
    [TopologicalSpace α] {g₁ g₂ : α → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂) :
    Continuous (fun a => f (g₁ a) (g₂ a)) :=
  hf.cont.comp (h₁.prodMk h₂)

/-- The axial potential `a_y(x, y) = ∫₀ˣ f(s, y) ds` of (19). -/
def axialPotential (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, f s y

theorem axialPotential_zero (f : ℝ → ℝ → ℝ) (y : ℝ) : axialPotential f 0 y = 0 := by
  simp [axialPotential]

theorem axialPotential_hasDerivAt {f : ℝ → ℝ → ℝ} {L : ℝ} (hf : Regular f L) (x y : ℝ) :
    HasDerivAt (fun x => axialPotential f x y) (f x y) x := by
  have hc : Continuous (fun s => f s y) := hf.cont2 continuous_id continuous_const
  exact integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Uniqueness of the axial representative: curvature plus `a_y(0,y) = 0`
determine the potential. -/
theorem axialPotential_unique {f : ℝ → ℝ → ℝ} {L : ℝ} (hf : Regular f L) (y : ℝ)
    (a : ℝ → ℝ) (ha : ∀ x, HasDerivAt a (f x y) x) (h0 : a 0 = 0) (x : ℝ) :
    a x = axialPotential f x y := by
  have hc : Continuous (fun s => f s y) := hf.cont2 continuous_id continuous_const
  have := integral_eq_sub_of_hasDerivAt (fun s _ => ha s) (hc.intervalIntegrable 0 x)
  unfold axialPotential
  rw [this, h0, sub_zero]

/-- One-cell quadrature error for a function with a pointwise oscillation bound. -/
theorem cell_error (g : ℝ → ℝ) (hg : Continuous g) (p h D : ℝ) (hh : 0 ≤ h)
    (hD : ∀ s ∈ Set.uIoc p (p + h), |g p - g s| ≤ D) :
    |h * g p - ∫ s in p..(p + h), g s| ≤ D * h := by
  have e1 : h * g p = ∫ _s in p..(p + h), g p := by
    rw [intervalIntegral.integral_const]; simp
  rw [e1, ← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]
  have := norm_integral_le_of_norm_le_const (a := p) (b := p + h) (C := D)
    (f := fun s => g p - g s) (fun s hs => by rw [Real.norm_eq_abs]; exact hD s hs)
  rw [Real.norm_eq_abs] at this
  refine this.trans_eq ?_
  rw [add_sub_cancel_left, abs_of_nonneg hh]

theorem mem_uIoc_dist {p h s : ℝ} (hh : 0 ≤ h) (hs : s ∈ Set.uIoc p (p + h)) :
    |p - s| ≤ h := by
  rw [Set.uIoc_of_le (by linarith)] at hs
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2]

/-- Riemann-sum error in `x` at fixed height. -/
theorem riemann_x {f : ℝ → ℝ → ℝ} {L : ℝ} (hf : Regular f L) (h y : ℝ) (hh : 0 ≤ h)
    (i : ℕ) :
    |h * ∑ a ∈ range i, f ((a : ℝ) * h) y - axialPotential f ((i : ℝ) * h) y|
      ≤ (i : ℝ) * (L * h * h) := by
  have hL := hf.nonneg
  have hc : Continuous (fun s => f s y) := hf.cont2 continuous_id continuous_const
  have hsum := sum_integral_adjacent_intervals (f := fun s => f s y) (μ := volume)
    (a := fun k : ℕ => (k : ℝ) * h) (n := i) (fun k _ => hc.intervalIntegrable _ _)
  simp only [Nat.cast_zero, zero_mul] at hsum
  unfold axialPotential
  rw [← hsum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hcell : ∀ a ∈ range i,
      |h * f ((a : ℝ) * h) y - ∫ s in ((a : ℝ) * h)..(((a + 1 : ℕ) : ℝ) * h), f s y|
        ≤ L * h * h := by
    intro a _
    have e : (((a + 1 : ℕ) : ℝ)) * h = (a : ℝ) * h + h := by push_cast; ring
    rw [e]
    refine cell_error (fun s => f s y) hc _ h (L * h) hh (fun s hs => ?_)
    exact (hf.lipX _ _ _).trans (mul_le_mul_of_nonneg_left (mem_uIoc_dist hh hs) hL)
  refine (sum_le_sum hcell).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

theorem axialPotential_lipY {f : ℝ → ℝ → ℝ} {L : ℝ} (hf : Regular f L) (x y y' : ℝ)
    (hx : 0 ≤ x) :
    |axialPotential f x y - axialPotential f x y'| ≤ x * L * |y - y'| := by
  have hc : ∀ r, Continuous (fun s => f s r) := fun r =>
    hf.cont2 continuous_id continuous_const
  unfold axialPotential
  rw [← intervalIntegral.integral_sub ((hc y).intervalIntegrable _ _)
    ((hc y').intervalIntegrable _ _)]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := L * |y - y'|)
    (f := fun s => f s y - f s y') (fun s _ => by rw [Real.norm_eq_abs]; exact hf.lipY s y y')
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx] at this
  linarith

theorem axialPotential_continuous {f : ℝ → ℝ → ℝ} {L : ℝ} (hf : Regular f L) (x : ℝ) :
    Continuous (fun r => axialPotential f x r) := by
  have hu : Continuous (Function.uncurry fun r s : ℝ => f s r) :=
    hf.cont.comp (continuous_snd.prodMk continuous_fst)
  exact continuous_parametric_intervalIntegral_of_continuous' hu 0 x

/-- Continuum phase of the vertical edge at column `i`, row `j`. -/
def continuumPhase (f : ℝ → ℝ → ℝ) (h : ℝ) (i j : ℕ) : ℝ :=
  ∫ r in ((j : ℝ) * h)..((j : ℝ) * h + h), axialPotential f ((i : ℝ) * h) r

/-- Lattice phase of the same edge in axial gauge: the plaquette curvatures to its left. -/
def latticePhase (fn : ℕ → ℕ → ℝ) (h : ℝ) (i j : ℕ) : ℝ :=
  h ^ 2 * ∑ a ∈ range i, fn a j

/-- **Vertical-link phase error.** -/
theorem phase_error {f : ℝ → ℝ → ℝ} {L : ℝ} (hf : Regular f L) (fn : ℕ → ℕ → ℝ)
    (h E : ℝ) (hh : 0 ≤ h) (i j : ℕ)
    (hE : ∀ a < i, |fn a j - f ((a : ℝ) * h) ((j : ℝ) * h)| ≤ E) :
    |latticePhase fn h i j - continuumPhase f h i j|
      ≤ (i : ℝ) * h * (h * E + 2 * L * h ^ 2) := by
  have hL := hf.nonneg
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  set y := (j : ℝ) * h with hy
  set S := ∑ a ∈ range i, f ((a : ℝ) * h) y with hS
  have h1 : |h ^ 2 * ∑ a ∈ range i, fn a j - h ^ 2 * S| ≤ h ^ 2 * ((i : ℝ) * E) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), hS, ← sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun a ha => hE a (mem_range.1 ha)).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have h2 : |h * (h * S - axialPotential f ((i : ℝ) * h) y)| ≤ h * ((i : ℝ) * (L * h * h)) := by
    rw [abs_mul, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (riemann_x hf h y hh i) hh
  have h3 : |h * axialPotential f ((i : ℝ) * h) y - continuumPhase f h i j|
      ≤ (i : ℝ) * h * L * h * h := by
    unfold continuumPhase
    refine cell_error (fun r => axialPotential f ((i : ℝ) * h) r)
      (axialPotential_continuous hf _) y h ((i : ℝ) * h * L * h) hh (fun s hs => ?_)
    refine (axialPotential_lipY hf _ _ _ (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (mem_uIoc_dist hh hs) (by positivity)
  have e : latticePhase fn h i j - continuumPhase f h i j
      = (h ^ 2 * ∑ a ∈ range i, fn a j - h ^ 2 * S)
        + h * (h * S - axialPotential f ((i : ℝ) * h) y)
        + (h * axialPotential f ((i : ℝ) * h) y - continuumPhase f h i j) := by
    unfold latticePhase; ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  have : h ^ 2 * ((i : ℝ) * E) + h * ((i : ℝ) * (L * h * h)) + (i : ℝ) * h * L * h * h
      = (i : ℝ) * h * (h * E + 2 * L * h ^ 2) := by ring
  linarith

theorem norm_exp_I_sub_le (u v : ℝ) :
    ‖Complex.exp (Complex.I * u) - Complex.exp (Complex.I * v)‖ ≤ |u - v| := by
  have e : Complex.exp (Complex.I * u) - Complex.exp (Complex.I * v)
      = Complex.exp (Complex.I * v) * (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hn : ‖Complex.exp (Complex.I * v)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I v
  rw [e, norm_mul, hn, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

/-- U(1) transport along a word of `m` vertical links: link `k` sits at column
`cols k`, row `rows k`, with orientation sign `sgn k`. -/
def transport (phase : ℕ → ℕ → ℝ) (m : ℕ) (cols rows : ℕ → ℕ) (sgn : ℕ → ℝ) : ℂ :=
  ∏ k ∈ range m, Complex.exp (Complex.I * ((sgn k * phase (cols k) (rows k) : ℝ) : ℂ))

theorem transport_eq_exp_sum (phase : ℕ → ℕ → ℝ) (m : ℕ) (cols rows : ℕ → ℕ) (sgn : ℕ → ℝ) :
    transport phase m cols rows sgn
      = Complex.exp (Complex.I * ((∑ k ∈ range m, sgn k * phase (cols k) (rows k) : ℝ) : ℂ)) := by
  unfold transport
  rw [← Complex.exp_sum, Complex.ofReal_sum, mul_sum]

/-- **Abelian transport bound (20).** For every word of `m` vertical links in
the first `n` columns, `n h ≤ 1`, with any orientations and repetitions, the
lattice transport is within `(m h)(E + 2 L h)` of the continuum transport of
the axial connection along the same grid path. -/
theorem wilson_path_error {f : ℝ → ℝ → ℝ} {L : ℝ} (hf : Regular f L) (fn : ℕ → ℕ → ℝ)
    (h E : ℝ) (hh : 0 ≤ h) (hE0 : 0 ≤ E) (m n : ℕ) (cols rows : ℕ → ℕ) (sgn : ℕ → ℝ)
    (hsgn : ∀ k, |sgn k| = 1) (hcols : ∀ k < m, cols k ≤ n) (hn : (n : ℝ) * h ≤ 1)
    (hE : ∀ a j, |fn a j - f ((a : ℝ) * h) ((j : ℝ) * h)| ≤ E) :
    ‖transport (latticePhase fn h) m cols rows sgn
        - transport (continuumPhase f h) m cols rows sgn‖
      ≤ (m : ℝ) * h * (E + 2 * L * h) := by
  have hL := hf.nonneg
  rw [transport_eq_exp_sum, transport_eq_exp_sum]
  refine (norm_exp_I_sub_le _ _).trans ?_
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hlink : ∀ k ∈ range m,
      |sgn k * latticePhase fn h (cols k) (rows k)
          - sgn k * continuumPhase f h (cols k) (rows k)| ≤ h * (E + 2 * L * h) := by
    intro k hk
    rw [← mul_sub, abs_mul, hsgn, one_mul]
    refine (phase_error hf fn h E hh (cols k) (rows k) (fun a _ => hE a _)).trans ?_
    have hc : ((cols k : ℕ) : ℝ) * h ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hcols k (mem_range.1 hk))) hh).trans hn
    have hpos : 0 ≤ h * E + 2 * L * h ^ 2 := by positivity
    calc ((cols k : ℕ) : ℝ) * h * (h * E + 2 * L * h ^ 2)
        ≤ 1 * (h * E + 2 * L * h ^ 2) := mul_le_mul_of_nonneg_right hc hpos
      _ = h * (E + 2 * L * h) := by ring
  refine (sum_le_sum hlink).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

end UnifiedTheory.LayerA.AbelianCurvatureHeatTransport
