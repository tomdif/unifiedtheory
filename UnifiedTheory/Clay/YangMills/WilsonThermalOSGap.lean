import UnifiedTheory.Clay.YangMills.OSPhysicalDecay
import UnifiedTheory.Clay.YangMills.TunedRenormalizedDynamics

/-!
A finite thermal criterion for the reconstructed OS Hamiltonian.
The power in a trace is counted in units of *two* physical time units.
All matrices are finite lists which may grow along the extraction.
No Wilson estimates or Yang--Mills construction are assumed by the algebraic lemmas.
-/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonThermalOSGap
noncomputable section
open MeasureTheory Filter ContinuumControl PeriodicLattice4 OSPositiveTimeKernel
open KernelHilbertCompletion OSScalarDynamics
open scoped NNReal Topology

/-- The vacuum is indexed by 0. Only the positive transfer spectrum is retained.
The matrix entry at i,k includes the inverse free collar and the inverse square
root of the partition function. Its diagonal has zero thermal mean. -/
structure Slice where
  s : Finset ℕ
  vac : 0 ∈ s
  l : ℕ → ℝ
  pos : ∀ i ∈ s, 0 < l i
  le_one : ∀ i ∈ s, l i ≤ 1
  top : l 0 = 1
  r : ℕ
  u : ℕ → ℕ → ℂ
  centered : ∑ i ∈ s, ((l i ^ (2*r) : ℝ) : ℂ) * u i i = 0

namespace Slice
variable (a : Slice)

def weight (i : ℕ) : ℝ := a.l i ^ (2*a.r)
def ratio (i k : ℕ) : ℝ := a.l k / a.l i
def row (i n : ℕ) : ℝ := ∑ k ∈ a.s, ‖a.u i k‖ ^ 2 * a.ratio i k ^ n
def corr (n : ℕ) : ℝ := ∑ i ∈ a.s, a.weight i * a.row i n
def rest (n : ℕ) : ℝ := ∑ i ∈ a.s.erase 0, a.weight i * a.row i n
def moment : ℝ := ∑ i ∈ a.s.erase 0, a.weight i * a.row i 0 ^ 2
def tail (k : ℕ) : ℝ := ∑ i ∈ a.s.erase 0, a.l i ^ k
def part (k : ℕ) : ℝ := ∑ i ∈ a.s, a.l i ^ k

theorem weight_nonneg (i : ℕ) : 0 ≤ a.weight i := by
  rw [weight, pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem row_nonneg (i : ℕ) (hi : i ∈ a.s) (n : ℕ) : 0 ≤ a.row i n := by
  refine Finset.sum_nonneg fun k hk => mul_nonneg (sq_nonneg _) (pow_nonneg ?_ _)
  exact div_nonneg (a.pos k hk).le (a.pos i hi).le

theorem rest_nonneg (n : ℕ) : 0 ≤ a.rest n :=
  Finset.sum_nonneg fun i hi => mul_nonneg (a.weight_nonneg i)
    (a.row_nonneg i (Finset.mem_of_mem_erase hi) n)

theorem corr_nonneg (n : ℕ) : 0 ≤ a.corr n :=
  Finset.sum_nonneg fun i hi => mul_nonneg (a.weight_nonneg i) (a.row_nonneg i hi n)

theorem split (n : ℕ) : a.corr n = a.row 0 n + a.rest n := by
  unfold corr rest
  rw [← Finset.add_sum_erase _ _ a.vac]
  simp only [weight, a.top, one_pow, one_mul]

theorem rest_le (n : ℕ) : a.rest n ≤ a.corr n := by
  rw [a.split]
  exact le_add_of_nonneg_left (a.row_nonneg 0 a.vac n)

theorem tail_nonneg (k : ℕ) : 0 ≤ a.tail k :=
  Finset.sum_nonneg fun i hi => pow_nonneg (a.pos i (Finset.mem_of_mem_erase hi)).le _

theorem part_eq (k : ℕ) : a.part k = 1 + a.tail k := by
  unfold part tail
  rw [← Finset.add_sum_erase _ _ a.vac, a.top, one_pow]

/-- A ratio of two periodic traces eliminates the unknown Perron normalization. -/
theorem tail_of_part {k : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : a.part k ^ 2 ≤ (1 + b) * a.part (2*k)) : a.tail k ≤ b := by
  have hmono : a.part (2*k) ≤ a.part k := by
    refine Finset.sum_le_sum fun i hi => ?_
    exact pow_le_pow_of_le_one (a.pos i hi).le (a.le_one i hi) (by omega)
  have hpos : 0 < a.part k := by rw [a.part_eq]; exact by have := a.tail_nonneg k; linarith
  have h' := h.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  rw [sq] at h'
  have h'' := le_of_mul_le_mul_right h' hpos
  rw [a.part_eq] at h''
  linarith

theorem eigen_le {q : ℝ} (hq : 0 ≤ q) {k : ℕ} (hk : k ≠ 0)
    (h : a.tail k ≤ q ^ k) (i : ℕ) (hi : i ∈ a.s.erase 0) : a.l i ≤ q := by
  apply (pow_le_pow_iff_left₀ (a.pos i (Finset.mem_of_mem_erase hi)).le hq hk).mp
  exact (Finset.single_le_sum (f := fun j => a.l j ^ k)
    (fun j hj => pow_nonneg (a.pos j (Finset.mem_of_mem_erase hj)).le k) hi).trans h

/-- A successful shorter clock also bounds every longer clock on this same list. -/
theorem extend_tail {q : ℝ} (hq : 0 ≤ q) {k N : ℕ} (hk : k ≠ 0)
    (h : a.tail k ≤ q ^ k) (hle : k ≤ N) : a.tail N ≤ q ^ N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add]
  refine le_trans (b := a.tail k * q ^ d) ?_ (mul_le_mul_of_nonneg_right h (pow_nonneg hq _))
  unfold tail
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [pow_add]
  have hi' := (a.pos i (Finset.mem_of_mem_erase hi)).le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi' (a.eigen_le hq hk h i hi) d)
    (pow_nonneg hi' _)

/-- Cauchy--Schwarz with the thermal weights. -/
theorem weighted_sq (f : ℕ → ℝ) :
    (∑ i ∈ a.s.erase 0, a.weight i * f i) ^ 2 ≤
      a.tail (2*a.r) * ∑ i ∈ a.s.erase 0, a.weight i * f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (a.s.erase 0)
    (fun i => a.l i ^ a.r) (fun i => a.l i ^ a.r * f i)
  simp only [mul_pow, ← mul_assoc, ← sq, ← pow_mul, Nat.mul_comm a.r 2] at h
  exact h

theorem rest_sq : a.rest 0 ^ 2 ≤ a.tail (2*a.r) * a.moment :=
  a.weighted_sq fun i => a.row i 0

/-- The thermal zero-mean condition controls the Perron entry without a
separate hypothesis matching the finite and infinite vacuum vectors. -/
theorem vac_sq : ‖a.u 0 0‖ ^ 2 ≤ a.tail (2*a.r) * a.corr 0 := by
  have hc := a.centered
  rw [← Finset.add_sum_erase _ _ a.vac] at hc
  simp only [a.top, one_pow, Complex.ofReal_one, one_mul] at hc
  have hv : ‖a.u 0 0‖ ≤ ∑ i ∈ a.s.erase 0, a.weight i * ‖a.u i i‖ := by
    rw [eq_neg_of_add_eq_zero_left hc, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖(a.weight i : ℂ) * a.u i i‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (a.weight_nonneg i)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans
    ((a.weighted_sq (fun i => ‖a.u i i‖)).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (a.tail_nonneg _)
  refine le_trans ?_ (a.rest_le 0)
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (a.weight_nonneg _)
  simp only [row, pow_zero, mul_one]
  exact Finset.single_le_sum (f := fun k => ‖a.u i k‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_of_mem_erase hi)

theorem row_vac {q : ℝ} (hq : 0 ≤ q) (hr : a.r ≠ 0)
    (h : a.tail (2*a.r) ≤ q ^ (2*a.r)) (n : ℕ) :
    a.row 0 n ≤ ‖a.u 0 0‖ ^ 2 + q ^ n * a.corr 0 := by
  have hsub : (∑ k ∈ a.s.erase 0, ‖a.u 0 k‖ ^ 2) ≤ a.corr 0 := by
    rw [a.split]
    refine le_trans ?_ (le_add_of_nonneg_right (a.rest_nonneg 0))
    simp only [row, pow_zero, mul_one]
    rw [← Finset.add_sum_erase a.s _ a.vac]
    exact le_add_of_nonneg_left (sq_nonneg _)
  unfold row
  rw [← Finset.add_sum_erase a.s _ a.vac]
  simp only [ratio, a.top, div_one, one_pow, mul_one]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left hsub (pow_nonneg hq n)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_comm (q ^ n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (a.pos i (Finset.mem_of_mem_erase hi)).le
      (a.eigen_le hq (by omega) h i hi) n) (sq_nonneg _)

theorem flat (n : ℕ) : a.rest n =
    ∑ p ∈ (a.s.erase 0) ×ˢ a.s, (a.l p.1 ^ a.r * ‖a.u p.1 p.2‖) ^ 2 *
      a.ratio p.1 p.2 ^ n := by
  rw [Finset.sum_product]
  simp only [rest, row, weight, Finset.mul_sum, mul_pow, ← pow_mul, Nat.mul_comm a.r 2,
    mul_assoc]

/-- No sign restriction on the energy differences. Even exponentially
increasing ratios are controlled using the value at twice the separation. -/
theorem midpoint (n : ℕ) : a.rest n ^ 2 ≤ a.rest 0 * a.corr (2*n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.rest_le (2*n)) (a.rest_nonneg 0))
  rw [a.flat n, a.flat 0, a.flat (2*n)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq ((a.s.erase 0) ×ˢ a.s)
    (fun p => a.l p.1 ^ a.r * ‖a.u p.1 p.2‖)
    (fun p => a.l p.1 ^ a.r * ‖a.u p.1 p.2‖ * a.ratio p.1 p.2 ^ n)
  rw [Nat.mul_comm 2 n]
  simpa only [pow_zero, mul_one, one_mul, pow_mul, sq, mul_assoc, mul_comm, mul_left_comm] using h

theorem comparison {q B : ℝ} (hq : 0 ≤ q) (hr : a.r ≠ 0)
    (h : a.tail (2*a.r) ≤ q ^ (2*a.r)) (hB : a.moment ≤ B) (n : ℕ) :
    a.corr n ≤ (q ^ (2*a.r) + q ^ n) * a.corr 0 +
      Real.sqrt (Real.sqrt (q ^ (2*a.r) * B) * a.corr (2*n)) := by
  have hM : 0 ≤ a.moment :=
    Finset.sum_nonneg fun i _ => mul_nonneg (a.weight_nonneg i) (sq_nonneg _)
  have hrest : a.rest 0 ≤ Real.sqrt (q ^ (2*a.r) * B) :=
    Real.le_sqrt_of_sq_le (a.rest_sq.trans (mul_le_mul h hB hM (pow_nonneg hq _)))
  rw [a.split n, add_mul]
  refine add_le_add ((a.row_vac hq hr h n).trans (add_le_add ?_ le_rfl)) ?_
  · exact a.vac_sq.trans (mul_le_mul_of_nonneg_right h (a.corr_nonneg 0))
  · exact Real.le_sqrt_of_sq_le ((a.midpoint n).trans
      (mul_le_mul_of_nonneg_right hrest (a.corr_nonneg _)))

end Slice

/-- Clock and state count may vary, even with the label. Only cofinal
success of the trace test is used, with a common q across labels. -/
structure Approximation (q c₀ c₁ : ℝ) where
  along : Filter ℕ
  a : ℕ → Slice
  grows : Tendsto (fun j => (a j).r) along atTop
  first : Tendsto (fun j => (a j).corr 0) along (𝓝 c₀)
  second : Tendsto (fun j => (a j).corr 1) along (𝓝 c₁)
  good : ∃ B K : ℝ, ∃ᶠ j in along, (a j).moment ≤ B ∧ (a j).corr 2 ≤ K ∧
    ∃ k : ℕ, 0 < k ∧ k ≤ 2*(a j).r ∧
      (a j).part k ^ 2 ≤ (1 + q ^ k) * (a j).part (2*k)

theorem decay_of_trace {q c₀ c₁ : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (A : Approximation q c₀ c₁) : c₁ ≤ q * c₀ := by
  obtain ⟨B, K, hB⟩ := A.good
  have hpow : Tendsto (fun j => q ^ (2*(A.a j).r)) A.along (𝓝 0) := by
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').comp
      (show Tendsto (fun j => 2*(A.a j).r) A.along atTop from ?_)
    exact tendsto_atTop_mono (fun j => by omega) A.grows
  have hlim := ((hpow.add_const (q^1)).mul A.first).add
    ((((hpow.mul_const B).sqrt).mul_const K).sqrt)
  have h := le_of_tendsto_of_tendsto_of_frequently A.second hlim (by
    apply hB.mono
    rintro j ⟨hm,hK,k,hk,hkr,ht⟩
    have htail := (A.a j).tail_of_part (pow_nonneg hq _) ht
    refine ((A.a j).comparison hq (by omega)
      ((A.a j).extend_tail hq hk.ne' htail hkr) hm 1).trans ?_
    exact add_le_add le_rfl (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hK (Real.sqrt_nonneg _))))
  simpa using h

variable {W : Hierarchy} {plane : Plane} {hp : Positive W plane}

/-- The physical input uses only values of a centered two-point function. -/
def diagonal (i : Label) (t : ℝ≥0) : ℝ :=
  (kernel W plane (i, shift (t+t) i)).re -
    ‖inner ℂ (OSVacuumSector.vacuum W plane hp)
      (canonical (positiveKernel W plane hp) i)‖ ^ 2

def source (i : Label) : Hilbert (positiveKernel W plane hp) :=
  OSVacuumSector.centered W plane hp (canonical (positiveKernel W plane hp) i)

section Dynamics

variable (D : Evolution W plane hp)
    (hn : ∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x)

include D hn

theorem diagonal_eq (i : Label) (t : ℝ≥0) :
    diagonal (hp := hp) i t = ‖D.operator t (source (hp := hp) i)‖ ^ 2 :=
  (OSFixedSector.centered_canonical_norm_sq D hn i t).symm

theorem diagonal_shift (i : Label) (s t : ℝ≥0) :
    diagonal (hp := hp) (shift t i) s = diagonal (hp := hp) i (s+t) := by
  rw [diagonal_eq D hn, diagonal_eq D hn, ← D.add]
  unfold source
  rw [← D.canonical_action t i, ← OSVacuumSector.evolution_centered]

theorem antitone_diagonal (i : Label) : Antitone (diagonal (hp := hp) i) := by
  intro s t h
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  rw [diagonal_eq D hn, diagonal_eq D hn, add_comm s d, ← D.add]
  exact pow_le_pow_left₀ (norm_nonneg _) (D.contraction d _) 2

/-- Shift stability turns a diagonal estimate at one clock step into decay on
all integer times. No assumption on linear combinations of labels is needed. -/
theorem iterate_diagonal {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (A : ∀ i, Approximation q (diagonal (hp := hp) i 0) (diagonal (hp := hp) i 1))
    (i : Label) (n : ℕ) : diagonal (hp := hp) i n ≤ q^n * diagonal (hp := hp) i 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := decay_of_trace hq hq' (A (shift n i))
    rw [diagonal_shift D hn, diagonal_shift D hn, zero_add] at h
    rw [Nat.cast_succ, add_comm (n : ℝ≥0), pow_succ', mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left ih hq)

theorem diagonalDecay_of_trace {m : ℝ} (hm : 0 < m)
    (A : ∀ i, Approximation (Real.exp (-2*m))
      (diagonal (hp := hp) i 0) (diagonal (hp := hp) i 1)) :
    OSPhysicalDecay.DiagonalDecay (hp := hp) m := by
  intro i
  have h0 : 0 ≤ diagonal (hp := hp) i 0 := by rw [diagonal_eq D hn]; exact sq_nonneg _
  refine ⟨diagonal (hp := hp) i 0 * Real.exp (2*m),
    mul_nonneg h0 (Real.exp_pos _).le, fun t => ?_⟩
  let n := ⌊(t : ℝ)⌋₊
  have hnt : (n : ℝ≥0) ≤ t := by
    change ((n : ℝ≥0) : ℝ) ≤ (t : ℝ)
    rw [NNReal.coe_natCast]
    exact Nat.floor_le t.prop
  have htn : (t : ℝ) < n + 1 := Nat.lt_floor_add_one _
  have hq : Real.exp (-2*m) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ((antitone_diagonal D hn i hnt).trans
    (iterate_diagonal D hn (Real.exp_pos _).le hq A i n)).trans ?_
  rw [← Real.exp_nat_mul, mul_comm _ (diagonal (hp := hp) i 0), mul_assoc,
    ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) h0

/-- A single lower bound on a family of centered finite correlations prevents
collapse of the orthogonal sector. The full vacuum and Hilbert space are
those of the project's Schwartz reconstruction. -/
theorem spectralRequirements_of_trace
    (hfull : FullPositiveTimeReflection.Positive W plane) {m : ℝ} (hm : 0 < m)
    (A : ∀ i, Approximation (Real.exp (-2*m))
      (diagonal (hp := hp) i 0) (diagonal (hp := hp) i 1))
    (survives : ∃ i, ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ j in (A i).along, δ ≤ ((A i).a j).corr 0) :
    SpectralGap.SpectralRequirements
      (FullSchwartzHamiltonian.hamiltonian W plane hp hfull D)
      (RenormalizedFullOSLimit.fullVacuum W plane hfull) m := by
  obtain ⟨i,δ,hδ,hi⟩ := survives
  have h0 := hδ.trans_le
    (le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (A i).first hi)
  rw [diagonal_eq D hn, D.zero] at h0
  let e := FullSchwartzHilbert.equivalence W plane hp hfull
  let v := source (hp := hp) i
  have hv : v ≠ 0 := by
    intro hz
    change 0 < ‖v‖ ^ 2 at h0
    simp [hz] at h0
  have hw : e v ≠ 0 := fun hz => hv (e.injective (hz.trans (map_zero e).symm))
  have ho : inner ℂ (RenormalizedFullOSLimit.fullVacuum W plane hfull) (e v) = 0 := by
    rw [← FullSchwartzVacuum.equivalence_vacuum W plane hp hfull]
    exact (e.inner_map_map _ _).trans (OSVacuumSector.centered_orthogonal W plane hp hn _)
  exact OSFiniteExcitation.full_spectralRequirements_of_quadraticDecay D hfull hn m hm
    (OSPhysicalDecay.quadraticDecay_of_diagonalDecay D hn m
      (diagonalDecay_of_trace D hn hm A)) (e v) hw ho

end Dynamics

open UltrafilterHierarchyCompactness OSFactorizedCollapse

/-- Both entries of this expression refer to a single finite hierarchy.
The second term uses the actual order-zero vacuum test. -/
def cutoff (S : Hierarchy) (plane : Plane) (i : Label) (t : ℝ≥0) : ℝ :=
  (kernel S plane (i, shift (t+t) i)).re - ‖kernel S plane (vacuumLabel,i)‖ ^ 2

theorem cutoff_eq (i : Label) (t : ℝ≥0) :
    cutoff W plane i t = diagonal (hp := hp) i t := by
  unfold cutoff diagonal OSVacuumSector.vacuum
  rw [canonical_inner]
  rfl

theorem cutoff_limit {l : Filter ℕ} {S : ℕ → Hierarchy}
    (h : WeakAlong l S W) (i : Label) (t : ℝ≥0) :
    Tendsto (fun j => cutoff (S j) plane i t) l (𝓝 (diagonal (hp := hp) i t)) := by
  have hk (x y : Label) :
      Tendsto (fun j => kernel (S j) plane (x,y)) l (𝓝 (kernel W plane (x,y))) :=
    h _ _
  rw [← cutoff_eq]
  exact ((Complex.continuous_re.tendsto _).comp (hk i (shift (t+t) i))).sub
    ((hk vacuumLabel i).norm.pow 2)

/-- Finite-cutoff requirements. The errors allow growing spectral truncations
and clock rounding. A source is tested at half-separations 0 and 1, with
only an upper bound at 2. All bounds refer to the chosen sequence. -/
structure Test (S : ℕ → Hierarchy) (plane : Plane) (q : ℝ) (i : Label) where
  a : ℕ → Slice
  grows : Tendsto (fun j => (a j).r) atTop atTop
  first : Tendsto (fun j => (a j).corr 0 - cutoff (S j) plane i 0) atTop (𝓝 0)
  second : Tendsto (fun j => (a j).corr 1 - cutoff (S j) plane i 1) atTop (𝓝 0)
  good : ∃ B K : ℝ, ∀ᶠ j in atTop, (a j).moment ≤ B ∧ (a j).corr 2 ≤ K ∧
    ∃ k : ℕ, 0 < k ∧ k ≤ 2*(a j).r ∧
      (a j).part k ^ 2 ≤ (1 + q ^ k) * (a j).part (2*k)

variable {l : Filter ℕ} [l.NeBot] {S : ℕ → Hierarchy} {q : ℝ}

def toApproximation (hle : l ≤ atTop) (h : WeakAlong l S W) (i : Label)
    (T : Test S plane q i) :
    Approximation q (diagonal (hp := hp) i 0) (diagonal (hp := hp) i 1) where
  along := l
  a := T.a
  grows := T.grows.mono_left hle
  first := by
    simpa only [sub_add_cancel, zero_add] using
      (T.first.mono_left hle).add (cutoff_limit (hp := hp) h i 0)
  second := by
    simpa only [sub_add_cancel, zero_add] using
      (T.second.mono_left hle).add (cutoff_limit (hp := hp) h i 1)
  good := by
    obtain ⟨B,K,hT⟩ := T.good
    exact ⟨B,K,(hT.filter_mono hle).frequently⟩

theorem gap_of_cutoffs (hle : l ≤ atTop) (h : WeakAlong l S W)
    (hn : ∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x)
    (D : Evolution W plane hp) (hfull : FullPositiveTimeReflection.Positive W plane)
    {m : ℝ} (hm : 0 < m) (T : ∀ i, Test S plane (Real.exp (-2*m)) i)
    (survives : ∃ i, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ ≤ ((T i).a j).corr 0) :
    SpectralGap.SpectralRequirements
      (FullSchwartzHamiltonian.hamiltonian W plane hp hfull D)
      (RenormalizedFullOSLimit.fullVacuum W plane hfull) m := by
  refine spectralRequirements_of_trace D hn hfull hm
    (fun i => toApproximation (hp := hp) hle h i (T i)) ?_
  obtain ⟨i,δ,hδ,hi⟩ := survives
  exact ⟨i,δ,hδ,(hi.filter_mono hle).frequently⟩

open LocalFields CellSpacetimeTranslation SchwartzTranslations

/-- Conditional result for the actual sequence of renormalized observables
with Wilson action. No continuum hierarchy, dynamics, decay, or spectral
data are premises. The uniform seminorms, finite thermal tests and surviving
signal have to be established for one and the same scaling trajectory. -/
theorem exists_wilson_limit_with_gap
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (period : ℕ → ℕ) [∀ k, NeZero (period k)] (a : ℕ → ℝ) (plane : Plane)
    (ψ : ℕ → G → ℂ) (χ : G → ℂ) (hcχ : Continuous χ)
    (B : ℕ → ℝ≥0) (hB : ∀ k g, ‖ψ k g‖ ≤ B k) (beta offset : ℕ → ℝ)
    (ha : ∀ k, 0 < a k) (ha0 : Tendsto a atTop (𝓝 0))
    (hlarge : Tendsto (fun k => (period k : ℝ) * a k) atTop atTop)
    (hcψ : ∀ k, Continuous (ψ k)) (hψ : ∀ k, RegulatedGauge.ClassFunction G (ψ k))
    (hinvψ : ∀ k g, (ψ k g⁻¹).re = (ψ k g).re)
    (hχ : RegulatedGauge.ClassFunction G χ) (hinvχ : ∀ g, (χ g⁻¹).re = (χ g).re)
    (p : ∀ d, Seminorm ℂ (CorrelationTest d)) (hp : ∀ d, Continuous (p d))
    (hb : ∀ k d f, ‖(RenormalizedOSWitness.sequence G period a plane ψ χ hcχ B hB
      beta offset k).correlation d f‖ ≤ p d f)
    {m : ℝ} (hm : 0 < m)
    (T : ∀ i, Test (RenormalizedOSWitness.sequence G period a plane ψ χ hcχ B hB
      beta offset) plane (Real.exp (-2*m)) i)
    (survives : ∃ i, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ ≤ ((T i).a j).corr 0) :
    ∃ W : Hierarchy,
      WeakAlong (regulatorUltrafilter : Filter ℕ)
        (RenormalizedOSWitness.sequence G period a plane ψ χ hcχ B hB beta offset) W ∧
      (∀ d f, ‖W.correlation d f‖ ≤ p d f) ∧
      (∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x) ∧
      (∀ (d : ℕ) (v : Spacetime) (f : CorrelationTest d),
        W.correlation d (translationCLM (displacement d v) f) = W.correlation d f) ∧
      ∃ (hpos : Positive W plane) (hfull : FullPositiveTimeReflection.Positive W plane)
        (D : Evolution W plane hpos),
        SpectralGap.SpectralRequirements
          (FullSchwartzHamiltonian.hamiltonian W plane hpos hfull D)
          (RenormalizedFullOSLimit.fullVacuum W plane hfull) m := by
  obtain ⟨W,hW,hbound,hn,hpos⟩ :=
    RenormalizedWilsonUltrafilter.exists_positive_limit G period a plane ψ χ hcχ B hB
      beta offset ha ha0 hlarge hcψ hψ hinvψ hχ hinvχ p hp hb
  have ht := RenormalizedSpacetimeTranslation.limit_translation G regulatorUltrafilter
    regulatorUltrafilter_le (fun k => 2 * period k) a ha ha0 plane ψ hcψ χ hcχ B hB
    beta offset p hp hb W hW
  let hfull := FullSchwartzReflection.positive_of_positive W plane hpos
  let D := OSTemperedDynamics.evolution W plane hpos (TunedRenormalizedDynamics.stationary W ht)
  exact ⟨W,hW,hbound,hn,ht,hpos,hfull,D,
    gap_of_cutoffs regulatorUltrafilter_le hW hn D hfull hm T survives⟩

end
end UnifiedTheory.Clay.YangMills.WilsonThermalOSGap
