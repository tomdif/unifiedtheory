import UnifiedTheory.Clay.YangMills.WilsonThermalCubeGap

/-!
A dyadic criterion based on the loss in the last rectangle of each cube.
The final directional loss at one level is the initial loss at the next.
All geometry comes from the cyclic rotations and the positive three-clock
trace representation in WilsonThermalCubeGap.Grid.
-/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonImprovedCube
noncomputable section
open WilsonThermalCubeGap WilsonThermalOSGap

/-- A short inverse-purity loss h bounds the excited trace u by a rational
inequality that is close to equality for small positive u. -/
theorem short_rational (a : Triple) :
    2 * (a.z-1) ≤ shortLoss a * (1 + (a.z-1) + (a.z-1)^2) := by
  let u := a.z - 1
  have hu : 0 ≤ u := sub_nonneg.mpr a.hz
  have hy := zero_lt_one.trans_le a.hy
  have h : 1 + 2*u/(1+u^2) ≤ a.z^2/a.y := by
    rw [le_div_iff₀ hy]
    have hb : a.y ≤ 1+u^2 := a.binary
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 + 2*u/(1+u^2))).trans ?_
    rw [add_mul, div_mul_cancel₀ _ (by positivity : (1+u^2) ≠ 0)]
    dsimp [u]
    exact le_of_eq (by ring)
  have hl := (Real.le_log_one_add_of_nonneg
    (show 0 ≤ 2*u/(1+u^2) by positivity)).trans (Real.log_le_log (by positivity) h)
  have he : 2*(2*u/(1+u^2))/(2*u/(1+u^2)+2) = 2*u/(1+u+u^2) := by
    field_simp
    ring
  rw [he] at hl
  exact (div_le_iff₀ (by positivity : 0 < 1+u+u^2)).mp hl

/-- A rational certificate for a cap U when the short loss is at most H. -/
def Safe (H U : ℝ) : Prop :=
  0 ≤ U ∧ U < 1 ∧ H ≤ 1/2 ∧ H * (1+U+U^2) ≤ 2*U

theorem cap (a : Triple) {H U t : ℝ} (ok : Safe H U)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hh : shortLoss a ≤ H*t) :
    longLoss a ≤ 2 * U^2 * t^2 := by
  obtain ⟨hU,hU',hH,hc⟩ := ok
  let u := a.z-1
  have hu : 0 ≤ u := sub_nonneg.mpr a.hz
  have hu' : u ≤ 1 := by
    have hsh : shortLoss a ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right hH ht]
    have h : 1/2 ≤ (a.z)⁻¹ := by linarith [(two_clocks a).1]
    rw [← one_div a.z, le_div_iff₀ (zero_lt_one.trans_le a.hz)] at h
    dsimp [u]
    linarith
  have h1 : 2*u ≤ H*t*(1+u+u^2) :=
    (short_rational a).trans (mul_le_mul_of_nonneg_right hh (by positivity))
  have hcap : u ≤ U := by
    by_contra! h
    have h2 : H*t*(1+U+U^2) ≤ 2*U := by
      have h' := mul_le_mul_of_nonneg_right hc ht
      nlinarith only [h', mul_le_mul_of_nonneg_left ht1 hU]
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1+U+U^2)
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1+u+u^2)
    have h5 : 0 < (u-U)*(1-u*U) := by
      apply mul_pos (sub_pos.mpr h)
      nlinarith [mul_le_mul_of_nonneg_right hu' hU]
    linarith only [h3,h4,h5]
  have htt := (short_nonneg a).trans hh
  have h5 := mul_le_mul_of_nonneg_left
    (show 1+u+u^2 ≤ 1+U+U^2 by gcongr) htt
  have h6 := mul_le_mul_of_nonneg_right hc ht
  have hc' : u ≤ U*t := by linarith only [h1,h5,h6]
  have hrat : (1-(a.z)⁻¹)/(a.z)⁻¹ = u := by
    have hp := zero_lt_one.trans_le a.hz
    dsimp [u]
    field_simp
  have hl := (two_clocks a).2.2.2
  rw [hrat] at hl
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+u^2 by positivity)
  nlinarith only [hl, hlog, pow_le_pow_left₀ hu hc' 2]

/-- Loss for a box with the time side halved relative to the next full cube. -/
def defect (G : Grid) (j : ℕ) :=
  2*G.Z (j+1) (j+1) (j+1) j - level G (j+1)

theorem first_loss (G : Grid) (j : ℕ) :
    shortLoss ((gridEdge G j).boxes 0) = defect G j := by
  simpa [gridEdge, defect, level, side] using (grid_losses G (j+1) (j+1) (j+1) j).1

theorem final_loss (G : Grid) (j : ℕ) :
    longLoss ((gridEdge G j).boxes 3) = defect G (j+1) := by
  simpa [gridEdge, defect, level, side] using (grid_losses G (j+2) (j+2) (j+2) j).2

theorem defect_nonneg (G : Grid) (j : ℕ) : 0 ≤ defect G j := by
  rw [← first_loss]
  exact short_nonneg _

theorem defect_le (G : Grid) (j : ℕ) :
    defect G j ≤ 16*(level G j - level G (j+1)/16) := by
  have h : 2 * G.Z (j+1) (j+1) (j+1) j ≤ 16*level G j := by
    simpa [rect, side] using grid_half G j 0 (by decide)
  unfold defect
  linarith

theorem half_decreases (G : Grid) (j i : ℕ) (hi : i < 3) :
    (gridEdge G j).half (i+1) ≤ (gridEdge G j).half i := by
  have h₀ := grid_third G (j+1) (j+1) (j+1) j
  have h₁ := grid_second G (j+1) (j+1) (j+2) j
  have h₂ := grid_first G (j+1) (j+2) (j+2) j
  interval_cases i <;> norm_num [gridEdge, rect, side] <;> linarith

theorem handoff (G : Grid) (j i : ℕ) (hi : i < 3) :
    let c := (gridEdge G j).boxes
    shortLoss (c (i+1)) ≤ 2 * shortLoss (c i) + longLoss (c i) := by
  let M := gridEdge G j
  change shortLoss (M.boxes (i+1)) ≤ 2 * shortLoss (M.boxes i) + longLoss (M.boxes i)
  rw [M.short (i+1) (by omega), M.short i (by omega), M.long i (by omega),
    pow_succ]
  have h : M.half (i+1) ≤ M.half i := half_decreases G j i hi
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^i)]

def advance (H U : ℝ) := 2*H + 2*U^2

theorem transfer (G : Grid) (j i : ℕ) (hi : i < 3) {H U t : ℝ}
    (ok : Safe H U) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (h : shortLoss ((gridEdge G j).boxes i) ≤ H*t) :
    shortLoss ((gridEdge G j).boxes (i+1)) ≤ advance H U * t := by
  refine (handoff G j i hi).trans ?_
  have hc := cap _ ok ht ht1 h
  have hs := mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith) (sq_nonneg U)
  unfold advance
  linarith only [h,hc,hs]

/-- Four scalar caps and an end-to-start ratio q. -/
structure Row where
  size : ℝ
  q : ℝ
  pos : 0 < size
  small : 2 * size ≤ q
  contracts : q < 1
  cert : ∃ u v w x,
    Safe size u ∧ Safe (advance size u) v ∧ Safe (advance (advance size u) v) w ∧
    Safe (advance (advance (advance size u) v) w) x ∧ 2*x^2 ≤ size*q

/-- This row permits a normalized cube pressure drop of 1/700. -/
def wide : Row where
  size := 16/700
  q := 0.997
  pos := by norm_num
  small := by norm_num
  contracts := by norm_num
  cert := by
    refine ⟨0.0115623, 0.0235449, 0.0489242, 0.1067438, ?_⟩
    norm_num [Safe, advance]

/-- This row relaxes the cube pressure bound and improves the rate together. -/
def middle : Row where
  size := 16/800
  q := 0.835
  pos := by norm_num
  small := by norm_num
  contracts := by norm_num
  cert := by
    refine ⟨0.0101021, 0.0205231, 0.0424219, 0.0913278, ?_⟩
    norm_num [Safe, advance]

/-- This row retains the original pressure threshold. -/
def fast : Row where
  size := 16/1500
  q := 0.39
  pos := by norm_num
  small := by norm_num
  contracts := by norm_num
  cert := by
    refine ⟨0.0053621, 0.0108124, 0.0219912, 0.0455718, ?_⟩
    norm_num [Safe, advance]

theorem q_pos (A : Row) : 0 < A.q := by linarith [A.small,A.pos]

theorem rectangle_step (G : Grid) (A : Row) (j : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (h : defect G j ≤ A.size*t) :
    defect G (j+1) ≤ A.size * A.q * t^2 := by
  obtain ⟨u,v,w,x,hu,hv,hw,hx,hl⟩ := A.cert
  rw [← first_loss] at h
  have h₁ := transfer G j 0 (by decide) hu ht ht1 h
  have h₂ := transfer G j 1 (by decide) hv ht ht1 h₁
  have h₃ := transfer G j 2 (by decide) hw ht ht1 h₂
  rw [← final_loss]
  exact (cap _ hx ht ht1 h₃).trans (mul_le_mul_of_nonneg_right hl (sq_nonneg t))

theorem rectangle_decay (G : Grid) (A : Row) (init : defect G 0 ≤ A.size) (j : ℕ) :
    defect G j ≤ A.size * A.q ^ (2^j-1 : ℕ) := by
  induction j with
  | zero => simpa using init
  | succ j ih =>
    have h := rectangle_step G A j (pow_nonneg (q_pos A).le _)
      (pow_le_one₀ (q_pos A).le A.contracts.le) ih
    rw [show 2^(j+1)-1 = (2^j-1)*2+1 by
      rw [pow_succ]
      have h₀ : 0 < (2:ℕ)^j := by positivity
      omega, pow_succ, pow_mul]
    exact h.trans_eq (by ring)

def rate (A : Row) (R : ℝ) := -Real.log A.q / R

theorem rate_pos (A : Row) {R : ℝ} (hR : 0 < R) : 0 < rate A R :=
  div_pos (neg_pos.mpr (Real.log_neg (q_pos A) A.contracts)) hR

theorem rate_middle {R : ℝ} (hR : 0 < R) : mass R < rate middle R := by
  unfold mass rate
  exact div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log (q_pos middle)
     (show middle.q < 1339/1500 by norm_num [middle]))) hR

theorem rate_fast {R : ℝ} (hR : 0 < R) : 8 * mass R < rate fast R := by
  unfold mass rate
  rw [← mul_div_assoc]
  apply div_lt_div_of_pos_right _ hR
  have h := Real.log_lt_log (q_pos fast)
    (show fast.q < (1339/1500:ℝ)^8 by norm_num [fast])
  rw [Real.log_pow, Nat.cast_ofNat] at h
  linarith

theorem decay_at_scale (A : Row) {R : ℝ} (hR : 0 < R) {k J : ℕ}
    (hk : 2 * (k : ℝ) ≤ R * ((2 ^ J : ℕ) : ℝ)) :
    A.q ^ (2 ^ J) ≤ Real.exp (-2 * rate A R) ^ k := by
  have h := mul_le_mul_of_nonneg_left hk (rate_pos A hR).le
  have he : rate A R * R = -Real.log A.q := div_mul_cancel₀ _ hR.ne'
  rw [← mul_assoc (rate A R) R, he] at h
  rw [← Real.exp_nat_mul,
    ← Real.log_le_iff_le_exp (pow_pos (q_pos A) _), Real.log_pow]
  linarith

/-- The initial rectangle loss suffices. The conclusion is exactly the purity
test required by WilsonThermalOSGap.Test at the new rate. -/
theorem rectangle_trace (G : Grid) (A : Row) (a : Slice) {R : ℝ} (hR : 0 < R)
    (J k : ℕ) (hscale : 2*(k : ℝ) ≤ R*((2 ^ J : ℕ) : ℝ))
    (hseed : defect G 0 ≤ A.size) (hfinal : loss a k ≤ defect G J) :
    a.part k ^ 2 ≤ (1 + Real.exp (-2*rate A R) ^ k) * a.part (2*k) := by
  have hx : Real.exp (-2*rate A R) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [rate_pos A hR])
  apply part_test a k (by positivity) (pow_le_one₀ (Real.exp_pos _).le hx)
  have hcap := mul_le_mul_of_nonneg_right A.small
    (pow_nonneg (q_pos A).le (2^J-1 : ℕ))
  rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ 2^J by exact Nat.one_le_pow J 2 (by decide))] at hcap
  linarith only [hcap, rectangle_decay G A hseed J, hfinal, decay_at_scale A hR hscale]

/-- Use this form for the original two cubic partition integrals. -/
theorem improved_cube_trace (G : Grid) (A : Row) (a : Slice) {R : ℝ} (hR : 0 < R)
    (J k : ℕ) (hscale : 2*(k : ℝ) ≤ R*((2 ^ J : ℕ) : ℝ))
    (hseed : level G 0 - level G 1 / 16 ≤ A.size / 16)
    (hfinal : loss a k ≤ 2*G.Z (J+1) (J+1) (J+1) J - level G (J+1)) :
    a.part k ^ 2 ≤ (1 + Real.exp (-2*rate A R) ^ k) * a.part (2*k) :=
  rectangle_trace G A a hR J k hscale (by linarith [defect_le G 0]) hfinal

/-- Existing successful cube witnesses automatically give the faster rate. -/
theorem original_box_faster {a : Slice} {R : ℝ} (hR : 0 < R) (C : Box a R) :
    a.part C.k ^ 2 ≤ (1 + Real.exp (-2*rate fast R) ^ C.k) * a.part (2*C.k) := by
  apply improved_cube_trace C.G fast a hR C.J C.k C.scale
  · change _ ≤ 16/1500/16
    linarith [C.initial]
  · exact (truncation_loss a C.k C.tail C.nonneg C.finite C.sorted).trans C.terminal.le

/-- A full trace identity and an initial directional bound. -/
structure Receipt (row : Row) (a : Slice) (R : ℝ) where
  G : Grid
  J : ℕ
  k : ℕ
  pos : 0 < k
  fits : k ≤ 2*a.r
  scale : 2 * (k : ℝ) ≤ R * ((2 ^ J : ℕ) : ℝ)
  initial : defect G 0 ≤ row.size
  tail : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ tail j
  finite : Summable tail
  sorted : ∀ j i, i ∈ a.s → tail j ≤ a.l i ^ k
  terminal : Real.log ((a.part k + ∑' j, tail j)^2 /
      (a.part (2*k) + ∑' j, tail j ^ 2)) =
    2 * G.Z (J+1) (J+1) (J+1) J - level G (J+1)

theorem receipt_test (row : Row) {a : Slice} {R : ℝ} (hR : 0 < R)
    (C : Receipt row a R) :
    a.part C.k ^ 2 ≤ (1 + Real.exp (-2*rate row R) ^ C.k) * a.part (2*C.k) :=
  rectangle_trace C.G row a hR C.J C.k C.scale C.initial
    ((truncation_loss a C.k C.tail C.nonneg C.finite C.sorted).trans C.terminal.le)

def ofOriginalBox {a : Slice} {R : ℝ} (C : Box a R) : Receipt fast a R where
  G := C.G
  J := C.J
  k := C.k
  pos := C.pos
  fits := C.fits
  scale := C.scale
  initial := by
    change defect C.G 0 ≤ 16/1500
    linarith [C.initial,defect_le C.G 0]
  tail := C.tail
  nonneg := C.nonneg
  finite := C.finite
  sorted := C.sorted
  terminal := C.terminal

open MeasureTheory Filter ContinuumControl PeriodicLattice4 OSPositiveTimeKernel
open scoped NNReal Topology
open OSFactorizedCollapse

/-- Same marked correlation hypotheses as WilsonThermalCubeGap.Data.
Only the required periodic partition function test changes. -/
structure Family (row : Row) (S : ℕ → Hierarchy) (plane : Plane) (R : ℝ) where
  a : Label → ℕ → Slice
  clock : ∀ i j, (a i j).r = (a vacuumLabel j).r
  parts : ∀ i j, (a i j).part = (a vacuumLabel j).part
  grows : Tendsto (fun j => (a vacuumLabel j).r) atTop atTop
  matches_at : ∀ i n, n ≤ 2 → Tendsto
    (fun j => (a i j).corr n - cutoff (S j) plane i n) atTop (𝓝 0)
  four : ∀ i, ∃ B : ℝ, ∀ᶠ j in atTop, ∃ s, repeated (a i j) s ≤ B
  cubes : ∀ᶠ j in atTop, Nonempty (Receipt row (a vacuumLabel j) R)

variable {S : ℕ → Hierarchy} {plane : Plane} {R : ℝ}

/-- For the old criterion even the same boxes and scale parameter work. -/
def ofOriginal (A : Data S plane R) : Family fast S plane R where
  a := A.a
  clock := A.clock
  parts := A.parts
  grows := A.grows
  matches_at := A.matches_at
  four := A.four
  cubes := A.cubes.mono fun _ ⟨C⟩ => ⟨ofOriginalBox C⟩

def familyTest (row : Row) (hR : 0 < R) (p : ∀ d, Seminorm ℂ (CorrelationTest d))
    (hb : ∀ j d f, ‖(S j).correlation d f‖ ≤ p d f) (A : Family row S plane R) (i : Label) :
    Test S plane (Real.exp (-2*rate row R)) i where
  a := A.a i
  grows := by simp_rw [A.clock i]; exact A.grows
  first := by simpa only [Nat.cast_zero] using A.matches_at i 0 (by decide)
  second := by simpa only [Nat.cast_one] using A.matches_at i 1 (by decide)
  good := by
    obtain ⟨B,hB⟩ := A.four i
    obtain ⟨K,hK⟩ := cutoff_bound p hb plane i (2 : ℕ)
    have h2 := (A.matches_at i 2 (by decide)).eventually (gt_mem_nhds zero_lt_one)
    refine ⟨B,K+1,?_⟩
    filter_upwards [A.cubes, hB, h2] with j hj h4 h
    obtain ⟨C⟩ := hj
    obtain ⟨s,hs⟩ := h4
    refine ⟨(moment_le_repeated _ s).trans hs, ?_, C.k, C.pos, ?_, ?_⟩
    · change (A.a i j).corr 2 - cutoff (S j) plane i (2 : ℕ) < 1 at h
      linarith [hK j]
    · rw [A.clock i j]
      exact C.fits
    · rw [A.parts i j]
      exact receipt_test row hR C

theorem familySignal {row : Row} (A : Family row S plane R) (i : Label) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ j in atTop, δ ≤ cutoff (S j) plane i 0) :
    ∀ᶠ j in atTop, δ/2 ≤ (A.a i j).corr 0 := by
  have he := (A.matches_at i 0 (by decide)).eventually
    (lt_mem_nhds (show -(δ/2) < 0 by linarith))
  filter_upwards [h, he] with j hj h'
  change -(δ/2) < (A.a i j).corr 0 - cutoff (S j) plane i (0 : ℕ) at h'
  rw [Nat.cast_zero] at h'
  linarith

open OSScalarDynamics UltrafilterHierarchyCompactness LocalFields CellSpacetimeTranslation SchwartzTranslations

/-- The finite cube and marked correlation criterion on a refining Wilson family.
No quantitative decay condition on a continuum state appears in the inputs. -/
theorem gap_from_rectangle (row : Row)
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
    (R : ℝ) (hR : 0 < R)
    (A : Family row (RenormalizedOSWitness.sequence G period a plane ψ χ hcχ B hB
      beta offset) plane R)
    (survives : ∃ i, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ ≤ cutoff
      (RenormalizedOSWitness.sequence G period a plane ψ χ hcχ B hB beta offset j) plane i 0) :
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
          (RenormalizedFullOSLimit.fullVacuum W plane hfull) (rate row R) := by
  refine exists_wilson_limit_with_gap G period a plane ψ χ hcχ B hB beta offset
    ha ha0 hlarge hcψ hψ hinvψ hχ hinvχ p hp hb (rate_pos row hR) (familyTest row hR p hb A) ?_
  obtain ⟨i,δ,hd,hi⟩ := survives
  exact ⟨i,δ/2,half_pos hd,familySignal A i hd hi⟩

end
end UnifiedTheory.Clay.YangMills.WilsonImprovedCube
