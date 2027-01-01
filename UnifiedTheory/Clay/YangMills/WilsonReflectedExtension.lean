import UnifiedTheory.Clay.YangMills.WilsonThermalMarks
import UnifiedTheory.Clay.YangMills.WilsonImprovedCube
import Mathlib.Analysis.Normed.Module.HahnBanach
/-!
Reconstruction from reflected finite Wilson readings and their translation
relations. Contributions internal to one half may be renormalized inside
that half. No common bound on raw coincident Wilson moments is imposed.
-/
set_option autoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonReflectedExtension
noncomputable section
open MeasureTheory Filter ContinuumControl PeriodicLattice4 OSPositiveTimeKernel
open KernelHilbertCompletion OSScalarDynamics UltrafilterHierarchyCompactness
open LocalFields CellSpacetimeTranslation SchwartzTranslations WilsonReflectedTensor
open OSFactorizedCollapse WilsonThermalOSGap
open scoped NNReal Topology

/-- Descend a dominated linear functional on presentations and extend it
without increasing the controlling seminorm. No density assumption. -/
theorem extend_dominated {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] (T : V →ₗ[ℂ] E) (A : V →ₗ[ℂ] ℂ)
    (p : Seminorm ℂ E) (h : ∀ v, ‖A v‖ ≤ p (T v)) :
    ∃ W : E →ₗ[ℂ] ℂ, (∀ v, W (T v) = A v) ∧ ∀ x, ‖W x‖ ≤ p x := by
  letI : SeminormedAddCommGroup E := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : NormedSpace ℂ E := { norm_smul_le := fun a x => (map_smul_eq_mul p a x).le }
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have hs' (z : T.range) : T (s z) = z := by
    have he := LinearMap.congr_fun hs z
    exact congrArg Subtype.val he
  let f := A.comp s
  have hf (z : T.range) : ‖f z‖ ≤ 1 * ‖z‖ := by
    rw [one_mul]
    change ‖A (s z)‖ ≤ p (z : E)
    rw [← hs']
    exact h _
  obtain ⟨g,hg,hgn⟩ := exists_extension_norm_eq T.range (f.mkContinuous 1 hf)
  have hn : ‖g‖ ≤ 1 := hgn.le.trans (f.mkContinuous_norm_le zero_le_one hf)
  refine ⟨g.toLinearMap, fun v => ?_, fun x => ?_⟩
  · have hdiff := h (s (T.rangeRestrict v) - v)
    rw [map_sub, map_sub, hs'] at hdiff
    change ‖A (s (T.rangeRestrict v)) - A v‖ ≤ p (T v - T v) at hdiff
    rw [sub_self, map_zero] at hdiff
    exact (hg (T.rangeRestrict v)).trans (sub_eq_zero.mp (norm_le_zero_iff.mp hdiff))
  · exact (g.le_opNorm x).trans (by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hn (norm_nonneg x)))

/-- Asymptotic bounds on each fixed finite combination suffice. -/
theorem limit_dominated {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] (T : V →ₗ[ℂ] E) (A : ℕ → V →ₗ[ℂ] ℂ)
    (p : Seminorm ℂ E) (hp : Continuous p)
    (h : ∀ v, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ‖A k v‖ ≤ p (T v) + ε) :
    ∃ W : E →L[ℂ] ℂ, (∀ v, Tendsto (fun k => A k v)
      (regulatorUltrafilter : Filter ℕ) (𝓝 (W (T v)))) ∧ ∀ x, ‖W x‖ ≤ p x := by
  have hex (v : V) : ∃ z : ℂ, Tendsto (fun k => A k v)
      (regulatorUltrafilter : Filter ℕ) (𝓝 z) := by
    let B := p (T v) + 1
    have hball : (Ultrafilter.map (fun k => A k v) regulatorUltrafilter : Filter ℂ)
        ≤ 𝓟 (Metric.closedBall 0 B) := by
      rw [Ultrafilter.coe_map, le_principal_iff]
      change ∀ᶠ k in (regulatorUltrafilter : Filter ℕ), A k v ∈ Metric.closedBall 0 B
      exact (atTop_eventually _ (h v 1 zero_lt_one)).mono fun k hk => by
        simpa only [Metric.mem_closedBall, dist_zero_right, B] using hk
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds _ hball
    exact ⟨z,hz⟩
  choose z hz using hex
  let L : V →ₗ[ℂ] ℂ :=
    { toFun := z
      map_add' := fun x y => tendsto_nhds_unique
        (by simpa only [map_add] using hz (x+y)) ((hz x).add (hz y))
      map_smul' := fun a x => tendsto_nhds_unique
        (by simpa only [map_smul] using hz (a • x)) (tendsto_const_nhds.smul (hz x)) }
  have hb (v : V) : ‖L v‖ ≤ p (T v) := by
    exact le_of_forall_pos_le_add fun ε hε =>
      le_of_tendsto (hz v).norm (atTop_eventually _ (h v ε hε))
  obtain ⟨W,hW,hpW⟩ := extend_dominated T L p hb
  refine ⟨⟨W,SeminormWeakCompactness.continuous_of_seminorm_bound W p hp hpW⟩,
    fun v => ?_,hpW⟩
  change Tendsto _ _ (𝓝 (W (T v)))
  rw [hW]
  exact hz v

/-- Only positive-half pairs, spacetime translation relations and the
normalization at order zero are tested. No unrestricted finite-cutoff
Schwartz hierarchy is required. -/
inductive Reading : ℕ → Type
  | pair (i j : Label) : Reading (i.1 + j.1)
  | translate (m : ℕ) (v : Spacetime) (g : CorrelationTest m) : Reading m
  | unit (f : CorrelationTest 0) : Reading 0

abbrev Gram := Label × Label → ℂ

def test (plane : Plane) : {m : ℕ} → Reading m → CorrelationTest m
  | _, .pair i j => reflectedTensor i.1 j.1 0 plane i.2.1 j.2.1
  | _, .translate m v g => translationCLM (displacement m v) g - g
  | _, .unit f => f

def entry (K : Gram) : {m : ℕ} → Reading m → ℂ
  | _, .pair i j => K (i,j)
  | _, .translate _ _ _ => 0
  | _, .unit f => ∫ x, f x

/-- A bound for a fixed finite combination, with the cutoff threshold
allowed to depend on the combination and the positive tolerance. -/
def Compatible (K : ℕ → Gram) (plane : Plane)
    (p : ∀ m, Seminorm ℂ (CorrelationTest m)) : Prop :=
  ∀ m (c : Reading m →₀ ℂ), ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    ‖Finsupp.linearCombination ℂ (entry (K k)) c‖ ≤
      p m (Finsupp.linearCombination ℂ (test plane) c) + ε

def Matched (K : ℕ → Gram) (W : Hierarchy) (plane : Plane) : Prop :=
  ∀ i j, Tendsto (fun k => K k (i,j)) (regulatorUltrafilter : Filter ℕ)
    (𝓝 (kernel W plane (i,j)))

def Translates (W : Hierarchy) : Prop :=
  ∀ (m : ℕ) (v : Spacetime) (g : CorrelationTest m),
    W.correlation m (translationCLM (displacement m v) g) = W.correlation m g

theorem build_hierarchy (K : ℕ → Gram) (plane : Plane)
    (p : ∀ m, Seminorm ℂ (CorrelationTest m)) (hp : ∀ m, Continuous (p m))
    (hc : Compatible K plane p) :
    ∃ W : Hierarchy, Matched K W plane ∧ (∀ m f, ‖W.correlation m f‖ ≤ p m f) ∧
      (∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x) ∧ Translates W := by
  have he (m : ℕ) := limit_dominated
    (Finsupp.linearCombination ℂ (test plane (m := m)))
    (fun k => Finsupp.linearCombination ℂ (entry (K k))) (p m) (hp m) (hc m)
  choose W hW hbound using he
  have hs {m : ℕ} (i : Reading m) :
      Tendsto (fun k => entry (K k) i) (regulatorUltrafilter : Filter ℕ)
        (𝓝 (W m (test plane i))) := by
    simpa only [Finsupp.linearCombination_single, one_smul] using
      hW m (Finsupp.single i 1)
  refine ⟨⟨W⟩, fun i j => hs (.pair i j), hbound, ?_, ?_⟩
  · intro f
    exact tendsto_nhds_unique (hs (.unit f)) tendsto_const_nhds
  · intro m v g
    have hh : W m (translationCLM (displacement m v) g - g) = 0 :=
      tendsto_nhds_unique (hs (.translate m v g)) tendsto_const_nhds
    exact sub_eq_zero.mp ((map_sub (W m) _ _).symm.trans hh)

open CountableCorrelationCompactness

theorem positive_of_match {K : ℕ → Gram} {W : Hierarchy} {plane : Plane}
    (hK : ∀ k, GramPositive (fun i j => (i,j)) (K k)) (h : Matched K W plane) :
    Positive W plane := by
  intro n index a
  have ht : Tendsto (fun k => gramValue (fun i j => (i,j)) (K k) n index a)
      (regulatorUltrafilter : Filter ℕ)
      (𝓝 (gramValue (fun i j => (i,j)) (kernel W plane) n index a)) := by
    apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    intro j _
    exact tendsto_const_nhds.mul (h (index i) (index j))
  constructor
  · exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp ht)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr (fun k => (hK k n index a).1.symm))
  · exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht)
      (Eventually.of_forall (fun k => (hK k n index a).2))

/-- A centered reading uses only the reflected Gram and its vacuum column. -/
def reading (K : Gram) (i : Label) (n : ℕ) : ℝ :=
  (K (i,shift ((n : ℝ≥0)+n) i)).re - ‖K (vacuumLabel,i)‖^2

theorem reading_limit {K : ℕ → Gram} {W : Hierarchy} {plane : Plane}
    {hp : Positive W plane} (h : Matched K W plane) (i : Label) (n : ℕ) :
    Tendsto (fun k => reading (K k) i n) (regulatorUltrafilter : Filter ℕ)
      (𝓝 (diagonal (hp := hp) i n)) := by
  rw [← cutoff_eq]
  exact ((Complex.continuous_re.tendsto _).comp (h i (shift ((n : ℝ≥0)+n) i))).sub
    ((h vacuumLabel i).norm.pow 2)

/-- A single decrease between two possibly late samples bounds the first
ratio of any nonnegative log-convex sequence. Zero samples are allowed. -/
theorem first_of_drop (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n)
    (hc : ∀ n, d (n+1)^2 ≤ d n * d (n+2)) {q : ℝ} (hq : 0 < q)
    (b r : ℕ) (h : d (b+r+1) ≤ q^(r+1) * d b) : d 1 ≤ q * d 0 := by
  by_contra! hn
  have strict (n : ℕ) : q * d n < d (n+1) := by
    induction n with
    | zero => exact hn
    | succ n ih =>
      have hp := (mul_nonneg hq.le (hd n)).trans_lt ih
      have he := (mul_lt_mul_of_pos_right ih hp).trans_le
        (by simpa only [sq] using hc n)
      by_contra! hf
      have hu := mul_le_mul_of_nonneg_left hf (hd n)
      linarith
  have ht (m : ℕ) : q^(m+1) * d b < d (b+m+1) := by
    induction m with
    | zero => simpa using strict b
    | succ m ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_lt_mul_of_pos_left ih hq).trans (strict (b+m+1))
  exact (ht r).not_ge h

/-- A pair of fixed clocks for each label. Their locations and the mesh
threshold may depend on the label. No comparison is made at the singular
continuum diagonal of the underlying local field. -/
def Drop (K : ℕ → Gram) (q : ℝ) : Prop :=
  ∀ i, ∃ b r : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    reading (K k) i (b+r+1) ≤ q^(r+1) * reading (K k) i b + ε

def Signal (K : ℕ → Gram) : Prop :=
  ∃ i, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, δ ≤ reading (K k) i 0

section Dynamics
variable {W : Hierarchy} {plane : Plane} {hp : Positive W plane}
    (D : Evolution W plane hp)
    (hn : ∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x)
include D hn

theorem midpoint_log_convex (i : Label) (n : ℕ) :
    diagonal (hp := hp) i (↑(n+1 : ℕ)) ^ 2 ≤
      diagonal (hp := hp) i (↑n) * diagonal (hp := hp) i (↑(n+2 : ℕ)) := by
  let v := source (hp := hp) i
  have hinner : inner ℂ (D.operator (↑(n+1 : ℕ)) v) (D.operator (↑(n+1 : ℕ)) v) =
      inner ℂ (D.operator (↑n) v) (D.operator (↑(n+2 : ℕ)) v) := by
    rw [D.symmetric, D.add, D.symmetric (↑n), D.add]
    rw [show ((↑(n+1 : ℕ) : ℝ≥0) + ↑(n+1 : ℕ)) = ↑n + ↑(n+2 : ℕ) by
      push_cast
      ring]
  have h : ‖D.operator (↑(n+1 : ℕ)) v‖^2 ≤
      ‖D.operator (↑n) v‖ * ‖D.operator (↑(n+2 : ℕ)) v‖ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
    apply (Complex.re_le_norm _).trans
    exact norm_inner_le_norm (𝕜 := ℂ) (D.operator (↑n) v) (D.operator (↑(n+2 : ℕ)) v)
  simp only [diagonal_eq D hn]
  simpa only [mul_pow] using pow_le_pow_left₀ (sq_nonneg _) h 2

theorem initial_step {K : ℕ → Gram} (h : Matched K W plane) {q : ℝ}
    (hq : 0 < q) (hdrop : Drop K q) (i : Label) :
    diagonal (hp := hp) i 1 ≤ q * diagonal (hp := hp) i 0 := by
  obtain ⟨b,r,hd⟩ := hdrop i
  let d : ℕ → ℝ := fun n => diagonal (hp := hp) i n
  have hd0 (n : ℕ) : 0 ≤ d n := by
    unfold d
    rw [diagonal_eq D hn]
    exact sq_nonneg _
  have he : d (b+r+1) ≤ q^(r+1) * d b := by
    apply le_of_forall_pos_le_add
    intro ε hε
    exact le_of_tendsto_of_tendsto (reading_limit (hp := hp) h i (b+r+1))
      (((reading_limit (hp := hp) h i b).const_mul (q^(r+1))).add_const ε)
      (atTop_eventually _ (hd ε hε))
  simpa only [d, Nat.cast_one, Nat.cast_zero] using
    first_of_drop d hd0 (midpoint_log_convex D hn i) hq b r he

theorem integer_decay {K : ℕ → Gram} (h : Matched K W plane) {q : ℝ}
    (hq : 0 < q) (hdrop : Drop K q) (i : Label) (n : ℕ) :
    diagonal (hp := hp) i n ≤ q^n * diagonal (hp := hp) i 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := initial_step D hn h hq hdrop (shift n i)
    rw [diagonal_shift D hn, diagonal_shift D hn, zero_add] at hh
    rw [Nat.cast_succ, add_comm (n : ℝ≥0), pow_succ', mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left ih hq.le)

theorem decay_of_drop {K : ℕ → Gram} (h : Matched K W plane) {m : ℝ} (hm : 0 < m)
    (hdrop : Drop K (Real.exp (-2*m))) :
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
  refine ((antitone_diagonal D hn i hnt).trans
    (integer_decay D hn h (Real.exp_pos _) hdrop i n)).trans ?_
  rw [← Real.exp_nat_mul, mul_comm _ (diagonal (hp := hp) i 0), mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) h0

theorem gap_of_drop (hfull : FullPositiveTimeReflection.Positive W plane)
    {K : ℕ → Gram} (h : Matched K W plane) {m : ℝ} (hm : 0 < m)
    (hdrop : Drop K (Real.exp (-2*m))) (hsig : Signal K) :
    SpectralGap.SpectralRequirements
      (FullSchwartzHamiltonian.hamiltonian W plane hp hfull D)
      (RenormalizedFullOSLimit.fullVacuum W plane hfull) m := by
  obtain ⟨i,δ,hδ,hi⟩ := hsig
  have h0 := hδ.trans_le (ge_of_tendsto (reading_limit (hp := hp) h i 0)
    (atTop_eventually _ hi))
  rw [diagonal_eq D hn, Nat.cast_zero, D.zero] at h0
  have hv : source (hp := hp) i ≠ 0 := by
    intro hz
    simp [hz] at h0
  obtain ⟨w, hw, ho, _⟩ := RenormalizedFullOSLimit.nonzero_full_state W plane hp hfull
    _ hv (OSVacuumSector.centered_orthogonal W plane hp hn _) 0 h0.le
  exact OSFiniteExcitation.full_spectralRequirements_of_quadraticDecay D hfull hn m hm
    (OSPhysicalDecay.quadraticDecay_of_diagonalDecay D hn m
      (decay_of_drop D hn h hm hdrop)) w hw ho

end Dynamics

open WilsonThermalMarks WilsonImprovedCube

/-- Delete the vacuum-to-vacuum entry and all rows starting in an excited
state. The retained entries contract at any two ordered sample times. -/
theorem projected_step (a : Slice) {q : ℝ} (hq : 0 ≤ q)
    {k : ℕ} (hk : 0 < k) (ht : a.part k ^ 2 ≤ (1+q^k)*a.part (2*k))
    (b r : ℕ) :
    (project a).corr (b+r) ≤ q^r * (project a).corr b := by
  have he := a.eigen_le hq hk.ne' (a.tail_of_part (pow_nonneg hq _) ht)
  rw [(project a).split, (project a).split, project_rest, project_rest, add_zero, add_zero]
  simp only [Slice.row, Slice.ratio, project, a.top, div_one, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases hi0 : i = 0
  · simp [hi0]
  rw [pow_add, ← mul_assoc, mul_comm (q^r)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (a.pos i hi).le (he i (Finset.mem_erase.mpr ⟨hi0, hi⟩)) r)
    (mul_nonneg (sq_nonneg _) (pow_nonneg (a.pos i hi).le b))

/-- A rectangular partition estimate and a shorter two-mark test per label.
The two observed readings need only one-sided comparison. All scales in a
witness are measured on the same regulator. -/
structure PairTest (K : ℕ → Gram) (row : Row) (R : ℝ) (i : Label) where
  a : ℕ → Slice
  b : ℕ
  r : ℕ
  early : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, (a j).corr b ≤ reading (K j) i b + ε
  late : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    reading (K j) i (b+r+1) ≤ (a j).corr (b+r+1) + ε
  short : Short a (Real.exp (-2 * rate row R)) (b+r+1)
  rectangles : ∀ᶠ j in atTop, Nonempty (Receipt row (a j) R)

theorem drop_of_pairs {K : ℕ → Gram} (row : Row) {R : ℝ} (hR : 0 < R)
    (A : ∀ i, PairTest K row R i) : Drop K (Real.exp (-2 * rate row R)) := by
  intro i
  let P := A i
  let q := Real.exp (-2 * rate row R)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [rate_pos row hR])
  have ht : ∀ᶠ j in atTop, ∃ k, 0 < k ∧ k ≤ 2*(P.a j).r ∧
      (P.a j).part k ^ 2 ≤ (1 + q^k) * (P.a j).part (2*k) := by
    filter_upwards [P.rectangles] with j hj
    obtain ⟨C⟩ := hj
    exact ⟨C.k, C.pos, C.fits, receipt_test row hR C⟩
  have hlim := project_limit hq hq' P.short ht le_rfl
  refine ⟨P.b, P.r, fun ε hε => ?_⟩
  have hε3 : 0 < ε/3 := by positivity
  filter_upwards [P.early _ hε3, P.late _ hε3, hlim.eventually (gt_mem_nhds hε3), ht]
    with j h₀ h₁ h₂ h₃
  obtain ⟨k,hk,_,htk⟩ := h₃
  have he : (project (P.a j)).corr P.b ≤ (P.a j).corr P.b := by
    have hx := project_difference (P.a j) P.b
    linarith only [hx, (P.a j).rest_nonneg P.b, sq_nonneg ‖(P.a j).u 0 0‖]
  have hstep := projected_step (P.a j) hq hk htk P.b (P.r+1)
  rw [← Nat.add_assoc] at hstep
  have hu := hstep.trans (mul_le_mul_of_nonneg_left (he.trans h₀) (pow_nonneg hq _))
  change (P.a j).corr (P.b+P.r+1) - (project (P.a j)).corr (P.b+P.r+1) < ε/3 at h₂
  change reading (K j) i (P.b+P.r+1) ≤ q^(P.r+1) * reading (K j) i P.b + ε
  have herr := mul_le_of_le_one_left hε3.le (show q^(P.r+1) ≤ 1 from pow_le_one₀ hq hq')
  linarith only [h₁, h₂, hu, herr]

open PeriodicHalfSplit

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (period : ℕ → ℕ) [∀ k, NeZero (period k)] (χ : G → ℂ) (beta offset : ℕ → ℝ)
    (F : ∀ k : ℕ, Label → BoundaryConfiguration (period k) G × HalfConfiguration (period k) G → ℂ)

def law : ℕ → Gram := fun k =>
  ReflectedWilsonKernel.kernel (period k) G χ (beta k) (offset k) (F k)

/-- Conditional spectral conclusion for actual finite Wilson laws. Assigning
the physical observables and checking compatibility, decay and survival are
separate inputs. The conclusion does not identify a continuum gauge theory. -/
theorem wilson_gap (plane : Plane) (hcχ : Continuous χ) (hχ : RegulatedGauge.ClassFunction G χ)
    (hinvχ : ∀ g, (χ g⁻¹).re = (χ g).re) (hF : ∀ k i, Continuous (F k i))
    (p : ∀ m, Seminorm ℂ (CorrelationTest m)) (hp : ∀ m, Continuous (p m))
    (hc : Compatible (law G period χ beta offset F) plane p)
    {m : ℝ} (hm : 0 < m) (hd : Drop (law G period χ beta offset F) (Real.exp (-2*m)))
    (hs : Signal (law G period χ beta offset F)) :
    ∃ W : Hierarchy, Matched (law G period χ beta offset F) W plane ∧
      (∀ n f, ‖W.correlation n f‖ ≤ p n f) ∧
      (∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x) ∧ Translates W ∧
      ∃ (hpos : Positive W plane) (hfull : FullPositiveTimeReflection.Positive W plane)
        (D : Evolution W plane hpos),
        SpectralGap.SpectralRequirements
          (FullSchwartzHamiltonian.hamiltonian W plane hpos hfull D)
          (RenormalizedFullOSLimit.fullVacuum W plane hfull) m := by
  obtain ⟨W, h, hb, hn, ht⟩ := build_hierarchy _ plane p hp hc
  have hpos := positive_of_match (fun k => ReflectedWilsonKernel.kernel_positive
    (period k) G χ hcχ hχ hinvχ (beta k) (offset k) (F k) (hF k)) h
  let hfull := FullSchwartzReflection.positive_of_positive W plane hpos
  let D := OSTemperedDynamics.evolution W plane hpos (TunedRenormalizedDynamics.stationary W ht)
  exact ⟨W,h,hb,hn,ht,hpos,hfull,D,gap_of_drop D hn hfull h hm hd hs⟩

/-- The required decrease can be discharged by the finite rectangular and
two-mark comparisons, with no all-order bound on a raw lattice hierarchy. -/
theorem wilson_gap_from_rectangles (plane : Plane) (hcχ : Continuous χ)
    (hχ : RegulatedGauge.ClassFunction G χ) (hinvχ : ∀ g, (χ g⁻¹).re = (χ g).re)
    (hF : ∀ k i, Continuous (F k i))
    (p : ∀ m, Seminorm ℂ (CorrelationTest m)) (hp : ∀ m, Continuous (p m))
    (hc : Compatible (law G period χ beta offset F) plane p)
    (row : Row) {R : ℝ} (hR : 0 < R)
    (A : ∀ i, PairTest (law G period χ beta offset F) row R i)
    (hs : Signal (law G period χ beta offset F)) :
    ∃ W : Hierarchy, Matched (law G period χ beta offset F) W plane ∧
      (∀ n f, ‖W.correlation n f‖ ≤ p n f) ∧
      (∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x) ∧ Translates W ∧
      ∃ (hpos : Positive W plane) (hfull : FullPositiveTimeReflection.Positive W plane)
        (D : Evolution W plane hpos),
        SpectralGap.SpectralRequirements
          (FullSchwartzHamiltonian.hamiltonian W plane hpos hfull D)
          (RenormalizedFullOSLimit.fullVacuum W plane hfull) (rate row R) :=
  wilson_gap G period χ beta offset F plane hcχ hχ hinvχ hF p hp hc
    (rate_pos row hR) (drop_of_pairs row hR A) hs

end
end UnifiedTheory.Clay.YangMills.WilsonReflectedExtension
