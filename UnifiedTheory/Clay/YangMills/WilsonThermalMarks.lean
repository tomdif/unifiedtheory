import UnifiedTheory.Clay.YangMills.WilsonThermalCubeGap

/-!
A balanced four-mark bound by a shorter two-mark norm, and a stronger
criterion using excision of the excited initial rows. The latter preserves
the limiting measurements even when an ordinary insertion norm grows.
-/
set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonThermalMarks
noncomputable section
open Filter ContinuumControl PeriodicLattice4 OSPositiveTimeKernel
open WilsonThermalOSGap WilsonThermalCubeGap OSFactorizedCollapse
open scoped NNReal Topology ComplexConjugate

/-- Same marked matrix and normalization, but a variable thermal clock. -/
def pair (a : Slice) (t : ℕ) : ℝ := ∑ i ∈ a.s, a.l i ^ t * a.row i 0

theorem pair_nonneg (a : Slice) (t : ℕ) : 0 ≤ pair a t :=
  Finset.sum_nonneg fun i hi =>
    mul_nonneg (pow_nonneg (a.pos i hi).le _) (a.row_nonneg i hi 0)

theorem gram_sq (a : Slice) (i h : ℕ) :
    ‖gram a i h‖ ^ 2 ≤ a.row i 0 * a.row h 0 := by
  have h₀ := norm_sum_le a.s (fun k => a.u i k * conj (a.u h k))
  simp only [norm_mul, RCLike.norm_conj] at h₀
  simp only [Slice.row, pow_zero, mul_one]
  exact (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq a.s (fun k => ‖a.u i k‖) (fun k => ‖a.u h k‖))

/-- Balancing the two free arcs splits the thermal powers in half. -/
theorem repeated_le_pair (a : Slice) : repeated a a.r ≤ pair a a.r ^ 2 := by
  rw [sq, pair, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun h hh => ?_
  have hw : a.weight i * a.ratio i h ^ a.r = a.l i ^ a.r * a.l h ^ a.r := by
    rw [Slice.weight, Slice.ratio, two_mul, pow_add, div_pow]
    have hn := (a.pos i hi).ne'
    field_simp
  rw [← mul_assoc, hw, mul_mul_mul_comm (a.l i ^ a.r) (a.row i 0)]
  exact mul_le_mul_of_nonneg_left (gram_sq a i h)
    (mul_nonneg (pow_nonneg (a.pos i hi).le _) (pow_nonneg (a.pos h hh).le _))

/-- The two-point norm may come from the ordinary normalized shorter ring. -/
theorem repeated_of_normalized_pair (a : Slice) {q K : ℝ} {k : ℕ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hk : 0 < k) (hkr : k ≤ a.r)
    (ht : a.part k ^ 2 ≤ (1 + q^k) * a.part (2*k))
    (hK : 0 ≤ K) (hp : pair a a.r * a.part (2*a.r) ≤ K * a.part a.r) :
    repeated a a.r ≤ (2*K)^2 := by
  have h := a.extend_tail hq hk.ne' (a.tail_of_part (pow_nonneg hq _) ht) hkr
  have h' : a.part a.r ≤ 2 := by
    rw [a.part_eq]
    linarith [pow_le_one₀ (n := a.r) hq hq']
  apply (repeated_le_pair a).trans
  apply pow_le_pow_left₀ (pair_nonneg _ _)
  have hh := mul_le_mul_of_nonneg_left (part_ge a (2*a.r)) (pair_nonneg a a.r)
  linarith [mul_le_mul_of_nonneg_left h' hK]

/-- Preserve the original transfer list. Only vacuum-to-excited amplitudes
    are used in this auxiliary measurement. -/
def project (a : Slice) : Slice where
  s := a.s
  vac := a.vac
  l := a.l
  pos := a.pos
  le_one := a.le_one
  top := a.top
  r := a.r
  u := fun i k => if i = 0 ∧ k ≠ 0 then a.u i k else 0
  centered := by simp

theorem project_row (a : Slice) (i : ℕ) (hi : i ≠ 0) (n : ℕ) :
    (project a).row i n = 0 := by
  simp [Slice.row, project, hi]

theorem project_rest (a : Slice) (n : ℕ) : (project a).rest n = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [project_row a i (Finset.mem_erase.mp hi).1, mul_zero]

theorem project_difference (a : Slice) (n : ℕ) :
    a.corr n - (project a).corr n = ‖a.u 0 0‖^2 + a.rest n := by
  rw [a.split n, (project a).split n, project_rest, add_zero]
  have h : a.row 0 n = ‖a.u 0 0‖^2 + (project a).row 0 n := by
    simp only [Slice.row, Slice.ratio, project, a.top, div_one]
    rw [← Finset.add_sum_erase a.s _ a.vac,
      ← Finset.add_sum_erase a.s (fun k =>
        ‖if True ∧ k ≠ 0 then a.u 0 k else 0‖ ^ 2 * a.l k ^ n) a.vac]
    simp only [a.top, one_pow, mul_one, ne_eq, not_true_eq_false, and_false,
      if_false, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
  rw [h]
  ring

theorem project_pair (a : Slice) : pair (project a) (project a).r = (project a).corr 0 := by
  rw [(project a).split, project_rest, add_zero, pair,
    ← Finset.add_sum_erase _ _ (project a).vac, (project a).top, one_pow, one_mul]
  have h : ∑ i ∈ (project a).s.erase 0, (project a).l i ^ (project a).r *
      (project a).row i 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [project_row a i (Finset.mem_erase.mp hi).1, mul_zero]
  rw [h, add_zero]

theorem project_four (a : Slice) : repeated (project a) (project a).r ≤ a.corr 0 ^ 2 := by
  apply (repeated_le_pair _).trans
  rw [project_pair]
  apply pow_le_pow_left₀ ((project a).corr_nonneg _)
  linarith [project_difference a 0, sq_nonneg ‖a.u 0 0‖, a.rest_nonneg 0]

theorem corr_le_pair (a : Slice) (t : ℕ) (ht : t ≤ 2*a.r) :
    a.corr 0 ≤ pair a t :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (a.pos i hi).le (a.le_one i hi) ht)
    (a.row_nonneg i hi 0)

/-- A source row can gain at most the inverse initial-state power. -/
theorem row_cost (a : Slice) (i : ℕ) (hi : i ∈ a.s) (n : ℕ) :
    a.l i ^ n * a.row i n ≤ a.row i 0 := by
  simp only [Slice.row, pow_zero, mul_one, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h : a.l i ^ n * a.ratio i k ^ n = a.l k ^ n := by
    rw [← mul_pow, Slice.ratio, mul_div_cancel₀ _ (a.pos i hi).ne']
  rw [mul_left_comm, h]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (a.pos k hk).le (a.le_one k hk))

theorem rest_le_pair (a : Slice) {q : ℝ} (hq : 0 ≤ q)
    (he : ∀ i ∈ a.s.erase 0, a.l i ≤ q) {t d n : ℕ} (hfit : t+d+n ≤ 2*a.r) :
    a.rest n ≤ q^d * pair a t := by
  unfold pair
  rw [← Finset.add_sum_erase a.s _ a.vac, mul_add]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (pow_nonneg hq _)
    (mul_nonneg (pow_nonneg (a.pos 0 a.vac).le _) (a.row_nonneg 0 a.vac _))))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_of_mem_erase hi
  have hi₀ := (a.pos i hi').le
  have h := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hi₀ (a.le_one i hi') hfit) (a.row_nonneg i hi' n)
  refine h.trans ?_
  rw [pow_add, pow_add, mul_assoc, mul_comm (a.l i ^ t), mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ hi₀ (he i hi) d)
    (mul_le_mul_of_nonneg_left (row_cost a i hi' n) (pow_nonneg hi₀ _))
    (by have := a.row_nonneg i hi' n; positivity) (pow_nonneg hq d)

/-- A positive two-mark measurement with any available shorter clock.
    The estimate allows this measurement to grow with the cutoff. -/
theorem project_error (a : Slice) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {k : ℕ} (hk : 0 < k) (hkr : k ≤ 2*a.r)
    (ht : a.part k ^ 2 ≤ (1 + q^k) * a.part (2*k))
    {t d n : ℕ} (hfit : t+d+n ≤ 2*a.r) :
    |a.corr n - (project a).corr n| ≤ 2 * (q^d * pair a t) := by
  have h := a.tail_of_part (pow_nonneg hq _) ht
  have he := a.eigen_le hq hk.ne' h
  have htail := a.extend_tail hq hk.ne' h hkr
  have h₀ := a.vac_sq.trans (mul_le_mul
    (htail.trans (pow_le_pow_of_le_one hq hq' (show d ≤ 2*a.r by omega)))
    (corr_le_pair a t (by omega)) (a.corr_nonneg _) (pow_nonneg hq _))
  rw [project_difference, abs_of_nonneg (add_nonneg (sq_nonneg _) (a.rest_nonneg _)), two_mul]
  exact add_le_add h₀ (rest_le_pair a hq he hfit)

/-- Row estimate for a bounded insertion before removing a free collar.
    The collar width counts powers of the transfer in the squared row. -/
theorem pair_of_rows (a : Slice) {M q : ℝ} (hM : 0 ≤ M) (hq : 0 ≤ q) (hq' : q ≤ 1)
    {k t w : ℕ} (_hk : 0 < k) (hfit : w+k ≤ t)
    (ht : a.part k ^ 2 ≤ (1 + q^k) * a.part (2*k))
    (hrow : ∀ i ∈ a.s, a.l i ^ w * a.row i 0 ≤ M) :
    pair a t ≤ 2 * M := by
  have htail := a.tail_of_part (pow_nonneg hq _) ht
  have hp : a.part k ≤ 2 := by
    rw [a.part_eq]
    linarith [pow_le_one₀ (n := k) hq hq']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp hM)
  rw [Slice.part, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi₀ := (a.pos i hi).le
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hi₀ (a.le_one i hi) hfit) (a.row_nonneg i hi 0)).trans ?_
  rw [pow_add, mul_comm (a.l i ^ w), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hrow i hi) (pow_nonneg hi₀ _)

/-- This condition only asks for one positive two-mark norm at each cutoff.
    Its growth is paid from the unused length of the long free arc. -/
def Short (a : ℕ → Slice) (q : ℝ) (N : ℕ) : Prop :=
  ∃ t d : ℕ → ℕ, (∀ᶠ j in atTop, t j + d j + N ≤ 2*(a j).r) ∧
    Tendsto (fun j => q ^ d j * pair (a j) (t j)) atTop (𝓝 0)

theorem short_of_rows (a : ℕ → Slice) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (N : ℕ) (t d : ℕ → ℕ) (M : ℕ → ℝ)
    (hlim : Tendsto (fun j => q ^ d j * M j) atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, t j + d j + N ≤ 2*(a j).r ∧ 0 ≤ M j ∧
      ∃ k w, 0 < k ∧ w+k ≤ t j ∧
        (a j).part k ^ 2 ≤ (1 + q^k) * (a j).part (2*k) ∧
        ∀ i ∈ (a j).s, (a j).l i ^ w * (a j).row i 0 ≤ M j) :
    Short a q N := by
  refine ⟨t, d, h.mono fun _ hj => hj.1, ?_⟩
  have hz : Tendsto (fun j => 2 * (q ^ d j * M j)) atTop (𝓝 0) := by
    simpa using hlim.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun j => mul_nonneg (pow_nonneg hq _)
    (pair_nonneg _ _)) ?_ hz
  filter_upwards [h] with j hj
  obtain ⟨_, hm, k, w, hk, hw, ht, hr⟩ := hj
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (pair_of_rows (a j) hm hq hq' hk hw ht hr)
    (pow_nonneg hq _)

theorem project_limit {a : ℕ → Slice} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {N : ℕ} (hs : Short a q N)
    (hp : ∀ᶠ j in atTop, ∃ k, 0 < k ∧ k ≤ 2*(a j).r ∧
      (a j).part k ^ 2 ≤ (1 + q^k) * (a j).part (2*k))
    {n : ℕ} (hn : n ≤ N) :
    Tendsto (fun j => (a j).corr n - (project (a j)).corr n) atTop (𝓝 0) := by
  obtain ⟨t, d, hfit, hlim⟩ := hs
  have hz : Tendsto (fun j => 2 * (q ^ d j * pair (a j) (t j))) atTop (𝓝 0) := by
    simpa using hlim.const_mul 2
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hz
  filter_upwards [hp, hfit] with j hj h
  obtain ⟨k,hk,hkr,ht⟩ := hj
  exact project_error (a j) hq hq' hk hkr ht (by omega)

/-- Unprojected thermal data before deleting the excited initial rows.
    At N = 1 only the two required source matchings are imposed. -/
structure Sources (S : ℕ → Hierarchy) (plane : Plane) (R : ℝ) (N : ℕ) where
  a : Label → ℕ → Slice
  clock : ∀ i j, (a i j).r = (a vacuumLabel j).r
  parts : ∀ i j, (a i j).part = (a vacuumLabel j).part
  grows : Tendsto (fun j => (a vacuumLabel j).r) atTop atTop
  matches_at : ∀ i n, n ≤ N → Tendsto
    (fun j => (a i j).corr n - cutoff (S j) plane i n) atTop (𝓝 0)
  short : ∀ i, Short (a i) (Real.exp (-2 * mass R)) N
  cubes : ∀ᶠ j in atTop, Nonempty (Box (a vacuumLabel j) R)

variable {S : ℕ → Hierarchy} {plane : Plane} {R : ℝ} {N : ℕ}

theorem sources_trace (hR : 0 < R) (A : Sources S plane R N) (i : Label) :
    ∀ᶠ j in atTop, ∃ k, 0 < k ∧ k ≤ 2*(A.a i j).r ∧
      (A.a i j).part k ^ 2 ≤ (1 + Real.exp (-2 * mass R)^k) * (A.a i j).part (2*k) := by
  filter_upwards [A.cubes] with j hj
  obtain ⟨C⟩ := hj
  rw [A.clock i j, A.parts i j]
  exact ⟨C.k, C.pos, C.fits, box_trace_test hR C⟩

theorem project_matches (hR : 0 < R) (A : Sources S plane R N) (i : Label)
    (n : ℕ) (hn : n ≤ N) :
    Tendsto (fun j => (project (A.a i j)).corr n - cutoff (S j) plane i n) atTop (𝓝 0) := by
  have hq : Real.exp (-2 * mass R) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [mass_pos hR])
  have h := project_limit (Real.exp_pos _).le hq (A.short i) (sources_trace hR A i) hn
  simpa only [sub_sub_sub_cancel_left, sub_zero] using (A.matches_at i n hn).sub h

theorem source_upper (A : Sources S plane R N)
    (p : ∀ d, Seminorm ℂ (CorrelationTest d))
    (hb : ∀ j d f, ‖(S j).correlation d f‖ ≤ p d f) (i : Label) :
    ∃ K : ℝ, ∀ᶠ j in atTop, (A.a i j).corr 0 ≤ K := by
  obtain ⟨K, hK⟩ := cutoff_bound p hb plane i (0 : ℕ)
  have h := (A.matches_at i 0 (Nat.zero_le _)).eventually (gt_mem_nhds zero_lt_one)
  refine ⟨K+1, ?_⟩
  filter_upwards [h] with j hj
  change (A.a i j).corr 0 - cutoff (S j) plane i (0 : ℕ) < 1 at hj
  linarith [hK j]

/-- The original cube criterion, with an auxiliary marked matrix on the
    *same* slices. No repeated four-mark estimate is taken as input. -/
def toData (hR : 0 < R) (A : Sources S plane R 2)
    (p : ∀ d, Seminorm ℂ (CorrelationTest d))
    (hb : ∀ j d f, ‖(S j).correlation d f‖ ≤ p d f) : Data S plane R where
  a := fun i j => project (A.a i j)
  clock := A.clock
  parts := A.parts
  grows := A.grows
  matches_at := project_matches hR A
  four := by
    intro i
    obtain ⟨K,hK⟩ := source_upper A p hb i
    refine ⟨K^2, ?_⟩
    filter_upwards [hK] with j hj
    exact ⟨_, (project_four _).trans (pow_le_pow_left₀ ((A.a i j).corr_nonneg _) hj _)⟩
  cubes := by
    filter_upwards [A.cubes] with j hj
    obtain ⟨C⟩ := hj
    exact ⟨⟨C.G, C.J, C.k, C.pos, C.fits, C.scale, C.initial, C.tail,
      C.nonneg, C.finite, C.sorted, C.terminal⟩⟩

theorem project_moment (a : Slice) : (project a).moment = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [project_row a i (Finset.mem_erase.mp hi).1, zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero]

theorem project_corr_le (a : Slice) (n : ℕ) : (project a).corr n ≤ a.corr 0 := by
  have h : (project a).corr 0 ≤ a.corr 0 := by
    linarith [project_difference a 0, sq_nonneg ‖a.u 0 0‖, a.rest_nonneg 0]
  refine le_trans ?_ h
  rw [(project a).split, (project a).split 0, project_rest, project_rest, add_zero, add_zero]
  have hh := row_cost (project a) 0 (project a).vac n
  rwa [(project a).top, one_pow, one_mul] at hh

/-- With the projected measurement the OS test only needs matching at
    half-separations zero and one. The second separation is bounded directly. -/
def toTest (hR : 0 < R) (A : Sources S plane R 1)
    (p : ∀ d, Seminorm ℂ (CorrelationTest d))
    (hb : ∀ j d f, ‖(S j).correlation d f‖ ≤ p d f) (i : Label) :
    Test S plane (Real.exp (-2 * mass R)) i where
  a := fun j => project (A.a i j)
  grows := by
    change Tendsto (fun j => (A.a i j).r) atTop atTop
    simp_rw [A.clock i]
    exact A.grows
  first := by simpa only [Nat.cast_zero] using project_matches hR A i 0 (by decide)
  second := by simpa only [Nat.cast_one] using project_matches hR A i 1 (by decide)
  good := by
    obtain ⟨K,hK⟩ := source_upper A p hb i
    refine ⟨0, K, ?_⟩
    filter_upwards [hK, sources_trace hR A i] with j hj ht
    exact ⟨(project_moment _).le, (project_corr_le _ _).trans hj, ht⟩

open MeasureTheory

/-- In the stationary slab measure the right endpoint eigenfunctions are
    orthonormal. A single bounded mark multiplies a unit left endpoint vector.
    Squared matrix entries may include an inverse collar and a partition. -/
theorem slab_row (a : Slice) (i w : ℕ) (hi : i ∈ a.s) {Z B : ℝ} (hZ : 1 ≤ Z)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : a.s → Lp ℂ 2 μ) (hv : Orthonormal ℂ v)
    (u f : Lp ℂ 2 μ) (hu : ‖u‖ = 1)
    (F : Ω → ℂ) (c : ℂ) (hc : ‖c‖ ≤ B) (hF : ∀ x, ‖F x‖ ≤ B)
    (hf : ∀ᵐ x ∂μ, f x = (F x - c) * u x)
    (hentry : ∀ k : a.s, Z * (a.l i ^ w * ‖a.u i k‖^2) = ‖inner ℂ (v k) f‖^2) :
    a.l i ^ w * a.row i 0 ≤ (2*B)^2 := by
  have hn : ‖f‖ ≤ 2*B * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hf] with x hx
    rw [hx, norm_mul, two_mul]
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add (hF x) hc)) (norm_nonneg _)
  rw [hu, mul_one] at hn
  have h : Z * (a.l i ^ w * a.row i 0) ≤ (2*B)^2 := by
    apply le_trans _ ((hv.sum_inner_products_le (s := a.s.attach) f).trans
      (pow_le_pow_left₀ (norm_nonneg _) hn 2))
    simp only [Slice.row, pow_zero, mul_one, Finset.mul_sum]
    rw [← Finset.sum_attach a.s (fun k => Z * (a.l i ^ w * ‖a.u i k‖ ^ 2))]
    exact Finset.sum_le_sum fun k _ => (hentry k).le
  exact (le_mul_of_one_le_left
    (mul_nonneg (pow_nonneg (a.pos i hi).le w) (a.row_nonneg i hi 0)) hZ).trans h

/-- The cutoff-dependent constant here is the actual smeared Wilson
    observable bound. The slab coefficient identity is an explicit input. -/
theorem wilson_slab_row (a : Slice) (i w : ℕ) (hi : i ∈ a.s) {Z : ℝ} (hZ : 1 ≤ Z)
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (N : ℕ) [NeZero N] (spacing : ℝ) (plane : Plane)
    (ψ χ : G → ℂ) (hcχ : Continuous χ) (B : ℝ≥0) (hB : ∀ g, ‖ψ g‖ ≤ B)
    (β offset : ℝ) (m : ℕ) (g : CorrelationTest m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → RegulatedGauge.Configuration (Vertex N) G)
    (v : a.s → Lp ℂ 2 μ) (hv : Orthonormal ℂ v)
    (u f : Lp ℂ 2 μ) (hu : ‖u‖ = 1)
    (hf : ∀ᵐ x ∂μ, f x =
      (WilsonSmearedObservable.observable G N spacing plane ψ m g (X x) -
        ∫ U, WilsonSmearedObservable.observable G N spacing plane ψ m g U
          ∂wilsonLaw N G χ β offset) * u x)
    (hentry : ∀ k : a.s, Z * (a.l i ^ w * ‖a.u i k‖^2) = ‖inner ℂ (v k) f‖^2) :
    a.l i ^ w * a.row i 0 ≤
      (2 * BoundedKernelDistribution.boundSeminorm volume (B ^ m) g)^2 := by
  letI := wilsonLaw_probability N G χ hcχ β offset
  have h := WilsonSmearedObservable.observable_bound G N spacing plane ψ B hB m g
  exact slab_row a i w hi hZ μ v hv u f hu
    (fun x => WilsonSmearedObservable.observable G N spacing plane ψ m g (X x))
    (∫ U, WilsonSmearedObservable.observable G N spacing plane ψ m g U
      ∂wilsonLaw N G χ β offset)
    (by simpa using norm_integral_le_of_norm_le_const (μ := wilsonLaw N G χ β offset)
          (f := WilsonSmearedObservable.observable G N spacing plane ψ m g)
          (Eventually.of_forall h)) (fun x => h (X x)) hf hentry

open CellTranslationCovariance CellReflectionCovariance SchwartzTranslations
open SchwartzConfigurationTensor SchwartzConfigurationConjugation
open AffineCellReflection WilsonReflectedTensor

/-- Moving the reflection plane and adding a small positive separation is
    one translation of a fixed tensor, in different directions on its blocks. -/
theorem collar_tensor (m n : ℕ) (f : CorrelationTest m) (g : CorrelationTest n)
    (plane : Plane) (a δ : ℝ) :
    reflectedTensor m n a plane f (translationCLM (timeVector n δ) g) =
      translationCLM (concat m n (offsetVector m (cellOffset a plane), timeVector n δ))
        (reflectedTensor m n 0 plane f g) := by
  have he (y : Configuration m) :
      reflectPoints m 0 plane (y - offsetVector m (cellOffset a plane)) =
        reflectPoints m a plane y := by
    ext p
    rcases p with ⟨i,b⟩
    by_cases hb : b = 0
    · subst b
      simp [reflectPoints, offsetVector, cellOffset]
    · simp [reflectPoints, offsetVector, hb]
  ext x
  simp only [translationCLM_apply, reflectedTensor, tensor_apply, conjugation_apply,
    reflectionPullback_apply, map_sub, split_concat, Prod.fst_sub, Prod.snd_sub, he]

theorem collar_limit (m n : ℕ) (f : CorrelationTest m) (g : CorrelationTest n)
    (plane : Plane) {a δ : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun j => reflectedTensor m n (a j) plane f (translationCLM (timeVector n (δ j)) g))
      atTop (𝓝 (reflectedTensor m n 0 plane f g)) := by
  have ho : Tendsto (fun j => cellOffset (a j) plane) atTop (𝓝 0) := by
    by_cases h : plane.1.1 = 0
    · simpa only [cellOffset, h, if_true] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · simpa only [cellOffset, h, if_false] using ha
  have hv : Tendsto (fun j =>
      concat m n (offsetVector m (cellOffset (a j) plane), timeVector n (δ j)))
      atTop (𝓝 0) := by
    have h := (((concat m n).continuous.tendsto _).comp
      ((((offsetVector_continuous m).tendsto 0).comp ho).prodMk_nhds
        (((ContinuumTimeTranslation.timeVector_continuous n).tendsto 0).comp hδ)))
    simpa only [Function.comp_def, offsetVector_zero, OSTestTranslation.timeVector_zero,
      Prod.mk_zero_zero, map_zero] using h
  simp_rw [collar_tensor]
  exact (tendsto_translation_zero _).comp hv

/-- Clock rounding and a positive free collar that shrinks in physical units
    do not change the source-matching test. No weak limit is used. -/
theorem collar_cutoff (p : ∀ d, Seminorm ℂ (CorrelationTest d))
    (hp : ∀ d, Continuous (p d))
    (hb : ∀ j d f, ‖(S j).correlation d f‖ ≤ p d f)
    (plane : Plane) (i : Label) (t : ℝ≥0) {a s : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 ((t+t : ℝ≥0) : ℝ))) :
    Tendsto (fun j => ((S j).correlation (i.1 + i.1)
      (reflectedTensor i.1 i.1 (a j) plane i.2.1
        (translationCLM (timeVector i.1 (s j)) i.2.1))).re -
      ‖kernel (S j) plane (vacuumLabel,i)‖ ^ 2 - cutoff (S j) plane i t)
      atTop (𝓝 0) := by
  let d := i.1 + i.1
  let f := reflectedTensor i.1 i.1 0 plane i.2.1 (shift (t+t) i).2.1
  let F (j : ℕ) := reflectedTensor i.1 i.1 (a j) plane i.2.1
    (translationCLM (timeVector i.1 (s j)) i.2.1)
  have hδ : Tendsto (fun j => s j - ((t+t : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa only [sub_self] using hs.sub_const ((t+t : ℝ≥0) : ℝ)
  have ht : Tendsto F atTop (𝓝 f) := by
    have h := collar_limit i.1 i.1 i.2.1 (shift (t+t) i).2.1 plane ha hδ
    simp only [shift, OSTestTranslation.translation_add, sub_add_cancel] at h
    exact h
  have hdiff : Tendsto (fun j => F j - f) atTop (𝓝 0) := by
    simpa only [sub_self] using ht.sub_const f
  have hsmall : Tendsto (fun j => (S j).correlation d (F j - f)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => hb j d _) (by simpa using ((hp d).tendsto 0).comp hdiff)
  have h := (Complex.continuous_re.tendsto _).comp hsmall
  simp only [Function.comp_def, map_sub, Complex.sub_re, Complex.zero_re] at h
  simp only [cutoff, sub_sub_sub_cancel_right]
  exact h

/-- Exact one-point subtraction in the actual Wilson law. -/
theorem wilson_mean
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (N : ℕ) [NeZero N] (a : ℝ) (ha : a ≠ 0) (plane : Plane)
    (ψ χ : G → ℂ) (hcψ : Continuous ψ) (hcχ : Continuous χ)
    (hψ : RegulatedGauge.ClassFunction G ψ) (hinv : ∀ g, (ψ g⁻¹).re = (ψ g).re)
    (B : ℝ≥0) (hB : ∀ g, ‖ψ g‖ ≤ B) (β offset : ℝ) (i : Label) :
    (∫ U, WilsonSmearedObservable.observable G N a plane (realPartCharacter G ψ)
      i.1 i.2.1 U ∂wilsonLaw N G χ β offset) =
    kernel (RenormalizedWilsonHierarchy.realHierarchy G N a plane ψ χ hcχ B hB β offset)
      plane (vacuumLabel, i) := by
  have h := RenormalizedWilsonHierarchy.reflected_pair_eq_hierarchy G N a ha plane ψ χ hcψ hcχ
    hψ hinv B hB β offset 0 i.1 vacuumTest i.2.1
  have he : reflectedTensor 0 i.1 a plane vacuumTest i.2.1 =
      reflectedTensor 0 i.1 0 plane vacuumTest i.2.1 := by
    ext x
    simp only [reflectedTensor, tensor_apply, conjugation_apply, reflectionPullback_apply,
      vacuumTest_apply]
  simp only [RenormalizedOSWitness.observable_vacuum, star_one, one_mul, he] at h
  exact h

/-- Matching the actual lattice pair at a rounded separation, including an
    extra vanishing free collar. The two observables have identical tests. -/
theorem wilson_pair_limit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (N : ℕ → ℕ) [∀ j, NeZero (N j)] (a : ℕ → ℝ) (ha : ∀ j, a j ≠ 0)
    (ha0 : Tendsto a atTop (𝓝 0)) (plane : Plane)
    (ψ : ℕ → G → ℂ) (χ : G → ℂ) (hcψ : ∀ j, Continuous (ψ j)) (hcχ : Continuous χ)
    (hψ : ∀ j, RegulatedGauge.ClassFunction G (ψ j))
    (hinv : ∀ j g, (ψ j g⁻¹).re = (ψ j g).re)
    (B : ℕ → ℝ≥0) (hB : ∀ j g, ‖ψ j g‖ ≤ B j) (β offset : ℕ → ℝ)
    (p : ∀ d, Seminorm ℂ (CorrelationTest d)) (hp : ∀ d, Continuous (p d))
    (hb : ∀ j d f, ‖(RenormalizedWilsonHierarchy.realHierarchy G (N j) (a j) plane
      (ψ j) χ hcχ (B j) (hB j) (β j) (offset j)).correlation d f‖ ≤ p d f)
    (i : Label) (t : ℝ≥0) (step : ℕ → ℤ)
    (hs : Tendsto (fun j => a j * step j) atTop (𝓝 ((t+t : ℝ≥0) : ℝ))) :
    let H := fun j => RenormalizedWilsonHierarchy.realHierarchy G (N j) (a j) plane
      (ψ j) χ hcχ (B j) (hB j) (β j) (offset j)
    let F := fun j => WilsonSmearedObservable.observable G (N j) (a j) plane
      (realPartCharacter G (ψ j)) i.1 i.2.1
    let μ := fun j => wilsonLaw (N j) G χ (β j) (offset j)
    Tendsto (fun j => (∫ U, star (F j (PeriodicTimeReflection.reflectConfiguration (N j) G U)) *
      F j (PeriodicTimeTranslation.shiftConfiguration (N j) G (step j : ZMod (N j)) U) ∂μ j).re -
      ‖∫ U, F j U ∂μ j‖ ^ 2 - cutoff (H j) plane i t) atTop (𝓝 0) := by
  dsimp only
  simp_rw [← CellTranslationCovariance.observable_translation G _ _ _ _ (ha _) plane,
    RenormalizedWilsonHierarchy.reflected_pair_eq_hierarchy G _ _ (ha _) plane _ χ (hcψ _) hcχ
      (hψ _) (hinv _) _ (hB _),
    wilson_mean G _ _ (ha _) plane _ χ (hcψ _) hcχ (hψ _) (hinv _) _ (hB _)]
  exact collar_cutoff (S := fun j => RenormalizedWilsonHierarchy.realHierarchy G (N j)
    (a j) plane (ψ j) χ hcχ (B j) (hB j) (β j) (offset j)) p hp hb plane i t ha0 hs

end
end UnifiedTheory.Clay.YangMills.WilsonThermalMarks
