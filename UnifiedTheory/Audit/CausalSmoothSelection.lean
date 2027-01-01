/-
Birth-by-birth support restriction for the harmonic Born kernel.
The cut budget and the one-sided jump test are *additional* conditions.
No formalization of continuum geometry or concentration is assumed here.
-/
import UnifiedTheory.Audit.KFCausalSetHarmonicBornAllRankSupport
import UnifiedTheory.Audit.KFCausalBornMicroscopicSelection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 650000

namespace UnifiedTheory.Audit.CausalSmoothSelection
noncomputable section
open scoped BigOperators
open UnifiedTheory.Audit.KFCausalSetSequentialGrowth
open UnifiedTheory.Audit.KFCausalSetTransitionEdges
open UnifiedTheory.Audit.KFCausalBornNormalizationTransfer
open UnifiedTheory.Audit.KFCausalSetHarmonicBornAllRankSupport
open UnifiedTheory.Audit.KFCausalSetHarmonicBornTrajectoryMeasure
open UnifiedTheory.Audit.KFCausalBornMicroscopicSelection

/-- Integer statistical budget. All counts exclude the three fixed probes. -/
def budget (n : ℕ) : ℕ := 1 + Nat.log 2 (8192 * (n+1)^4)

def lo (k L : ℕ) : ℕ :=
  if k ≤ L then 0 else k + L - (Nat.sqrt (4*k*L) + 1)

def hi (k L : ℕ) : ℕ := k + L + Nat.sqrt (4*k*L) + 1

def jumpOK (n m a b d : ℕ) : Prop :=
  lo a (budget n) * lo b (budget n) ≤ 4*m*hi d (budget n)

def capOK (n k : ℕ) : Prop := (2*k - n)^2 ≤ 2*n*budget n

/-- A finite crossing with two blocks of size 2048 fails the jump test,
even when its past size passes the independent cap. -/
theorem crossing_rejected : capOK 8196 4098 ∧ ¬jumpOK 8196 4096 2048 2048 0 := by
  unfold capOK jumpOK lo hi budget
  decide +kernel

theorem full_past_rejected (n : ℕ) (h : 2*budget n < n) : ¬ capOK n n := by
  unfold capOK
  rw [show 2*n-n = n by omega, pow_two]
  nlinarith

/-- The only geometric data read at a birth are the old order and the
downset of the new vertex. -/
def strict {n : ℕ} (p : CardinalCausalOrder n) (i j : Fin n) : Prop :=
  i ≠ j ∧ p.rel i j = true

def probeCount {n : ℕ} {p : CardinalCausalOrder n} (P : CausalPastSet p)
    (x y : Fin n) (f : Fin n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => P.mem i = true ∧ i ≠ x ∧ i ≠ y ∧ f i).card

def permits {n : ℕ} {p : CardinalCausalOrder n} (P : CausalPastSet p) : Prop :=
  capOK n P.ancestorCount ∧
  ∀ x y, P.mem x = true → P.mem y = true → strict p x y →
    jumpOK n (P.ancestorCount - 2)
      (probeCount P x y fun i => strict p i y ∧ ¬strict p i x)
      (probeCount P x y fun i => strict p y i)
      (probeCount P x y fun i => strict p x i ∧ ¬strict p y i)

theorem empty_permits {n : ℕ} (p : CardinalCausalOrder n) :
    permits (emptyCausalPastSet p) := by
  have hzero : (emptyCausalPastSet p).ancestorCount = 0 := by
    letI : IsEmpty {i : Fin n // (emptyCausalPastSet p).mem i = true} :=
      ⟨fun i => by simpa [emptyCausalPastSet] using i.property⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  constructor
  · simp [capOK, hzero]
  · intro x y hx
    simp [emptyCausalPastSet] at hx

abbrev Prefix (n : ℕ) := RankedGrowthPath CausalSetGrowthBranch n

/-- Use a witness in the transition fiber, on the actual unlabeled graph.
No choice of labeled parent enters the resulting predicate. -/
def keep (n : ℕ) (h : Prefix n) (c : CausalSetGrowthBranch n) : Prop :=
  ∃ p : CardinalCausalOrder n, Quotient.mk _ p = currentUnlabeledCausalOrder n h ∧
    ∃ P : CausalPastSet p, causalTransitionTarget p P = c ∧ permits P

theorem keep_physical {n : ℕ} {h : Prefix n} {c : CausalSetGrowthBranch n}
    (hk : keep n h c) : IsPhysicalCausalGrowthStep n h c := by
  obtain ⟨p, hp, P, hc, _⟩ := hk
  unfold IsPhysicalCausalGrowthStep
  rw [← hp, ← hc]
  exact isUnlabeledOneElementExtension_mk (precursor_is_oneElementExtension p P)

theorem keep_nonempty (n : ℕ) (h : Prefix n) : ∃ c, keep n h c := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep (currentUnlabeledCausalOrder n h)
  exact ⟨_, p, hp, emptyCausalPastSet p, rfl, empty_permits p⟩

open Classical in
def mass (χ : Fin 2) (n : ℕ) (h : Prefix n) (c : CausalSetGrowthBranch n) : ℝ :=
  if keep n h c then
    Complex.normSq ((canonicalHarmonicBornNormalizedGrowthLaw χ).transition n h c)
  else 0

theorem mass_nonneg (χ : Fin 2) (n : ℕ) (h : Prefix n) (c : CausalSetGrowthBranch n) :
    0 ≤ mass χ n h c := by
  unfold mass
  split
  · exact Complex.normSq_nonneg _
  · exact le_rfl

theorem mass_pos_iff (χ : Fin 2) (n : ℕ) (h : Prefix n) (c : CausalSetGrowthBranch n) :
    0 < mass χ n h c ↔ keep n h c := by
  unfold mass
  split
  · rename_i hk
    exact iff_of_true (Complex.normSq_pos.mpr
      ((canonicalHarmonicBornShellTransition_ne_zero_iff_physical χ n h c).mpr
        (keep_physical hk))) hk
  · simp_all

theorem denominator_pos (χ : Fin 2) (n : ℕ) (h : Prefix n) :
    0 < ∑ c, mass χ n h c := by
  obtain ⟨c,hc⟩ := keep_nonempty n h
  exact Finset.sum_pos' (fun i _ => mass_nonneg χ n h i)
    ⟨c, Finset.mem_univ _, (mass_pos_iff χ n h c).mpr hc⟩

def weight (χ : Fin 2) (n : ℕ) (h : Prefix n) (c : CausalSetGrowthBranch n) : ℝ :=
  mass χ n h c / ∑ i, mass χ n h i

theorem weight_nonneg (χ : Fin 2) (n : ℕ) (h : Prefix n) (c : CausalSetGrowthBranch n) :
    0 ≤ weight χ n h c :=
  div_nonneg (mass_nonneg χ n h c) (denominator_pos χ n h).le

theorem weight_normalized (χ : Fin 2) (n : ℕ) (h : Prefix n) :
    ∑ c, weight χ n h c = 1 := by
  simp only [weight, ← Finset.sum_div]
  exact div_self (denominator_pos χ n h).ne'

theorem weight_pos_iff (χ : Fin 2) (n : ℕ) (h : Prefix n) (c : CausalSetGrowthBranch n) :
    0 < weight χ n h c ↔ keep n h c := by
  rw [weight, lt_div_iff₀ (denominator_pos χ n h), zero_mul, mass_pos_iff]

/-- Reuse the repository's exact coherent lift. The lifted phases need
not be the original phases. -/
theorem coherent {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ b : ι → ℂ, (∑ i, b i) = 1 ∧ ∀ i, Complex.normSq (b i) = p i := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := ι)).ne'
  let e := Fintype.equivFinOfCardEq hk
  obtain ⟨a,ha,he⟩ := exists_coherent_prescribed_born k (fun i => p (e.symm i))
    (fun i => hp _) ((Equiv.sum_comp e.symm p).trans hs)
  exact ⟨fun i => a (e i), (Equiv.sum_comp e a).trans ha,
    fun i => by simpa using he (e i)⟩

theorem lift_exists (χ : Fin 2) (n : ℕ) (h : Prefix n) :
    ∃ b : CausalSetGrowthBranch n → ℂ,
      (∑ c, b c) = 1 ∧ ∀ c, Complex.normSq (b c) = weight χ n h c := by
  letI : Nonempty (CausalSetGrowthBranch n) := ⟨(keep_nonempty n h).choose⟩
  exact coherent _ (weight_nonneg χ n h) (weight_normalized χ n h)

def law (χ : Fin 2) : RankedBornNormalizedComplexGrowthLaw CausalSetGrowthBranch where
  transition n h := (lift_exists χ n h).choose
  bornNormalized := by
    intro n h
    simp only [(lift_exists χ n h).choose_spec.2]
    exact weight_normalized χ n h

theorem coherent_sum (χ : Fin 2) (n : ℕ) (h : Prefix n) :
    ∑ c, (law χ).transition n h c = 1 :=
  (lift_exists χ n h).choose_spec.1

theorem kernel_support (χ : Fin 2) (n : ℕ) (h : Prefix n) (c : CausalSetGrowthBranch n) :
    0 < causalBornStagePMF (law χ) n h c ↔ keep n h c := by
  rw [causalBornStagePMF_apply, ENNReal.ofReal_pos]
  change 0 < Complex.normSq ((lift_exists χ n h).choose c) ↔ _
  rw [(lift_exists χ n h).choose_spec.2, weight_pos_iff]

def passes : ∀ n : ℕ, Prefix n → Prop
  | 0, _ => True
  | n + 1, h => passes n h.1 ∧ keep n h.1 h.2

theorem path_support (χ : Fin 2) : ∀ (n : ℕ) (h : Prefix n),
    0 < finiteBornPathWeight (law χ) n h ↔ passes n h
  | 0, h => by simp [passes]
  | n + 1, h => by
    change 0 < Complex.normSq (finiteBornPathAmplitude (law χ) n h.1 *
      (lift_exists χ n h.1).choose h.2) ↔ passes n h.1 ∧ keep n h.1 h.2
    rw [Complex.normSq_mul, (lift_exists χ n h.1).choose_spec.2,
      ← path_support χ n h.1, ← weight_pos_iff χ n h.1 h.2]
    unfold finiteBornPathWeight
    rw [mul_pos_iff]
    simp only [not_lt.mpr (Complex.normSq_nonneg _), false_and, or_false]

/-- The causal inequalities used for the round product. The geometry
supplies A ≤ 4 s M/T and D ≥ s B/h, with h ≤ T. -/
theorem round_bound {A B D M T h s : ℝ} (hT : 0 < T)
    (hb : 0 ≤ B) (hd : 0 ≤ D) (hm : 0 ≤ M)
    (ht : h ≤ T) (ha : A*T ≤ 4*s*M) (hg : s*B ≤ h*D) :
    A*B ≤ 4*M*D := by
  apply le_of_mul_le_mul_right _ hT
  calc
    A*B*T = A*T*B := by ring
    _ ≤ 4*s*M*B := mul_le_mul_of_nonneg_right ha hb
    _ = 4*M*(s*B) := by ring
    _ ≤ 4*M*(T*D) := mul_le_mul_of_nonneg_left
      (hg.trans (mul_le_mul_of_nonneg_right ht hd)) (by positivity)
    _ = 4*M*D*T := by ring

/-- A strictly positive one-sided jump violates every fixed finite
distortion bound when the forward loss vanishes. -/
theorem jump_gap {A B M : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ¬ A*B ≤ 4*M*0 := by
  rw [mul_zero]
  exact not_le.mpr (mul_pos ha hb)

/-- The finite cut lower bound, valid for any chosen high-ancestor tail. -/
theorem tail_floor {ι : Type} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (A : ℝ) (s : Finset ι)
    (hl : ∀ i, 1 ≤ w i) (hu : ∀ i, w i ≤ A) :
    (s.card : ℝ) / (Fintype.card ι * A) ≤ (∑ i ∈ s, w i) / ∑ i, w i := by
  have hs : (s.card : ℝ) ≤ ∑ i ∈ s, w i := by
    simpa using (Finset.sum_le_sum (s := s) (f := fun _ => (1:ℝ))
      (g := w) (fun i _ => hl i))
  have hp : 0 < ∑ i, w i :=
    Finset.sum_pos (fun i _ => lt_of_lt_of_le (by norm_num) (hl i)) Finset.univ_nonempty
  have htop : (∑ i, w i) ≤ Fintype.card ι * A := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (f := w)
      (g := fun _ => A) (fun i _ => hu i))
  exact div_le_div₀ ((by positivity : (0:ℝ) ≤ s.card).trans hs) hs hp htop

open UnifiedTheory.Audit.KFCausalSetCompleteChiralBornTrajectoryMeasure
open MeasureTheory ProbabilityTheory Preorder

theorem cylinder_support (χ : Fin 2) (n : ℕ)
    (h : ∀ i : Finset.Iic n, CausalSetGrowthBranch i) :
    0 < (causalBornTrajectoryMeasure (law χ)).map (frestrictLe n) {h} ↔
      passes (n+1) (rankedGrowthPathOfIic n h) := by
  rw [causalBornTrajectoryMeasure_finiteCylinder_singleton, ENNReal.ofReal_pos]
  exact path_support χ _ _

theorem trajectory_passes_ae (χ : Fin 2) :
    ∀ᵐ ω ∂causalBornTrajectoryMeasure (law χ), ∀ n,
      passes (n+1) (rankedGrowthPathOfIic n (frestrictLe n ω)) := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  let bad : Set (∀ i : Finset.Iic n, CausalSetGrowthBranch i) :=
    {h | ¬ passes (n+1) (rankedGrowthPathOfIic n h)}
  change causalBornTrajectoryMeasure (law χ) ((frestrictLe n) ⁻¹' bad) = 0
  apply (measure_preimage_eq_zero_iff_of_countable (Set.to_countable bad)).2
  intro h hbad
  rw [← Measure.map_apply (measurable_frestrictLe n) (MeasurableSet.singleton h)]
  exact nonpos_iff_eq_zero.mp (not_lt.mp (mt (cylinder_support χ n h).mp hbad))

/-- Abstract last step of the prefix-clock argument. The footprint
measure is a.  The lower bound comes from averaging rotations, and the
upper bound comes from the small-time volume expansion. -/
theorem footprint_rigidity {a c C r₀ : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hc : 0 < c) (hC : 0 < C) (hr : 0 < r₀)
    (E : ℝ → ℝ)
    (boundary : ∀ r, 0 < r → r < r₀ → a*(1-a)*r^2 ≤ c*E r)
    (profile : ∀ r, 0 < r → r < r₀ → E r ≤ C*r^3) : a = 1 := by
  by_contra hne
  have h : 0 < a*(1-a) := mul_pos ha (sub_pos.mpr (lt_of_le_of_ne ha' hne))
  obtain ⟨r,hpos,hsmall⟩ := exists_between
    (lt_min hr (div_pos h (mul_pos hc hC)))
  have lt := (lt_min_iff.mp hsmall)
  have hbad := (lt_div_iff₀ (mul_pos hc hC)).mp lt.2
  have hstrict : c*(C*r^3) < a*(1-a)*r^2 := by
    calc
      c*(C*r^3) = r*(c*C)*r^2 := by ring
      _ < _ := mul_lt_mul_of_pos_right hbad (by positivity)
  exact (not_lt.mpr ((boundary r hpos lt.1).trans
    (mul_le_mul_of_nonneg_left (profile r hpos lt.1) hc.le))) hstrict

theorem prefix_duration {a S ρ T : ℝ} (ha : a = 1) (hs : 0 < S)
    (hρ : 0 < ρ) (ht : 0 < T) (hprofile : a^4*S^3 = (ρ*T)^3) :
    S = ρ*T := by
  apply (pow_left_inj₀ hs.le (mul_pos hρ ht).le (by decide : (3:ℕ) ≠ 0)).mp
  simpa [ha] using hprofile

/-- Old past counts are frozen under a maximal birth. As an application,
a literal interpretation of every rank as the same fixed-duration
round slab is inconsistent once the profile identities are in place. -/
theorem no_fixed_duration {T ρ : ℝ} (ht : 0 < T) (hr : ρ < 1) :
    T ≠ ρ*T := ne_of_gt (by simpa using mul_lt_mul_of_pos_right hr ht)

/-- A second route using positive spatial curvature. b = ρT/S, t is
the time at which the proposed shorter slab matches the past count at r.
V(t)/t⁴ strictly decreasing supplies the last implication. -/
theorem round_profile_ratio {a b r t P Q : ℝ}
    (ha : 0 < a) (hale : a ≤ 1) (hb : 0 < b)
    (ht : 0 < t) (hq : 0 < Q)
    (hcoeff : a^4 = b^3) (hprofile : b*Q = P) (hcut : b*t ≤ a*r)
    (hshape : P < Q → Q*r^4 < P*t^4) :
    b = 1 := by
  have hu : b ≤ 1 := by
    by_contra! h
    have hl : 1 < b^3 := one_lt_pow₀ h (by decide)
    have hh : a^4 ≤ 1 := pow_le_one₀ ha.le hale
    linarith
  by_contra ne
  have hlt : b < 1 := lt_of_le_of_ne hu ne
  have hs := hshape (by rw [← hprofile]; simpa using mul_lt_mul_of_pos_right hlt hq)
  have hrad : r^4 < b*t^4 := by
    apply lt_of_mul_lt_mul_left _ hq.le
    rw [← hprofile] at hs
    nlinarith only [hs]
  have bound := pow_le_pow_left₀ (mul_pos hb ht).le hcut 4
  rw [mul_pow, mul_pow, hcoeff] at bound
  have hcontra := mul_lt_mul_of_pos_left hrad (pow_pos hb 3)
  nlinarith only [bound, hcontra]

end
end UnifiedTheory.Audit.CausalSmoothSelection
