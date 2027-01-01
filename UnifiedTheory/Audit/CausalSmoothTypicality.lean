/-
An upper bound on a specified next child of the selected harmonic law.
This is a finite argument. It does not assert the probabilistic geometry
or the asymptotic existence of the competing children.
-/
import UnifiedTheory.Audit.CausalSmoothSelection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 720000
namespace UnifiedTheory.Audit.CausalSmoothTypicality
noncomputable section
open scoped BigOperators
open UnifiedTheory.Audit.KFCausalSetSequentialGrowth
open UnifiedTheory.Audit.KFCausalSetBellCausality
open UnifiedTheory.Audit.KFCausalSetCompleteChiralLaw
open UnifiedTheory.Audit.KFCausalSetMultiplicityCorrectedRunning
open UnifiedTheory.Audit.KFCausalBornShellGeneralLaw
open UnifiedTheory.Audit.KFCausalBornNormalizationTransfer
open UnifiedTheory.Audit.CausalSmoothSelection

/-- Translation of the complex vector cannot erase the large branch
while boosting the target and simultaneously erasing many small rivals. -/
theorem shift_norm {K : ℝ} (hk : 1 ≤ K) (a b x y z : ℂ)
    (hx : 4*K*‖x‖ ≤ ‖z‖) (hy : 4*K*‖y‖ ≤ ‖z‖) :
    K*‖a*x+b‖ ≤ 2*K*‖a*y+b‖ + ‖a*z+b‖ := by
  have hx' : 4*K*‖a*x‖ ≤ ‖a*z‖ := by
    rw [norm_mul, norm_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hx (norm_nonneg a)]
  have hy' : 4*K*‖a*y‖ ≤ ‖a*z‖ := by
    rw [norm_mul, norm_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hy (norm_nonneg a)]
  have hb : ‖b‖ ≤ ‖a*y+b‖ + ‖a*y‖ := by
    simpa using norm_sub_le (a*y+b) (a*y)
  have hz : ‖a*z‖ ≤ ‖a*z+b‖ + ‖b‖ := by
    simpa using norm_sub_le (a*z+b) b
  have hk' : 0 ≤ K := by linarith
  have hdiff := mul_le_mul_of_nonneg_left (norm_add_le (a*x) b) hk'
  have hshift := mul_le_mul_of_nonneg_left hb hk'
  have hyy := mul_le_mul_of_nonneg_right hk (norm_nonneg (a*y))
  have hyb := mul_le_mul_of_nonneg_right hk (norm_nonneg (a*y+b))
  nlinarith only [hx',hy',hb,hz,hdiff,hshift,hyy,hyb,norm_nonneg (a*z+b),
    norm_nonneg (a*y+b)]

theorem shift_mass {K : ℝ} (hk : 1 ≤ K) (a b x y z : ℂ)
    (hx : 4*K*‖x‖ ≤ ‖z‖) (hy : 4*K*‖y‖ ≤ ‖z‖) :
    K^2*Complex.normSq (a*x+b) ≤
    8*K^2*Complex.normSq (a*y+b) + 2*Complex.normSq (a*z+b) := by
  simp only [Complex.normSq_eq_norm_sq]
  have hk' : 0 ≤ K := by linarith
  have h := pow_le_pow_left₀ (mul_nonneg hk' (norm_nonneg _))
    (shift_norm hk a b x y z hx hy) 2
  nlinarith only [h, sq_nonneg (2*K*‖a*y+b‖ - ‖a*z+b‖)]

def raw (χ : Fin 2) (n : ℕ) (p : Prefix n) (c : CausalSetGrowthBranch n) : ℂ :=
  unlabeledAggregatedCausalEdgeAmplitude
    (interactingChiralCausalEdgeAmplitude (harmonicCriticalPairCoupling n) χ)
    (currentUnlabeledCausalOrder n p) c

/-- Identification with the pre-renormalization mass of the actual law. -/
theorem common_affine (χ : Fin 2) (n : ℕ) (p : Prefix n) :
    ∃ a b : ℂ, ∀ c, keep n p c →
      mass χ n p c = Complex.normSq (a * raw χ n p c + b) := by
  classical
  let z := unlabeledCausalEdgeAmplitudePartition
    (interactingChiralCausalEdgeAmplitude (harmonicCriticalPairCoupling n) χ)
    (currentUnlabeledCausalOrder n p)
  let u := supportUniformAmplitude (physicalCausalSuccessors n p)
  let s := explicitHarmonicCriticalBornShellScale χ n p
  refine ⟨s / z, u-s*u, ?_⟩
  intro c hc
  have hp : c ∈ physicalCausalSuccessors n p :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, keep_physical hc⟩
  rw [mass, if_pos hc]
  change Complex.normSq (finiteSupportBornShellCorrection
    (physicalCausalSuccessors n p) s
    ((harmonicCriticalCausalSetGrowthLaw χ).transition n p) c) = _
  rw [finiteSupportBornShellCorrection, if_pos hp]
  change Complex.normSq (u + s * (raw χ n p c / z - u)) = _
  congr 1
  ring

/-- K distinct retained weak rivals and one strong rival force a 10/K
probability ceiling. No assumption on the radial offset or phase. -/
theorem selected_child_bound (χ : Fin 2) (n : ℕ) (p : Prefix n)
    (x z : CausalSetGrowthBranch n) (S : Finset (CausalSetGrowthBranch n))
    (hs : S.Nonempty) (hx : keep n p x) (hz : keep n p z)
    (hsup : ∀ y ∈ S, keep n p y)
    (hgap : 4*(S.card : ℝ)*‖raw χ n p x‖ ≤ ‖raw χ n p z‖)
    (hweak : ∀ y ∈ S, 4*(S.card : ℝ)*‖raw χ n p y‖ ≤ ‖raw χ n p z‖) :
    (S.card : ℝ)*weight χ n p x ≤ 10 := by
  let K : ℝ := S.card
  have hk : 1 ≤ K := by
    have h : 1 ≤ S.card := Finset.card_pos.mpr hs
    unfold K
    exact_mod_cast h
  have hkp : 0 < K := by linarith
  let w := mass χ n p
  let W := ∑ i, w i
  have hW : 0 < W := denominator_pos χ n p
  have hnn : ∀ i, 0 ≤ w i := mass_nonneg χ n p
  have hw : (∑ i ∈ S, w i) ≤ W :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hnn i)
  have hwz : w z ≤ W := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ z)
  obtain ⟨a,b,h⟩ := common_affine χ n p
  have per (i) (hi : i ∈ S) : K^2*w x ≤ 8*K^2*w i + 2*w z := by
    unfold w
    rw [h x hx, h i (hsup i hi), h z hz]
    exact shift_mass hk a b _ _ _ hgap (hweak i hi)
  have sum := Finset.sum_le_sum (s := S) (fun i hi => per i hi)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at sum
  change K * (K^2 * w x) ≤ 8 * K^2 * (∑ i ∈ S, w i) + K * (2 * w z) at sum
  change K * (w x / W) ≤ 10
  rw [← mul_div_assoc, div_le_iff₀ hW]
  apply le_of_mul_le_mul_left _ (pow_pos hkp 2)
  have haux := mul_le_mul_of_nonneg_right hk (mul_nonneg hkp.le hW.le)
  nlinarith only [sum, mul_le_mul_of_nonneg_left hw (sq_nonneg K),
    mul_le_mul_of_nonneg_left hwz hkp.le, haux]

/-- A union of H candidate paths, each with r bottlenecks at scale K. -/
theorem path_family_bound {ι : Type} (S : Finset ι) (p : ι → ℝ)
    (r : ℕ) (K : ℝ) (hp : ∀ i ∈ S, p i ≤ (10/K)^r) :
    ∑ i ∈ S, p i ≤ S.card*(10/K)^r := by
  simpa using (Finset.sum_le_sum (s := S) hp)

/-- The finite entropy inequality, without computing enormous powers.
H counts bits sufficient to describe all candidate paths, k counts
independent weak choices, r is the number of final steps certified. -/
theorem entropy_budget {H k r e : ℕ} (h : H + 4*r + e ≤ k*r) :
    (2:ℝ)^H * (10/(2:ℝ)^k)^r * 2^e ≤ 1 := by
  rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  calc
    (2:ℝ)^H * 10^r * 2^e ≤ 2^H * (2^4)^r * 2^e := by
      gcongr
      norm_num
    _ = 2^(H+4*r+e) := by rw [pow_add, pow_add, pow_mul]
    _ ≤ 2^(k*r) := pow_le_pow_right₀ (by norm_num) h
    _ = ((2:ℝ)^k)^r := pow_mul _ _ _

def squeezed (χ : Fin 2) (n : ℕ) (p : Prefix n) (x : CausalSetGrowthBranch n)
    (k : ℕ) : Prop :=
  keep n p x → ∃ z : CausalSetGrowthBranch n, ∃ S : Finset (CausalSetGrowthBranch n),
    S.card = 2^k ∧ keep n p z ∧ (∀ y ∈ S, keep n p y) ∧
    4*(S.card : ℝ)*‖raw χ n p x‖ ≤ ‖raw χ n p z‖ ∧
    ∀ y ∈ S, 4*(S.card : ℝ)*‖raw χ n p y‖ ≤ ‖raw χ n p z‖

theorem squeezed_bound {χ : Fin 2} {n k : ℕ} {p : Prefix n}
    {x : CausalSetGrowthBranch n} (h : squeezed χ n p x k) :
    weight χ n p x ≤ 10 / (2:ℝ)^k := by
  by_cases hx : keep n p x
  · obtain ⟨z,S,he,hz,hsup,hgap,hweak⟩ := h hx
    have hs : S.Nonempty := Finset.card_pos.mp (by rw [he]; positivity)
    have hb := selected_child_bound χ n p x z S hs hx hz hsup hgap hweak
    rw [he, Nat.cast_pow, Nat.cast_ofNat, mul_comm] at hb
    exact (le_div_iff₀ (by positivity)).mpr hb
  · exact le_trans (le_of_not_gt (mt (weight_pos_iff χ n p x).mp hx)) (by positivity)

def lastTests (χ : Fin 2) (k : ℕ) : ∀ (n _r : ℕ), Prefix n → Prop
  | _, 0, _ => True
  | 0, _+1, _ => False
  | n+1, r+1, p => lastTests χ k n r p.1 ∧ squeezed χ n p.1 p.2 k

theorem squeezed_path (χ : Fin 2) (k : ℕ) :
    ∀ (n r : ℕ) (p : Prefix n), lastTests χ k n r p →
      finiteBornPathWeight (law χ) n p ≤ (10/(2:ℝ)^k)^r
  | n, 0, p, _ => by
    rw [pow_zero, ← finiteBornPathWeight_sum_univ (law χ) n]
    exact Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ p)
  | 0, r+1, p, h => False.elim h
  | n+1, r+1, p, h => by
    change lastTests χ k n r p.1 ∧ squeezed χ n p.1 p.2 k at h
    change Complex.normSq (finiteBornPathAmplitude (law χ) n p.1 *
        (lift_exists χ n p.1).choose p.2) ≤ _
    rw [Complex.normSq_mul, (lift_exists χ n p.1).choose_spec.2, pow_succ]
    exact mul_le_mul (squeezed_path χ k n r p.1 h.1) (squeezed_bound h.2)
      (weight_nonneg χ n p.1 p.2) (by positivity)

/-- Applies directly to the Born probability of a set of growth paths.
The combinatorial/geometry inputs are explicit hypotheses. -/
theorem family_probability (χ : Fin 2) {n H k r e : ℕ} (S : Finset (Prefix n))
    (hcard : S.card ≤ 2^H) (hbudget : H + 4*r + e ≤ k*r)
    (h : ∀ p ∈ S, lastTests χ k n r p) :
    finiteBornEventProbability (law χ) n S * 2^e ≤ 1 := by
  have hsub := path_family_bound S (finiteBornPathWeight (law χ) n)
    r ((2:ℝ)^k) (fun p hp => squeezed_path χ k n r p (h p hp))
  have hsize : (S.card : ℝ) ≤ 2^H := by exact_mod_cast hcard
  exact le_trans
    (mul_le_mul_of_nonneg_right
      (hsub.trans (mul_le_mul_of_nonneg_right hsize (by positivity))) (by positivity))
    (entropy_budget hbudget)

theorem finite_65536 (χ : Fin 2) (S : Finset (Prefix 65536))
    (hcard : S.card ≤ 2^(102*65536))
    (h : ∀ p ∈ S, lastTests χ 3600 65536 1966 p) :
    finiteBornEventProbability (law χ) 65536 S * (2:ℝ)^385064 ≤ 1 :=
  family_probability χ S hcard (by decide : 102*65536 + 4*1966 + 385064 ≤ 3600*1966) h

/-- A sufficient condition used to check all subset choices without
enumerating them. It deliberately gives no credit for positive d. -/
theorem quiet_jump {n m a b d : ℕ} (h : a*b ≤ 4*m*(budget n+1)) :
    jumpOK n m a b d := by
  have c (k : ℕ) : lo k (budget n) ≤ k := by
    unfold lo
    split
    · omega
    · rename_i hx
      have le : budget n ≤ Nat.sqrt (4*k*budget n) :=
        Nat.le_sqrt.mpr (by nlinarith)
      omega
  exact (Nat.mul_le_mul (c a) (c b)).trans (h.trans
    (Nat.mul_le_mul_left _ (by unfold hi; omega)))

/-- If each selected vertex changes its own detectable coordinate by
one, the unlabeled outcomes for all subsets really are distinct. -/
theorem encoded_choices {ι α : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (add : Finset ι → α) (read : α → ι → ℕ)
    (base : ι → ℕ) (h : ∀ S i, read (add S) i = base i + if i ∈ S then 1 else 0) :
    (Finset.univ.image add).card = 2^Fintype.card ι := by
  have hinj : Function.Injective add := by
    intro S U he
    ext i
    have same := congrArg (fun a => read a i) he
    change read (add S) i = read (add U) i at same
    rw [h,h] at same
    by_cases hs : i ∈ S <;> by_cases hu : i ∈ U <;> simp_all
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  exact Fintype.card_finset

/-- The finite constants in the lower bound for the logarithm of
the strong-to-weak raw amplitude ratio, after clearing denominators. -/
theorem finite_log_comparison :
    694*(2*65536+11)*(65536+3600+2) <
      (1000:ℕ)*11*(30802*30801-19006*19005) := by decide

end
end UnifiedTheory.Audit.CausalSmoothTypicality
