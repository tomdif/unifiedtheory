/-
Multi-step kernels of a positive transfer kernel, and an abstract symmetry-breaking bound.

If the kernel is at most `ε` between points that some `F i` separates, and at points where all
three `F i` are small, while two measure-preserving symmetries flip the signs of the `F i`, then
the purity `Z(2t)/Z(t)²` is at most `2/3` up to terms in `ε / Z(t)`.
-/
import UnifiedTheory.Audit.WilsonOneBoxTrace
import UnifiedTheory.Audit.WilsonOneBoxSlices
import Mathlib.Algebra.QuadraticDiscriminant

set_option autoImplicit false
set_option linter.style.whitespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open MeasureTheory
open UnifiedTheory.Clay.YangMills
open scoped ENNReal InnerProductSpace ComplexConjugate ComplexOrder

section steps
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
  (K : C(X × X, ℝ))

local notation "τ" => CompactKernelOperator.operator μ K
local notation "κ" => CompactKernelOperator.row μ K

/-- Integrand of the `(n+2)`-step kernel. -/
def stepF (n : ℕ) (u v : X) (x : Fin (n+1) → X) : ℝ :=
  K (u, x 0) * (∏ i : Fin n, K (x i.castSucc, x i.succ)) * K (v, x (Fin.last n))

/-- The `(n+2)`-step kernel. -/
def steps (n : ℕ) (u v : X) : ℝ := ∫ x : Fin (n+1) → X, stepF K n u v x ∂(Measure.pi fun _ => μ)

/-- The closed path integral with `n+2` steps. -/
def cyc (n : ℕ) : ℝ :=
  ∫ x : Fin (n+2) → X, ∏ i : Fin (n+2), K (x i, x (i+1)) ∂(Measure.pi fun _ => μ)

lemma stepF_continuous (n : ℕ) (u v : X) : Continuous (stepF K n u v) := by
  unfold stepF; fun_prop

lemma steps_eq (n : ℕ) (u v : X) : ((steps μ K n u v : ℝ) : ℂ) = inner ℂ (κ u) ((τ ^ n) (κ v)) := by
  have h1 := path_integral μ K n (CompactKernelOperator.rowContinuous K u)
    (CompactKernelOperator.rowContinuous K v)
  have h2 := CompactKernelOperator.smoothing_continuous_input μ K
    (rep μ K (CompactKernelOperator.rowContinuous K v) n) u
  rw [toLp_rep] at h2
  simp only [CompactKernelOperator.rowContinuous, ContinuousMap.coe_mk] at h1
  unfold steps stepF
  rw [← integral_complex_ofReal]
  push_cast
  exact h1.trans h2.symm

lemma steps_continuous (n : ℕ) : Continuous fun p : X × X => steps μ K n p.1 p.2 := by
  have hr := CompactKernelOperator.row_continuous μ K
  have h : Continuous fun p : X × X => (inner ℂ (κ p.1) ((τ ^ n) (κ p.2))).re :=
    Complex.continuous_re.comp ((hr.comp continuous_fst).inner
      ((τ ^ n).continuous.comp (hr.comp continuous_snd)))
  refine h.congr fun p => ?_
  rw [← steps_eq, Complex.ofReal_re]

variable {K}

lemma cyc_eq (hK : ∀ x y, K (x, y) = K (y, x)) (n : ℕ) :
    cyc μ K n = ∫ u, steps μ K n u u ∂μ := by
  apply Complex.ofReal_injective
  unfold cyc
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  push_cast
  rw [cyclic_integral μ K hK n]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (steps_eq μ K n x x).symm)

variable {μ}

lemma pow_symm (hsym : (τ).toLinearMap.IsSymmetric) (m : ℕ) (f g : Lp ℂ 2 μ) :
    inner ℂ ((τ ^ m) f) g = inner ℂ f ((τ ^ m) g) := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    refine (hsym _ _).trans ?_
    rw [ih, ← pow_succ', pow_succ]
    rfl

lemma steps_symm (hsym : (τ).toLinearMap.IsSymmetric) (n : ℕ) (u v : X) :
    steps μ K n u v = steps μ K n v u := by
  apply Complex.ofReal_injective
  rw [steps_eq, ← pow_symm hsym, ← inner_conj_symm, ← steps_eq, Complex.conj_ofReal]

lemma cyc_double (hK : ∀ x y, K (x, y) = K (y, x)) (hsym : (τ).toLinearMap.IsSymmetric) (n : ℕ) :
    cyc μ K (2*n+2) = ∫ p, steps μ K n p.1 p.2 ^ 2 ∂(μ.prod μ) := by
  rw [cyc_eq μ hK, integral_prod_symm _
    (integrable_of_cont _ ((steps_continuous μ K n).pow 2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  apply Complex.ofReal_injective
  simp only
  rw [steps_eq, ← integral_complex_ofReal, show 2*n+2 = (n+1)+(n+1) by ring, pow_add,
    ContinuousLinearMap.mul_apply, ← pow_symm hsym]
  have e : (τ ^ (n+1)) (κ v) = ContinuousMap.toLp 2 μ ℂ
      (CompactKernelOperator.smoothing μ K ((τ ^ n) (κ v))) := by
    rw [pow_succ', ContinuousLinearMap.mul_apply]; rfl
  rw [e, MeasureTheory.ContinuousMap.inner_toLp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have e2 : CompactKernelOperator.smoothing μ K ((τ ^ n) (κ v)) u
      = ((steps μ K n u v : ℝ) : ℂ) := (steps_eq μ K n u v).symm
  simp only [e2, Complex.conj_ofReal]
  push_cast; ring

lemma pow_re_nonneg (hpos : (τ).IsPositive) (n : ℕ) (f : Lp ℂ 2 μ) :
    0 ≤ (inner ℂ f ((τ ^ n) f)).re := by
  have hsym : (τ).toLinearMap.IsSymmetric := hpos.isSymmetric
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [two_mul, pow_add, ContinuousLinearMap.mul_apply, ← pow_symm hsym]
    exact inner_self_nonneg (𝕜 := ℂ)
  · rw [show 2*m+1 = m+(1+m) by ring, pow_add, ContinuousLinearMap.mul_apply, ← pow_symm hsym,
      pow_add, pow_one, ContinuousLinearMap.mul_apply]
    exact hpos.re_inner_nonneg_right _

/-- Cauchy–Schwarz for the multi-step kernel. -/
lemma steps_cs (hpos : (τ).IsPositive) (n : ℕ) (u v : X) :
    steps μ K n u v ^ 2 ≤ steps μ K n u u * steps μ K n v v := by
  have hsym : (τ).toLinearMap.IsSymmetric := hpos.isSymmetric
  have h : ∀ s : ℝ, 0 ≤ steps μ K n v v * (s * s) + (2 * steps μ K n u v) * s
      + steps μ K n u u := by
    intro s
    have h1 := pow_re_nonneg hpos n (κ u + (s : ℂ) • κ v)
    have e : inner ℂ (κ u + (s : ℂ) • κ v) ((τ ^ n) (κ u + (s : ℂ) • κ v))
        = ((steps μ K n v v * (s * s) + (2 * steps μ K n u v) * s + steps μ K n u u : ℝ) : ℂ) := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_left, inner_smul_right, inner_smul_right, ← steps_eq, ← steps_eq, ← steps_eq,
        ← steps_eq, steps_symm hsym n v u, Complex.conj_ofReal]
      push_cast; ring
    rw [e, Complex.ofReal_re] at h1
    exact h1
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

lemma steps_comp {C : X → X} (hC : MeasurePreserving C μ μ)
    (hKC : ∀ u v, K (C u, C v) = K (u, v)) (n : ℕ) (u v : X) :
    steps μ K n (C u) (C v) = steps μ K n u v := by
  have hp := measurePreserving_pi (fun _ : Fin (n+1) => μ) (fun _ => μ) (fun _ => hC)
  unfold steps
  rw [← integral_preserving hp (stepF_continuous K n (C u) (C v))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [stepF, hKC]

lemma tele (n : ℕ) (y : Fin (n+1) → ℝ) :
    |y 0 - y (Fin.last n)| ≤ ∑ i : Fin n, |y i.castSucc - y i.succ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i => y i.castSucc)
    have h2 := abs_sub_le (y 0) (y (Fin.last n).castSucc) (y (Fin.last (n+1)))
    simp only [Fin.castSucc_zero, Fin.succ_castSucc] at h ⊢
    rw [Fin.succ_last]
    linarith

variable (h0 : ∀ p, 0 ≤ K p) (h1 : ∀ p, K p ≤ 1)
include h0 h1

lemma stepF_nonneg (n : ℕ) (u v : X) (x : Fin (n+1) → X) : 0 ≤ stepF K n u v x :=
  mul_nonneg (mul_nonneg (h0 _) (Finset.prod_nonneg fun _ _ => h0 _)) (h0 _)

lemma prod_le (n : ℕ) (x : Fin (n+1) → X) : ∏ i : Fin n, K (x i.castSucc, x i.succ) ≤ 1 :=
  Finset.prod_le_one (fun _ _ => h0 _) (fun _ _ => h1 _)

lemma stepF_le_first (n : ℕ) (u v : X) (x : Fin (n+1) → X) : stepF K n u v x ≤ K (u, x 0) := by
  have hP := prod_le h0 h1 n x
  have hP0 : 0 ≤ ∏ i : Fin n, K (x i.castSucc, x i.succ) := Finset.prod_nonneg fun _ _ => h0 _
  calc _ ≤ K (u, x 0) * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hP (h0 _)) (h1 _) (h0 _)
        (by simpa using h0 _)
    _ = _ := by ring

lemma stepF_le_last (n : ℕ) (u v : X) (x : Fin (n+1) → X) :
    stepF K n u v x ≤ K (v, x (Fin.last n)) := by
  have hP := prod_le h0 h1 n x
  have hP0 : 0 ≤ ∏ i : Fin n, K (x i.castSucc, x i.succ) := Finset.prod_nonneg fun _ _ => h0 _
  calc _ ≤ 1 * K (v, x (Fin.last n)) :=
        mul_le_mul_of_nonneg_right (mul_le_one₀ (h1 _) hP0 hP) (h0 _)
    _ = _ := by ring

lemma stepF_le_mid (n : ℕ) (u v : X) (x : Fin (n+1) → X) (j : Fin n) :
    stepF K n u v x ≤ K (x j.castSucc, x j.succ) := by
  have hP0 : 0 ≤ ∏ i : Fin n, K (x i.castSucc, x i.succ) := Finset.prod_nonneg fun _ _ => h0 _
  have hPj : ∏ i : Fin n, K (x i.castSucc, x i.succ) ≤ K (x j.castSucc, x j.succ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact mul_le_of_le_one_right (h0 _)
      (Finset.prod_le_one (fun _ _ => h0 _) (fun _ _ => h1 _))
  calc _ ≤ 1 * K (x j.castSucc, x j.succ) * 1 :=
        mul_le_mul (mul_le_mul (h1 _) hPj hP0 zero_le_one) (h1 _) (h0 _)
          (by simpa using h0 _)
    _ = _ := by ring

omit h1 in
lemma steps_nonneg (n : ℕ) (u v : X) (h1 : ∀ p, K p ≤ 1) : 0 ≤ steps μ K n u v :=
  integral_nonneg fun x => stepF_nonneg h0 h1 n u v x

lemma steps_le_of (n : ℕ) (u v : X) {ε : ℝ} (h : ∀ x, stepF K n u v x ≤ ε) :
    steps μ K n u v ≤ ε := by
  have := integral_mono (μ := Measure.pi fun _ : Fin (n+1) => μ)
    (integrable_of_cont _ (stepF_continuous K n u v)) (integrable_const ε) h
  simpa [steps] using this

/-- If separated points have small kernel, separated endpoints have small multi-step kernel. -/
lemma steps_far (n : ℕ) {F : X → ℝ} {δ ε : ℝ}
    (h : ∀ u v, δ / (n+2) ≤ |F u - F v| → K (u, v) ≤ ε) (hK : ∀ x y, K (x, y) = K (y, x))
    {u v : X} (huv : δ ≤ |F u - F v|) : steps μ K n u v ≤ ε := by
  refine steps_le_of h0 h1 n u v fun x => ?_
  by_contra hc
  push_neg at hc
  have hn : (0:ℝ) < n + 2 := by positivity
  have a1 : |F u - F (x 0)| < δ / (n+2) := by
    by_contra hh; push_neg at hh
    exact absurd ((stepF_le_first h0 h1 n u v x).trans (h _ _ hh)) (not_le.mpr hc)
  have a2 : |F (x (Fin.last n)) - F v| < δ / (n+2) := by
    by_contra hh; push_neg at hh
    have := h _ _ hh
    rw [hK] at this
    exact absurd ((stepF_le_last h0 h1 n u v x).trans this) (not_le.mpr hc)
  have a3 : ∀ j : Fin n, |F (x j.castSucc) - F (x j.succ)| ≤ δ / (n+2) := fun j => by
    by_contra hh; push_neg at hh
    exact absurd ((stepF_le_mid h0 h1 n u v x j).trans (h _ _ hh.le)) (not_le.mpr hc)
  have a4 := tele n (fun i => F (x i))
  have a5 : ∑ i : Fin n, |F (x i.castSucc) - F (x i.succ)| ≤ n * (δ / (n+2)) := by
    calc _ ≤ ∑ _i : Fin n, δ / (n+2) := Finset.sum_le_sum fun j _ => a3 j
      _ = _ := by simp
  have a6 := abs_sub_le (F u) (F (x 0)) (F v)
  have a7 := abs_sub_le (F (x 0)) (F (x (Fin.last n))) (F v)
  have a8 : (n * (δ / (n+2)) + 2 * (δ / (n+2)) : ℝ) = δ := by field_simp
  simp only at a4
  linarith

/-- **Symmetry-breaking bound on the purity.** -/
theorem purity_bound (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : (τ).IsPositive) (n : ℕ)
    {F : Fin 3 → X → ℝ} (hF : ∀ i, Continuous (F i)) {δ ε : ℝ} (hε : 0 ≤ ε)
    (hfar : ∀ i u v, δ / (n+2) ≤ |F i u - F i v| → K (u, v) ≤ ε)
    (hnear : ∀ u, (∀ i, |F i u| < δ) → ∀ v, K (u, v) ≤ ε)
    {C D : X → X} (hC : MeasurePreserving C μ μ) (hD : MeasurePreserving D μ μ)
    (hKC : ∀ u v, K (C u, C v) = K (u, v)) (hKD : ∀ u v, K (D u, D v) = K (u, v))
    (hC0 : ∀ u, F 0 (C u) = - F 0 u) (hD1 : ∀ u, F 1 (D u) = - F 1 u)
    (hC2 : ∀ u, F 2 (C u) = - F 2 u) :
    cyc μ K (2*n+2) ≤ ε ^ 2 + cyc μ K n ^ 2 - (cyc μ K n ^ 2 - ε * cyc μ K n) / 3 := by
  have hsym : (τ).toLinearMap.IsSymmetric := hpos.isSymmetric
  set r : X → ℝ := fun u => steps μ K n u u with hr
  have hrc : Continuous r := (steps_continuous μ K n).comp (continuous_id.prodMk continuous_id)
  have hr0 : ∀ u, 0 ≤ r u := fun u => steps_nonneg h0 n u u h1
  have hZ : cyc μ K n = ∫ u, r u ∂μ := cyc_eq μ hK n
  set A : Set (X × X) := ⋃ i, {p | δ ≤ |F i p.1 - F i p.2|} with hA
  have hAm : MeasurableSet A := by
    refine MeasurableSet.iUnion fun i => IsClosed.measurableSet ?_
    exact isClosed_le continuous_const
      (((hF i).comp continuous_fst).sub ((hF i).comp continuous_snd)).abs
  have hrr : Integrable (fun p : X × X => r p.1 * r p.2) (μ.prod μ) :=
    integrable_of_cont _ ((hrc.comp continuous_fst).mul (hrc.comp continuous_snd))
  set gg : X × X → ℝ := A.indicator (fun p => r p.1 * r p.2) with hgg
  have hgi : Integrable gg (μ.prod μ) := hrr.indicator hAm
  have hmem : ∀ {u v : X} (i : Fin 3), δ ≤ |F i u - F i v| → gg (u, v) = r u * r v := by
    intro u v i h
    exact Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨i, h⟩) _
  have hg0 : ∀ p, 0 ≤ gg p := fun p =>
    Set.indicator_nonneg (fun q _ => mul_nonneg (hr0 _) (hr0 _)) p
  have move : ∀ {E : X → X}, MeasurePreserving E μ μ → 
      Integrable (fun p : X × X => gg (p.1, E p.2)) (μ.prod μ) ∧
      ∫ p, gg (p.1, E p.2) ∂(μ.prod μ) = ∫ p, gg p ∂(μ.prod μ) := by
    intro E hE
    have hp : MeasurePreserving (Prod.map id E) (μ.prod μ) (μ.prod μ) :=
      (MeasurePreserving.id μ).prod hE
    refine ⟨hp.integrable_comp_of_integrable hgi, ?_⟩
    have := integral_map (μ := μ.prod μ) hp.measurable.aemeasurable
      (f := gg) (by rw [hp.map_eq]; exact hgi.aestronglyMeasurable)
    rw [hp.map_eq] at this
    exact this.symm
  obtain ⟨iC, eC⟩ := move hC
  obtain ⟨iD, eD⟩ := move hD
  have rC : ∀ v, r (C v) = r v := fun v => steps_comp hC hKC n v v
  have rD : ∀ v, r (D v) = r v := fun v => steps_comp hD hKD n v v
  have flip : ∀ a b : ℝ, δ ≤ |b| → δ ≤ |a - b| ∨ δ ≤ |a - -b| := by
    intro a b h
    by_contra hh; push_neg at hh
    have h3 : |2 * b| ≤ |a - -b| + |a - b| := by
      have := abs_sub (a - -b) (a - b)
      calc |2*b| = |(a - -b) - (a - b)| := by congr 1; ring
        _ ≤ _ := this
    rw [abs_mul, abs_two] at h3
    linarith [hh.1, hh.2]
  -- lower bound for the separated mass
  have I2 : ∀ p : X × X, r p.1 * r p.2 - ε * r p.1
      ≤ gg p + gg (p.1, C p.2) + gg (p.1, D p.2) := by
    rintro ⟨u, v⟩
    simp only
    have n1 := hg0 (u, v); have n2 := hg0 (u, C v); have n3 := hg0 (u, D v)
    have n4 : 0 ≤ ε * r u := mul_nonneg hε (hr0 u)
    by_cases hv : ∀ i, |F i v| < δ
    · have : r v ≤ ε := steps_le_of h0 h1 n v v fun x =>
        (stepF_le_first h0 h1 n v v x).trans (hnear v hv _)
      nlinarith [mul_le_mul_of_nonneg_left this (hr0 u)]
    · push_neg at hv
      obtain ⟨i, hi⟩ := hv
      fin_cases i
      · rcases flip (F 0 u) (F 0 v) hi with h | h
        · rw [hmem 0 h]; linarith
        · rw [hmem (u := u) (v := C v) 0 (by rw [hC0]; exact h), rC]; linarith
      · rcases flip (F 1 u) (F 1 v) hi with h | h
        · rw [hmem 1 h]; linarith
        · rw [hmem (u := u) (v := D v) 1 (by rw [hD1]; exact h), rD]; linarith
      · rcases flip (F 2 u) (F 2 v) hi with h | h
        · rw [hmem 2 h]; linarith
        · rw [hmem (u := u) (v := C v) 2 (by rw [hC2]; exact h), rC]; linarith
  have I1 : ∀ p : X × X, steps μ K n p.1 p.2 ^ 2 ≤ ε ^ 2 + (r p.1 * r p.2 - gg p) := by
    rintro ⟨u, v⟩
    simp only
    by_cases hp : (u, v) ∈ A
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      rw [hmem i hi, sub_self, add_zero]
      exact pow_le_pow_left₀ (steps_nonneg h0 n u v h1)
        (steps_far h0 h1 n (hfar i) hK hi) 2
    · rw [hgg, Set.indicator_of_notMem hp, sub_zero]
      have := steps_cs hpos n u v
      have h2 := sq_nonneg ε
      linarith
  have hr1 : Integrable (fun p : X × X => ε * r p.1) (μ.prod μ) :=
    integrable_of_cont _ (continuous_const.mul (hrc.comp continuous_fst))
  have eZ2 : ∫ p : X × X, r p.1 * r p.2 ∂(μ.prod μ) = cyc μ K n ^ 2 := by
    rw [integral_prod_mul, hZ, sq]
  have eZ1 : ∫ p : X × X, ε * r p.1 ∂(μ.prod μ) = ε * cyc μ K n := by
    rw [integral_const_mul, hZ]
    congr 1
    have := integral_prod_mul (μ := μ) (ν := μ) r (fun _ => (1:ℝ))
    simpa using this
  have J2 := integral_mono (hrr.sub hr1) ((hgi.add iC).add iD) I2
  have J2' : cyc μ K n ^ 2 - ε * cyc μ K n ≤ 3 * ∫ p, gg p ∂(μ.prod μ) := by
    have e1 := integral_sub hrr hr1
    have e2 := integral_add (hgi.add iC) iD
    have e3 := integral_add hgi iC
    simp only [Pi.add_apply, Pi.sub_apply] at J2 e1 e2 e3
    rw [e1, e2, e3, eC, eD, eZ2, eZ1] at J2
    linarith
  have J1 := integral_mono (integrable_of_cont (μ.prod μ) ((steps_continuous μ K n).pow 2))
    ((integrable_const (ε ^ 2)).add (hrr.sub hgi)) I1
  have J1' : cyc μ K (2*n+2) ≤ ε ^ 2 + (cyc μ K n ^ 2 - ∫ p, gg p ∂(μ.prod μ)) := by
    have e1 := integral_add (integrable_const (ε ^ 2) (μ := μ.prod μ)) (hrr.sub hgi)
    have e2 := integral_sub hrr hgi
    simp only [Pi.add_apply, Pi.sub_apply] at J1 e1 e2
    rw [e1, e2, eZ2, ← cyc_double hK hsym n] at J1
    simpa using J1
  linarith

end steps
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.purity_bound
