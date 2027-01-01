/-
Finite steps from WILSON_SYM27_GRADED_GAS, MARKED_FLOW and SWITCH.
The switch works on a product of pairs of measured spaces, with an arbitrary
rule determined by symmetric slice tests.  This does not verify the
conditional probabilities, estimates on the actions, or reduction to the
terminal measure.
-/
import UnifiedTheory.Audit.WilsonRunningError
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonMarkedFlow

section Activities

/-- A contact penalty makes the optional activity positive and small. -/
theorem contact {w d C : ℝ} (n : ℕ) (hd : 0 ≤ d) (hw : |w| ≤ d)
    (hz : n = 0 → w = 0) (hn : (n:ℝ) ≤ C) (hsmall : (C+1)*d ≤ 1/2) :
    0 ≤ Real.exp (w + d*n) - 1 ∧ Real.exp (w + d*n) - 1 ≤ 2*(C+1)*d := by
  obtain ⟨hw1,hw2⟩ := abs_le.mp hw
  have ha : 0 ≤ w + d*n := by
    by_cases h : n = 0
    · simp [h,hz h]
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    linarith [mul_le_mul_of_nonneg_left h1 hd]
  have hb : w + d*n ≤ (C+1)*d := by linarith [mul_le_mul_of_nonneg_left hn hd]
  constructor
  · linarith [Real.add_one_le_exp (w + d*n)]
  · set x := w + d*n
    have hx : x ≤ 1/2 := hb.trans hsmall
    have h := Real.exp_bound_div_one_sub_of_interval ha (by linarith)
    have h' := (le_div_iff₀ (show 0 < 1-x by linarith)).mp h
    have h'' : Real.exp x ≤ 1 + 2*x := by
      apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith)
      nlinarith
    linarith

/-- Absorb all negative shifts separately into the retained activities. -/
theorem contact_identity {P Q : Type*} (s : Finset P) (u : Finset Q)
    (z : P → ℝ) (w d : Q → ℝ) (t : Q → P → ℝ) :
    (∏ i ∈ s, z i) * Real.exp (∑ q ∈ u, w q) =
     (∏ i ∈ s, z i * Real.exp (-(∑ q ∈ u, d q * t q i))) *
     ∏ q ∈ u, (1 + (Real.exp (w q + d q * ∑ i ∈ s, t q i) - 1)) := by
  simp only [show ∀ a : ℝ, 1 + (a-1) = a by intro a; ring]
  rw [Finset.prod_mul_distrib, mul_assoc, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add,
      Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := s)]
  simp_rw [Finset.mul_sum]
  ring_nf

/-- One retained volume error per step, normalized to the current volume.
The cost ratio includes all sixteen offsets at the finer level. -/
theorem residual {E r : ℕ → ℝ} {C q : ℝ} (hc : 0 ≤ C) (hq : q < 1)
    (hr : ∀ i, 0 ≤ r i) (h0 : E 0 ≤ C*r 0)
    (hstep : ∀ i, E (i+1) ≤ E i + C*r (i+1))
    (hshrink : ∀ i, r i ≤ q*r (i+1)) (i : ℕ) :
    (1-q)*E i ≤ C*r i := by
  induction i with
  | zero =>
    have hq0 : 0 ≤ q ∨ r 0 = 0 := by
      by_cases h : 0 ≤ q
      · exact Or.inl h
      exact Or.inr (le_antisymm ((hshrink 0).trans
        (mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (hr 1))) (hr 0))
    have h := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1-q by linarith)
    rcases hq0 with hq0|hq0
    · linarith [mul_nonneg hq0 (mul_nonneg hc (hr 0))]
    · rw [hq0] at h ⊢
      linarith
  | succ i ih =>
    have h := mul_le_mul_of_nonneg_left (hstep i) (show 0 ≤ 1-q by linarith)
    linarith [mul_le_mul_of_nonneg_left (hshrink i) hc]

end Activities

section Switch

variable {X I : Type*}

/-- Piecewise use of measure preserving maps chosen by a common invariant. -/
theorem select_preserving [MeasurableSpace X] [Countable I] {μ : Measure X}
    (cut : X → I) (branch : I → X → X)
    (hc : ∀ i, MeasurableSet {x | cut x = i})
    (hb : ∀ i, MeasurePreserving (branch i) μ μ)
    (hi : ∀ i x, cut (branch i x) = cut x) :
    MeasurePreserving (fun x => branch (cut x) x) μ μ := by
  let A (s : Set X) (i : I) := {x | cut x = i} ∩ s
  have ha (s : Set X) (hs : MeasurableSet s) (i : I) :
      MeasurableSet (A s i) := (hc i).inter hs
  have hd (s : Set X) : Pairwise (fun i j => Disjoint (A s i) (A s j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x h k => hij (h.1.symm.trans k.1)
  have hU (s : Set X) : (⋃ i, A s i) = s := by
    ext x
    simp [A]
  have hpre (s : Set X) (i : I) :
      A ((fun x => branch (cut x) x) ⁻¹' s) i = branch i ⁻¹' A s i := by
    ext x
    simp only [A, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, hi]
    exact and_congr_right fun h => by rw [h]
  have hm : Measurable (fun x => branch (cut x) x) := by
    intro s hs
    rw [← hU ((fun x => branch (cut x) x) ⁻¹' s)]
    apply MeasurableSet.iUnion
    intro i
    rw [hpre]
    exact (ha s hs i).preimage (hb i).measurable
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  have part (u : Set X) (hu : MeasurableSet u) : μ u = ∑' i, μ (A u i) :=
    (congrArg μ (hU u).symm).trans (measure_iUnion (hd u) (ha u hu))
  rw [part _ (hm hs), part s hs]
  apply tsum_congr
  intro i
  rw [hpre]
  exact (hb i).measure_preimage (ha s hs i).nullMeasurableSet

def exchange (mask : I → Bool) (x : I → X × X) (i : I) : X × X :=
  if mask i then (x i).swap else x i

def flags (test : X → Bool) (x : I → X × X) (i : I) : Bool :=
  test (x i).1 && test (x i).2

/-- This includes taking the suffix starting at the first all-true strip
and doing nothing in the absence of a success. -/
def join (test : X → Bool) (rule : (I → Bool) → (I → Bool)) (x : I → X × X) :=
  exchange (rule (flags test x)) x

theorem flags_exchange (mask : I → Bool) (test : X → Bool) (x : I → X × X) :
    flags test (exchange mask x) = flags test x := by
  funext i
  cases h : mask i <;> simp [flags, exchange, h, Bool.and_comm]

theorem join_involutive (test : X → Bool) (rule : (I → Bool) → (I → Bool)) :
    Function.Involutive (join test rule) := by
  intro x
  unfold join
  rw [flags_exchange]
  funext i
  cases h : rule (flags test x) i <;> simp [exchange,h]

variable [Fintype I] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

def pairs (I : Type*) [Fintype I] := Measure.pi fun _ : I => μ.prod μ

theorem exchange_preserving (mask : I → Bool) :
    MeasurePreserving (exchange (X := X) mask) (pairs μ I) (pairs μ I) := by
  refine measurePreserving_pi (fun _ : I => μ.prod μ) (fun _ : I => μ.prod μ)
    (f := fun i (p : X × X) => if mask i then p.swap else p) ?_
  intro i
  by_cases h : mask i = true
  · simpa only [h, if_true] using
      (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  · simpa only [h, if_false] using MeasurePreserving.id (μ.prod μ)

theorem join_preserving (test : X → Bool) (ht : Measurable test)
    (rule : (I → Bool) → (I → Bool)) :
    MeasurePreserving (join test rule) (pairs μ I) (pairs μ I) := by
  have hf : Measurable (flags (I := I) test) := by
    apply measurable_pi_iff.mpr
    intro i
    have h := measurable_pi_apply (X := fun _ : I => X × X) i
    exact (measurable_of_countable (fun p : Bool × Bool => p.1 && p.2)).comp
      ((ht.comp h.fst).prodMk (ht.comp h.snd))
  apply select_preserving (flags test) (fun a => exchange (rule a))
  · intro a
    exact (measurableSet_singleton a).preimage hf
  · exact fun a => exchange_preserving μ (rule a)
  · exact fun a x => flags_exchange (rule a) test x

/-- Put zero in F on failures and include the action loss in G. There is
no cost from the number of candidate switch times. -/
theorem join_integral (test : X → Bool) (ht : Measurable test)
    (rule : (I → Bool) → (I → Bool)) {F G : (I → X × X) → ℝ≥0∞}
    (hg : Measurable G) (h : ∀ x, F x ≤ G (join test rule x)) :
    ∫⁻ x, F x ∂pairs μ I ≤ ∫⁻ x, G x ∂pairs μ I :=
  (lintegral_mono h).trans_eq ((join_preserving μ test ht rule).lintegral_comp hg)
end Switch

/-- Use the original positive transfer only after comparing partition
ratios. z₂ ≤ z₁ refers to the two Perron-normalized traces. -/
theorem gap {z₁ z₂ s γ : ℝ} (hs : 0 < s) (hz : 0 < z₂)
    (hmono : z₂ ≤ z₁) (hl : 1 + Real.exp (-s*γ) ≤ z₁)
    (hu : z₁^2 ≤ (1 + Real.exp (-1))*z₂) : 1/s ≤ γ := by
  have h : z₁ ≤ 1 + Real.exp (-1) := by
    apply le_of_mul_le_mul_right _ hz
    nlinarith
  have he : Real.exp (-s*γ) ≤ Real.exp (-1) := by linarith
  apply (div_le_iff₀ hs).mpr
  linarith [Real.exp_le_exp.mp he]

end UnifiedTheory.Audit.WilsonMarkedFlow
