/-
A cutoff-removing sequence with a uniform gap in its own units.

`Certified β`: some box passes the one-box test at `β`. The set of certified couplings is open.
Take the smallest passing box `t(β)` as the unit of length. At the end of the first certified
interval, finite or infinite, `t(β)` is unbounded, so `1/t(β)` is a lattice spacing tending to
zero, and in these units the gap is at least `7.99` at every cutoff and in every volume `L ≥ 2`.
-/
import UnifiedTheory.Audit.WilsonOneBoxMassGap

set_option autoImplicit false
set_option linter.style.whitespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open MeasureTheory Filter Topology
open UnifiedTheory.Clay.YangMills
open UnifiedTheory.Clay.YangMills.RegulatedGauge

lemma g_strict {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : g x < g y := by
  unfold g
  have hw := Real.exp_pos (-y)
  have huw : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  have hu1 : Real.exp (-x) ≤ 1 := by simpa using hx
  set u := Real.exp (-y)
  set w := Real.exp (-x)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 < 1 - u * w := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr huw) h1]

section general
variable {G : Type} [Group G] {d : Type} [Fintype d] [DecidableEq d]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (ρ : G →* Matrix.unitaryGroup d ℂ) (hρ : Continuous (chi ρ))

/-- Some box passes the one-box test at coupling `β`. -/
def Certified (β : ℝ) : Prop := ∃ t : ℕ, 1000 ≤ t ∧ OneBox ρ β t 11

include hρ in
/-- Passing a box gives room to spare in the doubled box. -/
lemma onebox_double {β : ℝ} (hβ : 0 ≤ β) {t : ℕ} (ht : 1000 ≤ t) (h : OneBox ρ β t 11) :
    OneBox ρ β (2*t) 12 := by
  have hp := IsoTorus.propagate (S := wilsonTorus ρ hρ β hβ) ht (le_refl 11) h t
  rw [← two_mul] at hp
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have e : (301/100 : ℝ) + ((2*t : ℕ):ℝ) * ((11 - 301/100) / t) = 1899/100 := by
    push_cast; field_simp; norm_num
  rw [e] at hp
  exact hp.weaken (by norm_num) (by norm_num)

include hρ in
lemma certified_nhds {β : ℝ} (hβ : 0 ≤ β) (h : Certified ρ β) :
    ∀ᶠ b in 𝓝 β, Certified ρ b := by
  obtain ⟨t, ht, h⟩ := h
  have h2 := onebox_double ρ hρ hβ ht h
  set s := 2 * t with hs
  have hZ : 0 < torusZ ρ β s (2*s) (2*s) (2*s) := partition_pos ρ hρ β _
  have hc : Continuous fun b => torusZ ρ b (2*s) (2*s) (2*s) (2*s)
      - g 11 * torusZ ρ b s (2*s) (2*s) (2*s) ^ 2 :=
    (torusZ_continuous ρ hρ _ _ _ _).sub
      (continuous_const.mul ((torusZ_continuous ρ hρ _ _ _ _).pow 2))
  have h0 : 0 < torusZ ρ β (2*s) (2*s) (2*s) (2*s)
      - g 11 * torusZ ρ β s (2*s) (2*s) (2*s) ^ 2 := by
    have h3 : g 11 * torusZ ρ β s (2*s) (2*s) (2*s) ^ 2
        < g 12 * torusZ ρ β s (2*s) (2*s) (2*s) ^ 2 :=
      mul_lt_mul_of_pos_right (g_strict (by norm_num) (by norm_num)) (by positivity)
    have h4 : g 12 * torusZ ρ β s (2*s) (2*s) (2*s) ^ 2 ≤ torusZ ρ β (2*s) (2*s) (2*s) (2*s) := h2
    linarith
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h0] with b hb
  refine ⟨s, by omega, ?_⟩
  have hb' : 0 < torusZ ρ b (2*s) (2*s) (2*s) (2*s)
      - g 11 * torusZ ρ b s (2*s) (2*s) (2*s) ^ 2 := hb
  unfold OneBox; linarith

include hρ in
lemma fails_nhds {β : ℝ} {t : ℕ} (h : ¬ OneBox ρ β t 11) :
    ∀ᶠ b in 𝓝 β, ¬ OneBox ρ b t 11 := by
  have hc : IsClosed {b | OneBox ρ b t 11} :=
    isClosed_le (continuous_const.mul ((torusZ_continuous ρ hρ _ _ _ _).pow 2))
      (torusZ_continuous ρ hρ _ _ _ _)
  exact hc.isOpen_compl.mem_nhds h

lemma certified_zero : Certified ρ 0 := by
  refine ⟨1000, le_refl _, ?_⟩
  unfold OneBox
  rw [torusZ_zero, torusZ_zero]; linarith [g_lt_one 11]

/-- The smallest passing box. -/
def firstBox (β : ℝ) (h : Certified ρ β) : ℕ := by
  classical exact Nat.find h

lemma firstBox_spec {β : ℝ} (h : Certified ρ β) :
    1000 ≤ firstBox ρ β h ∧ OneBox ρ β (firstBox ρ β h) 11 := by
  classical exact Nat.find_spec h

lemma firstBox_min {β : ℝ} (h : Certified ρ β) {s : ℕ} (hs : 1000 ≤ s)
    (hlt : s < firstBox ρ β h) : ¬ OneBox ρ β s 11 := fun hh => by
  classical exact Nat.find_min h hlt ⟨hs, hh⟩

/-- If every fixed box eventually fails along a sequence, the first passing box diverges. -/
lemma firstBox_tendsto {β : ℕ → ℝ} (h : ∀ n, Certified ρ (β n))
    (hf : ∀ t, 1000 ≤ t → ∀ᶠ n in atTop, ¬ OneBox ρ (β n) t 11) :
    Tendsto (fun n => firstBox ρ (β n) (h n)) atTop atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  have : ∀ᶠ n in atTop, ∀ t ∈ Finset.Ico 1000 N, ¬ OneBox ρ (β n) t 11 :=
    (Filter.eventually_all_finset _).mpr fun t ht => hf t (Finset.mem_Ico.mp ht).1
  filter_upwards [this] with n hn
  by_contra hlt
  push_neg at hlt
  exact hn _ (Finset.mem_Ico.mpr ⟨(firstBox_spec ρ (h n)).1, hlt⟩) (firstBox_spec ρ (h n)).2

include hρ in
/-- **Scaling sequence.** Assume only that each fixed box fails at large enough `β`. Then there are
couplings `β n` and boxes `t n → ∞`, each the smallest passing box, approaching the end of the
first interval of certified couplings. Either all couplings are certified and `β n → ∞`, or the
end `βc` is finite. -/
theorem scaling_sequence
    (hweak : ∀ t, 1000 ≤ t → ∀ᶠ b in atTop, ¬ OneBox ρ b t 11) :
    ∃ (β : ℕ → ℝ) (t : ℕ → ℕ),
      (∀ n, 0 ≤ β n ∧ 1000 ≤ t n ∧ OneBox ρ (β n) (t n) 11 ∧
        ∀ s, 1000 ≤ s → s < t n → ¬ OneBox ρ (β n) s 11) ∧
      Tendsto t atTop atTop ∧
      (((∀ b, 0 ≤ b → Certified ρ b) ∧ Tendsto β atTop atTop) ∨
        ∃ βc, 0 < βc ∧ ¬ Certified ρ βc ∧ (∀ b, 0 ≤ b → b < βc → Certified ρ b) ∧
          (∀ n, β n < βc) ∧ Tendsto β atTop (𝓝 βc)) := by
  by_cases hall : ∀ b, 0 ≤ b → Certified ρ b
  · have h : ∀ n : ℕ, Certified ρ (n : ℝ) := fun n => hall _ (Nat.cast_nonneg n)
    refine ⟨fun n => n, fun n => firstBox ρ n (h n), fun n => ⟨Nat.cast_nonneg n,
      (firstBox_spec ρ (h n)).1, (firstBox_spec ρ (h n)).2,
      fun s hs hlt => firstBox_min ρ (h n) hs hlt⟩, ?_, Or.inl ⟨hall, tendsto_natCast_atTop_atTop⟩⟩
    exact firstBox_tendsto ρ h fun t ht => tendsto_natCast_atTop_atTop.eventually (hweak t ht)
  · push_neg at hall
    obtain ⟨b₁, hb₁, hn₁⟩ := hall
    set B : Set ℝ := {b | 0 ≤ b ∧ ¬ Certified ρ b} with hB
    have hne : B.Nonempty := ⟨b₁, hb₁, hn₁⟩
    have hbd : BddBelow B := ⟨0, fun b hb => hb.1⟩
    set βc := sInf B with hβc
    have h0 : 0 ≤ βc := le_csInf hne fun b hb => hb.1
    have hbelow : ∀ b, 0 ≤ b → b < βc → Certified ρ b := fun b hb hlt => by
      by_contra hh
      exact absurd (csInf_le hbd (show b ∈ B from ⟨hb, hh⟩)) (not_le.mpr hlt)
    have hnc : ¬ Certified ρ βc := fun hh => by
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (certified_nhds ρ hρ h0 hh)
      obtain ⟨b, hb, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf B < βc + ε by linarith)
      have hle : βc ≤ b := csInf_le hbd hb
      exact hb.2 (hball (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith))
    have hpos : 0 < βc := lt_of_le_of_ne h0 fun hh => hnc (hh ▸ certified_zero ρ)
    let β : ℕ → ℝ := fun n => βc * (1 - 1 / ((n:ℝ) + 1))
    have hq : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 1) ∧ 1 / ((n:ℝ) + 1) ≤ 1 := fun n => by
      have : (0:ℝ) < n + 1 := by positivity
      refine ⟨by positivity, ?_⟩
      rw [div_le_one this]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hβ0 : ∀ n, 0 ≤ β n := fun n => mul_nonneg h0 (by linarith [(hq n).2])
    have hβlt : ∀ n, β n < βc := fun n => by
      have := mul_pos hpos (hq n).1
      simp only [β]; linarith [mul_sub βc 1 (1 / ((n:ℝ) + 1))]
    have hlim : Tendsto β atTop (𝓝 βc) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
      have h2 := h1.const_mul βc
      simpa [β] using h2
    have h : ∀ n, Certified ρ (β n) := fun n => hbelow _ (hβ0 n) (hβlt n)
    refine ⟨β, fun n => firstBox ρ (β n) (h n), fun n => ⟨hβ0 n, (firstBox_spec ρ (h n)).1,
      (firstBox_spec ρ (h n)).2, fun s hs hlt => firstBox_min ρ (h n) hs hlt⟩, ?_,
      Or.inr ⟨βc, hpos, hnc, hbelow, hβlt, hlim⟩⟩
    refine firstBox_tendsto ρ h fun t ht => hlim.eventually (fails_nhds ρ hρ fun hh => ?_)
    exact hnc ⟨t, ht, hh⟩

/-- The gap in units of the passing box. -/
lemma gap_in_box_units {β : ℝ} (hβ : 0 ≤ β) {t : ℕ} (ht : 1000 ≤ t) (h : OneBox ρ β t 11)
    (L : ℕ) (hL : 2 * t ≤ L) : HasGap (boxTransfer ρ hρ β L) (1 / (t:ℝ) * (799/100)) := by
  have := one_box_mass_gap ρ hρ β hβ ht (le_refl 11) h L hL
  convert this using 1
  ring

end general
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.scaling_sequence
