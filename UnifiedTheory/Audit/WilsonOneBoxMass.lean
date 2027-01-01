/-
A cutoff-removing `SU(2)` sequence whose mass is of order one in its own units.

`Sized β ℓ`: the gap is at least `1/ℓ` in every volume of side at least `ℓ`. With the least such
`ℓ` as unit of length the gap is at least one in every volume of side at least one, and in some
volume of side at least `1 - 1/ℓ` it is below `1/(1 - 1/ℓ)`. At fixed volume the gap closes at weak coupling, so
`ℓ` diverges. The only hypothesis is a volume-uniform gap at arbitrarily weak coupling, with no
control of its size.
-/
import UnifiedTheory.Audit.WilsonOneBoxClosing
import UnifiedTheory.Audit.WilsonOneBoxLimit

set_option autoImplicit false
set_option linter.style.whitespace false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
namespace SU2
open Filter Topology

/-- Some gap, uniform in all large volumes. -/
def Gapped (β : ℝ) : Prop := ∃ m : ℝ, 0 < m ∧ ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → HasGap (T β L) m

/-- Gap at least `1/ℓ` in all volumes of side at least `ℓ`. -/
def Sized (β : ℝ) (ℓ : ℕ) : Prop := 1 ≤ ℓ ∧ ∀ L, ℓ ≤ L → HasGap (T β L) (1 / (ℓ:ℝ))

lemma Gapped.sized {β : ℝ} (h : Gapped β) : ∃ ℓ, Sized β ℓ := by
  obtain ⟨m, hm, L₀, h⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / m)
  refine ⟨max (max L₀ k) 1, le_max_right _ _, fun L hL => (h L ?_).mono ?_⟩
  · exact ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  · have h1 : (k:ℝ) ≤ (max (max L₀ k) 1 : ℕ) := by
      exact_mod_cast (le_max_right L₀ k).trans (le_max_left _ _)
    have h2 : 0 < 1 / m := by positivity
    rw [one_div]
    exact inv_le_of_inv_le₀ hm (by rw [← one_div]; exact hk.trans h1)

/-- A passing box gives a volume-uniform gap. -/
lemma gapped_of_certified {β : ℝ} (hβ : 0 ≤ β) (h : Certified defining β) : Gapped β := by
  obtain ⟨t, ht, h⟩ := h
  have : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  exact ⟨1 / (t:ℝ) * (799/100), by positivity, 2 * t, fun L hL =>
    gap_in_box_units defining chi_defining_continuous hβ ht h L hL⟩

/-- No fixed length works at weak coupling. -/
lemma sized_fails (ℓ : ℕ) : ∀ᶠ β in atTop, ¬ Sized β ℓ := by
  by_cases hℓ : 1 ≤ ℓ
  · have h0 : (0:ℝ) < 1 / (ℓ:ℝ) := by
      have : (0:ℝ) < ℓ := by exact_mod_cast hℓ
      positivity
    filter_upwards [fixed_volume_gap_closes ℓ h0] with β hβ h
    exact hβ (h.2 ℓ le_rfl)
  · exact Eventually.of_forall fun β h => hℓ h.1

/-- **Mass of order one along a cutoff-removing sequence.** Assume `SU(2)` Wilson theory has some
volume-uniform gap at arbitrarily large `β`. Then there are `β n → ∞` and lengths `ℓ n → ∞` such
that the gap is at least `1/ℓ n` in all volumes of side at least `ℓ n`, but is below
`1/(ℓ n - 1)` in some volume of side at least `ℓ n - 1`. -/
theorem mass_order_one (h : ∀ B : ℝ, ∃ b, B ≤ b ∧ Gapped b) :
    ∃ (β : ℕ → ℝ) (ℓ : ℕ → ℕ), Tendsto β atTop atTop ∧ Tendsto ℓ atTop atTop ∧
      (∀ n, 2 ≤ ℓ n) ∧
      (∀ n L, ℓ n ≤ L → HasGap (T (β n) L) (1 / (ℓ n : ℝ))) ∧
      ∀ n, ∃ L, ℓ n - 1 ≤ L ∧ ¬ HasGap (T (β n) L) (1 / ((ℓ n : ℝ) - 1)) := by
  classical
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp (sized_fails 1)
  choose β hβ hc using fun n : ℕ => h (max n B₁)
  have hlim : Tendsto β atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_left _ _).trans (hβ n)) tendsto_natCast_atTop_atTop
  have hs := fun n => (hc n).sized
  have h2 : ∀ n, 2 ≤ Nat.find (hs n) := fun n => by
    have h1 := (Nat.find_spec (hs n)).1
    by_contra hh
    have h3 : Nat.find (hs n) = 1 := by omega
    have h4 := Nat.find_spec (hs n)
    rw [h3] at h4
    exact hB₁ (β n) ((le_max_right _ _).trans (hβ n)) h4
  refine ⟨β, fun n => Nat.find (hs n), hlim, ?_, h2, fun n => (Nat.find_spec (hs n)).2, fun n => ?_⟩
  · refine tendsto_atTop.mpr fun N => ?_
    have : ∀ᶠ n in atTop, ∀ k ∈ Finset.range N, ¬ Sized (β n) k :=
      (Filter.eventually_all_finset _).mpr fun k _ => hlim.eventually (sized_fails k)
    filter_upwards [this] with n hn
    by_contra hlt
    push_neg at hlt
    exact hn _ (Finset.mem_range.mpr hlt) (Nat.find_spec (hs n))
  · have h1 := h2 n
    have h3 := Nat.find_min (hs n) (show Nat.find (hs n) - 1 < Nat.find (hs n) by omega)
    unfold Sized at h3
    push_neg at h3
    obtain ⟨L, hL, hg⟩ := h3 (by omega)
    refine ⟨L, hL, ?_⟩
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hg

end SU2
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.mass_order_one
