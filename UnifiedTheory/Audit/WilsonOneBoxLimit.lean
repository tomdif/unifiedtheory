/-
# `SU(2)`: a uniform mass gap along a cutoff-removing sequence

* `SU2.scaling_gap` (no hypothesis): there are couplings `β n` and boxes `t n → ∞` such that, with
  lattice spacing `1 / t n`, the `SU(2)` Wilson theories have gap at least `7.99` at every cutoff
  and in every spatial volume of side at least `2`. The couplings approach the end `βc ≤ ∞` of the
  first interval on which some box passes the test.
* `SU2.weak_coupling_gap`: if at arbitrarily large `β` SOME box passes, the couplings can be taken
  to infinity, with `t n` the SMALLEST passing box. Minimality is the content: without it the
  bound `7.99 / t n` would follow from any gap at all by taking `t n` large.

What is NOT proved: that boxes pass at arbitrarily large `β`; that `t n` is comparable to the
correlation length (if it were much longer, the limit in these units would be trivial, with
infinite mass); or any statement about continuum fields.
-/
import UnifiedTheory.Audit.WilsonOneBoxScaling
import UnifiedTheory.Audit.WilsonOneBoxWeak

set_option autoImplicit false
set_option linter.style.whitespace false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
namespace SU2
open Filter Topology

/-- The `SU(2)` Wilson transfer operator on the cubic spatial torus of side `L`. -/
abbrev T (β : ℝ) (L : ℕ) := boxTransfer defining chi_defining_continuous β L

/-- **Uniform gap along a cutoff-removing sequence**, without hypotheses. -/
theorem scaling_gap : ∃ (β : ℕ → ℝ) (t : ℕ → ℕ),
    (∀ n, 0 ≤ β n) ∧ Tendsto t atTop atTop ∧
    (∀ n L, 2 * t n ≤ L → HasGap (T (β n) L) (1 / (t n : ℝ) * (799/100))) ∧
    (∀ n s, 1000 ≤ s → s < t n → ¬ OneBox defining (β n) s 11) ∧
    (((∀ b, 0 ≤ b → Certified defining b) ∧ Tendsto β atTop atTop) ∨
      ∃ βc, 0 < βc ∧ ¬ Certified defining βc ∧ (∀ b, 0 ≤ b → b < βc → Certified defining b) ∧
        (∀ n, β n < βc) ∧ Tendsto β atTop (𝓝 βc)) := by
  obtain ⟨β, t, h, ht, hd⟩ :=
    scaling_sequence defining chi_defining_continuous onebox_fails_weak
  exact ⟨β, t, fun n => (h n).1, ht, fun n L hL => gap_in_box_units defining
    chi_defining_continuous (h n).1 (h n).2.1 (h n).2.2.1 L hL, fun n => (h n).2.2.2, hd⟩

/-- **Weak coupling.** If some box passes at arbitrarily large `β`, there is a sequence `β n → ∞`
with spacing `1 / t n → 0` and a gap uniform in the cutoff and the volume. -/
theorem weak_coupling_gap (h : ∀ B : ℝ, ∃ b, B ≤ b ∧ Certified defining b) :
    ∃ (β : ℕ → ℝ) (t : ℕ → ℕ), Tendsto β atTop atTop ∧ Tendsto t atTop atTop ∧
      (∀ n L, 2 * t n ≤ L → HasGap (T (β n) L) (1 / (t n : ℝ) * (799/100))) ∧
      ∀ n s, 1000 ≤ s → s < t n → ¬ OneBox defining (β n) s 11 := by
  choose β hβ hc using fun n : ℕ => h n
  have hlim : Tendsto β atTop atTop :=
    tendsto_atTop_mono hβ tendsto_natCast_atTop_atTop
  refine ⟨β, fun n => firstBox defining (β n) (hc n), hlim,
    firstBox_tendsto defining hc fun t ht => hlim.eventually (onebox_fails_weak t ht), ?_,
    fun n s hs hlt => firstBox_min defining (hc n) hs hlt⟩
  intro n L hL
  have hs := firstBox_spec defining (hc n)
  exact gap_in_box_units defining chi_defining_continuous
    ((Nat.cast_nonneg n).trans (hβ n)) hs.1 hs.2 L hL

end SU2
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.scaling_gap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.weak_coupling_gap
