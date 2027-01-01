import WilsonBoxFloor
import WilsonNontrivial

/-!
Consequences for ordinary measurements. If the physical spectrum enters a
proposed invariant-mass interval, one translated word violates the test
at *every* integer time with a quantitative lower bound. In particular,
some finite rate is too fast whenever the gauge group is simple.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.OS YM.Lattice YM.Extraction Filter WilsonPhaseTransfer
open WilsonThreeReadings
open scoped Topology

variable {G : YM.Gauge} {C : Family G} {f : Extraction.Order} {S : YM.Table C.book}
    (F : Spec.Final C f S)

def excess (q : ℝ) (c : ℕ → ℝ) (n : ℕ) := changeAt c (n+1) - q * changeAt c n

include F in
theorem word_bound {a : ℝ} (ha : 0 < a) (hn : ¬ Compare C f a) :
    ∃ (w : Future C.book timeAxis) (d : ℝ), 0 < d ∧
      ∀ n : ℕ, ∀ᶠ u in orderedTail, d * Real.exp (-a)^n <
        excess (Real.exp (-a)) (reading C f w u) n := by
  let V := F.α.room
  let T := step V
  let q := Real.exp (-a)
  have hq : 0 < q := Real.exp_pos _
  have hu : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hh := mt (comparison_iff C f V F.room.ordered F.room.kernel.smooth ha).mpr hn
  obtain ⟨w,N,hw⟩ := obstruction T (step_symm V) (step_le V) V.GNS.plant
    V.GNS.dense hq hu hh
  obtain ⟨v,hv⟩ := shift_vector V w N
  have h := hw N le_rfl
  rw [raw_change, raw_change, pow_succ', mul_apply_eq_comp, hv] at h
  let x := V.GNS.plant v
  let c := raw T x
  have he : 0 < excess q c 0 := by
    unfold excess c
    rw [raw_change,raw_change,pow_one,pow_zero,one_apply_eq_self]
    exact sub_pos.mpr h
  refine ⟨v,excess q c 0 / 2,half_pos he,fun n => ?_⟩
  have hc := actual_limit C f V F.room.ordered F.room.kernel.smooth v
  have ht : Tendsto (fun u => excess q (reading C f v u) n) orderedTail
      (𝓝 (excess q c n)) := ((hc (n+1)).sub (hc (n+2))).sub
        (((hc n).sub (hc (n+1))).const_mul q)
  apply ht.eventually (lt_mem_nhds _)
  have hd (k : ℕ) : WilsonThreeReadings.scaled T q x (k+1) -
      WilsonThreeReadings.scaled T q x k = excess q c k / q^(k+1) := by
    unfold WilsonThreeReadings.scaled excess c
    rw [raw_change,raw_change,pow_succ q]
    field_simp
  have hm := monotone_slope _ (convex_scaled T (step_symm V) (step_le V) x hq) (Nat.zero_le n)
  dsimp only at hm
  rw [hd, hd, pow_one, pow_succ q, ← div_div] at hm
  have he' := (le_div_iff₀ (pow_pos hq n)).mp ((div_le_div_iff_of_pos_right hq).mp hm)
  exact (mul_lt_mul_of_pos_right (half_lt_self he) (pow_pos hq n)).trans_le he'

theorem signal_of_mass {a : ℝ} (ha : 0 < a)
    (x : F.action.operators.H) {p : E4} (hp : p ∈ (F.action.momentum.diagonal x).support)
    (hn : p ≠ 0) (hm : Mink.m p < a^2) :
    ∃ (w : Future C.book timeAxis) (d : ℝ), 0 < d ∧
      ∀ n : ℕ, ∀ᶠ u in orderedTail, d * Real.exp (-a)^n <
        excess (Real.exp (-a)) (reading C f w u) n := by
  apply word_bound F ha
  intro hc
  have ho : IsOpen {k : E4 | k ≠ 0 ∧ Mink.m k < a^2} :=
    (show IsOpen {k : E4 | k ≠ 0} from isClosed_singleton.isOpen_compl).inter
      (isOpen_lt Mink.cont_m continuous_const)
  exact not_in_open_hole F.action x hp ho (designated_gap F ha hc).2.1 ⟨hn,hm⟩

include F in
/-- One rate and one unselected Wilson word, with no pressure hypothesis.
The tail thresholds can depend on the fixed integer n. -/
theorem actual_signal (hs : G.Simple) :
    ∃ (a : ℝ) (w : Future C.book timeAxis) (d : ℝ), 0 < a ∧ 0 < d ∧
      ∀ n : ℕ, ∀ᶠ u in orderedTail, d * Real.exp (-a)^n <
        excess (Real.exp (-a)) (reading C f w u) n := by
  obtain ⟨x,p,hp,ht⟩ := physical_positive_support F hs
  let a := p timeAxis + 1
  have ha : 0 < a := add_pos ht zero_lt_one
  have hn : ¬ Compare C f a := fun hc =>
    avoids_band F.action x hp (designated_gap F ha hc) ⟨ht,lt_add_of_pos_right _ zero_lt_one⟩
  obtain ⟨w,d,hd,hh⟩ := word_bound F ha hn
  exact ⟨a,w,d,ha,hd,hh⟩

include F in
/-- This is a common pressure lower bound for every fixed side. The
starting mesh index may depend on the period and the side. -/
theorem nonvanishing (hs : G.Simple) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (B : Row) (R : Side), Fits C f R →
      f.late fun N b => B.size * shrink E R.val ≤ difference C R N b := by
  obtain ⟨x,p,hp,ht⟩ := physical_positive_support F hs
  have hn : p ≠ 0 := fun he => ht.ne' (by rw [he]; rfl)
  exact ⟨_, Real.sqrt_nonneg (Mink.m p), fun B R hf => invariant_floor F B R hf x hp hn⟩

theorem fixed_pair_excited (hs : G.Simple) (B : Row) (R : Side) (hf : Fits C f R)
    (h : Starts C f R B) :
    0 < mass B R.val ∧ Gapped F.action (mass B R.val) ∧ Excited F.action (mass B R.val) := by
  have hg := fixed_pair_gap C f R F B hf h
  exact ⟨mass_pos B R.property,hg,excited_of_gapped F hs hg⟩

/-- The unresolved analytic inputs use only the original extraction,
scalar Haar partitions and simultaneous finite approximations. -/
theorem pair_reduction
    (h : ∀ g : YM.Gauge, g.Simple → ∃ (C : Family g) (f : Extraction.Order)
      (S : YM.Table C.book), Nonempty (Spec.Final C f S) ∧
      ∃ (B : Row) (R : Side), Fits C f R ∧ Starts C f R B) :
    GapStatement := by
  intro g hs
  obtain ⟨C,f,S,⟨F⟩,B,R,hf,ht⟩ := h g hs
  exact ⟨C,f,S,F,_,mass_pos B R.property,fixed_pair_gap C f R F B hf ht⟩

end UnifiedTheory.Clay.YangMills.WilsonBox
end
