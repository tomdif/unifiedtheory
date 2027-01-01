/-
Finite, order-only part of intrinsic cone reconstruction.
The geometric and statistical hypotheses are treated in INTRINSIC_LIGHT_CONE.md.
-/
import UnifiedTheory.Audit.CausalSmoothTypicality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 650000

namespace UnifiedTheory.Audit.IntrinsicLightCone
noncomputable section
open scoped BigOperators
open UnifiedTheory.Audit.KFCausalSetSequentialGrowth
open UnifiedTheory.Audit.KFCausalSetTransitionEdges
open UnifiedTheory.Audit.CausalSmoothSelection

variable {n : ℕ} {p : CardinalCausalOrder n}

def threshold (n : ℕ) : ℕ := 256 * (1 + Nat.log 2 (n+1))

def depth (p : CardinalCausalOrder n) (x : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun y => strict p y x).card

def tip (D : CausalPastSet p) : Prop :=
  D.ancestorCount < threshold n ∨
    ∃ x, D.mem x = true ∧ D.ancestorCount ≤ 8 * depth p x

theorem empty_tip (p : CardinalCausalOrder n) : tip (emptyCausalPastSet p) := by
  left
  letI : IsEmpty {i : Fin n // (emptyCausalPastSet p).mem i = true} :=
    ⟨fun i => by simpa [emptyCausalPastSet] using i.property⟩
  have hz : (emptyCausalPastSet p).ancestorCount = 0 :=
    Nat.card_eq_zero.mpr (Or.inl inferInstance)
  rw [hz]
  unfold threshold
  omega

theorem shallow_rejected (D : CausalPastSet p) (hn : n ≤ 65535)
    (hk : 15360 ≤ D.ancestorCount)
    (hd : ∀ x, D.mem x = true → depth p x ≤ 1519) : ¬ tip D := by
  have hl := Nat.log_mono_right (b := 2) (show n+1 ≤ 65536 by omega)
  rw [show Nat.log 2 65536 = 16 by decide +kernel] at hl
  rintro (h | ⟨x,hx,h⟩)
  · unfold threshold at h
    omega
  · have := hd x hx
    omega

/-- Loss counts the old vertices whose membership was changed. -/
def loss (R S : Fin n → Bool) : ℕ :=
  ∑ i, if R i = S i then 0 else 1

def supp (R : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => R i = true

def cost (R : Fin n → Bool) (D : CausalPastSet p) : ℕ :=
  (n+1) * loss R D.mem + (supp D.mem).card

def optimal (R : Fin n → Bool) (D : CausalPastSet p) : Prop :=
  ∀ E : CausalPastSet p, cost R D ≤ cost R E

theorem optimum_exists (p : CardinalCausalOrder n) (R : Fin n → Bool) :
    ∃ D : CausalPastSet p, optimal R D := by
  obtain ⟨D,_,h⟩ := Finset.exists_min_image
    (Finset.univ : Finset (CausalPastSet p)) (cost R)
    ⟨emptyCausalPastSet p, Finset.mem_univ _⟩
  exact ⟨D, fun E => h E (Finset.mem_univ E)⟩

def project (p : CardinalCausalOrder n) (R : Fin n → Bool) : CausalPastSet p :=
  (optimum_exists p R).choose

theorem project_optimal (p : CardinalCausalOrder n) (R : Fin n → Bool) :
    optimal R (project p R) := (optimum_exists p R).choose_spec

theorem nearest {R : Fin n → Bool} {D : CausalPastSet p}
    (h : optimal R D) (E : CausalPastSet p) : loss R D.mem ≤ loss R E.mem := by
  have hc := h E
  unfold cost at hc
  have hb : (supp E.mem).card ≤ n := by
    simpa using (Finset.card_le_univ (supp E.mem))
  by_contra! hlt
  have hm := Nat.mul_le_mul_left (n+1) (show loss R E.mem + 1 ≤ loss R D.mem by omega)
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

def common (D E : CausalPastSet p) : CausalPastSet p where
  mem i := D.mem i && E.mem i
  downwardClosed := by
    intro x y hx hy
    simp only [Bool.and_eq_true] at hx ⊢
    exact ⟨D.downwardClosed x y hx.1 hy, E.downwardClosed x y hx.2 hy⟩

def combined (D E : CausalPastSet p) : CausalPastSet p where
  mem i := D.mem i || E.mem i
  downwardClosed := by
    intro x y hx hy
    simp only [Bool.or_eq_true] at hx ⊢
    exact hx.imp (fun h => D.downwardClosed x y h hy) (fun h => E.downwardClosed x y h hy)

theorem uncross {R S : Fin n → Bool} (h : ∀ i, R i = true → S i = true)
    (D E : CausalPastSet p) :
    loss R (common D E).mem + loss S (combined D E).mem ≤
      loss R D.mem + loss S E.mem := by
  unfold loss
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have bit : ∀ r s a b : Bool, (r = true → s = true) →
      (if r = (a && b) then 0 else 1) + (if s = (a || b) then 0 else 1) ≤
      (if r = a then 0 else 1) + (if s = b then 0 else 1) := by decide
  exact bit (R i) (S i) (D.mem i) (E.mem i) (h i)

theorem optimal_mono {R S : Fin n → Bool} {D E : CausalPastSet p}
    (hr : optimal R D) (hs : optimal S E) (h : ∀ i, R i = true → S i = true) :
    ∀ i, D.mem i = true → E.mem i = true := by
  have hcross := uncross h D E
  have h1 := nearest hr (common D E)
  have h2 := nearest hs (combined D E)
  have hl : loss R D.mem = loss R (common D E).mem := by omega
  have hc := hr (common D E)
  unfold cost at hc
  rw [hl] at hc
  have hb : supp (common D E).mem ⊆ supp D.mem := by
    intro i hi
    simp [supp, common] at hi ⊢
    exact hi.1
  have he := Finset.eq_of_subset_of_card_le hb (by omega)
  intro i hi
  have hmem : i ∈ supp (common D E).mem := by rw [he]; simpa [supp] using hi
  simp [supp, common] at hmem
  exact hmem.2

theorem optimal_unique {R : Fin n → Bool} {D E : CausalPastSet p}
    (hd : optimal R D) (he : optimal R E) : D = E := by
  apply CausalPastSet.ext
  funext i
  have h1 := optimal_mono hd he (fun _ => id) i
  have h2 := optimal_mono he hd (fun _ => id) i
  cases h : D.mem i <;> cases g : E.mem i <;> simp_all

theorem project_mono {R S : Fin n → Bool} (p : CardinalCausalOrder n)
    (h : ∀ i, R i = true → S i = true) :
    ∀ i, (project p R).mem i = true → (project p S).mem i = true :=
  optimal_mono (project_optimal p R) (project_optimal p S) h

theorem repair_bound (R : Fin n → Bool) (D : CausalPastSet p) :
    loss (project p R).mem D.mem ≤ 2 * loss R D.mem := by
  have ht : loss (project p R).mem D.mem ≤ loss R (project p R).mem + loss R D.mem := by
    unfold loss
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    cases (project p R).mem i <;> cases R i <;> cases D.mem i <;> decide
  have := nearest (project_optimal p R) D
  omega

/-- Glue an arbitrary new causal block to the seed via the repaired pasts. -/
def glued {α : Type} (p : CardinalCausalOrder n)
    (L : α → α → Prop) (R : α → Fin n → Bool) :
    Fin n ⊕ α → Fin n ⊕ α → Prop
  | .inl i, .inl j => p.rel i j = true
  | .inl i, .inr a => (project p (R a)).mem i = true
  | .inr _, .inl _ => False
  | .inr a, .inr b => L a b

theorem glued_transitive {α : Type} (p : CardinalCausalOrder n)
    (L : α → α → Prop) (R : α → Fin n → Bool)
    (old : ∀ i j k, p.rel i j = true → p.rel j k = true → p.rel i k = true)
    (block : ∀ a b c, L a b → L b c → L a c)
    (nested : ∀ a b, L a b → ∀ i, R a i = true → R b i = true) :
    ∀ x y z, glued p L R x y → glued p L R y z → glued p L R x z := by
  rintro (i|a) (j|b) (k|c) h g
  · exact old i j k h g
  · exact (project p (R c)).downwardClosed j i g h
  · exact False.elim g
  · exact project_mono p (nested b c g) i h
  · exact False.elim h
  · exact False.elim h
  · exact False.elim g
  · exact block a b c h g

def successors (D : CausalPastSet p) (y : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => D.mem i = true ∧ strict p y i).card

/-- The numerical certificate needed for either of the two grafted cuts.
This proves the tests accept any downset with those bounds. -/
theorem graft_passes (D : CausalPastSet p) (hn : 63570 ≤ n)
    (hs : 13000 ≤ D.ancestorCount) (hl : D.ancestorCount ≤ 31202)
    (w : ∃ z, D.mem z = true ∧ 3901 ≤ depth p z)
    (hprod : ∀ y, D.mem y = true → depth p y * successors D y ≤ 4055376) :
    tip D ∧ permits D := by
  classical
  obtain ⟨z, hz, hpz⟩ := w
  refine ⟨Or.inr ⟨z,hz,by omega⟩, ?_, ?_⟩
  · unfold capOK
    rw [show 2*D.ancestorCount - n = 0 by omega]
    simp
  intro x y _ hy _
  apply UnifiedTheory.Audit.CausalSmoothTypicality.quiet_jump
  have aux (f : Fin n → Prop) (h : ∀ i, f i → strict p i y) :
      probeCount D x y f ≤ depth p y := by
    unfold probeCount depth
    apply Finset.card_le_card
    apply Finset.monotone_filter_right
    exact fun i _ hi => h i hi.2.2.2
  have ha := aux (fun i => strict p i y ∧ ¬strict p i x) (fun _ hi => hi.1)
  have hb : probeCount D x y (fun i => strict p y i) ≤ successors D y := by
    unfold probeCount successors
    apply Finset.card_le_card
    apply Finset.monotone_filter_right
    exact fun _ _ hi => ⟨hi.1,hi.2.2.2⟩
  have hbgt : 77 ≤ budget n := by
    have hmono : budget 63570 ≤ budget n := by
      unfold budget
      exact Nat.add_le_add_left (Nat.log_mono_right (by gcongr)) _
    exact le_trans (by decide +kernel : 77 ≤ budget 63570) hmono
  refine ((Nat.mul_le_mul ha hb).trans (hprod y hy)).trans ?_
  change 4*(13000-2)*((77:ℕ)+1) ≤ _
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hs _))
    (Nat.add_le_add_right hbgt _)

open Classical in
/-- Push probabilities through the actual transition fiber before taking
amplitudes. Here ι can index the finitely many raw masks of a continuous
angular distribution, with q their already-integrated probabilities. -/
theorem projected_born {ι : Type} [Fintype ι] [Nonempty ι]
    (p : CardinalCausalOrder n) (R : ι → Fin n → Bool)
    (q : ι → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) :
    ∃ b : CausalSetGrowthBranch n → ℂ, (∑ c, b c) = 1 ∧
      ∀ c, Complex.normSq (b c) =
        ∑ i, if causalTransitionTarget p (project p (R i)) = c then q i else 0 := by
  letI : Nonempty (CausalSetGrowthBranch n) :=
    ⟨causalTransitionTarget p (emptyCausalPastSet p)⟩
  apply coherent
  · intro c
    apply Finset.sum_nonneg
    intro i _
    split
    · exact hn i
    · exact le_rfl
  · rw [Finset.sum_comm]
    simpa using hs

end
end UnifiedTheory.Audit.IntrinsicLightCone
