/-
Finite steps in BOUNDARY_SMOOTH_DISCRIMINATION.md and its companion.
The manifold, sampling and spectral inputs are separate hypotheses.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.BoundarySmoothDiscrimination
open scoped BigOperators

/-- Ranks of the four boundary maps of an acyclic relative complex.
The same counts are obtained from ordinary adjacent-index births. -/
theorem matched_counts (c₀ c₁ c₂ c₃ c₄ r₁ r₂ r₃ r₄ : ℕ)
    (h₀ : c₀ = r₁) (h₁ : c₁ = r₁+r₂) (h₂ : c₂ = r₂+r₃)
    (h₃ : c₃ = r₃+r₄) (h₄ : c₄ = r₄) :
    c₀+c₁+c₂+c₃+c₄ = 2*(r₁+r₂+r₃+r₄) ∧
    2*c₁+c₂+2*c₃ = 2*r₁+3*r₂+3*r₃+2*r₄ := by omega

/-- A slightly wider cone lets the projected segment reach the axis
strictly before the missing point. -/
theorem reach_axis {u c d δ : ℝ} (hu : 0 ≤ u) (hc : 0 < c)
    (hd : d < c) (hδ : 0 < δ) (h : u ≤ d*δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ u < c*(δ-ε) := by
  have hlt : u < c*δ := h.trans_lt (mul_lt_mul_of_pos_right hd hδ)
  refine ⟨(c*δ-u)/(2*c), div_pos (by linarith) (by linarith), ?_, ?_⟩
  · apply (div_lt_iff₀ (by linarith : 0 < 2*c)).mpr
    nlinarith
  · have hmul : c*((c*δ-u)/(2*c)) = (c*δ-u)/2 := by
      field_simp
    linarith

/-- Marker m denotes one fixed sequence of regular points tending to a
deleted point in a particular pair of local angular components. -/
def captures {σ W : Type*} (ray : σ → ℕ → W) (D : Set W) (m : σ) : Prop :=
  ∃ b : ℕ, ∀ j : ℕ, b ≤ j → ray m j ∈ D

theorem marker_packing {ι σ W : Type*} [Fintype ι] [Fintype σ]
    (ray : σ → ℕ → W) (D : ι → Set W)
    (apart : ∀ i j, ∀ y ∈ D i, y ∈ D j → i = j)
    (hit : ∀ i, ∃ m, captures ray (D i) m) :
    Fintype.card ι ≤ Fintype.card σ := by
  classical
  let f : ι → σ := fun i => (hit i).choose
  have hall : ∀ i, captures ray (D i) (f i) := fun i => (hit i).choose_spec
  apply Fintype.card_le_of_injective f
  intro i j eq
  obtain ⟨a,ha⟩ := hall i
  obtain ⟨b,hb⟩ := hall j
  exact apart i j _ (ha (max a b) (le_max_left _ _))
    (by rw [eq]; exact hb (max a b) (le_max_right _ _))

/-- Only finitely many exceptions can have disjoint arbitrarily small
test diamonds, each of whose images captures some marker tail. -/
theorem finite_exceptions {X σ W : Type*} [Fintype σ]
    (ray : σ → ℕ → W) (bad : Set X)
    (windows : ∀ t : Set X, t ⊆ bad → t.Finite → ∃ D : t → Set W,
      (∀ i j, ∀ y ∈ D i, y ∈ D j → i = j) ∧
      (∀ i, ∃ m, captures ray (D i) m)) :
    bad.Finite ∧ bad.ncard ≤ Fintype.card σ := by
  have bound (t : Set X) (h : t ⊆ bad) (ht : t.Finite) :
      t.ncard ≤ Fintype.card σ := by
    letI := ht.fintype
    obtain ⟨D,ha,hh⟩ := windows t h ht
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact marker_packing ray D ha hh
  have hf : bad.Finite := by
    by_contra hi
    obtain ⟨t,h,ht,hk⟩ := Set.Infinite.exists_subset_ncard_eq hi (Fintype.card σ + 1)
    have := bound t h ht
    omega
  exact ⟨hf,bound bad (Set.Subset.refl _) hf⟩

/-- Each edit can spoil at most L probes. The probe set can consist of
all subsets of a given size, without assuming probe independence. -/
theorem altered_probes {α β : Type*} (samples : Finset α) (edits : Finset β)
    (hit : α → β → ℕ) (changed : α → ℕ) (L : ℕ)
    (hcover : ∀ i ∈ samples, changed i ≤ ∑ j ∈ edits, hit i j)
    (hcount : ∀ j ∈ edits, (∑ i ∈ samples, hit i j) ≤ L) :
    (∑ i ∈ samples, changed i) ≤ edits.card * L := by
  calc
    _ ≤ ∑ i ∈ samples, ∑ j ∈ edits, hit i j := Finset.sum_le_sum hcover
    _ = ∑ j ∈ edits, ∑ i ∈ samples, hit i j := Finset.sum_comm
    _ ≤ ∑ _j ∈ edits, L := Finset.sum_le_sum hcount
    _ = edits.card * L := by simp

theorem positive_gap {p q x y x' y' : ℝ}
    (hx : x-p < (q-p)/4) (hy : q-y < (q-p)/4)
    (hx' : x'-x ≤ (q-p)/4) (hy' : y-y' ≤ (q-p)/4) :
    x' < (p+q)/2 ∧ (p+q)/2 < y' := by constructor <;> linarith

/-- Probability that at least one sampled point is in the hidden block. -/
theorem hidden_block {ε : ℝ} (h : 0 ≤ ε) (hle : ε ≤ 1) (n : ℕ) :
    1-(1-ε)^n ≤ n*ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hle)
    rw [pow_succ, Nat.cast_succ]
    have ha : 0 ≤ (n:ℝ)*ε*ε := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h) h
    nlinarith

/-- Restriction of a negative Yamabe test to the slab. Here s is square
root volume, m its squared L2 mass, q the closed squared L4 norm.
The caps have strictly positive energy on the chosen test. -/
theorem boundary_gap {a s m q e caps eig : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hm : 0 < m)
    (hc : 0 < caps) (hclosed : e+caps ≤ -a*q)
    (hholder : m ≤ s*q) (hray : eig*m ≤ e) :
    eig*s < -a := by
  apply lt_of_mul_lt_mul_right _ hm.le
  have h1 := mul_lt_mul_of_pos_right (show eig*m < -a*q by linarith) hs
  have h2 := mul_le_mul_of_nonneg_left hholder ha.le
  nlinarith only [h1,h2]

/-- A finite readout time cannot guarantee growth when the observable
overlap with the negative mode is allowed to become arbitrarily small. -/
theorem small_overlap {G ε : ℝ} (hg : 0 < G) (he : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ w*G < ε :=
  ⟨(ε/2)/G, div_pos (by linarith) hg, by rw [div_mul_cancel₀ _ hg.ne']; linarith⟩

/-- Every additional squared-mode contribution is nonnegative. -/
theorem visible_pole {w G H tail P : ℝ} (h : H = w*G+tail)
    (ht : 0 ≤ tail) (hw : P < w*G) : P < H := by linarith

/-- A common index type labels two dense sets of probes. The relation here
is strict chronology, not the closed causal relation. -/
structure Probes (I X : Type*) where
  pt : I → X
  rel : X → X → Prop
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  dense : ∀ {x y}, rel x y → ∃ i, rel x (pt i) ∧ rel (pt i) y
  separated : ∀ x y, (∀ i, rel (pt i) x → rel (pt i) y) →
    (∀ i, rel x (pt i) → rel y (pt i)) → x = y

variable {I X Y : Type*}

/-- Every probe strictly bracketing x on one side also brackets y. -/
def bracket (A : Probes I X) (B : Probes I Y) (x : X) (y : Y) : Prop :=
  (∀ i, A.rel (A.pt i) x → B.rel (B.pt i) y) ∧
  (∀ i, A.rel x (A.pt i) → B.rel y (B.pt i))

theorem back_and_forth {A : Probes I X} {B : Probes I Y} {x : X} {y : Y} {z : X}
    (f : bracket A B x y) (g : bracket B A y z) : x = z :=
  A.separated x z (fun i h => g.1 i (f.1 i h)) (fun i h => g.2 i (f.2 i h))

theorem transfer_relation {A : Probes I X} {B : Probes I Y}
    {x x' : X} {y y' : Y} (f : bracket A B x y) (g : bracket A B x' y')
    (h : A.rel x x') : B.rel y y' := by
  obtain ⟨i,hi,hj⟩ := A.dense h
  exact B.trans (f.2 i hi) (g.1 i hj)

/-- Compact containment on both sides supplies the two existence
hypotheses in the paper argument. All other extension steps are here. -/
theorem extend_probes (A : Probes I X) (B : Probes I Y)
    (same : ∀ i j, A.rel (A.pt i) (A.pt j) ↔ B.rel (B.pt i) (B.pt j))
    (forth : ∀ x, ∃ y, bracket A B x y)
    (back : ∀ y, ∃ x, bracket B A y x) :
    ∃ e : X ≃ Y, (∀ i, e (A.pt i) = B.pt i) ∧
      ∀ x x', A.rel x x' ↔ B.rel (e x) (e x') := by
  classical
  let f : X → Y := fun x => (forth x).choose
  let g : Y → X := fun y => (back y).choose
  have hf : ∀ x, bracket A B x (f x) := fun x => (forth x).choose_spec
  have hg : ∀ y, bracket B A y (g y) := fun y => (back y).choose_spec
  have gf (x) : g (f x) = x := (back_and_forth (hf x) (hg (f x))).symm
  have fg (y) : f (g y) = y := (back_and_forth (hg y) (hf (g y))).symm
  refine ⟨⟨f,g,gf,fg⟩, ?_, ?_⟩
  · intro i
    have h : bracket B A (B.pt i) (A.pt i) :=
      ⟨fun j => (same j i).mpr, fun j => (same i j).mpr⟩
    exact (back_and_forth h (hf (A.pt i))).symm
  · intro x x'
    change A.rel x x' ↔ B.rel (f x) (f x')
    refine ⟨transfer_relation (hf x) (hf x'), fun h => ?_⟩
    simpa only [gf] using transfer_relation (hg (f x)) (hg (f x')) h

/-- In a round warped neck, y is the squared radius and D its second
derivative. This bounds the scalar loss in the cut-off region. -/
theorem neck_lower {D y η R : ℝ} (hy : 0 < y)
    (h : D ≤ 2+η*y) (metric : R*y = 6-3*D) : -3*η ≤ R := by
  apply le_of_mul_le_mul_right _ hy
  nlinarith

/-- The derivative of the first bump's weight has alternating sign over
the independent choices of weights one and two on all remaining bumps.
The first bump's exponent, and hence its derivative factor, is r. -/
def signedColumn {J : Type*} [Fintype J] [DecidableEq J] (r : ℕ) (e : J → ℕ) : ℝ :=
  r * ∑ bits : J → Bool, ∏ j, (if bits j then (2:ℝ)^(e j) else -1)

theorem factor_column {J : Type*} [Fintype J] [DecidableEq J] (r : ℕ) (e : J → ℕ) :
    signedColumn r e = (r : ℝ) * ∏ j, ((2:ℝ)^(e j)-1) := by
  classical
  let f : J → Bool → ℝ := fun j b => if b then (2:ℝ)^(e j) else -1
  have hs : ∀ j, (∑ b : Bool, f j b) = (2:ℝ)^(e j)-1 := by
    intro j
    simp [f, sub_eq_add_neg, add_comm]
  unfold signedColumn
  rw [show (∑ bits : J → Bool, ∏ j, (if bits j then (2:ℝ)^(e j) else -1)) =
    ∏ j, ∑ b : Bool, f j b from (Fintype.prod_sum f).symm]
  simp_rw [hs]

/-- Up to total degree equal to the number of sites, only the product
of all distinct bump weights contributes to this derivative. -/
theorem select_squarefree {J : Type*} [Fintype J] [DecidableEq J] (r : ℕ) (e : J → ℕ)
    (hd : r + (∑ j, e j) ≤ Fintype.card J + 1) :
    (r = 1 ∧ (∀ j, e j = 1) ∧ signedColumn r e = 1) ∨ signedColumn r e = 0 := by
  classical
  rw [factor_column]
  by_cases hr : r = 0
  · right
    simp [hr]
  by_cases hz : ∃ j, e j = 0
  · obtain ⟨j,hj⟩ := hz
    right
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
  have low : ∀ j ∈ (Finset.univ : Finset J), 1 ≤ e j := by
    intro j _
    have hne : e j ≠ 0 := fun h => hz ⟨j,h⟩
    omega
  have he : Fintype.card J ≤ ∑ j, e j := by
    simpa using Finset.sum_le_sum low
  have hr1 : r = 1 := by omega
  have he1 : ∀ j, e j = 1 := by
    intro j
    have hj := low j (Finset.mem_univ j)
    by_contra h
    have hlt : Fintype.card J < ∑ k, e k := by
      have hsum := Finset.sum_lt_sum low ⟨j,Finset.mem_univ j,by omega⟩
      simpa using hsum
    omega
  left
  refine ⟨hr1, he1, ?_⟩
  simp [hr1, he1, show (2:ℝ)-1 = 1 by ring]

/-- A specific universal decision rule is powerless at a matched rank. -/
theorem matched_accuracy {Ω : Type*} [Fintype Ω] (p q d : Ω → ℝ)
    (hs : ∑ i, p i = 1) (he : ∀ i, q i = p i) :
    (∑ i, (p i * (1-d i)+q i*d i))/2 = 1/2 := by
  simp_rw [he, show ∀ x y : ℝ, x*(1-y)+x*y = x from fun x y => by ring]
  rw [hs]

end UnifiedTheory.Audit.BoundarySmoothDiscrimination
