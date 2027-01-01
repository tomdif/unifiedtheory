/-
  LayerA/SMMinimalHiggsPhase.lean — a template-free lower bound for the
  Standard Model fermion count, for an arbitrary colour group.

  `SMUniqueness`, `ColorGroupForced` and `GaugeGroupDerived` reach the Standard
  Model inside a fixed multiplet template and with the bound "at most 15 Weyl
  fermions" as an input (GAUGE_AND_ALPHA_GATES_2026-10-25.md §1). Here the
  fermion content is an ARBITRARY finite family of multiplets of
  (colour) × SU(2) × U(1): any colour representations, weak singlet or doublet,
  any rational hypercharge. No template, no bound on the number of multiplets.

  Colour enters only through a `ColourSystem` (representations with a dimension,
  a conjugation and a trivial representation) and the hypothesis `hdim` that the
  colour representations which actually occur have dimension at least 3. That
  holds for every representation of SU(N), N ≥ 3, of SO(3), of G₂, and so on.
  It also follows from one cleaner input, `weyl_ge_fifteen_of_complex`: every
  coloured fermion sits in a complex (not self-conjugate) colour representation
  of a semisimple group.

  Hypotheses (physical inputs, not derived from the causal order):
  * colour acts on some fermion;
  * the SU(2) Witten anomaly cancels;
  * `YukawaComplete`: for a Higgs doublet of hypercharge `h ≠ 0`, every doublet
    component that is coloured or electrically charged (`Y ± h ≠ 0`) has its
    own singlet partner of conjugate colour and opposite charge, and every
    coloured or charged singlet is such a partner. This is "all charged and
    coloured fermions get renormalizable Dirac masses from one Higgs doublet".

  Results:
  * `weyl_ge_fifteen`: at least 15 Weyl fermions;
  * `colour_dim_eq_three_of_weyl_eq_fifteen`: at 15 every coloured doublet has
    colour dimension exactly 3; for SU(N) this is `N = 3`;
  * `charges_of_weyl_eq_fifteen`: at 15, with the SU(2)²U(1) anomaly cancelled,
    the content is one coloured doublet and one colourless doublet with
    `Y_L = ± h` and `3 Y_q + Y_L = 0`: the Standard Model hypercharge ratios;
  * `oneGeneration_*`: for ANY colour system with a 3-dimensional
    representation, the Standard-Model-shaped content satisfies every
    hypothesis with exactly 15 fermions. So the bound is sharp, and it is
    attained both by SU(3) colour (`smOneGeneration`) and by SO(3) colour with
    quarks in the real vector representation (`so3Twin`).

  Consequence: fermion counting with the dimension input fixes the colour
  dimension and the hypercharges but cannot distinguish SU(3) from SO(3)
  colour. Two further observations separate them:
  * `so3Twin_not_complex`: the complex-representation input excludes the twin,
    whose quark representation is real;
  * `bSO3_neg_of_two_le`, `bSU3_pos_iff`: with two or more generations SO(3)
    colour is not asymptotically free at one loop, while SU(3) colour is for up
    to eight generations.

  Not claimed: groups with a 2-dimensional representation are excluded by
  hypothesis, and for SU(2) colour with doublet quarks a 14-fermion theory
  exists (PHYSICS_GAPS_ATTACK_2026-11-09.md). Weak representations larger than
  the doublet are outside the stated class. The perturbative anomaly conditions
  are not needed for the bound.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.LayerA.SMMinimalHiggsPhase

/-- Weak representation: singlet or doublet. -/
inductive Weak
  | one | two
  deriving DecidableEq

def dimW : Weak → ℕ
  | .one => 1
  | .two => 2

/-- Colour representations with dimension, conjugation and a trivial
representation. No bound on dimensions is built in; the theorems assume one
only for the representations that actually occur. -/
structure ColourSystem (C : Type*) where
  dim : C → ℕ
  conj : C → C
  one : C
  dim_one : dim one = 1
  dim_pos : ∀ c, 1 ≤ dim c
  conj_eq_one_iff : ∀ c, conj c = one ↔ c = one
  dim_conj : ∀ c, dim (conj c) = dim c

/-- A fermion multiplet: colour rep, weak rep, hypercharge. -/
structure Mult (C : Type*) where
  c : C
  w : Weak
  y : ℚ

variable {C : Type*} (S : ColourSystem C)

/-- Number of Weyl fermions in a multiplet. -/
def Mult.dim (m : Mult C) : ℕ := S.dim m.c * dimW m.w

theorem ColourSystem.one_le_dim (c : C) : 1 ≤ S.dim c := S.dim_pos c

theorem ColourSystem.conj_ne_one {c : C} (hc : c ≠ S.one) : S.conj c ≠ S.one :=
  fun h => hc ((S.conj_eq_one_iff c).1 h)

theorem ColourSystem.ne_one_of_conj_ne_one {c : C} (hc : S.conj c ≠ S.one) : c ≠ S.one :=
  fun h => hc ((S.conj_eq_one_iff c).2 h)

variable {ι : Type*} [Fintype ι]

/-- Total number of Weyl fermions. -/
def weyl (T : ι → Mult C) : ℕ := ∑ i, (T i).dim S

/-- Sign of a doublet component: upper `+1`, lower `-1`. -/
def sgn (s : Bool) : ℚ := if s then 1 else -1

/-- Component `s` of multiplet `i` is a doublet component that is coloured or
electrically charged in the Higgs phase (charge proportional to `Y ± h`). -/
def Needs (T : ι → Mult C) (h : ℚ) (i : ι) (s : Bool) : Prop :=
  (T i).w = .two ∧ ((T i).c ≠ S.one ∨ (T i).y + sgn s * h ≠ 0)

/-- Renormalizable Yukawa masses from one Higgs doublet of hypercharge `h`. -/
structure YukawaComplete (T : ι → Mult C) (h : ℚ) where
  partner : ι → Bool → ι
  spec : ∀ i s, Needs S T h i s →
    (T (partner i s)).w = .one ∧ (T (partner i s)).c = S.conj (T i).c ∧
      (T (partner i s)).y = -((T i).y + sgn s * h)
  inj : ∀ i s i' s', Needs S T h i s → Needs S T h i' s' → partner i s = partner i' s' →
    i = i' ∧ s = s'
  surj : ∀ j, (T j).w = .one → ((T j).c ≠ S.one ∨ (T j).y ≠ 0) →
    ∃ i s, Needs S T h i s ∧ partner i s = j

/-- SU(2) Witten anomaly: an even number of doublets, counted with colour. -/
def WittenEven (T : ι → Mult C) : Prop :=
  Even (∑ i, if (T i).w = .two then S.dim (T i).c else 0)

theorem three_le_sum (f : ι → ℕ) (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c ≤ ∑ i, f i := by
  classical
  calc f a + f b + f c = ∑ i ∈ ({a, b, c} : Finset ι), f i := by
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
          Finset.sum_singleton]
        ring
    _ ≤ ∑ i, f i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem sum_add_le_of_notMem (f : ι → ℕ) (F : Finset ι) (x : ι) (hx : x ∉ F) :
    ∑ i ∈ F, f i + f x ≤ ∑ i, f i := by
  classical
  rw [add_comm, ← Finset.sum_insert hx]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

omit [Fintype ι] in
/-- If colour acts at all, some doublet is coloured. -/
theorem exists_coloured_doublet {T : ι → Mult C} {h : ℚ} (Y : YukawaComplete S T h)
    (hcol : ∃ i, (T i).c ≠ S.one) : ∃ q, (T q).w = .two ∧ (T q).c ≠ S.one := by
  obtain ⟨i, hi⟩ := hcol
  cases hw : (T i).w with
  | two => exact ⟨i, hw, hi⟩
  | one =>
    obtain ⟨d, s, hn, hp⟩ := Y.surj i hw (Or.inl hi)
    have hc := (Y.spec d s hn).2.1
    rw [hp] at hc
    exact ⟨d, hn.1, S.ne_one_of_conj_ne_one (hc ▸ hi)⟩

/-- A coloured doublet of colour dimension `d`, with its two partners, accounts
for `4 d` Weyl fermions. -/
theorem four_dim_le_weyl {T : ι → Mult C} {h : ℚ} (Y : YukawaComplete S T h) (q : ι)
    (hqw : (T q).w = .two) (hqc : (T q).c ≠ S.one) : 4 * S.dim (T q).c ≤ weyl S T := by
  have nt : Needs S T h q true := ⟨hqw, Or.inl hqc⟩
  have nf : Needs S T h q false := ⟨hqw, Or.inl hqc⟩
  obtain ⟨h1w, h1c, -⟩ := Y.spec q true nt
  obtain ⟨h2w, h2c, -⟩ := Y.spec q false nf
  have h12 : Y.partner q true ≠ Y.partner q false := fun e => by
    simpa using (Y.inj q true q false nt nf e).2
  have hq1 : q ≠ Y.partner q true := fun e => by rw [← e, hqw] at h1w; cases h1w
  have hq2 : q ≠ Y.partner q false := fun e => by rw [← e, hqw] at h2w; cases h2w
  have dq : (T q).dim S = S.dim (T q).c * 2 := by simp [Mult.dim, hqw, dimW]
  have d1 : (T (Y.partner q true)).dim S = S.dim (T q).c := by
    simp [Mult.dim, h1c, h1w, dimW, S.dim_conj]
  have d2 : (T (Y.partner q false)).dim S = S.dim (T q).c := by
    simp [Mult.dim, h2c, h2w, dimW, S.dim_conj]
  have := three_le_sum (fun i => (T i).dim S) q (Y.partner q true) (Y.partner q false)
    hq1 hq2 h12
  simp only [dq, d1, d2] at this
  unfold weyl
  omega

/-- The facts shared by the bound and the rigidity statement, when the coloured
doublet has colour dimension 3. -/
theorem skeleton {T : ι → Mult C} {h : ℚ} (hh : h ≠ 0) (Y : YukawaComplete S T h)
    (hW : WittenEven S T) (q : ι) (hqw : (T q).w = .two) (hd : S.dim (T q).c = 3) :
    ∃ L s, L ≠ q ∧ (T L).w = .two ∧ Needs S T h L s := by
  classical
  have hL : ∃ L, L ≠ q ∧ (T L).w = .two := by
    by_contra hno
    push_neg at hno
    have hsum : (∑ i, if (T i).w = .two then S.dim (T i).c else 0) = 3 := by
      rw [Finset.sum_eq_single q]
      · simp [hqw, hd]
      · intro b _ hb
        have : (T b).w ≠ .two := fun hw => hno b hb hw
        simp [this]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    have hodd : ¬ Even (3 : ℕ) := by decide
    exact hodd (hsum ▸ hW)
  obtain ⟨L, hLq, hLw⟩ := hL
  refine ⟨L, ?_⟩
  by_cases hLc : (T L).c = S.one
  · by_cases h1 : (T L).y + sgn true * h = 0
    · refine ⟨false, hLq, hLw, hLw, Or.inr ?_⟩
      intro h2
      simp only [sgn, if_true, one_mul] at h1
      simp only [sgn, Bool.false_eq_true, if_false, neg_mul, one_mul] at h2
      exact hh (by linarith)
    · exact ⟨true, hLq, hLw, hLw, Or.inr h1⟩
  · exact ⟨true, hLq, hLw, hLw, Or.inl hLc⟩

/-- **Lower bound.** For any colour system without representations of
dimension 2, a cancelled Witten anomaly and renormalizable masses from one
Higgs doublet, any fermion content — any number of multiplets, any colour
representations, any hypercharges — has at least 15 Weyl fermions. -/
theorem weyl_ge_fifteen {T : ι → Mult C} {h : ℚ} (hh : h ≠ 0)
    (Y : YukawaComplete S T h) (hW : WittenEven S T) (hcol : ∃ i, (T i).c ≠ S.one)
    (hdim : ∀ i, (T i).c ≠ S.one → 3 ≤ S.dim (T i).c) :
    15 ≤ weyl S T := by
  classical
  obtain ⟨q, hqw, hqc⟩ := exists_coloured_doublet S Y hcol
  have h3 := hdim q hqc
  have h4 := four_dim_le_weyl S Y q hqw hqc
  rcases Nat.lt_or_ge (S.dim (T q).c) 4 with hlt | hge
  swap
  · omega
  have hd : S.dim (T q).c = 3 := by omega
  obtain ⟨L, s, hLq, hLw, nL⟩ := skeleton S hh Y hW q hqw hd
  have nt : Needs S T h q true := ⟨hqw, Or.inl hqc⟩
  have nf : Needs S T h q false := ⟨hqw, Or.inl hqc⟩
  obtain ⟨h1w, h1c, -⟩ := Y.spec q true nt
  obtain ⟨h2w, h2c, -⟩ := Y.spec q false nf
  obtain ⟨hpw, -, -⟩ := Y.spec L s nL
  set p1 := Y.partner q true
  set p2 := Y.partner q false
  set pL := Y.partner L s
  have h12 : p1 ≠ p2 := fun e => by simpa using (Y.inj q true q false nt nf e).2
  have hq1 : q ≠ p1 := fun e => by rw [← e, hqw] at h1w; cases h1w
  have hq2 : q ≠ p2 := fun e => by rw [← e, hqw] at h2w; cases h2w
  have hqL : q ≠ L := fun e => hLq e.symm
  have hqp : q ≠ pL := fun e => by rw [← e, hqw] at hpw; cases hpw
  have h1L : p1 ≠ L := fun e => by rw [e, hLw] at h1w; cases h1w
  have h2L : p2 ≠ L := fun e => by rw [e, hLw] at h2w; cases h2w
  have h1p : p1 ≠ pL := fun e => hLq (Y.inj q true L s nt nL e).1.symm
  have h2p : p2 ≠ pL := fun e => hLq (Y.inj q false L s nf nL e).1.symm
  have hLp : L ≠ pL := fun e => by rw [← e, hLw] at hpw; cases hpw
  have dq : (T q).dim S = 6 := by simp [Mult.dim, hd, hqw, dimW]
  have d1 : (T p1).dim S = 3 := by simp [Mult.dim, h1c, S.dim_conj, hd, h1w, dimW]
  have d2 : (T p2).dim S = 3 := by simp [Mult.dim, h2c, S.dim_conj, hd, h2w, dimW]
  have dL : 2 ≤ (T L).dim S := by
    have := S.one_le_dim (T L).c
    simp only [Mult.dim, hLw, dimW]
    omega
  have dp : 1 ≤ (T pL).dim S := by
    have := S.one_le_dim (T pL).c
    simp only [Mult.dim, hpw, dimW]
    omega
  have hsum : ∑ i ∈ ({q, p1, p2, L, pL} : Finset ι), (T i).dim S
      = 6 + 3 + 3 + (T L).dim S + (T pL).dim S := by
    rw [Finset.sum_insert (by simp [hq1, hq2, hqL, hqp]),
      Finset.sum_insert (by simp [h12, h1L, h1p]), Finset.sum_insert (by simp [h2L, h2p]),
      Finset.sum_insert (by simp [hLp]), Finset.sum_singleton, dq, d1, d2]
    ring
  have hle : ∑ i ∈ ({q, p1, p2, L, pL} : Finset ι), (T i).dim S ≤ weyl S T :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- At 15 Weyl fermions every coloured doublet has colour dimension exactly 3. -/
theorem colour_dim_eq_three_of_weyl_eq_fifteen {T : ι → Mult C} {h : ℚ}
    (Y : YukawaComplete S T h) (hdim : ∀ i, (T i).c ≠ S.one → 3 ≤ S.dim (T i).c)
    (he : weyl S T = 15) (q : ι) (hqw : (T q).w = .two)
    (hqc : (T q).c ≠ S.one) : S.dim (T q).c = 3 := by
  have h3 := hdim q hqc
  have h4 := four_dim_le_weyl S Y q hqw hqc
  omega

/-- **Rigidity at the minimum.** If the count is exactly 15 and the SU(2)²U(1)
anomaly cancels, the content is one coloured doublet `q` of colour dimension 3
and one colourless doublet `L` with `Y_L = ± h` (one neutral component) and
`3 Y_q + Y_L = 0`. Together with `YukawaComplete.spec`, which fixes every
singlet's hypercharge, these are the Standard Model hypercharge ratios. -/
theorem charges_of_weyl_eq_fifteen {T : ι → Mult C} {h : ℚ} (hh : h ≠ 0)
    (Y : YukawaComplete S T h) (hW : WittenEven S T) (hcol : ∃ i, (T i).c ≠ S.one)
    (hdim : ∀ i, (T i).c ≠ S.one → 3 ≤ S.dim (T i).c) (he : weyl S T = 15)
    (hmix : (∑ i, if (T i).w = .two then (S.dim (T i).c : ℚ) * (T i).y else 0) = 0) :
    ∃ q L, (T q).w = .two ∧ S.dim (T q).c = 3 ∧ (T L).w = .two ∧ (T L).c = S.one ∧
      ((T L).y = h ∨ (T L).y = -h) ∧ 3 * (T q).y + (T L).y = 0 := by
  classical
  obtain ⟨q, hqw, hqc⟩ := exists_coloured_doublet S Y hcol
  have hd := colour_dim_eq_three_of_weyl_eq_fifteen S Y hdim he q hqw hqc
  obtain ⟨L, s, hLq, hLw, nL⟩ := skeleton S hh Y hW q hqw hd
  have nt : Needs S T h q true := ⟨hqw, Or.inl hqc⟩
  have nf : Needs S T h q false := ⟨hqw, Or.inl hqc⟩
  obtain ⟨h1w, h1c, -⟩ := Y.spec q true nt
  obtain ⟨h2w, h2c, -⟩ := Y.spec q false nf
  obtain ⟨hpw, -, -⟩ := Y.spec L s nL
  set p1 := Y.partner q true with hp1
  set p2 := Y.partner q false with hp2
  set pL := Y.partner L s with hpL
  have h12 : p1 ≠ p2 := fun e => by simpa using (Y.inj q true q false nt nf e).2
  have hq1 : q ≠ p1 := fun e => by rw [← e, hqw] at h1w; cases h1w
  have hq2 : q ≠ p2 := fun e => by rw [← e, hqw] at h2w; cases h2w
  have hqL : q ≠ L := fun e => hLq e.symm
  have hqp : q ≠ pL := fun e => by rw [← e, hqw] at hpw; cases hpw
  have h1L : p1 ≠ L := fun e => by rw [e, hLw] at h1w; cases h1w
  have h2L : p2 ≠ L := fun e => by rw [e, hLw] at h2w; cases h2w
  have h1p : p1 ≠ pL := fun e => hLq (Y.inj q true L s nt nL e).1.symm
  have h2p : p2 ≠ pL := fun e => hLq (Y.inj q false L s nf nL e).1.symm
  have hLp : L ≠ pL := fun e => by rw [← e, hLw] at hpw; cases hpw
  have dq : (T q).dim S = 6 := by simp [Mult.dim, hd, hqw, dimW]
  have d1 : (T p1).dim S = 3 := by simp [Mult.dim, h1c, S.dim_conj, hd, h1w, dimW]
  have d2 : (T p2).dim S = 3 := by simp [Mult.dim, h2c, S.dim_conj, hd, h2w, dimW]
  have dL : (T L).dim S = S.dim (T L).c * 2 := by simp [Mult.dim, hLw, dimW]
  have dcL := S.one_le_dim (T L).c
  have dp : 1 ≤ (T pL).dim S := by
    have := S.one_le_dim (T pL).c
    simp only [Mult.dim, hpw, dimW]
    omega
  set F : Finset ι := {q, p1, p2, L, pL} with hF
  have hFsum : ∑ i ∈ F, (T i).dim S = 6 + 3 + 3 + S.dim (T L).c * 2 + (T pL).dim S := by
    rw [hF, Finset.sum_insert (by simp [hq1, hq2, hqL, hqp]),
      Finset.sum_insert (by simp [h12, h1L, h1p]), Finset.sum_insert (by simp [h2L, h2p]),
      Finset.sum_insert (by simp [hLp]), Finset.sum_singleton, dq, d1, d2, dL]
    ring
  have hle : ∑ i ∈ F, (T i).dim S ≤ 15 := by
    rw [← he]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  -- nothing else is present
  have hall : ∀ i, i ∈ F := by
    intro i
    by_contra hi
    have h1 := sum_add_le_of_notMem (fun i => (T i).dim S) F i hi
    have hpos : 1 ≤ (T i).dim S := by
      have b : 1 ≤ dimW (T i).w := by cases (T i).w <;> simp [dimW]
      exact Nat.mul_pos (S.one_le_dim _) b
    unfold weyl at he
    simp only at h1
    omega
  have hcL1 : S.dim (T L).c = 1 := by omega
  have hLc : (T L).c = S.one := by
    by_contra hne
    have := hdim L hne
    omega
  -- the other component of L is neutral
  have hother : ¬ Needs S T h L (!s) := by
    intro nL'
    obtain ⟨hw', -, -⟩ := Y.spec L (!s) nL'
    have hmem := hall (Y.partner L (!s))
    simp only [hF, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e | e | e | e
    · rw [e, hqw] at hw'; cases hw'
    · exact hLq (Y.inj q true L (!s) nt nL' e.symm).1.symm
    · exact hLq (Y.inj q false L (!s) nf nL' e.symm).1.symm
    · rw [e, hLw] at hw'; cases hw'
    · have := (Y.inj L (!s) L s nL' nL e).2
      cases s <;> simp at this
  have hneutral : (T L).y + sgn (!s) * h = 0 := by
    by_contra hne
    exact hother ⟨hLw, Or.inr hne⟩
  have hyL : (T L).y = h ∨ (T L).y = -h := by
    cases s
    · right
      simp only [sgn, Bool.not_false, if_true, one_mul] at hneutral
      linarith
    · left
      simp only [sgn, Bool.not_true, Bool.false_eq_true, if_false, neg_mul, one_mul] at hneutral
      linarith
  -- the mixed anomaly involves only q and L
  have huniv : (Finset.univ : Finset ι) = F := (Finset.eq_univ_of_forall hall).symm
  rw [huniv, hF, Finset.sum_insert (by simp [hq1, hq2, hqL, hqp]),
    Finset.sum_insert (by simp [h12, h1L, h1p]), Finset.sum_insert (by simp [h2L, h2p]),
    Finset.sum_insert (by simp [hLp]), Finset.sum_singleton] at hmix
  have hdq : (S.dim (T q).c : ℚ) = 3 := by rw [hd]; norm_num
  have hdL : (S.dim (T L).c : ℚ) = 1 := by rw [hcL1]; norm_num
  simp only [hqw, h1w, h2w, hLw, hpw, if_true, reduceCtorEq, if_false, hdq, hdL] at hmix
  refine ⟨q, L, hqw, hd, hLw, hLc, hyL, ?_⟩
  linarith

/-! ## The bound is attained by every colour system with a 3-dimensional representation -/

/-- Standard-Model-shaped content with quarks in a colour representation `t`:
`Q(t,2)₁, u(t̄,1)₋₄, d(t̄,1)₂, L(1,2)₋₃, e(1,1)₆`, hypercharges in units of 1/6. -/
def oneGeneration (t : C) : Fin 5 → Mult C :=
  ![⟨t, .two, 1⟩, ⟨S.conj t, .one, -4⟩, ⟨S.conj t, .one, 2⟩, ⟨S.one, .two, -3⟩,
    ⟨S.one, .one, 6⟩]

theorem oneGeneration_weyl (t : C) (hd : S.dim t = 3) : weyl S (oneGeneration S t) = 15 := by
  simp [weyl, Fin.sum_univ_five, oneGeneration, Mult.dim, dimW, S.dim_conj, S.dim_one, hd]

theorem oneGeneration_witten (t : C) (hd : S.dim t = 3) : WittenEven S (oneGeneration S t) := by
  unfold WittenEven
  have : (∑ i, if (oneGeneration S t i).w = .two then S.dim (oneGeneration S t i).c else 0)
      = 4 := by
    simp [Fin.sum_univ_five, oneGeneration, S.dim_one, hd]
  rw [this]
  decide

theorem oneGeneration_colour (t : C) (ht : t ≠ S.one) :
    ∃ i, (oneGeneration S t i).c ≠ S.one := ⟨0, by simpa [oneGeneration] using ht⟩

/-- The Higgs doublet of hypercharge 3 gives every charged or coloured fermion
a renormalizable mass; the neutrino is left unpaired. -/
def oneGeneration_yukawa (t : C) (ht : t ≠ S.one) : YukawaComplete S (oneGeneration S t) 3 where
  partner i s := if i = 0 then (if s then 1 else 2) else 4
  spec := by
    intro i s hn
    have hc := S.conj_ne_one ht
    have h1 : S.conj S.one = S.one := (S.conj_eq_one_iff _).2 rfl
    fin_cases i <;> cases s <;>
      simp [Needs, oneGeneration, sgn, h1] at hn ⊢ <;> norm_num
  inj := by
    intro i s i' s' hn hn' he
    fin_cases i <;> fin_cases i' <;> cases s <;> cases s' <;>
      simp [Needs, oneGeneration, sgn] at hn hn' he ⊢
  surj := by
    intro j hw hc
    have hct := S.conj_ne_one ht
    fin_cases j <;> simp [oneGeneration] at hw hc
    · exact ⟨0, true, by simp [Needs, oneGeneration, ht], by simp⟩
    · exact ⟨0, false, by simp [Needs, oneGeneration, ht], by simp⟩
    · exact ⟨3, false, by simp [Needs, oneGeneration, sgn], by simp⟩

/-- The colour-independent anomalies of the content cancel. -/
theorem oneGeneration_anomalies (t : C) (hd : S.dim t = 3) :
    -- SU(2)² U(1)
    (∑ i, if (oneGeneration S t i).w = .two then
        (S.dim (oneGeneration S t i).c : ℚ) * (oneGeneration S t i).y else 0) = 0 ∧
    -- gravitational
    (∑ i, ((oneGeneration S t i).dim S : ℚ) * (oneGeneration S t i).y) = 0 ∧
    -- U(1)³
    (∑ i, ((oneGeneration S t i).dim S : ℚ) * (oneGeneration S t i).y ^ 3) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_five, oneGeneration, Mult.dim, dimW, S.dim_conj, S.dim_one, hd] <;>
    norm_num

/-- **Sharpness, for any colour system with a 3-dimensional representation.** -/
theorem oneGeneration_dim (t : C) (hd : S.dim t = 3) :
    ∀ i, (oneGeneration S t i).c ≠ S.one → 3 ≤ S.dim (oneGeneration S t i).c := by
  intro i hi
  fin_cases i <;> simp [oneGeneration, S.dim_conj, hd] at hi ⊢

theorem bound_is_sharp (t : C) (ht : t ≠ S.one) (hd : S.dim t = 3) :
    weyl S (oneGeneration S t) = 15 ∧ 15 ≤ weyl S (oneGeneration S t) :=
  ⟨oneGeneration_weyl S t hd,
    weyl_ge_fifteen S (by norm_num) (oneGeneration_yukawa S t ht) (oneGeneration_witten S t hd)
      (oneGeneration_colour S t ht) (oneGeneration_dim S t hd)⟩

/-! ## A single input: quarks in a complex colour representation

For a semisimple compact colour group, a representation that is not
self-conjugate has dimension at least 3, and the only ones of dimension exactly
3 are the triplet and antitriplet of SU(3). (Classical representation theory,
used here as the hypothesis `hcx`; it is not formalized.) So "every coloured
fermion sits in a complex colour representation" supplies the dimension bound
without excluding any group by hand, and it removes both self-conjugate
competitors: SO(3) colour (real) and SU(2) colour with doublet quarks
(pseudoreal). -/

/-- The lower bound from complex colour representations. -/
theorem weyl_ge_fifteen_of_complex {T : ι → Mult C} {h : ℚ} (hh : h ≠ 0)
    (Y : YukawaComplete S T h) (hW : WittenEven S T) (hcol : ∃ i, (T i).c ≠ S.one)
    (hcx : ∀ c, S.conj c ≠ c → 3 ≤ S.dim c)
    (hT : ∀ i, (T i).c ≠ S.one → S.conj (T i).c ≠ (T i).c) : 15 ≤ weyl S T :=
  weyl_ge_fifteen S hh Y hW hcol (fun i hi => hcx _ (hT i hi))

/-- At the minimum the quark doublet sits in a complex colour representation of
dimension exactly 3. -/
theorem complex_triplet_of_weyl_eq_fifteen {T : ι → Mult C} {h : ℚ}
    (Y : YukawaComplete S T h) (hcol : ∃ i, (T i).c ≠ S.one)
    (hcx : ∀ c, S.conj c ≠ c → 3 ≤ S.dim c)
    (hT : ∀ i, (T i).c ≠ S.one → S.conj (T i).c ≠ (T i).c) (he : weyl S T = 15) :
    ∃ q, (T q).w = .two ∧ S.conj (T q).c ≠ (T q).c ∧ S.dim (T q).c = 3 := by
  obtain ⟨q, hqw, hqc⟩ := exists_coloured_doublet S Y hcol
  exact ⟨q, hqw, hT q hqc,
    colour_dim_eq_three_of_weyl_eq_fifteen S Y (fun i hi => hcx _ (hT i hi)) he q hqw hqc⟩

/-! ## SU(N) colour -/

/-- Colour representations of SU(N) used here: trivial, fundamental, antifundamental. -/
inductive Col
  | one | fund | anti
  deriving DecidableEq

/-- The SU(N) colour system, `N ≥ 3`. -/
def suSystem (N : ℕ) (hN : 3 ≤ N) : ColourSystem Col where
  dim := fun c => match c with | .one => 1 | .fund => N | .anti => N
  conj := fun c => match c with | .one => .one | .fund => .anti | .anti => .fund
  one := .one
  dim_one := rfl
  dim_pos := by intro c; cases c <;> simp <;> omega
  conj_eq_one_iff := by intro c; cases c <;> simp
  dim_conj := by intro c; cases c <;> rfl

/-- For SU(N) colour, 15 Weyl fermions force `N = 3`. -/
theorem colours_eq_three_of_weyl_eq_fifteen (N : ℕ) (hN : 3 ≤ N) {T : ι → Mult Col} {h : ℚ}
    (Y : YukawaComplete (suSystem N hN) T h) (hcol : ∃ i, (T i).c ≠ .one)
    (he : weyl (suSystem N hN) T = 15) : N = 3 := by
  obtain ⟨q, hqw, hqc⟩ := exists_coloured_doublet (suSystem N hN) Y hcol
  have hdim : ∀ i, (T i).c ≠ (suSystem N hN).one → 3 ≤ (suSystem N hN).dim (T i).c := by
    intro i hi
    have hi' : (T i).c ≠ Col.one := hi
    cases hc : (T i).c <;> simp_all [suSystem]
  have := colour_dim_eq_three_of_weyl_eq_fifteen (suSystem N hN) Y hdim he q hqw hqc
  have hq : (T q).c ≠ Col.one := hqc
  cases hc : (T q).c <;> simp_all [suSystem]

/-- The one-generation Standard Model. -/
def smOneGeneration : Fin 5 → Mult Col := oneGeneration (suSystem 3 le_rfl) .fund

theorem smOneGeneration_weyl : weyl (suSystem 3 le_rfl) smOneGeneration = 15 :=
  oneGeneration_weyl _ _ rfl

/-- The colour anomalies of the Standard Model instance cancel. -/
theorem smOneGeneration_colour_anomalies :
    -- SU(3)³
    (∑ i, (dimW (smOneGeneration i).w : ℤ) *
        (match (smOneGeneration i).c with | .one => 0 | .fund => 1 | .anti => -1)) = 0 ∧
    -- SU(3)² U(1)
    (∑ i, if (smOneGeneration i).c ≠ .one then
        (dimW (smOneGeneration i).w : ℚ) * (smOneGeneration i).y else 0) = 0 := by
  refine ⟨?_, ?_⟩ <;>
    simp [Fin.sum_univ_five, smOneGeneration, oneGeneration, suSystem, dimW] <;> norm_num

/-! ## SO(3) colour: a twin with the same count -/

/-- Representations of SO(3) used here: trivial and the real 3-dimensional vector. -/
inductive RealCol
  | one | vec
  deriving DecidableEq

/-- SO(3) colour (equivalently SU(2) colour with adjoint quarks): the vector
representation is real, so conjugation is the identity. -/
def so3System : ColourSystem RealCol where
  dim := fun c => match c with | .one => 1 | .vec => 3
  conj := id
  one := .one
  dim_one := rfl
  dim_pos := by intro c; cases c <;> simp
  conj_eq_one_iff := by intro c; rfl
  dim_conj := by intro c; rfl

/-- Standard-Model hypercharges with quarks in the vector of SO(3). -/
def so3Twin : Fin 5 → Mult RealCol := oneGeneration so3System .vec

/-- **The SO(3)-colour twin also attains the bound.** Counting cannot
distinguish it from the Standard Model. -/
theorem so3Twin_attains_bound :
    weyl so3System so3Twin = 15 ∧ WittenEven so3System so3Twin ∧
      Nonempty (YukawaComplete so3System so3Twin 3) :=
  ⟨oneGeneration_weyl _ _ rfl, oneGeneration_witten _ _ rfl,
    ⟨oneGeneration_yukawa _ _ (by simp [so3System])⟩⟩

/-- The Standard Model quarks are in a complex colour representation. -/
theorem smOneGeneration_complex :
    ∀ i, (smOneGeneration i).c ≠ (suSystem 3 le_rfl).one →
      (suSystem 3 le_rfl).conj (smOneGeneration i).c ≠ (smOneGeneration i).c := by
  intro i hi
  fin_cases i <;> simp [smOneGeneration, oneGeneration, suSystem] at hi ⊢

/-- The SO(3) twin is excluded by the complex-representation input: its quark
representation is real. -/
theorem so3Twin_not_complex :
    ¬ ∀ i, (so3Twin i).c ≠ so3System.one → so3System.conj (so3Twin i).c ≠ (so3Twin i).c := by
  intro hall
  exact hall 0 (by simp [so3Twin, oneGeneration, so3System]) rfl

/-! ## Asymptotic freedom with several generations

One-loop coefficient `b = (11/3) C_A − (2/3) T(R) n`, with `n` Weyl fermions in
the representation `R`. The group constants are standard inputs: SU(3) triplet
`C_A = 3, T = 1/2`; SO(3) vector, i.e. SU(2) adjoint, `C_A = 2, T = 2`. Each
generation of the minimal content has 4 coloured Weyl multiplets of colour
dimension 3 (the doublet counts twice). -/

/-- One-loop beta coefficient; positive means asymptotically free. -/
def oneLoopB (CA TR : ℚ) (nWeyl : ℕ) : ℚ := 11 / 3 * CA - 2 / 3 * TR * nWeyl

/-- SU(3) colour with `g` generations. -/
def bSU3 (g : ℕ) : ℚ := oneLoopB 3 (1 / 2) (4 * g)

/-- SO(3) colour with `g` generations. -/
def bSO3 (g : ℕ) : ℚ := oneLoopB 2 2 (4 * g)

theorem bSO3_one_pos : 0 < bSO3 1 := by norm_num [bSO3, oneLoopB]

/-- With two or more generations SO(3) colour is not asymptotically free. -/
theorem bSO3_neg_of_two_le (g : ℕ) (hg : 2 ≤ g) : bSO3 g < 0 := by
  have : (2 : ℚ) ≤ g := by exact_mod_cast hg
  simp only [bSO3, oneLoopB]
  push_cast
  linarith

/-- SU(3) colour stays asymptotically free exactly up to eight generations. -/
theorem bSU3_pos_iff (g : ℕ) : 0 < bSU3 g ↔ g ≤ 8 := by
  simp only [bSU3, oneLoopB]
  push_cast
  constructor
  · intro h
    have : (g : ℚ) < 33 / 4 := by linarith
    have : (g : ℚ) < 9 := by linarith
    have : g < 9 := by exact_mod_cast this
    omega
  · intro h
    have : (g : ℚ) ≤ 8 := by exact_mod_cast h
    linarith

end UnifiedTheory.LayerA.SMMinimalHiggsPhase
