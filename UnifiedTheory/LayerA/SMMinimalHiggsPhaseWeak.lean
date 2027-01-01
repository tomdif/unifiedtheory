/-
  LayerA/SMMinimalHiggsPhaseWeak.lean — the 15-fermion lower bound with weak
  representations of ARBITRARY dimension.

  `SMMinimalHiggsPhase` restricts weak representations to singlets and doublets.
  Here a multiplet has any colour representation, any weak dimension `n ≥ 1`
  (isospin `(n-1)/2`) and any rational hypercharge.

  In the Higgs phase the component `k < n` of a multiplet has charge
  proportional to `Y + (n - 1 - 2k) h`. A single Higgs doublet couples weak
  dimensions that differ by one, so a renormalizable Dirac mass pairs a
  component of an `n`-plet with a component of an `(n ± 1)`-plet of conjugate
  colour and opposite charge. `WYukawa` asks for such a pairing of all coloured
  or charged components. A nonsingular mass matrix implies one, so the
  hypothesis is weaker than the physical statement and the bound applies to it.

  The SU(2) Witten anomaly counts the multiplets with `n ≡ 2 (mod 4)`.

  Result: `general_weyl_ge_fifteen`. With colour acting, the occurring colour
  representations of dimension at least 3, the Witten anomaly cancelled and a
  `WYukawa` pairing, any such content has at least 15 Weyl fermions. So
  allowing triplets, quartets and higher weak multiplets does not lower the
  bound of `SMMinimalHiggsPhase.weyl_ge_fifteen`.

  `general_bound_is_sharp`: the Standard-Model-shaped content satisfies the
  hypotheses in this formalism with exactly 15.

  `general_minimum_structure`: at exactly 15, with the SU(2)²U(1) anomaly
  cancelled, every multiplet is a weak singlet or doublet, the quark doublet has
  colour dimension 3, and the hypercharges satisfy the Standard Model relations.
  So the minimum of the general class lies in the singlet/doublet class.
-/
import UnifiedTheory.LayerA.SMMinimalHiggsPhase

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.LayerA.SMMinimalHiggsPhaseWeak

open UnifiedTheory.LayerA.SMMinimalHiggsPhase

/-- A multiplet with weak dimension `n`. -/
structure WMult (C : Type*) where
  c : C
  n : ℕ
  y : ℚ

variable {C : Type*} (S : ColourSystem C) {ι : Type*} [Fintype ι]

/-- Total number of Weyl fermions. -/
def wweyl (T : ι → WMult C) : ℕ := ∑ i, S.dim (T i).c * (T i).n

/-- Charge of component `p = (i, k)` in the Higgs phase, up to normalization. -/
def charge (T : ι → WMult C) (h : ℚ) (p : ι × ℕ) : ℚ :=
  (T p.1).y + (((T p.1).n : ℚ) - 1 - 2 * (p.2 : ℚ)) * h

/-- A genuine component that is coloured or charged. -/
def WNeeds (T : ι → WMult C) (h : ℚ) (p : ι × ℕ) : Prop :=
  p.2 < (T p.1).n ∧ ((T p.1).c ≠ S.one ∨ charge T h p ≠ 0)

/-- A pairing of all coloured or charged components by renormalizable Yukawa
couplings to one Higgs doublet. -/
structure WYukawa (T : ι → WMult C) (h : ℚ) where
  σ : ι × ℕ → ι × ℕ
  spec : ∀ p, WNeeds S T h p →
    WNeeds S T h (σ p) ∧ (T (σ p).1).c = S.conj (T p.1).c ∧
      charge T h (σ p) = -charge T h p ∧
      ((T (σ p).1).n = (T p.1).n + 1 ∨ (T p.1).n = (T (σ p).1).n + 1) ∧ σ (σ p) = p

/-- SU(2) Witten anomaly for general isospin: the multiplets with
`n ≡ 2 (mod 4)`, counted with colour, are even in number. -/
def WWitten (T : ι → WMult C) : Prop :=
  Even (∑ i, if (T i).n % 4 = 2 then S.dim (T i).c else 0)

/-- Any set of genuine components is counted by `wweyl`. -/
theorem comp_sum_le (T : ι → WMult C) (F : Finset (ι × ℕ))
    (hF : ∀ p ∈ F, p.2 < (T p.1).n) : ∑ p ∈ F, S.dim (T p.1).c ≤ wweyl S T := by
  classical
  let e := (Equiv.sigmaEquivProd ι ℕ).symm
  have h1 : ∑ p ∈ F, S.dim (T p.1).c = ∑ x ∈ F.map e.toEmbedding, S.dim (T x.1).c := by
    rw [Finset.sum_map]; rfl
  have h2 : F.map e.toEmbedding ⊆
      (Finset.univ : Finset ι).sigma (fun i => Finset.range (T i).n) := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_univ _, Finset.mem_range.2 (hF p hp)⟩
  calc ∑ p ∈ F, S.dim (T p.1).c
      = ∑ x ∈ F.map e.toEmbedding, S.dim (T x.1).c := h1
    _ ≤ ∑ x ∈ (Finset.univ : Finset ι).sigma (fun i => Finset.range (T i).n),
          S.dim (T x.1).c := Finset.sum_le_sum_of_subset h2
    _ = ∑ i, ∑ _k ∈ Finset.range (T i).n, S.dim (T i).c := Finset.sum_sigma _ _ _
    _ = wweyl S T := by
        simp [wweyl, Finset.sum_const, Finset.card_range, mul_comm]

omit [Fintype ι] in
/-- Some coloured multiplet has weak dimension at least 2. -/
theorem exists_coloured_wide {T : ι → WMult C} {h : ℚ} (Y : WYukawa S T h)
    (hcol : ∃ i, (T i).c ≠ S.one) (hpos : ∀ i, 1 ≤ (T i).n) :
    ∃ q, (T q).c ≠ S.one ∧ 2 ≤ (T q).n := by
  obtain ⟨i, hi⟩ := hcol
  by_cases h2 : 2 ≤ (T i).n
  · exact ⟨i, hi, h2⟩
  · have hn : WNeeds S T h (i, 0) := ⟨hpos i, Or.inl hi⟩
    obtain ⟨hr, hc, -, hnn, -⟩ := Y.spec (i, 0) hn
    have hc' : (T (Y.σ (i, 0)).1).c = S.conj (T i).c := hc
    have hnn' : (T (Y.σ (i, 0)).1).n = (T i).n + 1 ∨ (T i).n = (T (Y.σ (i, 0)).1).n + 1 := hnn
    refine ⟨(Y.σ (i, 0)).1, ?_, ?_⟩
    · rw [hc']; exact S.conj_ne_one hi
    · have h1 := hr.1
      have h0 := hpos i
      omega

/-- **Lower bound with arbitrary weak representations.** -/
theorem general_weyl_ge_fifteen {T : ι → WMult C} {h : ℚ} (hh : h ≠ 0)
    (Y : WYukawa S T h) (hW : WWitten S T) (hcol : ∃ i, (T i).c ≠ S.one)
    (hdim : ∀ i, (T i).c ≠ S.one → 3 ≤ S.dim (T i).c) (hpos : ∀ i, 1 ≤ (T i).n) :
    15 ≤ wweyl S T := by
  classical
  obtain ⟨q, hqc, hq2⟩ := exists_coloured_wide S Y hcol hpos
  have h3 := hdim q hqc
  -- the two top components of q and their partners
  have na0 : WNeeds S T h (q, 0) := ⟨by show 0 < (T q).n; omega, Or.inl hqc⟩
  have na1 : WNeeds S T h (q, 1) := ⟨by show 1 < (T q).n; omega, Or.inl hqc⟩
  obtain ⟨nb0, cb0, -, nn0, s0⟩ := Y.spec (q, 0) na0
  obtain ⟨nb1, cb1, -, nn1, s1⟩ := Y.spec (q, 1) na1
  set b0 := Y.σ (q, 0) with hb0
  set b1 := Y.σ (q, 1) with hb1
  have cb0' : (T b0.1).c = S.conj (T q).c := cb0
  have cb1' : (T b1.1).c = S.conj (T q).c := cb1
  have nn0' : (T b0.1).n = (T q).n + 1 ∨ (T q).n = (T b0.1).n + 1 := nn0
  have nn1' : (T b1.1).n = (T q).n + 1 ∨ (T q).n = (T b1.1).n + 1 := nn1
  have a01 : ((q, 0) : ι × ℕ) ≠ (q, 1) := by simp
  have b01 : b0 ≠ b1 := fun e => a01 (by rw [← s0, ← s1, e])
  have hq_b0 : b0.1 ≠ q := fun e => by rw [e] at nn0'; omega
  have hq_b1 : b1.1 ≠ q := fun e => by rw [e] at nn1'; omega
  have a0b0 : ((q, 0) : ι × ℕ) ≠ b0 := fun e => hq_b0 (congrArg Prod.fst e).symm
  have a0b1 : ((q, 0) : ι × ℕ) ≠ b1 := fun e => hq_b1 (congrArg Prod.fst e).symm
  have a1b0 : ((q, 1) : ι × ℕ) ≠ b0 := fun e => hq_b0 (congrArg Prod.fst e).symm
  have a1b1 : ((q, 1) : ι × ℕ) ≠ b1 := fun e => hq_b1 (congrArg Prod.fst e).symm
  have db0 : S.dim (T b0.1).c = S.dim (T q).c := by rw [cb0']; exact S.dim_conj _
  have db1 : S.dim (T b1.1).c = S.dim (T q).c := by rw [cb1']; exact S.dim_conj _
  set F4 : Finset (ι × ℕ) := {(q, 0), (q, 1), b0, b1} with hF4
  have hF4sum : ∑ p ∈ F4, S.dim (T p.1).c = 4 * S.dim (T q).c := by
    rw [hF4, Finset.sum_insert (by simp [a01, a0b0, a0b1]),
      Finset.sum_insert (by simp [a1b0, a1b1]), Finset.sum_insert (by simp [b01]),
      Finset.sum_singleton, db0, db1]
    ring
  have hF4valid : ∀ p ∈ F4, p.2 < (T p.1).n := by
    intro p hp
    simp only [hF4, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [na0.1, na1.1, nb0.1, nb1.1]
  have hF4col : ∀ p ∈ F4, (T p.1).c ≠ S.one := by
    intro p hp
    simp only [hF4, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hqc
    · exact hqc
    · rw [cb0']; exact S.conj_ne_one hqc
    · rw [cb1']; exact S.conj_ne_one hqc
  have h4 := comp_sum_le S T F4 hF4valid
  rw [hF4sum] at h4
  rcases Nat.lt_or_ge (S.dim (T q).c) 4 with hlt | hge
  swap
  · omega
  have hd : S.dim (T q).c = 3 := by omega
  by_cases hA : ∃ p : ι × ℕ, p.2 < (T p.1).n ∧ (T p.1).c ≠ S.one ∧ p ∉ F4
  · -- a fifth coloured component
    obtain ⟨p, hpv, hpc, hpn⟩ := hA
    have h5 := comp_sum_le S T (insert p F4) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [hpv, hF4valid _ hx])
    rw [Finset.sum_insert hpn, hF4sum] at h5
    have := hdim p.1 hpc
    omega
  · push_neg at hA
    -- q is a doublet
    have hnq : (T q).n = 2 := by
      by_contra hne
      have h3n : 2 < (T q).n := by omega
      have hm := hA (q, 2) h3n hqc
      simp only [hF4, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with e | e | e | e
      · simp at e
      · simp at e
      · exact hq_b0 (congrArg Prod.fst e).symm
      · exact hq_b1 (congrArg Prod.fst e).symm
    -- a colourless multiplet with n ≡ 2 mod 4 exists, by the Witten condition
    have hL : ∃ L, (T L).c = S.one ∧ (T L).n % 4 = 2 := by
      by_contra hno
      push_neg at hno
      have hsum : (∑ i, if (T i).n % 4 = 2 then S.dim (T i).c else 0) = 3 := by
        rw [Finset.sum_eq_single q]
        · simp [hnq, hd]
        · intro b _ hbq
          by_cases hb4 : (T b).n % 4 = 2
          swap
          · simp [hb4]
          exfalso
          by_cases hbc : (T b).c = S.one
          · exact hno b hbc hb4
          · have hm := hA (b, 0) (by show 0 < (T b).n; omega) hbc
            simp only [hF4, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with e | e | e | e
            · exact hbq (congrArg Prod.fst e)
            · exact hbq (congrArg Prod.fst e)
            · have hb : b = b0.1 := congrArg Prod.fst e
              rw [hb] at hb4
              omega
            · have hb : b = b1.1 := congrArg Prod.fst e
              rw [hb] at hb4
              omega
        · intro hq; exact absurd (Finset.mem_univ q) hq
      have hodd : ¬ Even (3 : ℕ) := by decide
      exact hodd (hsum ▸ hW)
    obtain ⟨L, hLc, hL4⟩ := hL
    have hL2 : 2 ≤ (T L).n := by omega
    -- one of its two top components is charged
    have hk : ∃ k, k < 2 ∧ charge T h (L, k) ≠ 0 := by
      by_cases c0 : charge T h (L, 0) = 0
      · refine ⟨1, by norm_num, ?_⟩
        intro c1
        have : charge T h (L, 0) - charge T h (L, 1) = 2 * h := by
          simp only [charge]; push_cast; ring
        rw [c0, c1] at this
        exact hh (by linarith)
      · exact ⟨0, by norm_num, c0⟩
    obtain ⟨k, hk2, hkc⟩ := hk
    have ne : WNeeds S T h (L, k) := ⟨by show k < (T L).n; omega, Or.inr hkc⟩
    obtain ⟨nf, cf, -, nnf, -⟩ := Y.spec (L, k) ne
    set f := Y.σ (L, k) with hf
    have cf' : (T f.1).c = S.one := by
      have : (T f.1).c = S.conj (T L).c := cf
      rw [this, hLc]; exact (S.conj_eq_one_iff _).2 rfl
    have nnf' : (T f.1).n = (T L).n + 1 ∨ (T L).n = (T f.1).n + 1 := nnf
    have fL : f.1 ≠ L := fun e => by rw [e] at nnf'; omega
    set G : Finset (ι × ℕ) := {(L, 0), (L, 1), f} with hG
    have hGsum : ∑ p ∈ G, S.dim (T p.1).c = 3 := by
      have n1 : ((L, 0) : ι × ℕ) ∉ ({(L, 1), f} : Finset (ι × ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (e | e)
        · simp at e
        · exact fL (congrArg Prod.fst e).symm
      have n2 : ((L, 1) : ι × ℕ) ∉ ({f} : Finset (ι × ℕ)) := by
        simp only [Finset.mem_singleton]
        intro e
        exact fL (congrArg Prod.fst e).symm
      rw [hG, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton]
      show S.dim (T L).c + (S.dim (T L).c + S.dim (T f.1).c) = 3
      rw [hLc, cf', S.dim_one]
    have hGvalid : ∀ p ∈ G, p.2 < (T p.1).n := by
      intro p hp
      simp only [hG, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 0 < (T L).n; omega
      · show 1 < (T L).n; omega
      · exact nf.1
    have hGcol : ∀ p ∈ G, (T p.1).c = S.one := by
      intro p hp
      simp only [hG, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [hLc, hLc, cf']
    have hdisj : Disjoint F4 G :=
      Finset.disjoint_left.2 fun p hp4 hpG => hF4col p hp4 (hGcol p hpG)
    have h7 := comp_sum_le S T (F4 ∪ G) (by
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      exacts [hF4valid _ hx, hGvalid _ hx])
    rw [Finset.sum_union hdisj, hF4sum, hGsum] at h7
    omega

/-- **Rigidity with arbitrary weak representations.** If the count is exactly
15 and the SU(2)²U(1) anomaly cancels (weak index `n(n²-1)/6`), then every
multiplet is a weak singlet or doublet, and there are a coloured doublet `q` of
colour dimension 3 and a colourless doublet `L` with `Y_L = ± h` and
`3 Y_q + Y_L = 0`. So the minimum lies in the singlet/doublet class of
`SMMinimalHiggsPhase`, with the Standard Model hypercharge ratios. -/
theorem general_minimum_structure {T : ι → WMult C} {h : ℚ} (hh : h ≠ 0)
    (Y : WYukawa S T h) (hW : WWitten S T) (hcol : ∃ i, (T i).c ≠ S.one)
    (hdim : ∀ i, (T i).c ≠ S.one → 3 ≤ S.dim (T i).c) (hpos : ∀ i, 1 ≤ (T i).n)
    (he : wweyl S T = 15)
    (hmix : (∑ i, (S.dim (T i).c : ℚ) * (((T i).n : ℚ) * (((T i).n : ℚ) ^ 2 - 1) / 6)
      * (T i).y) = 0) :
    (∀ i, (T i).n ≤ 2) ∧ ∃ q L, (T q).n = 2 ∧ S.dim (T q).c = 3 ∧ (T L).n = 2 ∧
      (T L).c = S.one ∧ ((T L).y = h ∨ (T L).y = -h) ∧ 3 * (T q).y + (T L).y = 0 := by
  classical
  obtain ⟨q, hqc, hq2⟩ := exists_coloured_wide S Y hcol hpos
  have h3 := hdim q hqc
  have na0 : WNeeds S T h (q, 0) := ⟨by show 0 < (T q).n; omega, Or.inl hqc⟩
  have na1 : WNeeds S T h (q, 1) := ⟨by show 1 < (T q).n; omega, Or.inl hqc⟩
  obtain ⟨nb0, cb0, -, nn0, s0⟩ := Y.spec (q, 0) na0
  obtain ⟨nb1, cb1, -, nn1, s1⟩ := Y.spec (q, 1) na1
  set b0 := Y.σ (q, 0) with hb0
  set b1 := Y.σ (q, 1) with hb1
  have cb0' : (T b0.1).c = S.conj (T q).c := cb0
  have cb1' : (T b1.1).c = S.conj (T q).c := cb1
  have nn0' : (T b0.1).n = (T q).n + 1 ∨ (T q).n = (T b0.1).n + 1 := nn0
  have nn1' : (T b1.1).n = (T q).n + 1 ∨ (T q).n = (T b1.1).n + 1 := nn1
  have a01 : ((q, 0) : ι × ℕ) ≠ (q, 1) := by simp
  have b01 : b0 ≠ b1 := fun e => a01 (by rw [← s0, ← s1, e])
  have hq_b0 : b0.1 ≠ q := fun e => by rw [e] at nn0'; omega
  have hq_b1 : b1.1 ≠ q := fun e => by rw [e] at nn1'; omega
  have a0b0 : ((q, 0) : ι × ℕ) ≠ b0 := fun e => hq_b0 (congrArg Prod.fst e).symm
  have a0b1 : ((q, 0) : ι × ℕ) ≠ b1 := fun e => hq_b1 (congrArg Prod.fst e).symm
  have a1b0 : ((q, 1) : ι × ℕ) ≠ b0 := fun e => hq_b0 (congrArg Prod.fst e).symm
  have a1b1 : ((q, 1) : ι × ℕ) ≠ b1 := fun e => hq_b1 (congrArg Prod.fst e).symm
  have db0 : S.dim (T b0.1).c = S.dim (T q).c := by rw [cb0']; exact S.dim_conj _
  have db1 : S.dim (T b1.1).c = S.dim (T q).c := by rw [cb1']; exact S.dim_conj _
  set F4 : Finset (ι × ℕ) := {(q, 0), (q, 1), b0, b1} with hF4
  have hF4sum : ∑ p ∈ F4, S.dim (T p.1).c = 4 * S.dim (T q).c := by
    rw [hF4, Finset.sum_insert (by simp [a01, a0b0, a0b1]),
      Finset.sum_insert (by simp [a1b0, a1b1]), Finset.sum_insert (by simp [b01]),
      Finset.sum_singleton, db0, db1]
    ring
  have hF4valid : ∀ p ∈ F4, p.2 < (T p.1).n := by
    intro p hp
    simp only [hF4, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [na0.1, na1.1, nb0.1, nb1.1]
  have hF4col : ∀ p ∈ F4, (T p.1).c ≠ S.one := by
    intro p hp
    simp only [hF4, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hqc
    · exact hqc
    · rw [cb0']; exact S.conj_ne_one hqc
    · rw [cb1']; exact S.conj_ne_one hqc
  have h4 := comp_sum_le S T F4 hF4valid
  rw [hF4sum] at h4
  have hd : S.dim (T q).c = 3 := by omega
  -- every coloured component is one of the four: a fifth would bring a sixth
  have hA : ∀ p : ι × ℕ, p.2 < (T p.1).n → (T p.1).c ≠ S.one → p ∈ F4 := by
    intro p hpv hpc
    by_contra hpn
    have np : WNeeds S T h p := ⟨hpv, Or.inl hpc⟩
    obtain ⟨nr, cr, -, nnr, sr⟩ := Y.spec p np
    set r := Y.σ p with hr
    have hrc : (T r.1).c ≠ S.one := by rw [cr]; exact S.conj_ne_one hpc
    have hrp : r ≠ p := fun e => by rw [e] at nnr; omega
    have hrn : r ∉ F4 := by
      intro hr4
      apply hpn
      simp only [hF4, Finset.mem_insert, Finset.mem_singleton] at hr4 ⊢
      rcases hr4 with e | e | e | e
      · right; right; left; rw [← sr, e]
      · right; right; right; rw [← sr, e]
      · left; rw [← sr, e]; exact s0
      · right; left; rw [← sr, e]; exact s1
    have h6 := comp_sum_le S T (insert r (insert p F4)) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact nr.1
      · rcases Finset.mem_insert.1 hx with rfl | hx
        exacts [hpv, hF4valid _ hx])
    rw [Finset.sum_insert (by simp [hrp, hrn]), Finset.sum_insert hpn, hF4sum] at h6
    have := hdim p.1 hpc
    have := hdim r.1 hrc
    omega
  have hnq : (T q).n = 2 := by
    by_contra hne
    have h3n : 2 < (T q).n := by omega
    have hm := hA (q, 2) h3n hqc
    simp only [hF4, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with e | e | e | e
    · simp at e
    · simp at e
    · exact hq_b0 (congrArg Prod.fst e).symm
    · exact hq_b1 (congrArg Prod.fst e).symm
  have hL : ∃ L, (T L).c = S.one ∧ (T L).n % 4 = 2 := by
    by_contra hno
    push_neg at hno
    have hsum : (∑ i, if (T i).n % 4 = 2 then S.dim (T i).c else 0) = 3 := by
      rw [Finset.sum_eq_single q]
      · simp [hnq, hd]
      · intro b _ hbq
        by_cases hb4 : (T b).n % 4 = 2
        swap
        · simp [hb4]
        exfalso
        by_cases hbc : (T b).c = S.one
        · exact hno b hbc hb4
        · have hm := hA (b, 0) (by show 0 < (T b).n; omega) hbc
          simp only [hF4, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with e | e | e | e
          · exact hbq (congrArg Prod.fst e)
          · exact hbq (congrArg Prod.fst e)
          · have hb : b = b0.1 := congrArg Prod.fst e
            rw [hb] at hb4
            omega
          · have hb : b = b1.1 := congrArg Prod.fst e
            rw [hb] at hb4
            omega
      · intro hq; exact absurd (Finset.mem_univ q) hq
    have hodd : ¬ Even (3 : ℕ) := by decide
    exact hodd (hsum ▸ hW)
  obtain ⟨L, hLc, hL4⟩ := hL
  have hL2 : 2 ≤ (T L).n := by omega
  have hk : ∃ k, k < 2 ∧ charge T h (L, k) ≠ 0 := by
    by_cases c0 : charge T h (L, 0) = 0
    · refine ⟨1, by norm_num, ?_⟩
      intro c1
      have : charge T h (L, 0) - charge T h (L, 1) = 2 * h := by
        simp only [charge]; push_cast; ring
      rw [c0, c1] at this
      exact hh (by linarith)
    · exact ⟨0, by norm_num, c0⟩
  obtain ⟨k, hk2, hkc⟩ := hk
  have ne : WNeeds S T h (L, k) := ⟨by show k < (T L).n; omega, Or.inr hkc⟩
  obtain ⟨nf, cf, -, nnf, sf⟩ := Y.spec (L, k) ne
  set f := Y.σ (L, k) with hf
  have cf' : (T f.1).c = S.one := by
    have : (T f.1).c = S.conj (T L).c := cf
    rw [this, hLc]; exact (S.conj_eq_one_iff _).2 rfl
  have nnf' : (T f.1).n = (T L).n + 1 ∨ (T L).n = (T f.1).n + 1 := nnf
  have fL : f.1 ≠ L := fun e => by rw [e] at nnf'; omega
  set G : Finset (ι × ℕ) := {(L, 0), (L, 1), f} with hG
  have hGsum : ∑ p ∈ G, S.dim (T p.1).c = 3 := by
    have n1 : ((L, 0) : ι × ℕ) ∉ ({(L, 1), f} : Finset (ι × ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (e | e)
      · simp at e
      · exact fL (congrArg Prod.fst e).symm
    have n2 : ((L, 1) : ι × ℕ) ∉ ({f} : Finset (ι × ℕ)) := by
      simp only [Finset.mem_singleton]
      intro e
      exact fL (congrArg Prod.fst e).symm
    rw [hG, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton]
    show S.dim (T L).c + (S.dim (T L).c + S.dim (T f.1).c) = 3
    rw [hLc, cf', S.dim_one]
  have hGvalid : ∀ p ∈ G, p.2 < (T p.1).n := by
    intro p hp
    simp only [hG, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · show 0 < (T L).n; omega
    · show 1 < (T L).n; omega
    · exact nf.1
  have hGcol : ∀ p ∈ G, (T p.1).c = S.one := by
    intro p hp
    simp only [hG, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    exacts [hLc, hLc, cf']
  have hdisj : Disjoint F4 G :=
    Finset.disjoint_left.2 fun p hp4 hpG => hF4col p hp4 (hGcol p hpG)
  have hFGvalid : ∀ x ∈ F4 ∪ G, x.2 < (T x.1).n := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    exacts [hF4valid _ hx, hGvalid _ hx]
  -- at 15 there is no other component
  have hallc : ∀ x : ι × ℕ, x.2 < (T x.1).n → x ∈ F4 ∪ G := by
    intro x hx
    by_contra hxn
    have h8 := comp_sum_le S T (insert x (F4 ∪ G)) (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      exacts [hx, hFGvalid _ hz])
    rw [Finset.sum_insert hxn, Finset.sum_union hdisj, hF4sum, hGsum] at h8
    have := S.one_le_dim (T x.1).c
    omega
  have hGall : ∀ x : ι × ℕ, x.2 < (T x.1).n → (T x.1).c = S.one → x ∈ G := by
    intro x hx hc
    rcases Finset.mem_union.1 (hallc x hx) with h' | h'
    · exact absurd hc (hF4col x h')
    · exact h'
  -- weak dimensions are at most 2
  have hn2 : ∀ i, (T i).n ≤ 2 := by
    intro i
    by_contra hgt
    have h3i : 3 ≤ (T i).n := by omega
    set X : Finset (ι × ℕ) := {(i, 0), (i, 1), (i, 2)} with hX
    have hXc : X.card = 3 := by
      rw [hX, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
    have hfst : ∀ x ∈ X, x.1 = i := by
      intro x hx
      simp only [hX, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> rfl
    have hXv : ∀ x ∈ X, x.2 < (T x.1).n := by
      intro x hx
      simp only [hX, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · show 0 < (T i).n; omega
      · show 1 < (T i).n; omega
      · show 2 < (T i).n; omega
    by_cases hic : (T i).c = S.one
    · have hXG : X ⊆ G := fun x hx =>
        hGall x (hXv x hx) (by rw [hfst x hx]; exact hic)
      have hGc : G.card ≤ 3 := by rw [hG]; exact Finset.card_le_three
      have hXeq : X = G := Finset.eq_of_subset_of_card_le hXG (by rw [hXc]; exact hGc)
      have e1 : L = i := hfst (L, 0) (by rw [hXeq, hG]; simp)
      have e2 : f.1 = i := hfst f (by rw [hXeq, hG]; simp)
      exact fL (e2.trans e1.symm)
    · by_cases hiq : i = q
      · rw [hiq] at h3i; omega
      · have hsub : X ⊆ ({b0, b1} : Finset (ι × ℕ)) := by
          intro x hx
          have hx1 : x.1 = i := hfst x hx
          have hx4 : x ∈ F4 := hA x (hXv x hx) (by rw [hx1]; exact hic)
          simp only [hF4, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
          rcases hx4 with e | e | e | e
          · exact absurd (by rw [← hx1, e]) hiq
          · exact absurd (by rw [← hx1, e]) hiq
          · exact Or.inl e
          · exact Or.inr e
        have := Finset.card_le_card hsub
        have h2 : ({b0, b1} : Finset (ι × ℕ)).card ≤ 2 := Finset.card_le_two
        omega
  have hnL : (T L).n = 2 := by have := hn2 L; omega
  -- the other component of L is neutral
  have hneut : charge T h (L, 1 - k) = 0 := by
    by_contra hch
    have ng : WNeeds S T h (L, 1 - k) := ⟨by show 1 - k < (T L).n; omega, Or.inr hch⟩
    obtain ⟨ngv, cg, -, nng, sg⟩ := Y.spec (L, 1 - k) ng
    set g := Y.σ (L, 1 - k) with hg
    have cg' : (T g.1).c = S.one := by
      have : (T g.1).c = S.conj (T L).c := cg
      rw [this, hLc]; exact (S.conj_eq_one_iff _).2 rfl
    have nng' : (T g.1).n = (T L).n + 1 ∨ (T L).n = (T g.1).n + 1 := nng
    have gL : g.1 ≠ L := fun e => by rw [e] at nng'; omega
    have hgG := hGall g ngv.1 cg'
    simp only [hG, Finset.mem_insert, Finset.mem_singleton] at hgG
    rcases hgG with e | e | e
    · exact gL (congrArg Prod.fst e)
    · exact gL (congrArg Prod.fst e)
    · have hkk : ((L, 1 - k) : ι × ℕ) = (L, k) := by rw [← sg, e, sf]
      simp only [Prod.mk.injEq, true_and] at hkk
      omega
  have hyL : (T L).y = h ∨ (T L).y = -h := by
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · left
      simp only [charge, hnL] at hneut
      norm_num at hneut
      linarith
    · right
      simp only [charge, hnL] at hneut
      norm_num at hneut
      linarith
  -- every other multiplet is a weak singlet
  have hterm : ∀ i, i ≠ q → i ≠ L → (T i).n = 1 := by
    intro i hiq hiL
    have h1 := hpos i
    have h2 := hn2 i
    by_contra hne
    have hi2 : (T i).n = 2 := by omega
    by_cases hic : (T i).c = S.one
    · have m0 := hGall (i, 0) (by show 0 < (T i).n; omega) hic
      have m1 := hGall (i, 1) (by show 1 < (T i).n; omega) hic
      simp only [hG, Finset.mem_insert, Finset.mem_singleton] at m0 m1
      have e0 : ((i, 0) : ι × ℕ) = f := by
        rcases m0 with e | e | e
        exacts [absurd (congrArg Prod.fst e) hiL, absurd (congrArg Prod.fst e) hiL, e]
      have e1 : ((i, 1) : ι × ℕ) = f := by
        rcases m1 with e | e | e
        exacts [absurd (congrArg Prod.fst e) hiL, absurd (congrArg Prod.fst e) hiL, e]
      have := e0.trans e1.symm
      simp at this
    · have m0 := hA (i, 0) (by show 0 < (T i).n; omega) hic
      simp only [hF4, Finset.mem_insert, Finset.mem_singleton] at m0
      rcases m0 with e | e | e | e
      · exact hiq (congrArg Prod.fst e)
      · exact hiq (congrArg Prod.fst e)
      · have hb : i = b0.1 := congrArg Prod.fst e
        rw [hb] at hi2
        omega
      · have hb : i = b1.1 := congrArg Prod.fst e
        rw [hb] at hi2
        omega
  have hqL : q ≠ L := fun e => hqc (e ▸ hLc)
  have hz : ∀ i ∈ (Finset.univ : Finset ι), i ∉ ({q, L} : Finset ι) →
      (S.dim (T i).c : ℚ) * (((T i).n : ℚ) * (((T i).n : ℚ) ^ 2 - 1) / 6) * (T i).y = 0 := by
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [hterm i hi.1 hi.2]
    norm_num
  rw [← Finset.sum_subset (Finset.subset_univ ({q, L} : Finset ι)) hz, Finset.sum_pair hqL,
    hnq, hnL, hd, hLc, S.dim_one] at hmix
  refine ⟨hn2, q, L, hnq, hd, hnL, hLc, hyL, ?_⟩
  norm_num at hmix
  linarith

/-! ## The bound is attained in this formalism too -/

/-- Standard-Model-shaped content: weak dimensions 2, 1, 1, 2, 1. -/
def wOneGeneration (t : C) : Fin 5 → WMult C :=
  ![⟨t, 2, 1⟩, ⟨S.conj t, 1, -4⟩, ⟨S.conj t, 1, 2⟩, ⟨S.one, 2, -3⟩, ⟨S.one, 1, 6⟩]

/-- The pairing: `u` with the upper quark, `d` with the lower quark, `e` with
the lower lepton; the neutrino is left alone. -/
def wSigma (p : Fin 5 × ℕ) : Fin 5 × ℕ :=
  if p = (0, 0) then (1, 0) else if p = (1, 0) then (0, 0)
  else if p = (0, 1) then (2, 0) else if p = (2, 0) then (0, 1)
  else if p = (3, 1) then (4, 0) else if p = (4, 0) then (3, 1) else p

theorem wOneGeneration_weyl (t : C) (hd : S.dim t = 3) :
    wweyl S (wOneGeneration S t) = 15 := by
  simp [wweyl, Fin.sum_univ_five, wOneGeneration, S.dim_conj, S.dim_one, hd]

theorem wOneGeneration_witten (t : C) (hd : S.dim t = 3) :
    WWitten S (wOneGeneration S t) := by
  unfold WWitten
  have : (∑ i, if (wOneGeneration S t i).n % 4 = 2 then S.dim (wOneGeneration S t i).c else 0)
      = 4 := by
    simp [Fin.sum_univ_five, wOneGeneration, S.dim_one, hd]
  rw [this]
  decide

/-- The Standard-Model-shaped content has a complete Yukawa pairing with the
Higgs doublet of hypercharge 3. -/
def wOneGeneration_yukawa (t : C) (ht : t ≠ S.one) (hinv : S.conj (S.conj t) = t) :
    WYukawa S (wOneGeneration S t) 3 where
  σ := wSigma
  spec := by
    rintro ⟨i, k⟩ ⟨hk, hc⟩
    have h1 : S.conj S.one = S.one := (S.conj_eq_one_iff _).2 rfl
    have hct := S.conj_ne_one ht
    fin_cases i <;> simp [wOneGeneration] at hk <;> (first | subst hk | interval_cases k) <;>
      simp [WNeeds, wSigma, wOneGeneration, charge, h1, ht, hct, hinv] at hc ⊢ <;>
      first | (norm_num at hc; done) | norm_num

/-- Sharpness of `general_weyl_ge_fifteen`. -/
theorem general_bound_is_sharp (t : C) (ht : t ≠ S.one) (hd : S.dim t = 3)
    (hinv : S.conj (S.conj t) = t) :
    wweyl S (wOneGeneration S t) = 15 ∧ Nonempty (WYukawa S (wOneGeneration S t) 3) ∧
      WWitten S (wOneGeneration S t) :=
  ⟨wOneGeneration_weyl S t hd, ⟨wOneGeneration_yukawa S t ht hinv⟩, wOneGeneration_witten S t hd⟩

end UnifiedTheory.LayerA.SMMinimalHiggsPhaseWeak
