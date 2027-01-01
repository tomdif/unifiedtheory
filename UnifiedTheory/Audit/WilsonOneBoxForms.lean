/-
Lattice Maxwell algebra on `ℤ⁴`, as identities in the group ring `ℝ[ℤ⁴]`.

`P = 1 - Λ/16` is one step of a lazy random walk, `Λ` the lattice Laplacian, `G n = (1/16) ∑ P^k`
an approximate inverse of `Λ`. For a slowly varying magnetic source `g` in one time slice, the
approximate energy `tr (G n w w*)`, `w = δ(g e₁₂)`, is much larger than `tr (w w*)`, so a shift by
one time step changes it by a small fraction.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option linter.style.whitespace false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
namespace Forms
open Finset Filter Topology

abbrev Z4 := Fin 4 → ℤ
abbrev R := AddMonoidAlgebra ℝ Z4

/-- Monomial. -/
def mon (z : Z4) (c : ℝ) : R := AddMonoidAlgebra.single z c
lemma mon_mul (z w : Z4) (c e : ℝ) : mon z c * mon w e = mon (z+w) (c*e) :=
  AddMonoidAlgebra.single_mul_single _ _ _ _
lemma one_eq : (1 : R) = mon 0 1 := rfl
lemma mon_apply (z w : Z4) (c : ℝ) : (mon z c) w = if z = w then c else 0 := Finsupp.single_apply

/-- Unit shifts. -/
def ee (j : Fin 4) : Z4 := Pi.single j 1
def t (j : Fin 4) : R := mon (ee j) 1
def ti (j : Fin 4) : R := mon (-ee j) 1
lemma t_ti (j : Fin 4) : t j * ti j = 1 := by simp [t, ti, mon_mul, one_eq]

/-- Reflection `z ↦ -z`. -/
def st : R →+* R := AddMonoidAlgebra.mapDomainRingHom ℝ (-(AddMonoidHom.id Z4))
lemma st_mon (z : Z4) (c : ℝ) : st (mon z c) = mon (-z) c := by
  simp [st, mon, AddMonoidAlgebra.mapDomainRingHom_apply]
lemma st_t (j : Fin 4) : st (t j) = ti j := st_mon _ _
lemma st_ti (j : Fin 4) : st (ti j) = t j := by simp [ti, t, st_mon]

/-- Linear induction over monomials. -/
lemma lin_ind {p : R → Prop} (a : R) (h0 : p 0) (ha : ∀ a b, p a → p b → p (a+b))
    (hm : ∀ z c, p (mon z c)) : p a := by
  induction a using Finsupp.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact ha f g hf hg
  | single z c => exact hm z c

lemma st_st (a : R) : st (st a) = a := by
  refine lin_ind (p := fun a => st (st a) = a) a (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
  intro z c; rw [st_mon, st_mon, neg_neg]

/-- Coefficient at zero. -/
def tr : R →+ ℝ := Finsupp.applyAddHom (0 : Z4)
lemma tr_mon (z : Z4) (c : ℝ) : tr (mon z c) = if z = 0 then c else 0 := mon_apply _ _ _
lemma tr_smul (c : ℝ) (a : R) : tr (mon 0 c * a) = c * tr a := by
  refine lin_ind (p := fun a => tr (mon 0 c * a) = c * tr a) a (by simp)
    (fun a b ha hb => by beta_reduce at *; rw [mul_add, map_add, map_add, ha, hb]; ring) ?_
  intro z e; beta_reduce; rw [mon_mul, zero_add, tr_mon, tr_mon]; split_ifs <;> simp

lemma tr_st (a : R) : tr (st a) = tr a := by
  refine lin_ind (p := fun a => tr (st a) = tr a) a (by simp)
    (fun a b ha hb => by simp only [map_add, ha, hb]) ?_
  intro z c; rw [st_mon, tr_mon, tr_mon]; simp

/-- Pairing by coefficients. -/
lemma tr_pair (a b : R) : tr (a * st b) = a.sum fun z c => c * b z := by
  refine lin_ind (p := fun a => tr (a * st b) = a.sum fun z c => c * b z) a (by simp)
    (fun a a' ha hb => ?_) ?_
  · beta_reduce at *; rw [add_mul, map_add, ha, hb, Finsupp.sum_add_index'] <;> intros <;> ring
  · intro z c
    beta_reduce
    rw [show (mon z c).sum (fun z c => c * b z) = c * b z from Finsupp.sum_single_index (by simp)]
    refine lin_ind (p := fun b => tr (mon z c * st b) = c * b z) b (by simp)
      (fun a b ha hb => ?_) ?_
    · beta_reduce at *; rw [map_add, mul_add, map_add, ha, hb, Finsupp.add_apply]; ring
    · intro w e
      beta_reduce
      rw [st_mon, mon_mul, tr_mon, mon_apply]
      by_cases h : w = z
      · simp [h]
      · rw [if_neg, if_neg h, mul_zero]
        intro h2; exact h (by have := add_neg_eq_zero.mp h2; exact this.symm)

lemma tr_sq (a : R) : tr (a * st a) = ∑ z ∈ a.support, a z ^ 2 := by
  rw [tr_pair]; unfold Finsupp.sum; exact Finset.sum_congr rfl fun z _ => (sq _).symm
lemma tr_sq_nonneg (a : R) : 0 ≤ tr (a * st a) := by
  rw [tr_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma tr_sq_ge (a : R) : tr a ^ 2 ≤ tr (a * st a) := by
  rw [tr_sq]
  by_cases h : (0:Z4) ∈ a.support
  · exact Finset.single_le_sum (f := fun z => a z ^ 2) (fun _ _ => sq_nonneg _) h
  · have : tr a = 0 := Finsupp.notMem_support_iff.mp h
    rw [this]; simpa using Finset.sum_nonneg fun z _ => sq_nonneg (a z)

/-! ### Positive elements -/
/-- `a` is positive: `tr (a c c*) ≥ 0` for all `c`. -/
def Pos (a : R) : Prop := ∀ c, 0 ≤ tr (a * (c * st c))
lemma Pos.add {a b : R} (ha : Pos a) (hb : Pos b) : Pos (a+b) := fun c => by
  rw [add_mul, map_add]; exact add_nonneg (ha c) (hb c)
lemma Pos.sq_mul {a : R} (ha : Pos a) (d : R) : Pos (a * (d * st d)) := fun c => by
  have e : a * (d * st d) * (c * st c) = a * ((d * c) * st (d * c)) := by rw [map_mul st]; ring
  rw [e]; exact ha (d * c)
lemma Pos.one : Pos 1 := fun c => by rw [one_mul]; exact tr_sq_nonneg c
lemma Pos.zero : Pos 0 := fun c => by simp
lemma Pos.smul {a : R} (ha : Pos a) {c : ℝ} (hc : 0 ≤ c) : Pos (mon 0 c * a) := fun d => by
  rw [mul_assoc, tr_smul]; exact mul_nonneg hc (ha d)
lemma Pos.sum {ι : Type} {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, Pos (f i)) :
    Pos (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pos.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- `(1 - t_j)(1 - t_j)*`. -/
def lj (j : Fin 4) : R := (1 - t j) * st (1 - t j)
def Lam : R := ∑ j, lj j
def P : R := mon 0 (1/16) * ∑ j, (1 + t j) * st (1 + t j)

lemma lj_eq (j : Fin 4) : lj j = 2 - t j - ti j := by
  unfold lj; rw [map_sub, map_one, st_t]
  linear_combination t_ti j
lemma P_eq : P = 1 - mon 0 (1/16) * Lam := by
  have h : ∀ j, (1 + t j) * st (1 + t j) = 4 - lj j := fun j => by
    rw [lj_eq, map_add, map_one, st_t]; linear_combination t_ti j
  unfold P Lam
  simp_rw [h]
  rw [Finset.sum_sub_distrib, mul_sub]
  congr 1
  have : (∑ _j : Fin 4, (4:R)) = mon 0 16 := by
    have h16 : (mon 0 16 : R) = ((16:ℕ) : R) := by
      rw [← nsmul_one, one_eq]; simp [mon]
    rw [h16]; simp; norm_num
  rw [this, mon_mul, one_eq]; norm_num

/-- Approximate Green function. -/
def Gr (n : ℕ) : R := mon 0 (1/16) * ∑ k ∈ range n, P ^ k
lemma Gr_Lam (n : ℕ) : Gr n * Lam = 1 - P ^ n := by
  have h := geom_sum_mul_neg P n
  have h2 : 1 - P = mon 0 (1/16) * Lam := by rw [P_eq]; ring
  rw [h2] at h
  unfold Gr; rw [← h]; ring

lemma P_mul_pos {a : R} (ha : Pos a) : Pos (P * a) := by
  unfold P
  rw [mul_assoc]
  refine Pos.smul ?_ (by norm_num)
  rw [Finset.sum_mul]
  refine Pos.sum fun j _ => ?_
  have := ha.sq_mul (1 + t j)
  rwa [mul_comm] at this
lemma P_pow_pos (n : ℕ) : Pos (P ^ n) := by
  induction n with
  | zero => simpa using Pos.one
  | succ n ih => rw [pow_succ']; exact P_mul_pos ih
lemma Gr_pos (n : ℕ) : Pos (Gr n) := (Pos.sum fun k _ => P_pow_pos k).smul (by norm_num)

lemma st_lj (j : Fin 4) : st (lj j) = lj j := by
  unfold lj; rw [map_mul, st_st, mul_comm]
lemma st_Lam : st Lam = Lam := by unfold Lam; rw [map_sum]; simp_rw [st_lj]
lemma st_P : st P = P := by
  rw [P_eq, map_sub, map_one, map_mul, st_Lam, st_mon, neg_zero]
lemma st_Gr (n : ℕ) : st (Gr n) = Gr n := by
  unfold Gr; rw [map_mul, st_mon, neg_zero, map_sum]; simp_rw [map_pow, st_P]

/-- One time step changes the energy by at most the local norm. -/
lemma step_loss (n : ℕ) (w : R) :
    tr (Gr n * (((1 - t 0) * w) * st ((1 - t 0) * w))) ≤ tr (w * st w) := by
  have h1 : tr (Gr n * Lam * (w * st w)) ≤ tr (w * st w) := by
    rw [Gr_Lam, sub_mul, one_mul, map_sub]
    linarith [P_pow_pos n w]
  refine le_trans ?_ h1
  have h2 : Gr n * Lam * (w * st w) = ∑ j, Gr n * (((1 - t j) * w) * st ((1 - t j) * w)) := by
    unfold Lam lj
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  rw [h2, map_sum]
  exact Finset.single_le_sum
    (f := fun j => tr (Gr n * (((1 - t j) * w) * st ((1 - t j) * w))))
    (fun j _ => Gr_pos n _) (Finset.mem_univ 0)

/-- Variational lower bound for the energy. -/
lemma energy_lower (n : ℕ) (w ζ : R) : 2 * (tr (w * st ζ) - tr (P ^ n * (w * st ζ)))
    - tr (Lam * (ζ * st ζ)) ≤ tr (Gr n * (w * st w)) := by
  have h1 := Gr_pos n (w - Lam * ζ)
  have h2 : Gr n * ((w - Lam * ζ) * st (w - Lam * ζ)) = Gr n * (w * st w)
      - (Gr n * Lam * (w * st ζ) + Gr n * Lam * (ζ * st w)) + Gr n * Lam * (Lam * (ζ * st ζ)) := by
    rw [map_sub, map_mul, st_Lam]; ring
  rw [h2, Gr_Lam, map_add, map_sub, map_add] at h1
  have h3 : tr ((1 - P^n) * (ζ * st w)) = tr ((1 - P^n) * (w * st ζ)) := by
    rw [← tr_st, map_mul st, map_mul st, st_st, map_sub, map_one, map_pow, st_P, mul_comm (st ζ)]
  have h4 : 0 ≤ tr (P ^ n * (Lam * (ζ * st ζ))) := by
    unfold Lam lj
    rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    have := P_pow_pos n ((1 - t j) * ζ)
    convert this using 2; rw [map_mul st]; ring
  rw [h3] at h1
  simp only [sub_mul, one_mul, map_sub] at h1
  linarith

/-! ### The `ℓ¹` norm -/
def n1 (a : R) : ℝ := a.sum fun _ c => |c|
lemma n1_eq {s : Finset Z4} {a : R} (h : a.support ⊆ s) : n1 a = ∑ z ∈ s, |a z| :=
  Finsupp.sum_of_support_subset _ h _ (by simp)
lemma n1_nonneg (a : R) : 0 ≤ n1 a := Finset.sum_nonneg fun _ _ => abs_nonneg _
lemma n1_mon (z : Z4) (c : ℝ) : n1 (mon z c) = |c| := Finsupp.sum_single_index (by simp)
lemma n1_zero : n1 0 = 0 := Finsupp.sum_zero_index
lemma n1_add (a b : R) : n1 (a+b) ≤ n1 a + n1 b := by
  classical
  have h1 : a.support ⊆ a.support ∪ b.support := Finset.subset_union_left
  have h2 : b.support ⊆ a.support ∪ b.support := Finset.subset_union_right
  rw [n1_eq h1, n1_eq h2, n1_eq (Finsupp.support_add : (a+b).support ⊆ _), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun z _ => by rw [Finsupp.add_apply]; exact abs_add_le _ _
lemma n1_neg (a : R) : n1 (-a) = n1 a := by
  unfold n1 Finsupp.sum; rw [Finsupp.support_neg]; simp
lemma n1_sum {ι : Type} (s : Finset ι) (f : ι → R) : n1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, n1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [n1_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (n1_add _ _).trans (by linarith)
lemma expand (a : R) : a = ∑ z ∈ a.support, mon z (a z) := (Finsupp.sum_single a).symm
lemma n1_mul (a b : R) : n1 (a * b) ≤ n1 a * n1 b := by
  conv_lhs => rw [expand a, expand b, Finset.sum_mul_sum]
  refine (n1_sum _ _).trans ?_
  refine (Finset.sum_le_sum fun z _ => n1_sum _ _).trans (le_of_eq ?_)
  simp_rw [mon_mul, n1_mon, abs_mul]
  exact (Finset.sum_mul_sum _ _ _ _).symm
lemma n1_pow (a : R) (n : ℕ) : n1 (a ^ n) ≤ n1 a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_eq, n1_mon]; simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (n1_mul _ _).trans (mul_le_mul_of_nonneg_right ih (n1_nonneg _))
lemma tr_le_n1 (a : R) : |tr a| ≤ n1 a := by
  by_cases h : (0:Z4) ∈ a.support
  · exact Finset.single_le_sum (f := fun z => |a z|) (fun _ _ => abs_nonneg _) h
  · have : tr a = 0 := Finsupp.notMem_support_iff.mp h
    rw [this, abs_zero]; exact n1_nonneg a

/-! ### The walk forgets a unit shift -/
/-- `1 + t + ⋯ + t^{k-1}` in direction `j`. -/
def geo (j : Fin 4) (k : ℕ) : R := ∑ i ∈ range k, t j ^ i
lemma geo_mul (j : Fin 4) (k : ℕ) : geo j k * (1 - t j) = 1 - t j ^ k := geom_sum_mul_neg _ _
lemma t_pow (j : Fin 4) (k : ℕ) : t j ^ k = mon (k • ee j) 1 := by
  induction k with
  | zero => simp [one_eq]
  | succ k ih => rw [pow_succ, ih, t, mon_mul, succ_nsmul, one_mul]
lemma n1_t_pow (j : Fin 4) (k : ℕ) : n1 (t j ^ k) = 1 := by rw [t_pow, n1_mon, abs_one]
lemma n1_one : n1 1 = 1 := by rw [one_eq, n1_mon, abs_one]
lemma n1_sub (a b : R) : n1 (a - b) ≤ n1 a + n1 b := by
  rw [sub_eq_add_neg]; exact (n1_add _ _).trans (by rw [n1_neg])
lemma n1_geo (j : Fin 4) (k : ℕ) : n1 (geo j k) ≤ k := by
  refine (n1_sum _ _).trans (le_of_eq ?_)
  simp [n1_t_pow]

/-- The part of the walk that does not move by `1` or `t j`. -/
def Crest (j : Fin 4) : R := P - mon 0 (1/16) * (1 + t j)
lemma st_n1 (a : R) : n1 (st a) ≤ n1 a := by
  conv_lhs => rw [expand a, map_sum]
  refine (n1_sum _ _).trans (le_of_eq ?_)
  simp_rw [st_mon, n1_mon]; rfl
lemma n1_Crest (j : Fin 4) : n1 (Crest j) ≤ 14/16 := by
  have hsq : ∀ k, (1 + t k) * st (1 + t k) = (1 + t k) + (1 + ti k) := fun k => by
    rw [map_add, map_one, st_t]; linear_combination t_ti k
  have e : Crest j = mon 0 (1/16) * ((1 + ti j) + ∑ k ∈ univ.erase j, ((1 + t k) + (1 + ti k))) := by
    unfold Crest P
    simp_rw [hsq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring
  have ht : ∀ k, n1 (1 + t k) ≤ 2 := fun k => (n1_add _ _).trans (by
    rw [n1_one, show n1 (t k) = 1 by simp [t, n1_mon]]; norm_num)
  have hti : ∀ k, n1 (1 + ti k) ≤ 2 := fun k => (n1_add _ _).trans (by
    rw [n1_one, show n1 (ti k) = 1 by simp [ti, n1_mon]]; norm_num)
  have hs : n1 (∑ k ∈ univ.erase j, ((1 + t k) + (1 + ti k))) ≤ 12 := by
    refine (n1_sum _ _).trans ((Finset.sum_le_sum fun k _ =>
      (n1_add _ _).trans (add_le_add (ht k) (hti k))).trans ?_)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
    norm_num
  rw [e]
  refine (n1_mul _ _).trans ?_
  rw [n1_mon]
  have := (n1_add (1 + ti j) (∑ k ∈ univ.erase j, ((1 + t k) + (1 + ti k)))).trans
    (add_le_add (hti j) hs)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/16)]
  linarith

lemma P_split (j : Fin 4) : P = mon 0 (1/16) * (1 + t j) + Crest j := by unfold Crest; ring
lemma n1_P : n1 P ≤ 1 := by
  rw [P_split 0]
  refine (n1_add _ _).trans ?_
  have h1 : n1 (mon 0 (1/16) * (1 + t 0)) ≤ 1/16 * 2 := by
    refine (n1_mul _ _).trans ?_
    rw [n1_mon, abs_of_pos (by norm_num : (0:ℝ) < 1/16)]
    refine mul_le_mul_of_nonneg_left ((n1_add _ _).trans ?_) (by norm_num)
    rw [n1_one, show n1 (t 0) = 1 by simp [t, n1_mon]]; norm_num
  linarith [n1_Crest 0]

/-- `P^k` contains a uniform multiple of `1 + t + ⋯ + t^k`. -/
lemma P_pow_geo (j : Fin 4) (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ r : R,
    P ^ k = mon 0 c * geo j (k+1) + r ∧ n1 r ≤ 1 - c * (k+1) := by
  induction k with
  | zero => exact ⟨1, one_pos, 0, by rw [← one_eq]; simp [geo], by simp [n1_zero]⟩
  | succ k ih =>
    obtain ⟨c, hc, r, hP, hr⟩ := ih
    refine ⟨c/16, by positivity,
      mon 0 (c/16) * (t j * geo j k) + mon 0 c * (Crest j * geo j (k+1)) + P * r, ?_, ?_⟩
    · have h1 : (1 + t j) * geo j (k+1) = geo j (k+2) + t j * geo j k := by
        have a1 : geo j (k+2) = geo j (k+1) + t j ^ (k+1) := Finset.sum_range_succ _ _
        have a2 : geo j (k+1) = t j * geo j k + 1 := by
          unfold geo; rw [Finset.sum_range_succ', Finset.mul_sum]; simp [pow_succ']
        have a3 : geo j (k+1) = geo j k + t j ^ k := Finset.sum_range_succ _ _
        rw [a1, pow_succ']
        linear_combination (t j) * a3 
      have h2 : (mon 0 (c/16) : R) = mon 0 (1/16) * mon 0 c := by
        rw [mon_mul, add_zero]; congr 1; ring
      rw [pow_succ', hP]
      nth_rewrite 1 [P_split j]
      rw [h2]
      have h3 : P * r = (mon 0 (1/16) * (1 + t j) + Crest j) * r := by rw [← P_split]
      rw [h3]
      linear_combination mon 0 (1/16) * mon 0 c * h1
    · have b1 : n1 (mon 0 (c/16) * (t j * geo j k)) ≤ c/16 * k := by
        refine (n1_mul _ _).trans ?_
        rw [n1_mon, abs_of_pos (by positivity)]
        refine mul_le_mul_of_nonneg_left ((n1_mul _ _).trans ?_) (by positivity)
        rw [show n1 (t j) = 1 by simp [t, n1_mon], one_mul]; exact n1_geo j k
      have b2 : n1 (mon 0 c * (Crest j * geo j (k+1))) ≤ c * (14/16 * (k+1)) := by
        refine (n1_mul _ _).trans ?_
        rw [n1_mon, abs_of_pos hc]
        refine mul_le_mul_of_nonneg_left ((n1_mul _ _).trans ?_) hc.le
        have := n1_geo j (k+1); push_cast at this
        exact mul_le_mul (n1_Crest j) this (n1_nonneg _) (by norm_num)
      have b3 : n1 (P * r) ≤ 1 - c * (k+1) := (n1_mul _ _).trans (by
        nlinarith [n1_P, n1_nonneg r, n1_nonneg P])
      have := (n1_add _ _).trans (add_le_add ((n1_add _ _).trans (add_le_add b1 b2)) b3)
      refine this.trans (le_of_eq ?_)
      push_cast; ring

/-- **The walk forgets a unit shift.** -/
theorem walk_forgets (j : Fin 4) : Tendsto (fun n => n1 (P ^ n * (1 - t j))) atTop (𝓝 0) := by
  set f : ℕ → ℝ := fun n => n1 (P ^ n * (1 - t j)) with hf
  have hanti : Antitone f := antitone_nat_of_succ_le fun n => by
    simp only [hf]; rw [pow_succ', mul_assoc]
    refine (n1_mul _ _).trans ?_
    nlinarith [n1_P, n1_nonneg (P ^ n * (1 - t j))]
  have hbd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨n, rfl⟩; exact n1_nonneg _⟩
  have hl := tendsto_atTop_ciInf hanti hbd
  set d := ⨅ n, f n
  have hd0 : 0 ≤ d := le_ciInf fun n => n1_nonneg _
  have hk : ∀ k : ℕ, ((k:ℝ)+1) * d ≤ 2 := by
    intro k
    obtain ⟨c, hc, r, hP, hr⟩ := P_pow_geo j k
    have h1 : ∀ n, f (n+k) ≤ c * 2 + (1 - c * (k+1)) * f n := by
      intro n
      have e : P ^ (n+k) * (1 - t j) = mon 0 c * (P ^ n * (1 - t j ^ (k+1)))
          + r * (P ^ n * (1 - t j)) := by
        rw [pow_add, hP, ← geo_mul]; ring
      simp only [hf]; rw [e]
      refine (n1_add _ _).trans (add_le_add ?_ ?_)
      · refine (n1_mul _ _).trans ?_
        rw [n1_mon, abs_of_pos hc]
        refine mul_le_mul_of_nonneg_left ((n1_mul _ _).trans ?_) hc.le
        have a1 : n1 (P ^ n) ≤ 1 := (n1_pow _ _).trans (pow_le_one₀ (n1_nonneg _) n1_P)
        have a2 : n1 (1 - t j ^ (k+1)) ≤ 2 := (n1_sub _ _).trans (by
          rw [n1_one, n1_t_pow]; norm_num)
        nlinarith [n1_nonneg (P^n), n1_nonneg (1 - t j ^ (k+1))]
      · exact (n1_mul _ _).trans (mul_le_mul_of_nonneg_right hr (n1_nonneg _))
    have h2 : d ≤ c * 2 + (1 - c * (k+1)) * d :=
      le_of_tendsto_of_tendsto' ((tendsto_add_atTop_iff_nat k).mpr hl)
        ((hl.const_mul _).const_add _) h1
    have h3 : c * (((k:ℝ)+1) * d) ≤ c * 2 := by linarith
    exact le_of_mul_le_mul_left h3 hc
  have : d = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) hd0
    obtain ⟨k, hk1⟩ := exists_nat_gt (2/ε)
    have h1 := hk k
    rw [div_lt_iff₀ hε] at hk1
    by_contra hcon
    push_neg at hcon
    nlinarith
  rw [this] at hl; exact hl

/-! ### Product sources -/
abbrev R1 := AddMonoidAlgebra ℝ ℤ
def m1 (n : ℤ) (c : ℝ) : R1 := AddMonoidAlgebra.single n c
lemma m1_mul (n k : ℤ) (c e : ℝ) : m1 n c * m1 k e = m1 (n+k) (c*e) :=
  AddMonoidAlgebra.single_mul_single _ _ _ _
def tr1 : R1 →+ ℝ := Finsupp.applyAddHom (0:ℤ)
lemma tr1_m (n : ℤ) (c : ℝ) : tr1 (m1 n c) = if n = 0 then c else 0 := Finsupp.single_apply
/-- One-variable polynomials in direction `j`. -/
def ph (j : Fin 4) : R1 →+* R := AddMonoidAlgebra.mapDomainRingHom ℝ (AddMonoidHom.single (fun _ => ℤ) j)
lemma ph_m (j : Fin 4) (n : ℤ) (c : ℝ) : ph j (m1 n c) = mon (Pi.single j n) c := by
  simp [ph, m1, mon, AddMonoidAlgebra.mapDomainRingHom_apply]
def st1 : R1 →+* R1 := AddMonoidAlgebra.mapDomainRingHom ℝ (-(AddMonoidHom.id ℤ))
lemma st1_m (n : ℤ) (c : ℝ) : st1 (m1 n c) = m1 (-n) c := by
  simp [st1, m1, AddMonoidAlgebra.mapDomainRingHom_apply]
lemma lin1 {p : R1 → Prop} (a : R1) (h0 : p 0) (ha : ∀ a b, p a → p b → p (a+b))
    (hm : ∀ z c, p (m1 z c)) : p a := by
  induction a using Finsupp.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact ha f g hf hg
  | single z c => exact hm z c
lemma st_ph (j : Fin 4) (a : R1) : st (ph j a) = ph j (st1 a) := by
  refine lin1 (p := fun a => st (ph j a) = ph j (st1 a)) a (by simp)
    (fun a b ha hb => by beta_reduce at *; simp only [map_add, ha, hb]) (fun z c => ?_)
  beta_reduce; rw [ph_m, st_mon, st1_m, ph_m, Pi.single_neg]

/-- Products over the four directions. -/
def pr (a b c d : R1) : R := ph 0 a * ph 1 b * ph 2 c * ph 3 d
lemma pr_mul (a b c d a' b' c' d' : R1) :
    pr a b c d * pr a' b' c' d' = pr (a*a') (b*b') (c*c') (d*d') := by
  unfold pr; simp only [map_mul]; ring
lemma st_pr (a b c d : R1) : st (pr a b c d) = pr (st1 a) (st1 b) (st1 c) (st1 d) := by
  unfold pr; simp only [map_mul, st_ph]
lemma tr_pr (a b c d : R1) : tr (pr a b c d) = tr1 a * tr1 b * tr1 c * tr1 d := by
  refine lin1 (p := fun a => tr (pr a b c d) = tr1 a * tr1 b * tr1 c * tr1 d) a (by simp [pr])
    (fun a a' ha hb => by
      beta_reduce at *; unfold pr at *; simp only [map_add, add_mul, ha, hb]) (fun z1 c1 => ?_)
  refine lin1 (p := fun b => tr (pr (m1 z1 c1) b c d) = tr1 (m1 z1 c1) * tr1 b * tr1 c * tr1 d) b
    (by simp [pr]) (fun a a' ha hb => by
      beta_reduce at *; unfold pr at *; simp only [map_add, add_mul, mul_add, ha, hb])
    (fun z2 c2 => ?_)
  refine lin1 (p := fun c => tr (pr (m1 z1 c1) (m1 z2 c2) c d)
      = tr1 (m1 z1 c1) * tr1 (m1 z2 c2) * tr1 c * tr1 d) c
    (by simp [pr]) (fun a a' ha hb => by
      beta_reduce at *; unfold pr at *; simp only [map_add, add_mul, mul_add, ha, hb])
    (fun z3 c3 => ?_)
  refine lin1 (p := fun d => tr (pr (m1 z1 c1) (m1 z2 c2) (m1 z3 c3) d)
      = tr1 (m1 z1 c1) * tr1 (m1 z2 c2) * tr1 (m1 z3 c3) * tr1 d) d
    (by simp [pr]) (fun a a' ha hb => by
      beta_reduce at *; unfold pr at *; simp only [map_add, add_mul, mul_add, ha, hb])
    (fun z4 c4 => ?_)
  beta_reduce; unfold pr
  simp only [ph_m, mon_mul, tr_mon, tr1_m]
  have e : (Pi.single 0 z1 + Pi.single 1 z2 + Pi.single 2 z3 + Pi.single 3 z4 : Z4) = 0
      ↔ z1 = 0 ∧ z2 = 0 ∧ z3 = 0 ∧ z4 = 0 := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using congrFun h 0
      · simpa using congrFun h 1
      · simpa using congrFun h 2
      · simpa using congrFun h 3
    · rintro ⟨rfl, rfl, rfl, rfl⟩; simp
  rw [if_congr e rfl rfl]
  by_cases h1 : z1 = 0 <;> by_cases h2 : z2 = 0 <;> by_cases h3 : z3 = 0 <;> by_cases h4 : z4 = 0 <;>
    simp only [h1, h2, h3, h4, and_true, and_false, if_true, if_false, mul_zero, zero_mul]

/-! ### Squares of blocks -/
def u1 : R1 := 1 - m1 1 1
def gg (k : ℕ) : R1 := ∑ i ∈ range k, m1 (i:ℤ) 1
def bb (k : ℕ) : R1 := gg k * st1 (gg k)
lemma one1 : (1 : R1) = m1 0 1 := rfl
lemma st1_st1 (a : R1) : st1 (st1 a) = a := by
  refine lin1 (p := fun a => st1 (st1 a) = a) a (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
  intro z c; beta_reduce; rw [st1_m, st1_m, neg_neg]
lemma st1_bb (k : ℕ) : st1 (bb k) = bb k := by unfold bb; rw [map_mul, st1_st1, mul_comm]
lemma u1_gg (k : ℕ) : u1 * gg k = 1 - m1 k 1 := by
  unfold u1 gg
  induction k with
  | zero => simp [one1]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, m1_mul]
    push_cast; rw [add_comm (1:ℤ)]; norm_num
lemma ph_one (j : Fin 4) : ph j 1 = 1 := map_one _
lemma tr1_sq_ge (a : R1) : tr1 a ^ 2 ≤ tr1 (a * st1 a) := by
  have h := tr_sq_ge (pr a 1 1 1)
  rw [st_pr, pr_mul, tr_pr, tr_pr] at h
  have h1 : tr1 (1 * st1 1) = 1 := by rw [map_one, one_mul, one1, tr1_m, if_pos rfl]
  have h2 : tr1 1 = 1 := by rw [one1, tr1_m, if_pos rfl]
  rw [h1, h2] at h; simpa using h
lemma bb_eq (k : ℕ) : bb k = ∑ i ∈ range k, ∑ j ∈ range k, m1 ((i:ℤ) - j) 1 := by
  unfold bb gg; rw [map_sum, Finset.sum_mul_sum]
  simp_rw [st1_m, m1_mul, one_mul, ← sub_eq_add_neg]
lemma tr1_shift (k : ℕ) (s : ℤ) : tr1 (m1 s 1 * bb k)
    = ∑ i ∈ range k, ∑ j ∈ range k, if s + ((i:ℤ) - j) = 0 then (1:ℝ) else 0 := by
  rw [bb_eq, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [m1_mul, tr1_m, one_mul]
lemma tr1_bb (k : ℕ) : tr1 (bb k) = k := by
  have h := tr1_shift k 0
  rw [← one1, one_mul] at h
  rw [h]
  have : ∀ i ∈ range k, (∑ j ∈ range k, if (0:ℤ) + ((i:ℤ) - j) = 0 then (1:ℝ) else 0) = 1 := by
    intro i hi
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => if_neg (by omega)), if_pos (by omega)]
  rw [Finset.sum_congr rfl this]; simp
lemma tr1_bb_far (k : ℕ) (s : ℤ) (hs : (k:ℤ) ≤ |s|) (hk : 0 < k) : tr1 (m1 s 1 * bb k) = 0 := by
  rw [tr1_shift]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => if_neg fun h => ?_
  rw [Finset.mem_range] at hi hj
  have : s = (j:ℤ) - i := by omega
  rw [this] at hs
  have := abs_lt.mpr ⟨(by omega : -(k:ℤ) < (j:ℤ) - i), (by omega : (j:ℤ) - i < k)⟩
  omega
/-- `(1-t)(1-t)*` in one variable. -/
def l1 : R1 := u1 * st1 u1
lemma l1_bb (k : ℕ) : l1 * bb k = 2 - m1 k 1 - m1 (-(k:ℤ)) 1 := by
  have h : l1 * bb k = (u1 * gg k) * st1 (u1 * gg k) := by unfold l1 bb; rw [map_mul]; ring
  rw [h, u1_gg, map_sub, map_one, st1_m]
  have : m1 (k:ℤ) 1 * m1 (-(k:ℤ)) 1 = 1 := by rw [m1_mul, add_neg_cancel, one_mul, one1]
  linear_combination this
def q0 (k : ℕ) : ℝ := tr1 (bb k * bb k)
lemma q0_ge (k : ℕ) : (k:ℝ) ^ 2 ≤ q0 k := by
  have := tr1_sq_ge (bb k)
  rwa [st1_bb, tr1_bb] at this
lemma q1_eq (k : ℕ) (hk : 0 < k) : tr1 (l1 * (bb k * bb k)) = 2 * k := by
  rw [← mul_assoc, l1_bb, sub_mul, sub_mul, map_sub, map_sub, tr1_bb_far k _ (by simp) hk,
    tr1_bb_far k _ (by simp) hk, two_mul, map_add, tr1_bb]; ring
lemma q2_eq (k : ℕ) (hk : 0 < k) : tr1 (l1 * (l1 * (bb k * bb k))) = 6 := by
  have h : l1 * (l1 * (bb k * bb k)) = (l1 * bb k) * (l1 * bb k) := by ring
  have e : (2 : R1) = m1 0 2 := by
    rw [show (2:R1) = 1 + 1 by norm_num, one1]; simp only [m1]
    rw [← AddMonoidAlgebra.single_add]; norm_num
  rw [h, l1_bb, e]
  simp only [sub_mul, mul_sub, m1_mul, map_sub, tr1_m]
  have a1 : (k:ℤ) + k ≠ 0 := by omega
  have a2 : -(k:ℤ) + -k ≠ 0 := by omega
  simp [hk.ne', a1, a2]; norm_num

/-! ### The source -/
/-- Current of a magnetic source `g` in the `12` plane. -/
def cur (g : R) : Fin 4 → R := ![0, (1 - t 2) * g, -((1 - t 1) * g), 0]
lemma cur_div (g : R) : ∑ i, (1 - t i) * cur g i = 0 := by
  simp [cur, Fin.sum_univ_four]; ring
/-- Local norm, energy, and one-step shifted energy. -/
def nrm (g : R) : ℝ := ∑ i, tr (cur g i * st (cur g i))
def enA (g : R) (n : ℕ) : ℝ := ∑ i, tr (Gr n * (cur g i * st (cur g i)))
def enB (g : R) (n : ℕ) : ℝ := ∑ i, tr (Gr n * (cur g i * st (t 0 * cur g i)))

lemma Gr_symm (n : ℕ) (a b : R) : tr (Gr n * (a * st b)) = tr (Gr n * (b * st a)) := by
  rw [← tr_st, map_mul st, map_mul st, st_st, st_Gr, mul_comm (st a)]

lemma enB_ge (g : R) (n : ℕ) : enA g n - nrm g / 2 ≤ enB g n := by
  have h : ∀ i, tr (Gr n * (cur g i * st (cur g i))) - tr (cur g i * st (cur g i)) / 2
      ≤ tr (Gr n * (cur g i * st (t 0 * cur g i))) := by
    intro i
    set w := cur g i
    have h1 := step_loss n w
    have h2 : Gr n * (((1 - t 0) * w) * st ((1 - t 0) * w)) = Gr n * (w * st w)
        - Gr n * (w * st (t 0 * w)) - Gr n * ((t 0 * w) * st w) + Gr n * (w * st w) := by
      rw [map_mul st, map_mul st, map_sub, map_one, st_t]
      linear_combination Gr n * w * st w * t_ti 0
    rw [h2, map_add, map_sub, map_sub, Gr_symm n (t 0 * w) w] at h1
    linarith
  unfold enA enB nrm
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  simp only [div_eq_mul_inv, Finset.sum_sub_distrib, ← Finset.sum_mul] at this ⊢
  exact this

lemma enA_le (g : R) (n : ℕ) : enA g n ≤ tr (g * st g) := by
  have h1 : tr (Gr n * Lam * (g * st g)) ≤ tr (g * st g) := by
    rw [Gr_Lam, sub_mul, one_mul, map_sub]; linarith [P_pow_pos n g]
  refine le_trans ?_ h1
  have h2 : Gr n * Lam * (g * st g) = ∑ j, Gr n * (((1 - t j) * g) * st ((1 - t j) * g)) := by
    unfold Lam lj
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  rw [h2, map_sum]
  unfold enA
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  have hp : ∀ j, 0 ≤ tr (Gr n * (((1 - t j) * g) * st ((1 - t j) * g))) := fun j => Gr_pos n _
  have e2 : tr (Gr n * (cur g 2 * st (cur g 2)))
      = tr (Gr n * (((1 - t 1) * g) * st ((1 - t 1) * g))) := by
    simp only [cur, Matrix.cons_val, map_neg, neg_mul_neg]
  have e0 : tr (Gr n * (cur g 0 * st (cur g 0))) = 0 := by simp [cur]
  have e3 : tr (Gr n * (cur g 3 * st (cur g 3))) = 0 := by simp [cur]
  have e1 : tr (Gr n * (cur g 1 * st (cur g 1)))
      = tr (Gr n * (((1 - t 2) * g) * st ((1 - t 2) * g))) := rfl
  rw [e0, e1, e2, e3]
  linarith [hp 0, hp 3]

lemma ph_u1 (j : Fin 4) : ph j u1 = 1 - t j := by
  unfold u1; rw [map_sub, map_one, ph_m]; rfl

/-- Energy of a product current `pr 1 a b c` is large when its spatial derivatives are small. -/
lemma product_energy (x : Fin 3 → R1) (S : ℕ) (hS : 0 < S)
    (w : R) (hw : w = pr 1 (x 0) (x 1) (x 2))
    (hder : q0 S * (tr (lj 1 * (w * st w)) + tr (lj 2 * (w * st w)) + tr (lj 3 * (w * st w)))
      ≤ S * tr (w * st w))
    (hforget : Tendsto (fun n => n1 (P ^ n * w)) atTop (𝓝 0)) (hW : 0 < tr (w * st w)) :
    ∀ᶠ n in atTop, (S/4 : ℝ) * tr (w * st w) ≤ tr (Gr n * (w * st w)) := by
  set W := tr (w * st w) with hWd
  obtain ⟨e, hed⟩ : ∃ e : R1, e = m1 0 (1/3) * bb S := ⟨_, rfl⟩
  have hme : ∀ a : R1, tr1 (m1 0 (1/3) * a) = 1/3 * tr1 a := fun a => by
    refine lin1 (p := fun a => tr1 (m1 0 (1/3) * a) = 1/3 * tr1 a) a (by simp)
      (fun a b ha hb => by beta_reduce at *; rw [mul_add, map_add, map_add, ha, hb]; ring) ?_
    intro z c; beta_reduce; rw [m1_mul, zero_add, tr1_m, tr1_m]; split_ifs <;> simp
  have hse : st1 e = e := by rw [hed, map_mul, st1_m, st1_bb, neg_zero]
  let ζ : R := ph 0 e * w
  have fac : ∀ a : R1, ∀ (x' : Fin 3 → R1), tr (ph 0 a * pr 1 (x' 0) (x' 1) (x' 2))
      = tr1 a * tr (pr 1 (x' 0) (x' 1) (x' 2)) := by
    intro a x'
    have : ph 0 a * pr 1 (x' 0) (x' 1) (x' 2) = pr a (x' 0) (x' 1) (x' 2) := by
      unfold pr; rw [map_one]; ring
    rw [this, tr_pr, tr_pr, one1, tr1_m, if_pos rfl]; ring
  have hww : w * st w = pr 1 (x 0 * st1 (x 0)) (x 1 * st1 (x 1)) (x 2 * st1 (x 2)) := by
    rw [hw, st_pr, pr_mul, map_one, one_mul]
  have hljp : ∀ j, lj j = ph j l1 := fun j => by
    unfold lj l1; rw [map_mul, ph_u1, ← ph_u1, st_ph]
  have f0 : ∀ a : R1, tr (ph 0 a * (w * st w)) = tr1 a * W := fun a => by
    rw [hWd, hww]
    exact fac a ![x 0 * st1 (x 0), x 1 * st1 (x 1), x 2 * st1 (x 2)]
  have f1 : ∀ a : R1, tr (ph 0 a * (lj 1 * (w * st w))) = tr1 a * tr (lj 1 * (w * st w)) := by
    intro a
    have : lj 1 * (w * st w) = pr 1 (l1 * (x 0 * st1 (x 0))) (x 1 * st1 (x 1)) (x 2 * st1 (x 2)) := by
      rw [hww, hljp]; unfold pr; rw [map_mul (ph 1) l1]; ring
    rw [this]
    exact fac a ![l1 * (x 0 * st1 (x 0)), x 1 * st1 (x 1), x 2 * st1 (x 2)]
  have f2 : ∀ a : R1, tr (ph 0 a * (lj 2 * (w * st w))) = tr1 a * tr (lj 2 * (w * st w)) := by
    intro a
    have : lj 2 * (w * st w) = pr 1 (x 0 * st1 (x 0)) (l1 * (x 1 * st1 (x 1))) (x 2 * st1 (x 2)) := by
      rw [hww, hljp]; unfold pr; rw [map_mul (ph 2) l1]; ring
    rw [this]
    exact fac a ![x 0 * st1 (x 0), l1 * (x 1 * st1 (x 1)), x 2 * st1 (x 2)]
  have f3 : ∀ a : R1, tr (ph 0 a * (lj 3 * (w * st w))) = tr1 a * tr (lj 3 * (w * st w)) := by
    intro a
    have : lj 3 * (w * st w) = pr 1 (x 0 * st1 (x 0)) (x 1 * st1 (x 1)) (l1 * (x 2 * st1 (x 2))) := by
      rw [hww, hljp]; unfold pr; rw [map_mul (ph 3) l1]; ring
    rw [this]
    exact fac a ![x 0 * st1 (x 0), x 1 * st1 (x 1), l1 * (x 2 * st1 (x 2))]
  have hzz : ζ * st ζ = ph 0 (e * e) * (w * st w) := by
    change (ph 0 e * w) * st (ph 0 e * w) = _
    rw [map_mul st, st_ph, hse, map_mul (ph 0)]; generalize ph 0 e = E; ring
  have hee : e * e = m1 0 (1/3) * (m1 0 (1/3) * (bb S * bb S)) := by rw [hed]; ring
  have t1 : tr (w * st ζ) = 1/3 * S * W := by
    have : w * st ζ = ph 0 e * (w * st w) := by 
      change w * st (ph 0 e * w) = _
      rw [map_mul st, st_ph, hse]; generalize ph 0 e = E; ring
    rw [this, f0, hed, hme, tr1_bb]
  have t2 : tr (Lam * (ζ * st ζ)) ≤ 1/3 * S * W := by
    have h0 : tr (lj 0 * (ζ * st ζ)) = 1/9 * (2 * S) * W := by
      have : lj 0 * (ζ * st ζ) = ph 0 (l1 * (e * e)) * (w * st w) := by
        rw [hzz, hljp, map_mul (ph 0) l1]; ring
      have h2 : l1 * (e * e) = m1 0 (1/3) * (m1 0 (1/3) * (l1 * (bb S * bb S))) := by rw [hee]; ring
      rw [this, f0, h2, hme, hme, q1_eq S hS]; ring
    have he2 : tr1 (e * e) = 1/9 * q0 S := by rw [hee, hme, hme]; unfold q0; ring
    have hj : ∀ j, lj j * (ζ * st ζ) = ph 0 (e*e) * (lj j * (w * st w)) := fun j => by rw [hzz]; ring
    unfold Lam
    rw [Finset.sum_mul, map_sum, Fin.sum_univ_four, h0, hj 1, hj 2, hj 3, f1, f2, f3, he2]
    linarith
  have hlim : Tendsto (fun n => tr (P ^ n * (w * st ζ))) atTop (𝓝 0) := by
    have hb : ∀ n, |tr (P ^ n * (w * st ζ))| ≤ n1 (P ^ n * w) * n1 (st ζ) := fun n => by
      rw [← mul_assoc]; exact (tr_le_n1 _).trans (n1_mul _ _)
    refine squeeze_zero_norm hb ?_
    simpa using hforget.mul_const (n1 (st ζ))
  have hSW : 0 < (S:ℝ) * W := mul_pos (by exact_mod_cast hS) hW
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < (S:ℝ) * W / 24))] with n hn
  have := energy_lower n w ζ
  rw [t1] at this
  linarith

set_option maxHeartbeats 1600000 in
/-- **Slowly varying source.** Its energy exceeds its local norm by any factor. -/
theorem source (K : ℕ) (hK : 0 < K) : ∃ g : R, (∀ z ∈ g.support, z 0 = 0) ∧
    Tendsto (fun n => n1 (P ^ n * g)) atTop (𝓝 0) ∧ 0 < nrm g ∧
    ∀ᶠ n in atTop, (K:ℝ) * nrm g ≤ enA g n := by
  set S := 4 * K with hSd
  have hS : 0 < S := by omega
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * q0 S)
  have hq0S : 0 < q0 S := lt_of_lt_of_le (by positivity) (q0_ge S)
  have hN0 : 0 < N := by
    have : (0:ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  set b := bb N
  set g : R := pr 1 b b (u1 * b) with hg
  have hstb : st1 b = b := st1_bb N
  have hsu : ∀ a : R1, (u1 * a) * st1 (u1 * a) = l1 * (a * st1 a) := fun a => by
    unfold l1; rw [map_mul]; ring
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  set β0 := q0 N
  have hβ0 : (N:ℝ)^2 ≤ β0 := q0_ge N
  have hβ0p : 0 < β0 := lt_of_lt_of_le (by positivity) hβ0
  have c0 : tr1 (b * st1 b) = β0 := by rw [hstb]; rfl
  have c1 : tr1 ((u1 * b) * st1 (u1 * b)) = 2 * N := by rw [hsu, hstb, q1_eq N hN0]
  have c2 : tr1 (l1 * ((u1 * b) * st1 (u1 * b))) = 6 := by rw [hsu, hstb, q2_eq N hN0]
  have c1' : tr1 (l1 * (b * st1 b)) = 2 * N := by rw [hstb, q1_eq N hN0]
  have c3 : tr1 (1 * st1 1) = 1 := by rw [map_one, one_mul, one1, tr1_m, if_pos rfl]
  have hf : ∀ v : R, Tendsto (fun n => n1 (P ^ n * ((1 - t 3) * v))) atTop (𝓝 0) := by
    intro v
    refine squeeze_zero (fun n => n1_nonneg _) (g := fun n => n1 (P ^ n * (1 - t 3)) * n1 v)
      (fun n => ?_) ?_
    · rw [← mul_assoc]; exact n1_mul _ _
    · simpa using (walk_forgets 3).mul_const (n1 v)
  have hgf : g = (1 - t 3) * pr 1 b b b := by
    rw [hg]; unfold pr; rw [map_mul, ph_u1]; ring
  have w1e : (1 - t 2) * g = pr 1 b (u1 * b) (u1 * b) := by
    rw [hg]; unfold pr; rw [map_mul (ph 2), ph_u1]; ring
  have w2e : (1 - t 1) * g = pr 1 (u1 * b) b (u1 * b) := by
    rw [hg]; unfold pr; rw [map_mul (ph 1), ph_u1]; ring
  have hljp : ∀ j, lj j = ph j l1 := fun j => by
    unfold lj l1; rw [map_mul, ph_u1, ← ph_u1, st_ph]
  have key : ∀ x : Fin 3 → R1, (x = ![b, u1 * b, u1 * b] ∨ x = ![u1 * b, b, u1 * b]) →
      ∀ w, w = pr 1 (x 0) (x 1) (x 2) → tr (w * st w) = β0 * (2*N) * (2*N) ∧
      q0 S * (tr (lj 1 * (w * st w)) + tr (lj 2 * (w * st w)) + tr (lj 3 * (w * st w)))
      ≤ S * tr (w * st w) := by
    intro x hx w hw
    have hww : w * st w = pr (1 * st1 1) (x 0 * st1 (x 0)) (x 1 * st1 (x 1)) (x 2 * st1 (x 2)) := by
      rw [hw, st_pr, pr_mul]
    have e1 : lj 1 * (w * st w) = pr (1 * st1 1) (l1 * (x 0 * st1 (x 0))) (x 1 * st1 (x 1))
        (x 2 * st1 (x 2)) := by rw [hww, hljp]; unfold pr; rw [map_mul (ph 1) l1]; ring
    have e2 : lj 2 * (w * st w) = pr (1 * st1 1) (x 0 * st1 (x 0)) (l1 * (x 1 * st1 (x 1)))
        (x 2 * st1 (x 2)) := by rw [hww, hljp]; unfold pr; rw [map_mul (ph 2) l1]; ring
    have e3 : lj 3 * (w * st w) = pr (1 * st1 1) (x 0 * st1 (x 0)) (x 1 * st1 (x 1))
        (l1 * (x 2 * st1 (x 2))) := by rw [hww, hljp]; unfold pr; rw [map_mul (ph 3) l1]; ring
    have hS1 : (1:ℝ) ≤ S := by exact_mod_cast hS
    have main : q0 S * ((2*N)*(2*N)*(2*N) + β0*6*(2*N) + β0*(2*N)*6) ≤ S * (β0*(2*N)*(2*N)) := by
      have h1 : (2*N)*(2*N)*(2*N) + β0*6*(2*N) + β0*(2*N)*6 ≤ 32 * (β0 * N) := by nlinarith
      have h2 : q0 S * ((2*N)*(2*N)*(2*N) + β0*6*(2*N) + β0*(2*N)*6) ≤ q0 S * (32 * (β0 * N)) :=
        mul_le_mul_of_nonneg_left h1 hq0S.le
      have h3 : q0 S * (32 * (β0 * N)) ≤ 4 * N * (β0 * N) := by
        have : 0 < β0 * N := by positivity
        nlinarith
      have h4 : 4 * N * (β0 * N) ≤ S * (β0*(2*N)*(2*N)) := by
        have : 0 ≤ β0 * N * N := by positivity
        nlinarith
      linarith
    rcases hx with rfl | rfl
    · rw [e1, e2, e3, hww]; simp only [tr_pr, Matrix.cons_val, c0, c1, c2, c1', c3]
      refine ⟨by ring, le_trans (le_of_eq ?_) (main.trans (le_of_eq ?_))⟩ <;> ring
    · rw [e1, e2, e3, hww]; simp only [tr_pr, Matrix.cons_val, c0, c1, c2, c1', c3]
      refine ⟨by ring, le_trans (le_of_eq ?_) (main.trans (le_of_eq ?_))⟩ <;> ring
  obtain ⟨n1w, d1⟩ := key _ (Or.inl rfl) _ w1e
  obtain ⟨n2w, d2⟩ := key _ (Or.inr rfl) _ w2e
  have hWp : 0 < β0 * (2*N) * (2*N) := by positivity
  have hnrm : nrm g = tr (((1 - t 2) * g) * st ((1 - t 2) * g))
      + tr (((1 - t 1) * g) * st ((1 - t 1) * g)) := by
    unfold nrm; rw [Fin.sum_univ_four]
    simp only [cur, Matrix.cons_val, map_neg, neg_mul_neg, zero_mul, map_zero]; ring
  have E1 := product_energy ![b, u1 * b, u1 * b] S hS _ w1e d1 (by
    have : (1 - t 2) * g = (1 - t 3) * ((1 - t 2) * pr 1 b b b) := by rw [hgf]; ring
    rw [this]; exact hf _) (n1w ▸ hWp)
  have E2 := product_energy ![u1 * b, b, u1 * b] S hS _ w2e d2 (by
    have : (1 - t 1) * g = (1 - t 3) * ((1 - t 1) * pr 1 b b b) := by rw [hgf]; ring
    rw [this]; exact hf _) (n2w ▸ hWp)
  refine ⟨g, ?_, by rw [hgf]; exact hf _, by rw [hnrm, n1w, n2w]; linarith, ?_⟩
  · -- the source sits in one time slice
    have hz : ∀ a b c : R1, ∀ z, (pr 1 a b c) z ≠ 0 → z 0 = 0 := by
      intro a b c z hz
      by_contra h0
      apply hz
      refine lin1 (p := fun a => (pr 1 a b c) z = 0) a (by simp [pr])
        (fun a a' ha hb => by
          beta_reduce at *; unfold pr at *
          rw [map_add, mul_add, add_mul, add_mul, Finsupp.add_apply, ha, hb, add_zero])
        (fun z1 c1 => ?_)
      refine lin1 (p := fun b => (pr 1 (m1 z1 c1) b c) z = 0) b (by simp [pr])
        (fun a a' ha hb => by
          beta_reduce at *; unfold pr at *
          rw [map_add, mul_add, add_mul, Finsupp.add_apply, ha, hb, add_zero]) (fun z2 c2 => ?_)
      refine lin1 (p := fun c => (pr 1 (m1 z1 c1) (m1 z2 c2) c) z = 0) c (by simp [pr])
        (fun a a' ha hb => by
          beta_reduce at *; unfold pr at *
          rw [map_add, mul_add, Finsupp.add_apply, ha, hb, add_zero]) (fun z3 c3 => ?_)
      beta_reduce; unfold pr
      rw [map_one, one_mul, ph_m, ph_m, ph_m, mon_mul, mon_mul, mon_apply, if_neg]
      intro h; apply h0; rw [← h]; simp
    intro z hz'
    exact hz _ _ _ z (Finsupp.mem_support_iff.mp hz')
  · filter_upwards [E1, E2] with n e1 e2
    have hA : enA g n = tr (Gr n * (((1 - t 2) * g) * st ((1 - t 2) * g)))
        + tr (Gr n * (((1 - t 1) * g) * st ((1 - t 1) * g))) := by
      unfold enA; rw [Fin.sum_univ_four]
      simp only [cur, Matrix.cons_val, map_neg, neg_mul_neg, zero_mul, map_zero, mul_zero]; ring
    rw [hA, hnrm]
    have : (S:ℝ) / 4 = K := by rw [hSd]; push_cast; ring
    rw [this] at e1 e2
    linarith

end Forms
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.Forms.energy_lower
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.Forms.n1_mul
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.Forms.walk_forgets
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.Forms.tr_pr
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.Forms.source
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.Forms.enB_ge
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.Forms.enA_le
