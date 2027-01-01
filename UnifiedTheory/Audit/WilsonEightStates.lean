/-
Finite group and summable-spectrum parts of WILSON_SYM27_EIGHT_STATES.
The cylinder estimates, conditioning on exterior data, and the scalar
asymptotics for the Wilson integral are analytic inputs.
-/
import UnifiedTheory.Audit.WilsonMarkedFlow
import Mathlib.Data.ZMod.Basic

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonEightStates

abbrev G := Fin 3 → ZMod 2
def phase (u : ZMod 2) : ℝ := if u = 0 then 1 else -1
def walsh (a x : G) : ℝ := phase (∑ j, a j * x j)
def unitVec (j : Fin 3) : G := Pi.single j 1
def coeff (p : G → ℝ) (a : G) : ℝ := ∑ x, p x * walsh a x
def conv (p q : G → ℝ) (x : G) := ∑ y, p y * q (x-y)

theorem group_size : Fintype.card G = 8 := by simp [G, ZMod.card]

theorem phase_add (a b : ZMod 2) : phase (a+b) = phase a * phase b := by
  by_cases ha : a = 0
  · simp [ha,phase]
  by_cases hb : b = 0
  · simp [hb,phase]
  have h : a+b=0 := (show ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u+v=0 by decide) a b ha hb
  simp [phase,h,ha,hb]

theorem walsh_add (a x y : G) : walsh a (x+y) = walsh a x * walsh a y := by
  simp [walsh, mul_add, sum_add_distrib, phase_add]

theorem walsh_symm (a x : G) : walsh a x = walsh x a := by
  simp [walsh, mul_comm]

theorem walsh_abs (a x : G) : |walsh a x| = 1 := by
  unfold walsh phase
  split <;> norm_num

theorem flip_bit {a : G} (ha : a ≠ 0) : ∃ j, walsh a (unitVec j) = -1 := by
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  refine ⟨j,?_⟩
  unfold walsh
  rw [Fintype.sum_eq_single j (fun x hx => by simp [unitVec,Pi.single_eq_of_ne hx])]
  simp [unitVec,phase,hj]

theorem orthogonal (x : G) : ∑ a, walsh a x = if x = 0 then 8 else 0 := by
  by_cases hx : x = 0
  · simp [hx,walsh,phase]
  rw [if_neg hx]
  obtain ⟨j,hj⟩ := flip_bit hx
  have shift (a : G) : walsh (unitVec j + a) x = - walsh a x := by
    rw [walsh_symm,walsh_add,hj,walsh_symm x a,neg_one_mul]
  have h := Fintype.sum_equiv (Equiv.addLeft (unitVec j))
    (fun a => -walsh a x) (fun a => walsh a x) (fun a => (shift a).symm)
  rw [sum_neg_distrib] at h
  linarith

theorem inversion (p : G → ℝ) (x : G) :
    ∑ a, coeff p a * walsh a x = 8*p x := by
  unfold coeff
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← walsh_add, ← mul_sum, orthogonal]
  rw [Fintype.sum_eq_single x]
  · have h : x+x = 0 := funext fun i =>
      (show ∀ u : ZMod 2, u+u=0 by decide) (x i)
    rw [h,if_pos rfl,mul_comm]
  intro y hy
  have h : y+x ≠ 0 := by
    intro eq
    apply hy
    funext i
    apply (show ∀ u v : ZMod 2, u+v=0 → u=v by decide)
    exact congrFun eq i
  simp [h]

theorem coeff_conv (p q : G → ℝ) (a : G) :
    coeff (conv p q) a = coeff p a * coeff q a := by
  unfold coeff conv
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight y)
  intro x
  rw [Equiv.subRight_apply]
  have h := walsh_add a y (x-y)
  rw [add_sub_cancel] at h
  rw [h]
  ring

/-- The increment at a qualified interval has an atom at x and at each
of its three neighbors. No symmetry of its other probabilities is used. -/
theorem contraction {p : G → ℝ} {x a : G} {c : ℝ} (ha : a ≠ 0)
    (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1)
    (hx : c ≤ p x) (hn : ∀ j, c ≤ p (x+unitVec j)) :
    |coeff p a| ≤ 1-2*c := by
  obtain ⟨j,hj⟩ := flip_bit ha
  have one (z : G) (hz : c ≤ p z) : -walsh a z * coeff p a ≤ 1-2*c := by
    let f (y : G) := p y + walsh a z * (p y * walsh a y)
    have hf (y : G) : 0 ≤ f y := by
      have e : |walsh a z * walsh a y| = 1 := by rw [abs_mul,walsh_abs,walsh_abs,one_mul]
      have h := (abs_le.mp (le_of_eq e)).1
      dsimp [f]
      nlinarith [mul_nonneg (hp y) (show 0 ≤ 1 + walsh a z * walsh a y by linarith)]
    have h1 := single_le_sum (f := f) (fun y _ => hf y) (mem_univ z)
    have h2 : f z = 2 * p z := by
      unfold f walsh phase
      split <;> ring
    have h3 : ∑ y, f y = 1 + walsh a z * coeff p a := by
      simp only [f, sum_add_distrib, hs, ← mul_sum, coeff]
    rw [h2,h3] at h1
    linarith
  have h0 := one x hx
  have h1 := one _ (hn j)
  rw [walsh_add,hj] at h1
  have hsign : walsh a x = 1 ∨ walsh a x = -1 := by
    unfold walsh phase
    split <;> simp
  rw [abs_le]
  rcases hsign with he|he <;> rw [he] at h0 h1 <;> constructor <;> linarith

/-- Uniform bound on each individual sign at the end of a stretch. -/
theorem pointwise_mixing (p : G → ℝ) (x : G) (q : ℝ)
    (hs : ∑ y, p y = 1) (hb : ∀ a, a ≠ 0 → |coeff p a| ≤ q) :
    |p x - 1/8| ≤ (7/8)*q := by
  let s : Finset G := univ.erase 0
  have hc : s.card = 7 := by
    simp [s,card_erase_of_mem]
  have h0 : coeff p 0 * walsh 0 x = 1 := by simp [coeff,walsh,phase,hs]
  have he : ∑ a ∈ s, coeff p a * walsh a x = 8 * p x - 1 := by
    rw [sum_erase_eq_sub (mem_univ (0 : G)),inversion,h0]
  have h := (abs_sum_le_sum_abs (fun a => coeff p a * walsh a x) s).trans
    (sum_le_sum (g := fun _ => q) fun a ha => by
      rw [abs_mul,walsh_abs,mul_one]
      exact hb a (mem_erase.mp ha).1)
  rw [he,sum_const,hc,nsmul_eq_mul] at h
  norm_num at h
  rw [abs_le] at h ⊢
  constructor <;> linarith

def walk (p : ℕ → G → ℝ) : ℕ → G → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | r+1 => conv (p r) (walk p r)

theorem walk_coeff (p : ℕ → G → ℝ) (a : G) (r : ℕ) :
    coeff (walk p r) a = ∏ j ∈ range r, coeff (p j) a := by
  induction r with
  | zero =>
    rw [coeff, Fintype.sum_eq_single (0 : G) (fun x hx => by simp [walk,hx])]
    simp [walk,walsh,phase]
  | succ r ih => rw [walk,coeff_conv,ih,prod_range_succ,mul_comm]

theorem walk_mixing (p : ℕ → G → ℝ) (x : G) (d : ℕ → ℝ) (r : ℕ)
    (hs : ∀ j, ∑ y, p j y = 1) (hb : ∀ j a, a ≠ 0 → |coeff (p j) a| ≤ d j) :
    |walk p r x - 1/8| ≤ (7/8)*∏ j ∈ range r, d j := by
  apply pointwise_mixing
  · have h := walk_coeff p 0 r
    simpa [coeff,walsh,phase,hs] using h
  intro a ha
  rw [walk_coeff,Finset.abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => hb j a ha

/-- A trace gap in the range of the plateau controls rounding error
in the number of Boltzmann factors exceeding one half. -/
theorem scalar_round {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 1) :
    |(if x > 1/2 then (1:ℝ) else 0) - x| ≤ 2*(x-x^2) := by
  split <;> rw [abs_le] <;> constructor <;> nlinarith

theorem count_round (x : ℕ → ℝ) (hx : Summable x)
    (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) :
    ∃ s : Finset ℕ, (∀ i, i ∈ s ↔ x i > 1/2) ∧
     |(s.card : ℝ) - ∑' i, x i| ≤ 2*((∑' i, x i) - ∑' i, (x i)^2) := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1
    (hx.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  let s := (range n).filter (fun i => x i > 1/2)
  have hs (i : ℕ) : i ∈ s ↔ x i > 1/2 := by
    simp only [s,mem_filter,mem_range]
    exact and_iff_right_of_imp fun hi => lt_of_not_ge fun hg => hi.not_ge (hn i hg).le
  let y (i : ℕ) : ℝ := if x i > 1/2 then 1 else 0
  have hy0 : ∀ i ∉ s, y i = 0 := fun i hi => if_neg (mt (hs i).mpr hi)
  have hy : Summable y := summable_of_ne_finset_zero hy0
  have he : ∑' i, y i = (s.card:ℝ) := by
    rw [tsum_eq_sum hy0]
    calc
      _ = ∑ _i ∈ s, (1:ℝ) :=
        sum_congr rfl fun i h => if_pos ((hs i).mp h)
      _ = _ := by simp
  have hx2 : Summable (fun i => (x i)^2) := hx.of_nonneg_of_le
    (fun i => sq_nonneg _) (fun i => by nlinarith [h0 i,h1 i])
  have h := ((hy.sub hx).abs.tsum_le_tsum
    (fun i => scalar_round (h0 i) (h1 i)) ((hx.sub hx2).mul_left 2))
  refine ⟨s,hs,?_⟩
  rw [← he, ← hy.tsum_sub hx, ← hx.tsum_sub hx2, ← (hx.sub hx2).tsum_mul_left 2]
  have hnorm : Summable (fun i => ‖y i - x i‖) := by
    simp only [Real.norm_eq_abs]
    exact (hy.sub hx).abs
  have hu := norm_tsum_le_tsum_norm (f := fun i => y i - x i) hnorm
  simp only [Real.norm_eq_abs] at hu
  exact hu.trans h

/-- With a total rounding tolerance strictly below one the plateau
gives the count exactly, with no truncation of the high spectrum. -/
theorem count_eight (x : ℕ → ℝ) (hx : Summable x)
    (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1)
    (he : |(∑' i, x i) - 8| + 2*((∑' i, x i) - ∑' i, (x i)^2) < 1) :
    ∃ s : Finset ℕ, s.card = 8 ∧ (∀ i, i ∈ s ↔ x i > 1/2) := by
  obtain ⟨s,hs,h⟩ := count_round x hx h0 h1
  have l := (abs_le.mp h).1
  have u := (abs_le.mp h).2
  have l' := neg_le_abs ((∑' i, x i) - 8)
  have u' := le_abs_self ((∑' i, x i) - 8)
  have hlo : (7 : ℝ) < s.card := by linarith
  have hhi : (s.card : ℝ) < 9 := by linarith
  have hn : 7 < s.card := by exact_mod_cast hlo
  have hm : s.card < 9 := by exact_mod_cast hhi
  exact ⟨s,by omega,hs⟩

end UnifiedTheory.Audit.WilsonEightStates
