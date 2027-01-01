/-
  Two observations on a thermal circle. WILSON_QUARTER_PAIR.md.
  The finite transfer theorem starts from the normalized spectral data.
  The scalar lemmas also allow truncation errors.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonQuarterPairBounds
open Finset
variable {ι : Type*} [DecidableEq ι]

def weight (i j : ι) : ℝ := (1 + if i = j then 1 else 0)/2

def mass (s : Finset ι) (x : ι → ℝ) := ∑ i ∈ s, x i ^ 2
def fourth (s : Finset ι) (x : ι → ℝ) := ∑ i ∈ s, x i ^ 4

def gram (s : Finset ι) (z b : ι → ℝ) (T : ι → ι → ℝ) (h : ℝ) :=
  h^2 + (∑ i ∈ s, (1+4*z i+z i^2)*b i^2) +
    ∑ i ∈ s, ∑ j ∈ s, weight i j * (T i j)^2

def moment (s : Finset ι) (x z b : ι → ℝ) (T : ι → ι → ℝ) (h l : ℝ) :=
  h + (∑ i ∈ s, x i*(l+z i)*b i) +
    l * ∑ i ∈ s, ∑ j ∈ s, weight i j * (x i*x j)*T i j

theorem weight_sum (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, weight i j * (x i*x j)^2) =
    (mass s x ^ 2 + fourth s x)/2 := by
  have hi (i : ι) (his : i ∈ s) :
      (∑ j ∈ s, weight i j * (x i*x j)^2) =
      (x i^2 * mass s x + x i^4)/2 := by
    have h (j : ι) : weight i j * (x i*x j)^2 =
        (x i^2*x j^2 + if i = j then x i^4 else 0)/2 := by
      unfold weight
      split_ifs with he
      · subst j; ring
      · ring
    simp only [h, div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← mul_sum, sum_ite_eq, if_pos his]
    rfl
  rw [sum_congr rfl hi]
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  unfold mass fourth
  ring

omit [DecidableEq ι] in
theorem fourth_le (s : Finset ι) (x : ι → ℝ) (k : ℝ)
    (h : ∀ i ∈ s, x i^2 ≤ k) : fourth s x ≤ k * mass s x := by
  unfold fourth mass
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  nlinarith only [mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg (x i))]

omit [DecidableEq ι] in
theorem square_le_mass (s : Finset ι) (x : ι → ℝ) {i : ι} (hi : i ∈ s) :
    x i ^ 2 ≤ mass s x := single_le_sum (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg (x j)) hi

theorem basic_cost (l z : ℝ) (hl : 4/5 ≤ l) (hz : 0 ≤ z) (hk : z ≤ 1) :
    (l+z)^2 ≤ (1+4*z+z^2)*l^2 := by
  have a : 2*l ≤ (5/2)*l^2 := by nlinarith
  have b : 1 ≤ (25/16)*l^2 := by nlinarith
  have d : z^2 ≤ z := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right a hz,
    mul_le_mul_of_nonneg_right b (sq_nonneg z),
    mul_le_mul_of_nonneg_right d (sq_nonneg l), mul_nonneg hz (sq_nonneg l)]

theorem quarter_cost (l z p : ℝ) (hl : 8/9 ≤ l) (hz : 0 ≤ z)
    (hk : z ≤ 1) (hp : 0 ≤ p) (hu : p ≤ 1/4) (hw : p ≤ z) :
    (l+z)^2 ≤ (1+4*z+z^2)*l^2*(1-p/2) := by
  have a : 2*l ≤ (9/4)*l^2 := by nlinarith
  have b : 1 ≤ (81/64)*l^2 := by nlinarith
  have d : z^2 ≤ z := by nlinarith
  have e : (1+4*z+z^2)*p ≤ (9/4)*z := by
    nlinarith [mul_le_mul_of_nonneg_right d hp, mul_le_mul_of_nonneg_right hu hz]
  nlinarith only [mul_le_mul_of_nonneg_right a hz,
    mul_le_mul_of_nonneg_right b (sq_nonneg z),
    mul_le_mul_of_nonneg_right d (sq_nonneg l), mul_nonneg hz (sq_nonneg l),
    mul_le_mul_of_nonneg_right e (sq_nonneg l)]

theorem cross_square (c l z x b d : ℝ) (hz : 0 ≤ z)
    (hc : (l+z)^2 ≤ (1+4*z+z^2)*l^2*(1-d*x^2)) :
    2*c*(x*(l+z)*b) ≤ (1+4*z+z^2)*b^2 + c^2*l^2*(x^2-d*x^4) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+4*z+z^2)
  nlinarith only [sq_nonneg ((1+4*z+z^2)*b-c*x*(l+z)),
    mul_le_mul_of_nonneg_right hc (sq_nonneg (c*x))]

theorem sum_squares (s : Finset ι) (x z b : ι → ℝ) (T : ι → ι → ℝ) (h c l d : ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i)
    (hc : ∀ i ∈ s, (l+z i)^2 ≤ (1+4*z i+z i^2)*l^2*(1-d*x i^2)) :
    2*c*moment s x z b T h l ≤ gram s z b T h +
    c^2*(1+l^2*(mass s x + (mass s x ^ 2 + fourth s x)/2 - d*fourth s x)) := by
  have a := sum_le_sum (s := s) fun i hi =>
    cross_square c l (z i) (x i) (b i) d (hz i hi) (hc i hi)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at a
  have m (i j : ι) :
      (2*c*l)*(weight i j * (x i*x j)*T i j) ≤
      weight i j * T i j ^ 2 + (c^2*l^2)*(weight i j * (x i*x j)^2) := by
    have hw : 0 ≤ weight i j := by unfold weight; split_ifs <;> norm_num
    nlinarith only [mul_nonneg hw (sq_nonneg (T i j - c*l*x i*x j))]
  have n := sum_le_sum (s := s) fun i _ => sum_le_sum (s := s) fun j _ => m i j
  simp only [sum_add_distrib, ← mul_sum] at n
  rw [weight_sum] at n
  unfold gram moment
  unfold mass fourth at *
  linarith only [a, n, sq_nonneg (h-c)]

theorem row_interpolation (s : Finset ι) (x z b : ι → ℝ) (T : ι → ι → ℝ) (h e l : ℝ)
    (h₀ : 1-e ≤ moment s x z b T h 0)
    (h₁ : 1+mass s x-e ≤ moment s x z b T h 1)
    (hl : 0 ≤ l) (hm : l ≤ 1) :
    1+l*mass s x-e ≤ moment s x z b T h l := by
  have i : moment s x z b T h l =
      (1-l)*moment s x z b T h 0 + l*moment s x z b T h 1 := by
    have k (i : ι) : x i*(l+z i)*b i =
        (1-l)*(x i*(0+z i)*b i) + l*(x i*(1+z i)*b i) := by ring
    unfold moment
    simp only [k, sum_add_distrib, ← mul_sum]
    ring
  rw [i]
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hm),
    mul_le_mul_of_nonneg_left h₁ hl]

structure Input (s : Finset ι) (x z b : ι → ℝ) (T : ι → ι → ℝ) (h t e : ℝ) : Prop where
  hz : ∀ i ∈ s, 0 ≤ z i
  hk : ∀ i ∈ s, z i ≤ 1
  hx : ∀ i ∈ s, x i^2 ≤ 1
  hg : gram s z b T h ≤ 1+t
  h₀ : 1-e ≤ moment s x z b T h 0
  h₁ : 1+mass s x-e ≤ moment s x z b T h 1
  he : 0 ≤ e
  ht : t+2*e ≤ 1/9

variable {s : Finset ι} {x z b : ι → ℝ} {T : ι → ι → ℝ} {h t e : ℝ}

theorem preliminary (q : Input s x z b T h t e) : mass s x ≤ 1/4 := by
  have hu : 0 ≤ mass s x := by unfold mass; positivity
  let c := (1+mass s x/2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc' : c*(1+mass s x/2) = 1 := inv_mul_cancel₀ (by positivity)
  have a := sum_squares s x z b T h c 1 0 q.hz (by
    intro i hi
    simpa only [zero_mul, sub_zero, mul_one] using
      basic_cost 1 (z i) (by norm_num) (q.hz i hi) (q.hk i hi))
  have d := mul_le_mul_of_nonneg_left (fourth_le s x 1 q.hx) (sq_nonneg c)
  have v : 2*c*(1+mass s x-e) ≤ 1+t+c*(1+mass s x) := by
    have m : c^2*((1+mass s x/2)*(1+mass s x)) = c*(1+mass s x) := by
      linear_combination c*(1+mass s x)*hc'
    linarith only [a, d, m, q.hg, mul_le_mul_of_nonneg_left q.h₁ (show 0 ≤ 2*c by positivity)]
  have w := mul_le_mul_of_nonneg_left v (show 0 ≤ 1+mass s x/2 by positivity)
  have ht' : t ≤ 1/9 := by linarith [q.ht, q.he]
  have k : 2*(1+mass s x-e) ≤ (1+t)*(1+mass s x/2)+(1+mass s x) := by
    linear_combination w - (1+mass s x-2*e)*hc'
  linarith [q.ht, mul_le_mul_of_nonneg_right ht' hu]

theorem optimized (q : Input s x z b T h t e) (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hw : ∀ l : ℝ, l*(1+(1-d)*mass s x) = 1 → ∀ i ∈ s,
      (l+z i)^2 ≤ (1+4*z i+z i^2)*l^2*(1-d*x i^2)) :
    mass s x ≤ (t+2*e)/(1-(1-d)*(t+2*e)) := by
  have hu : 0 ≤ mass s x := by unfold mass; positivity
  have hk : 0 ≤ 1-d := by linarith
  let l := (1+(1-d)*mass s x)⁻¹
  have hl : 0 < l := by unfold l; positivity
  have hl' : l*(1+(1-d)*mass s x) = 1 := inv_mul_cancel₀ (by positivity)
  have hm : l ≤ 1 := by
    linarith [mul_nonneg hl.le (mul_nonneg hk hu)]
  have a := sum_squares s x z b T h 1 l d q.hz (hw l hl')
  have n := row_interpolation s x z b T h e l q.h₀ q.h₁ hl.le hm
  have f := fourth_le s x (mass s x) fun _ hi => square_le_mass s x hi
  have v : l*mass s x ≤ t+2*e := by
    have m : l^2*(mass s x+(1-d)*(mass s x)^2) = l*mass s x := by
      linear_combination l*mass s x * hl'
    linarith only [a,q.hg,n,m, mul_le_mul_of_nonneg_left f
      (show 0 ≤ l^2*(1/2-d) by exact mul_nonneg (sq_nonneg l) (by linarith))]
  have ht := mul_le_mul_of_nonneg_left q.ht hk
  apply (le_div_iff₀ (by linarith)).mpr
  have w := mul_le_mul_of_nonneg_right v (show 0 ≤ 1+(1-d)*mass s x by positivity)
  linear_combination w - mass s x*hl'

theorem all_lags (q : Input s x z b T h t e) :
    mass s x ≤ (t+2*e)/(1-(t+2*e)) := by
  suffices mass s x ≤ (t+2*e)/(1-(1-0)*(t+2*e)) by simpa using this
  apply optimized q 0 (le_refl _) (by norm_num)
  intro l hl i hi
  have hu : 0 ≤ mass s x := by unfold mass; positivity
  have hp : 0 ≤ l := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn.le hu]
  have ha : 4/5 ≤ l := by nlinarith [mul_le_mul_of_nonneg_left (preliminary q) hp]
  simpa using basic_cost l (z i) ha (q.hz i hi) (q.hk i hi)

theorem quarter (q : Input s x z b T h t e) (hw : ∀ i ∈ s, x i^2 ≤ z i) :
    mass s x ≤ (t+2*e)/(1-(1/2)*(t+2*e)) := by
  have g := optimized q (1/2) (by norm_num) (le_refl _) (by
    intro l hl i hi
    have hu : 0 ≤ mass s x := by unfold mass; positivity
    have hp : 0 ≤ l := by
      by_contra! hn
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hn.le hu]
    have ha : 8/9 ≤ l := by nlinarith [mul_le_mul_of_nonneg_left (preliminary q) hp]
    have hb := (square_le_mass s x hi).trans (preliminary q)
    have a := quarter_cost l (z i) (x i^2) ha (q.hz i hi) (q.hk i hi)
      (sq_nonneg _) hb (hw i hi)
    convert a using 1
    ring)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at g
  exact g

theorem rounded_threshold (u w a : ℝ) (ha : a ≤ 91503/1000000)
    (hu : u ≤ a/(1-(1/2)*a)) (hw : w ≤ 1/1000000) :
    u+w < 959/10000 := by
  have k : a/(1-(1/2)*a) < 95899/1000000 := by
    apply (div_lt_iff₀ (by linarith : 0 < 1-(1/2)*a)).mpr
    linarith
  linarith

/- Ordered Gram entries. The inner sum for (i,i) retains every (k,k).
   The sum for (i,j), i ≠ j, retains (i,j) and (j,i). -/

def grouped (R : ι → ι → ℝ) (i j : ι) :=
  if i = j then R i j else R i j + R j i

def cost (R : ι → ι → ℝ) (i j : ι) :=
  R i j ^ 2 + if i = j then 0 else 2 * R i j * R j i

theorem gram_selection (r : Finset ι) (R : ι → ι → ℝ) (E : ι → ι → ι → ι → ℝ)
    (pos : ∀ i ∈ r, ∀ j ∈ r, ∀ k ∈ r, ∀ l ∈ r, 0 ≤ E i j k l)
    (diag : ∀ i j, E i j i j = R i j ^ 2)
    (rev : ∀ i j, E i j j i = R i j * R j i)
    (swap : ∀ i j, E i i j j = R i j * R j i) :
    (∑ i ∈ r, ∑ j ∈ r, cost R i j) ≤
    ∑ i ∈ r, ∑ j ∈ r, ∑ k ∈ r, ∑ l ∈ r, E i j k l := by
  refine sum_le_sum fun i hi => ?_
  let g := fun j => if i = j then 0 else R i j * R j i
  have a (j : ι) (hj : j ∈ r) :
      R i j ^ 2 + g j + (if i = j then ∑ k ∈ r, g k else 0) ≤
      ∑ k ∈ r, ∑ l ∈ r, E i j k l := by
    by_cases ij : i = j
    · subst j
      have w : (∑ k ∈ r, R i k * R k i) ≤ ∑ k ∈ r, ∑ l ∈ r, E i i k l := by
        refine sum_le_sum fun k hk => ?_
        rw [← swap]
        exact single_le_sum (f := E i i k) (pos i hi i hi k hk) hk
      have h (k : ι) : R i k * R k i = (if i = k then R i i^2 else 0) + g k := by
        unfold g
        split_ifs with eq
        · subst k; ring
        · ring
      rw [sum_congr rfl (fun k _ => h k), sum_add_distrib, sum_ite_eq, if_pos hi] at w
      simpa [g] using w
    · have w : E i j i j + E i j j i ≤ ∑ k ∈ r, ∑ l ∈ r, E i j k l := by
        have a := single_le_sum (f := E i j i) (pos i hi j hj i hi) hj
        have b := single_le_sum (f := E i j j) (pos i hi j hj j hj) hi
        apply (add_le_add a b).trans
        have sub : ({i, j} : Finset ι) ⊆ r := by
          intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact hi
          · exact hj
        have c := sum_le_sum_of_subset_of_nonneg sub
          (f := fun k => ∑ l ∈ r, E i j k l)
          (fun k hk _ => sum_nonneg (pos i hi j hj k hk))
        simpa [ij] using c
      rw [diag, rev] at w
      simpa [g, ij] using w
  have v := sum_le_sum a
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, if_pos hi] at v
  have e (j : ι) : cost R i j = R i j ^ 2 + g j + g j := by
    unfold cost g
    split_ifs <;> ring
  rw [sum_congr rfl (fun j _ => e j), sum_add_distrib, sum_add_distrib]
  exact v

theorem group_cost (s : Finset ι) (R : ι → ι → ℝ)
    (hr : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ R i j) :
    (∑ i ∈ s, ∑ j ∈ s, weight i j * (grouped R i j)^2) ≤
      ∑ i ∈ s, ∑ j ∈ s, cost R i j := by
  have m (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      2*(weight i j * (grouped R i j)^2) ≤ cost R i j + cost R j i := by
    by_cases he : i = j
    · subst j; simp [weight, grouped, cost]; linarith
    · simp only [weight, grouped, cost, if_neg he, if_neg (Ne.symm he)]
      nlinarith only [mul_nonneg (hr i hi j hj) (hr j hj i hi)]
  have w := sum_le_sum fun i hi => sum_le_sum (m i hi)
  simp only [← mul_sum, sum_add_distrib] at w
  rw [sum_comm (f := fun i j => cost R j i)] at w
  linarith

theorem group_moment (s : Finset ι) (R : ι → ι → ℝ) (x : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, weight i j * (x i*x j) * grouped R i j) =
      ∑ i ∈ s, ∑ j ∈ s, x i*(R i j*x j) := by
  have m (i j : ι) : 2*(weight i j * (x i*x j)*grouped R i j) =
      x i*(R i j*x j) + x j*(R j i*x i) := by
    unfold weight grouped
    split_ifs with he
    · subst j; ring
    · ring
  have w := sum_congr (s₁ := s) rfl fun i _ =>
    sum_congr (s₁ := s) rfl fun j _ => m i j
  simp only [← mul_sum, sum_add_distrib] at w
  have k := sum_comm (s := s) (t := s) (f := fun i j => x j*(R j i*x i))
  rw [k] at w
  simp only [← mul_sum] at w ⊢
  linarith

theorem zero_cost (s : Finset ι) (o : ι) (ho : o ∉ s) (R : ι → ι → ℝ) (z : ι → ℝ)
    (hr : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ R i j)
    (hz : ∀ i ∈ s, R o i = z i * R i o) :
    gram s z (fun i => R i o) (grouped R) (R o o) ≤
      ∑ i ∈ insert o s, ∑ j ∈ insert o s, cost R i j := by
  rw [sum_insert ho]
  simp only [sum_insert ho, sum_add_distrib]
  have k (i : ι) (hi : i ∈ s) : (1+4*z i+z i^2)*R i o^2 =
      cost R o i + cost R i o := by
    have h : o ≠ i := fun e => ho (e.symm ▸ hi)
    simp only [cost, if_neg h, if_neg (Ne.symm h), hz i hi]
    ring
  have c := sum_congr rfl k
  rw [sum_add_distrib] at c
  have d : cost R o o = R o o ^ 2 := by simp [cost]
  unfold gram
  linarith only [d, c, group_cost s R hr]


theorem row_to_moment (s : Finset ι) (o : ι) (ho : o ∉ s)
    (R : ι → ι → ℝ) (x z : ι → ℝ) (l : ℝ)
    (h0 : x o = 1) (hz : ∀ i ∈ s, R o i = z i * R i o)
    (hr : ∀ i ∈ insert o s, (∑ j ∈ insert o s, R i j*x j) = x i) :
    moment s x z (fun i => R i o) (grouped R) (R o o) l = 1+l*mass s x := by
  have a := hr o (mem_insert_self o s)
  rw [sum_insert ho, h0, mul_one] at a
  have b (i : ι) (hi : i ∈ s) : x i*(l+z i)*R i o =
      R o i*x i + l*(x i^2 - ∑ j ∈ s, x i*(R i j*x j)) := by
    have m := hr i (mem_insert_of_mem hi)
    rw [sum_insert ho, h0, mul_one] at m
    rw [hz i hi, ← mul_sum]
    linear_combination l*x i*m
  have c := sum_congr rfl b
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at c
  unfold moment mass
  rw [group_moment, c]
  simp only [← mul_sum]
  linarith only [a]

variable {α β : Type*}

theorem weighted_gram (r : Finset β) (v : Finset α) (w : β → ℝ)
    (p : α → ℝ) (F : β → α → ℝ) :
    (∑ i ∈ r, ∑ j ∈ r, w i*w j *
      (∑ a ∈ v, p a*(F i a*F j a))^2) =
    ∑ a ∈ v, ∑ b ∈ v, p a*p b *
      (∑ i ∈ r, w i*(F i a*F i b))^2 := by
  have switch (G : β → β → α → α → ℝ) :
      (∑ i ∈ r, ∑ j ∈ r, ∑ a ∈ v, ∑ b ∈ v, G i j a b) =
       ∑ a ∈ v, ∑ b ∈ v, ∑ i ∈ r, ∑ j ∈ r, G i j a b := by
    have k := sum_comm (s := r ×ˢ r) (t := v ×ˢ v)
      (f := fun i a => G i.1 i.2 a.1 a.2)
    simp only [sum_product] at k
    exact k
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [switch]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def entry (v : Finset α) (p : α → ℝ) (f : ι → α → ℝ) (x z : ι → ℝ) (i j : ι) :=
  x i * (x j*z j) * ∑ a ∈ v, p a*(f i a*f j a)^2

def kernel (r : Finset ι) (f : ι → α → ℝ) (x z : ι → ℝ) (a b : α) :=
  ∑ i ∈ r, ∑ j ∈ r, x i * (x j*z j) * ((f i a*f j a)*(f i b*f j b))

omit [DecidableEq ι] in
theorem entry_row (r : Finset ι) (v : Finset α) (p : α → ℝ) (f : ι → α → ℝ)
    (x z : ι → ℝ) (Z : ℝ)
    (thermal : ∀ a ∈ v, (∑ j ∈ r, x j^2*z j*f j a^2) = Z)
    (normal : ∀ i ∈ r, Z * (∑ a ∈ v, p a*f i a^2) = 1) (i : ι) (hi : i ∈ r) :
    (∑ j ∈ r, entry v p f x z i j*x j) = x i := by
  unfold entry
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  have k (a : α) (ha : a ∈ v) :
      (∑ j ∈ r, x i*(x j*z j)*(p a*(f i a*f j a)^2)*x j) =
      x i*(Z*(p a*f i a^2)) := by
    rw [← thermal a ha, sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [sum_congr rfl k, ← mul_sum, ← mul_sum, normal i hi, mul_one]


theorem kernel_gram (r : Finset ι) (v : Finset α) (p : α → ℝ)
    (f : ι → α → ℝ) (x z : ι → ℝ) (hx : ∀ i ∈ r, 0 ≤ x i) (hz : ∀ i ∈ r, 0 ≤ z i) :
    (∑ i ∈ r, ∑ j ∈ r, cost (entry v p f x z) i j) ≤
      ∑ a ∈ v, ∑ b ∈ v, p a*p b*(kernel r f x z a b)^2 := by
  let w := fun k : ι × ι => x k.1 * (x k.2 * z k.2)
  let F := fun (k : ι × ι) (a : α) => f k.1 a * f k.2 a
  let E := fun i j k l => w (i,j)*w (k,l) *
    (∑ a ∈ v, p a*(F (i,j) a*F (k,l) a))^2
  have eq := weighted_gram (r ×ˢ r) v w p F
  simp only [sum_product] at eq
  change (∑ i ∈ r, ∑ j ∈ r, ∑ k ∈ r, ∑ l ∈ r, E i j k l) =
      (∑ a ∈ v, ∑ b ∈ v, p a*p b*(kernel r f x z a b)^2) at eq
  rw [← eq]
  apply gram_selection r (entry v p f x z) E
  · intro i hi j hj k hk l hl
    have a := hx i hi
    have b := hx j hj
    have c := hx k hk
    have d := hx l hl
    have u := hz j hj
    have y := hz l hl
    dsimp only [E, w]
    positivity
  · intro i j
    dsimp only [entry,E,w,F]
    simp only [sq]
    ring
  · intro i j
    dsimp only [entry,E,w,F]
    have a (y : α) : f i y * f j y * (f j y * f i y) = (f i y * f j y)^2 := by ring
    have b (y : α) : (f j y * f i y)^2 = (f i y * f j y)^2 := by ring
    simp only [a,b]
    ring
  · intro i j
    dsimp only [entry,E,w,F]
    have a (y : α) : f i y * f i y * (f j y * f j y) = (f i y * f j y)^2 := by ring
    have b (y : α) : (f j y * f i y)^2 = (f i y * f j y)^2 := by ring
    simp only [a,b]
    ring

theorem finite_transfer (s : Finset ι) (o : ι) (ho : o ∉ s)
    (v : Finset α) (p : α → ℝ) (hp : ∀ a ∈ v, 0 ≤ p a)
    (f : ι → α → ℝ) (x z : ι → ℝ) (Z t : ℝ)
    (h0 : x o = 1) (z0 : z o = 1)
    (hx : ∀ i ∈ insert o s, 0 ≤ x i) (hu : ∀ i ∈ s, x i^2 ≤ 1)
    (hz : ∀ i ∈ insert o s, 0 ≤ z i) (hk : ∀ i ∈ s, z i ≤ 1)
    (thermal : ∀ a ∈ v, (∑ j ∈ insert o s, x j^2*z j*f j a^2) = Z)
    (normal : ∀ i ∈ insert o s, Z * (∑ a ∈ v, p a*f i a^2) = 1)
    (score : (∑ a ∈ v, ∑ b ∈ v, p a*p b*(kernel (insert o s) f x z a b)^2) ≤ 1+t)
    (ht : t ≤ 1/9) :
    mass s x ≤ t/(1-t) ∧ ((∀ i ∈ s, x i^2 ≤ z i) → mass s x ≤ t/(1-t/2)) := by
  let R := entry v p f x z
  have hz' (i : ι) (_ : i ∈ s) : R o i = z i * R i o := by
    have b (a : α) : (f o a * f i a)^2 = (f i a * f o a)^2 := by ring
    simp only [R,entry,h0,z0,b]
    ring
  have hr (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) : 0 ≤ R i j := by
    have a := hx i (mem_insert_of_mem hi)
    have b := hx j (mem_insert_of_mem hj)
    have c := hz j (mem_insert_of_mem hj)
    exact mul_nonneg (mul_nonneg a (mul_nonneg b c))
      (sum_nonneg fun k h => mul_nonneg (hp k h) (sq_nonneg _))
  have rows := entry_row (insert o s) v p f x z Z thermal normal
  have hm := fun l => row_to_moment s o ho R x z l h0 hz' rows
  have q : Input s x z (fun i => R i o) (grouped R) (R o o) t 0 := by
    refine ⟨fun i hi => hz i (mem_insert_of_mem hi), hk, hu, ?_, ?_, ?_, le_rfl, ?_⟩
    · exact (zero_cost s o ho R z hr hz').trans
        ((kernel_gram (insert o s) v p f x z hx hz).trans score)
    · rw [hm]; simp
    · rw [hm]; simp
    · simpa using ht
  constructor
  · simpa using all_lags q
  · intro hw
    have k := quarter q hw
    rw [mul_zero, add_zero, one_div, inv_mul_eq_div] at k
    exact k


theorem truncation_bootstrap (u t e Z r : ℝ)
    (hu : 0 ≤ u) (ht : t ≤ 91501/1000000) (hz : 1 ≤ Z)
    (hr : 0 ≤ r) (h4 : r^4 = Z) (hB : Z ≤ 1+u+e)
    (he : 100*e ≤ r) (hk : (1-t)*u/2 ≤ t+2*e) :
    u < 1/3 ∧ r < 11/10 := by
  have hp : 1 ≤ r := by
    by_contra! h
    have a := pow_lt_pow_left₀ h hr (by decide : (4:ℕ) ≠ 0)
    norm_num at a
    linarith
  have hs : r ≤ Z := by
    rw [← h4]
    exact le_self_pow₀ hp (by decide)
  have hm : u < 1/3 := by linarith [mul_le_mul_of_nonneg_right ht hu]
  refine ⟨hm, ?_⟩
  by_contra! h
  have a := pow_le_pow_left₀ (show (0:ℝ) ≤ 11/10 by norm_num) h 4
  linarith

theorem lower_cap_threshold (u w a : ℝ) (ha : a ≤ 76/1000)
    (hu : u ≤ a/(1-(1/2)*a)) (hw : w ≤ 11/1000) :
    u+w < 959/10000 := by
  have k : a/(1-(1/2)*a) < 8/100 := by
    apply (div_lt_iff₀ (by linarith : 0 < 1-(1/2)*a)).mpr
    linarith
  linarith

theorem small_pressure_score (b t : ℝ) (hb : 0 ≤ b) (hk : b ≤ 1/600)
    (ht : t ≤ (2*b^2+b+b^3)^2 + 2*200^4*b^4) : t < 25/1000 := by
  have m (j : ℕ) := pow_le_pow_left₀ hb hk j
  have w : 2*b^2+b+b^3 ≤ 2*(1/600:ℝ)^2+1/600+(1/600:ℝ)^3 := by linarith [m 2, m 3]
  have k := pow_le_pow_left₀ (by positivity) w 2
  linarith only [ht,k,m 4]


end UnifiedTheory.Audit.WilsonQuarterPairBounds
