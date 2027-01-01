/-
Finite deductions in WILSON_WINDING_INFRARED.md, WILSON_OPEN_PATHS.md
and WILSON_AVERAGED_COLORS.md. The Wilson operator, Fourier, probability
and thermodynamic-limit arguments are given separately.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonWindingInfrared

section Infrared

/-- Test the cyclic second differences against a cosine peaking at zero. -/
theorem origin_bound {ι : Type*} [Fintype ι] (o : ι)
    (d c : ι → ℝ) (hs : ∑ i, d i = 0)
    (hneg : ∀ i, i ≠ o → d i ≤ 0) (hc : c o = 1)
    (hl : ∀ i, -1 ≤ c i) :
    ∑ i, d i * c i ≤ 2*d o := by
  classical
  have h : ∀ i, d i * (c i + 1) ≤ if i = o then 2*d o else 0 := by
    intro i
    by_cases hi : i = o
    · subst i; simp [hc]; linarith
    · rw [if_neg hi]
      exact mul_nonpos_of_nonpos_of_nonneg (hneg i hi) (by linarith [hl i])
  have a := sum_le_sum (s := univ) (fun i _ => h i)
  simpa [mul_add, sum_add_distrib, hs] using a

theorem cyclic_fourier {ι : Type*} [Fintype ι] (S : Equiv.Perm ι)
    (x w : ι → ℝ) (c : ℝ)
    (hw : ∀ i, w (S i)+w (S.symm i) = 2*c*w i) :
    ∑ i, (x i-(x (S i)+x (S.symm i))/2)*w i =
      (1-c)*∑ i, x i*w i := by
  have a : (∑ i, x (S i)*w i) = ∑ i, x i*w (S.symm i) := by
    simpa using (Equiv.sum_comp S (fun i => x i*w (S.symm i)))
  have b : (∑ i, x (S.symm i)*w i) = ∑ i, x i*w (S i) := by
    simpa using (Equiv.sum_comp S.symm (fun i => x i*w (S i)))
  have k : (∑ i, x (S i)*w i) + (∑ i, x (S.symm i)*w i) =
      2*c*∑ i, x i*w i := by
    rw [a,b,← sum_add_distrib, mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← mul_add, add_comm (w (S.symm i)), hw i]
    ring
  have d (i : ι) : (x i-(x (S i)+x (S.symm i))/2)*w i =
      x i*w i - (x (S i)*w i+x (S.symm i)*w i)*(1/2) := by ring
  simp only [d, sum_sub_distrib, ← sum_mul, sum_add_distrib]
  linarith

theorem shell3 (j : ℝ) (h : 1 ≤ j) :
    (2*j+1)^3-(2*j-1)^3 ≤ 26*j^2 := by nlinarith

theorem shell2 (j : ℝ) :
    (2*j+1)^2-(2*j-1)^2 = 8*j := by ring

theorem time_sum (N j : ℝ) (hj : 0 < j) :
    8*j*(N/(2*j)-1/2)=4*N-4*j := by field_simp; ring

theorem shell_sum (N m : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ N) (hh : 2*m ≤ N) :
    4*N*m-2*m*(m+1) ≤ 3/2*N^2 := by
  linarith [mul_nonneg (show 0 ≤ N-2*m by linarith)
    (show 0 ≤ 3*N-2*m by linarith)]

theorem rayleigh (l w u a N : ℝ) (hN : 0 < N)
    (ha : 0 < a) (hw : a ≤ w) (hl : l ≤ 1)
    (h : 2*(1-l)*w ≤ u/N^2) :
    1-l ≤ u/(2*N^2*a) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*N^2*a)).2
  have k : 2*(1-l)*a ≤ u/N^2 :=
    (mul_le_mul_of_nonneg_left hw (by linarith)).trans h
  linarith [(le_div_iff₀ (pow_pos hN 2)).1 k]

theorem two_product (u v x y : ℝ)
    (hu : u^2 ≤ 1) (hy : y^2 ≤ 1) :
    (u*v-x*y)^2 ≤ 2*((v-y)^2+(u-x)^2) := by
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (v-y)),
    mul_le_mul_of_nonneg_right hy (sq_nonneg (u-x)),
    sq_nonneg (u*(v-y)-y*(u-x))]

theorem three_product (u v w x y z : ℝ)
    (hu : u^2 ≤ 1) (hv : v^2 ≤ 1) (hy : y^2 ≤ 1) (hz : z^2 ≤ 1) :
    (u*v*w-x*y*z)^2 ≤ 3*((w-z)^2+(v-y)^2+(u-x)^2) := by
  have k : (u*v)^2 ≤ 1 := by rw [mul_pow]; nlinarith [mul_le_mul hu hv (sq_nonneg v) zero_le_one]
  have l : (u*z)^2 ≤ 1 := by rw [mul_pow]; nlinarith [mul_le_mul hu hz (sq_nonneg z) zero_le_one]
  have m : (y*z)^2 ≤ 1 := by rw [mul_pow]; nlinarith [mul_le_mul hy hz (sq_nonneg z) zero_le_one]
  linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg (w-z)),
    mul_le_mul_of_nonneg_right l (sq_nonneg (v-y)),
    mul_le_mul_of_nonneg_right m (sq_nonneg (u-x)),
    sq_nonneg (u*v*(w-z)-u*z*(v-y)), sq_nonneg (u*v*(w-z)-y*z*(u-x)),
    sq_nonneg (y*z*(u-x)-u*z*(v-y))]

theorem first_window :
    ((1:ℝ)+1/4+(1/4)^2/2+(1/4)^3/6+(1/4)^4/24*(20/19)-1)/4 < 1/14 ∧
    (1:ℝ)/7 ≤ 1/4-3/2*(1/14) ∧
    (1:ℝ)/14/(2*(1/7)) ≤ 1/4 := by norm_num

theorem eight_window :
    ((1:ℝ)/(1-1/512)-1)/4 ≤ 1/2044 ∧
    ((1:ℝ)/(1-3/512)-1)/4 ≤ 3/2036 ∧
    (1:ℝ)/128 ≤ 1/64-27/4088 ∧
    (3:ℝ)/2036/(2*(1/128)) ≤ 1/8 := by norm_num

theorem purity (z w q : ℝ) (hq : 0 < q) (hz : q ≤ z) (hw : w ≤ z) :
    w/z^2 ≤ 1/q := by
  rw [div_le_div_iff₀ (pow_pos (hq.trans_le hz) 2) hq]
  linarith [mul_le_mul_of_nonneg_right hw hq.le,
    mul_le_mul_of_nonneg_left hz (hq.trans_le hz).le]

end Infrared

section Paths

/-- A scalar version on each spectral value of the first positive
average. The other vector need not arise from a commuting operator. -/
theorem two_average (a x y : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    ((1-a)*x+a*y)^2 ≤ (1-a)*x^2+a*y^2 := by
  linarith [mul_nonneg (mul_nonneg ha (show 0 ≤ 1-a by linarith)) (sq_nonneg (x-y))]

theorem iteration (s t u r c : ℝ) (hs : 0 ≤ s)
    (h : u ≤ c+s*t) (hk : t ≤ c*(r-1)/(s-1)) (hs' : 1 < s) :
    u ≤ c*(s*r-1)/(s-1) := by
  have a := mul_le_mul_of_nonneg_left hk hs
  have d : 0 < s-1 := by linarith
  rw [← mul_div_assoc] at a
  have b := (le_div_iff₀ d).1 a
  apply (le_div_iff₀ d).2
  linarith [mul_le_mul_of_nonneg_right h d.le]

theorem norm_weight (a b : ℝ) :
    (a-b)^2*(4*a*b) ≤ (a^2-b^2)^2 := by
  linarith [show 0 ≤ (a-b)^4 by positivity]

theorem dyadic_series (r : ℝ) (h : 2*r^2=1) :
    r^2 < 1 ∧ r < 1 := by constructor <;> nlinarith

theorem displacement (a x e d y : ℝ) (hd : 0 ≤ d)
    (hp : e ≤ x^2*d/8)
    (hm : a ≥ x*y/2-2*e) :
    d*a + d^2*x^2 ≥ d*x*y/2 + d^2*x^2/2 := by
  linarith [mul_le_mul_of_nonneg_left hm hd,
    mul_le_mul_of_nonneg_left hp hd, mul_nonneg (sq_nonneg d) (sq_nonneg x)]

end Paths

end UnifiedTheory.Audit.WilsonWindingInfrared
