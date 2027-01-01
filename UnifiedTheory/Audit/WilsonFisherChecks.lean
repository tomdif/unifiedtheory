/-
Selected deductions in the spatial operator, Fisher and exact-cube arguments.
Analytic lifts, physical transfer inputs and limit arguments are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonFisherChecks

theorem poisson_gap (q y : ℝ) :
    (1+q^2+2*q*y)*(1+q^2-2*q*y)-(1-q^2)^2
      = 4*q^2*(1-y^2) := by ring

theorem poisson_secant (q y : ℝ) (hq : q^2 < 1) (hy : y^2 ≤ 1) :
    (1-q^2)/(1+q^2-2*q*y) ≤ (1+q^2+2*q*y)/(1-q^2) := by
  have ha : 0 < 1-q^2 := by linarith
  have hv : 0 < 1+q^2-2*q*y := by
    by_contra! h
    have hsq : (q-y)^2 = 0 := by nlinarith [sq_nonneg (q-y)]
    have hq' : q=y := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    subst q
    linarith
  apply (div_le_div_iff₀ hv ha).mpr
  nlinarith [poisson_gap q y, mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hy)]

theorem supporting_slope (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β) :
    |β-α| ≤ α+β ∧ (α+β)+(β-α)=2*β := by
  constructor
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · ring

theorem tied_velocity {ι : Type*} (J : Finset ι) (w v : ι → ℝ) (a : ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i)
    (h : ∑ i ∈ J, w i*(v i-a) = 0) :
    ∑ i ∈ J, w i*a^2 ≤ ∑ i ∈ J, w i*(v i)^2 := by
  have h' : 0 ≤ ∑ i ∈ J, w i*(v i-a)^2 :=
    sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have key : (∑ i ∈ J, w i*(v i)^2) - (∑ i ∈ J, w i*a^2) =
       (∑ i ∈ J, w i*(v i-a)^2) + 2*a*∑ i ∈ J, w i*(v i-a) := by
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [h] at key
  linarith

theorem mixed_entropy (a b c d : ℝ) (h : a^2 ≤ b*c)
    (hb : 0 ≤ b) (hc : c ≤ d+29*b) :
    (3*a)^2 ≤ 9*b*(d+29*b) := by
  nlinarith [mul_le_mul_of_nonneg_left hc hb]

theorem diagonal_optimum (r : ℝ) (hr : 1 < r) :
    3125/108 ≤ r^5/(r-1)^2 := by
  have hr' : 0 < r-1 := by linarith
  have a : 0 < (r-1)^2 := by positivity
  apply (le_div_iff₀ a).mpr
  have b : 0 ≤ (3*r-5)^2 * (12*(r-1)^3+76*(r-1)^2+216*(r-1)+27) := by
    positivity
  have c : 108*r^5-3125*(r-1)^2 = (3*r-5)^2 * (12*(r-1)^3+76*(r-1)^2+216*(r-1)+27) := by ring
  linarith

theorem diagonal_value : (5/3:ℝ)^5/(5/3-1)^2=3125/108 ∧
    (3125:ℝ)/108 < 29 := by norm_num

theorem log_change (F H b u v w y : ℝ)
    (hF : u = 4*(F-H)) (hFF : v=4*u-4*w)
    (h : y ≤ v+(b-1)*u+16*b^2*(H-F)) :
    y+4*w ≤ (16*b^2-4*b-12)*(H-F) := by
  rw [hFF,hF] at h
  linarith

theorem fisher_bound (F H k I w : ℝ) (h : I+4*w ≤
    (16*2^2-4*2-12)*(H-F))
    (hH : H ≤ k) (hF : -F ≤ 15*k) : I+4*w ≤ 704*k := by
  linarith

theorem integrated_fisher (x y u a B : ℝ)
    (h : u+4*(y-x) ≤ 704*a*B) (hx : x ≤ B) (hy : 0 ≤ y) :
    u ≤ (704*a+4)*B := by linarith

theorem centered_derivative {ι : Type*} (J : Finset ι)
    (d t : ι → ℝ) (L : ℝ) (h : ∑ i ∈ J, d i = 0) :
    (∑ i ∈ J, d i*(L*t i+1-(t i)^2))
        = ∑ i ∈ J, d i*(L*t i-(t i)^2) := by
  calc
    _ = ∑ i ∈ J, (d i*(L*t i-(t i)^2)+d i) :=
      sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [sum_add_distrib, h, add_zero]

theorem balanced_l2 {ι : Type*} (J : Finset ι) (s t w : ι → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (ht : ∀ i ∈ J, |t i| ≤ 1) :
    (∑ i ∈ J, s i * (w i*(L*t i-(t i)^2)))^2 ≤
      (∑ i ∈ J, (s i)^2) * ((L+1)^2 * ∑ i ∈ J, (w i*t i)^2) := by
  refine (sum_mul_sq_le_sq_mul_sq J s (fun i => w i*(L*t i-(t i)^2))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun _ _ => sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨h₁,h₂⟩ := abs_le.mp (ht i hi)
  have hsq : (L-t i)^2 ≤ (L+1)^2 := by
    nlinarith [mul_nonneg hL (sub_nonneg.mpr h₂),mul_nonneg hL (show 0 ≤ 1+t i by linarith)]
  have a := mul_le_mul_of_nonneg_right hsq (sq_nonneg (w i*t i))
  rw [show (w i*(L*t i-(t i)^2))^2 = (L-t i)^2 * (w i*t i)^2 by ring]
  exact a

theorem error_scale : (1024:ℝ)^2*65 ≤ 8256^2 ∧
    (8256+101:ℝ)^2*21 < (50000*0.855)^2 ∧
    (8256+1:ℝ)^2*21 < (40000*0.979)^2 ∧
    (708:ℝ) < 27^2 := by norm_num

theorem close_running_max (A B D : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hm : B ≤ A)
    (h : A^2 ≤ B^2 + 0.01*A^2+1080000*A*D) :
    A ≤ 2*B+1200000*D := by
  have hb : B^2 ≤ A*B := by nlinarith
  apply le_of_mul_le_mul_left _ hA
  linarith [mul_nonneg hA.le hB,sq_nonneg A]

theorem iterate_cost (old next a : ℝ) (ha : a < 1)
    (h : next ≤ old+a*next) : next ≤ old/(1-a) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-a)).mpr
  linarith

theorem iteration_constants : (1200000:ℝ)*10^(-7:ℤ) ≤ 0.12 ∧
    4*(1200000:ℝ)/10000000=0.48 ∧ (0.48:ℝ)<1 := by norm_num

theorem half_trace {ι : Type*} (J : Finset ι) (z : ι → ℝ) (t : ℝ)
    (h : ∀ i ∈ J, z i ≤ t) (hn : ∀ i ∈ J, 0 ≤ z i) :
    (∑ i ∈ J, (z i)^2) ≤ t * ∑ i ∈ J, z i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h i hi) (hn i hi)


theorem cell_square (s x y : ℝ) (h : |s| ≤ x+3*y) :
    s^2 ≤ 2*x^2+18*y^2 := by
  obtain ⟨a,b⟩ := abs_le.mp h
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),sq_nonneg (x-3*y)]

theorem cell_chain {ι : Type*} (J : Finset ι) (w I : ι → ℝ) (d : ℝ)
    (hn : ∀ i ∈ J, 0 ≤ w i) (hu : ∀ i ∈ J, w i ≤ d)
    (hi : ∀ i ∈ J, 0 ≤ I i) :
    (∑ i ∈ J, (w i)^2*I i) ≤ d^2 * ∑ i ∈ J, I i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi'
  exact mul_le_mul_of_nonneg_right (by nlinarith [hn i hi',hu i hi']) (hi i hi')

theorem grid_budget (e d : ℝ) (h : |e| ≤ (4/10^12)*d) :
    42*d^2+12744*e^2 ≤ (7*d)^2 := by
  obtain ⟨a,b⟩ := abs_le.mp h
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b), sq_nonneg d]

theorem grid_constants : (8300:ℝ)*7*27 < 0.98*2000000 ∧
    18*708=12744 ∧ (4:ℝ)*2000000/10^8=0.08 ∧
    (1:ℝ)/(1+0.032)^2>0.9369 := by norm_num

end UnifiedTheory.Audit.WilsonFisherChecks
