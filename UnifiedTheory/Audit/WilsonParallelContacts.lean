/-
Finite algebra for WILSON_PARALLEL_CONTACTS.
No claim to formalize the transfer representation, geometric enumeration,
series implementation, interval data or propagation in volume.
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonParallelContacts

theorem face_rates :
    (1.078589:ℝ) ≤ 1.109028 * 0.97256 ∧
    (1.326602:ℝ) ≤ 1.078589 * 1.109028^2 ∧
    (1.837074:ℝ) ≤ 1.078589^2 * 1.109028^4 * 1.043866 ∧
    (1.078589:ℝ) ≤ 1.038552^2 := by norm_num

theorem visit_rates :
    (0.141030:ℝ) * 1.109028 ≤ 0.156650 ∧
    (0.141030:ℝ) ≤ 0.156650 * 0.90170 := by norm_num

theorem repeated_pass (m d distinct duplicates : ℕ)
    (h : d ≤ 2*distinct) (k : distinct + duplicates = m) :
    duplicates ≤ (2*m-d)/2 := by omega

theorem shares {x y z : ℕ} :
    (x+2*y+4*z)*2 = 2*x+4*y+8*z := by ring

theorem opposite_count {ι : Type*} (a : Finset ι) (p j : ι → ℕ)
    (k : ∀ i ∈ a, 1 ≤ j i) (n : ℕ) (c : ∑ i ∈ a, p i = 2*n) :
    4*n ≤ 2*(∑ i ∈ a, j i * p i) := by
  have h : ∑ i ∈ a, p i ≤ ∑ i ∈ a, j i * p i := by
    apply Finset.sum_le_sum
    intro i hi
    simpa using Nat.mul_le_mul_right (p i) (k i hi)
  omega

theorem average_powers {ι : Type*} (s : Finset ι) (n : ℕ) (hn : 0 < n)
    (k : s.card = n) (v : ι → ℝ) (hv : ∀ i ∈ s, 0 ≤ v i)
    (y : ℝ) (hy : 0 ≤ y) (h : y^n ≤ ∏ i ∈ s, v i) :
    y ≤ (∑ i ∈ s, v i)/(n:ℝ) := by
  have cp : (0:ℝ)< n := by exact_mod_cast hn
  have t := Real.geom_mean_le_arith_mean s (fun _ => 1) v (by simp)
    (by simpa [k] using cp) hv
  simp [k] at t
  have m := Real.rpow_le_rpow (pow_nonneg hy n) h (inv_nonneg.mpr cp.le)
  rw [← Real.rpow_natCast_mul hy, mul_inv_cancel₀ cp.ne', Real.rpow_one] at m
  exact m.trans t

theorem pass_average {ι : Type*} (s : Finset ι) (l P : ℕ) (hl : 0 < l)
    (k : s.card = 2*l) (p : ι → ℕ) (h : 4*P ≤ ∑ i ∈ s, p i)
    (d : ι → ℝ) (hd : ∀ i ∈ s, 0 ≤ d i)
    (f a : ℝ) (hf : 0 ≤ f) (ha : 1 ≤ a) (b : f ≤ a^2) :
    f^P * (∏ i ∈ s, d i) ≤
      (∑ i ∈ s, (a^l)^(p i) * (d i)^(2*l)) / ((2*l:ℕ):ℝ) := by
  have ha' : 0 ≤ a := by linarith
  have dd := Finset.prod_nonneg hd
  apply average_powers s (2*l) (by omega) k _
    (fun i hi => mul_nonneg (by positivity) (pow_nonneg (hd _ hi) _)) _
    (mul_nonneg (by positivity) dd)
  rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    (f^P)^(2*l) ≤ ((a^2)^P)^(2*l) :=
      pow_le_pow_left₀ (pow_nonneg hf _) (pow_le_pow_left₀ hf b _) _
    _ = a^(l*(4*P)) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ a^(l*(∑ i ∈ s, p i)) := pow_le_pow_right₀ ha (Nat.mul_le_mul_left _ h)
    _ = _ := pow_mul _ _ _

theorem parent_two :
    (0.867:ℝ)^2 ≤ 2*(1-0.429) := by norm_num

theorem parent_three :
    (0.867:ℝ)^3 ≤ (1-0.429)+2*(1-2*0.429) := by norm_num

theorem parent_four_or_more (n : ℕ) (hn : 4 ≤ n) :
    (0.867:ℝ)^n ≤ (n:ℝ)*(1-2*0.429) := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.867)
     (by norm_num : (0.867:ℝ) ≤ 1) hn).trans ?_
  linarith

theorem v_field (v a b t : ℝ) :
    v/4 - t*a + (v/4 - t*b) = v/2 - t*(a+b) := by ring

theorem two_endpoint (x a b c : ℝ) (h : 1-x^2 ≠ 0)
    (u : c = x*(a-x*b)+x^2*c) :
    c = x/(1-x^2)*a - x^2/(1-x^2)*b := by
  field_simp
  linear_combination u

theorem pass_product (e f g k x y z w : ℝ) :
    e*(g*x-k*y)-f*(g*z-k*w) = e*g*x-e*k*y-f*g*z+f*k*w := by ring

theorem green_identity (g k b c x : ℝ) (h : k^2 = g*(1+g)) :
    k*((1+g)*x-k*b) - g*((1+g)*c-k*x-1) =
      g-g*(1+g)*(b+c)+k*(1+2*g)*x := by
  linear_combination -b*h

theorem subset_difference (a b x y : ℝ) :
    a*x - b*y = (a-b)*x + b*(x-y) := by ring

theorem exclusion_step (p q : ℝ) : p + q - q = p := by ring

theorem parity_step (p q : ℝ) : (p+q + (p-q))/2=p ∧ (p+q - (p-q))/2=q := by
  constructor <;> ring

theorem inverse_error (u v r R s t a b : ℝ)
    (hu : |u| ≤ a) (hv : |u-v| ≤ b)
    (hr : |r-R| ≤ s) (ht : |R| ≤ t) :
    |u*r-v*R| ≤ a*s+b*t := by
  rw [show u*r-v*R = u*(r-R)+(u-v)*R by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hu hr (abs_nonneg _) ((abs_nonneg _).trans hu))
    (mul_le_mul hv ht (abs_nonneg _) ((abs_nonneg _).trans hv))

theorem disk_truncation (c d x y b : ℝ) (hb : 1 < b)
    (hc : 0 ≤ c) (hc' : c ≤ b) (hd : 0 ≤ d) (hd' : d ≤ b)
    (hx : 0 ≤ x) (hx' : x ≤ b) (hy : 0 ≤ y) (hy' : y ≤ b) :
    0 ≤ (c*x+d*y)/b^2 + c*d/b^3 ∧ (c*x+d*y)/b^2 + c*d/b^3 ≤ 3 := by
  have pb : 0 < b := by linarith
  have h : c*x+d*y ≤ 2*b^2 := by
    have a := mul_le_mul hc' hx' hx pb.le
    have z := mul_le_mul hd' hy' hy pb.le
    nlinarith
  have k : c*d ≤ b^3 :=
    (mul_le_mul hc' hd' hd pb.le).trans (by
      nlinarith [mul_le_mul_of_nonneg_right hb.le (sq_nonneg b)])
  have h₁ : (c*x+d*y)/b^2 ≤ 2 := (div_le_iff₀ (by positivity)).mpr h
  have h₂ : c*d/b^3 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using k)
  exact ⟨by positivity, by linarith⟩

theorem quadrant_charge (x y : ℝ) (hy : 0 ≤ y)
    (h : 2*x + y ≤ 0.131970) :
    (x+y)^2 ≤ x^2 + 0.131970*y := by
  nlinarith [mul_le_mul_of_nonneg_right h hy]

theorem class_sum (x y a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a+b+c ≤ y) (hx : 0 ≤ x) :
    (x+a)^2+(x+b)^2+(x+c)^2 ≤ 3*x^2+2*x*y+y^2 := by
  have hh : (a+b+c)^2 ≤ y^2 := pow_le_pow_left₀ (by positivity) h _
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc,
    mul_le_mul_of_nonneg_left h hx]

theorem previous :
    let m : ℝ := 0.131970
    let x : ℝ := 0.001015
    0.000674*0.191773+
    0.006782*0.034859+(m-0.006782)*0.007890+
    0.001790*0.046670+(m-0.001790)*0.005960+
    0.013122*0.012044+(m-0.013122)*0.002065+
    0.010640*0.005127+(m-0.010640)*0.000710+
    0.015687*0.001813+(m-0.015687)*0.000266+
    0.003737*0.005030+(m-0.003737)*0.000599+
    0.004093*0.000727+(m-0.004093)*0.000091+
    0.017046*0.000208+(m-0.017046)*0.000039+
    0.002969*0.001331+(m-0.002969)*0.000142+
    m*0.036820+3*x^2+2*x*0.005565+0.005565^2 = 0.007861354867 := by norm_num

theorem old_rates :
    (0.01020:ℝ) ≤ 0.01030 ∧ (0.01030:ℝ) ≤ 0.31858^4 ∧
    (2:ℝ)*(0.001015+0.005565+0.00435)+0.000454 < 0.131970 := by norm_num

theorem total (a b c d z : ℝ) (ha : a ≤ 0.01663)
    (hb : 0 ≤ b) (hb' : b ≤ 0.00435)
    (hc : 0 ≤ c) (hc' : c ≤ 0.00136)
    (hd : 0 ≤ d) (hd' : d ≤ 0.00056)
    (hz : z ≤ 0.007861354867+0.131970*a+
       6*0.001015*b+2*0.005565*max b (max c d)+3*b^2+3*c^2+d^2) :
    z < 0.01020 := by
  have h : max b (max c d) ≤ 0.00435 :=
    max_le hb' (max_le (by linarith) (by linarith))
  linarith [pow_le_pow_left₀ hb hb' 2, pow_le_pow_left₀ hc hc' 2,
     pow_le_pow_left₀ hd hd' 2]

end UnifiedTheory.Audit.WilsonParallelContacts
