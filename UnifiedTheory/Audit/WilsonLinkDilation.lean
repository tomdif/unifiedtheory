/-
Scalar implications of WILSON_LINK_DILATION.
No Haar integration, Gaussian identities or interval runs are assumed formalized.
-/
import UnifiedTheory.Audit.WilsonEigenvalueBudget
import Mathlib.Tactic.FieldSimp

open Finset
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonLinkDilation

theorem direct_face (b l u : ℝ) :
    b*l^2*(2+2*u)/2-b = b*l^2*u+b*(l^2-1) := by ring

theorem radial_slack (a R r : ℝ) (ha : 0 ≤ a) (hR : 0 < R) :
    a*r ≤ a*R/2 + a*r^2/(2*R) := by
  field_simp
  linarith [mul_nonneg ha (sq_nonneg (r-R))]

theorem parent_face (b s z a j u t R : ℝ) (hs : 0 < s) (hz : 0 < z) :
    b*(s*a^2+j^2/s+2*a*j*u)/(2*z) - b*(s+1/s)/2 + t*R/2 =
    b*a*j/z*u + b/2*((s*a^2+j^2/s)/z-s-1/s) + t*R/2 := by
  field_simp
  ring

theorem angular_split (x y a b : ℝ) :
    2*(x*a)*(y*b) ≤ x^2*a^2+y^2*b^2 := by
  linarith [sq_nonneg (x*a-y*b)]

theorem face_cost (n m1 m2 m3 m4 q1 q2 q3 q4 qt : ℝ)
    (h : m1+2*m2+3*m3+4*m4=4*n) :
    qt*n+2*(m1*q1+m2*q2+m3*q3+m4*q4) =
    (qt+8*q1)*n+2*m2*(q2-2*q1)+2*m3*(q3-3*q1)+2*m4*(q4-4*q1) := by
  linarith [congrArg (fun x : ℝ => x*q1) h]

theorem mean_square_shift (x y z a b : ℝ) :
    (x+a)*(y+b)+z = x*y+z+(x*b+a*y+a*b) := by ring

theorem second_harmonic (u : ℝ) : (2*u)^2 = 1+3*(1-4/3*(1-u^2)) := by ring

theorem gaussian_square (a h k u v : ℝ) :
    (a+h*u-k*v)^2 =
    a^2+2*a*h*u-2*a*k*v+h^2*u^2-2*h*k*(u*v)+k^2*v^2 := by ring

theorem cap_quadratic (a h k z : ℝ) (hk : 0 < k) :
    a+h*z-k*z^2 ≤ a+h^2/(4*k) := by
  field_simp
  linarith [sq_nonneg (2*k*z-h)]

theorem radial_interpolation (l : ℝ) (hl : l ≤ 1.06) (hp : 0 ≤ l) :
    4+8*l+8*l^2 ≤ 21.4688 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1.06+l by positivity)]

theorem angular_error : (0.08560:ℝ) + 0.00001 + 4*0.04^2/8 ≤ 0.0865 := by
  norm_num

theorem pressure_test {ι : Type*} (s : Finset ι) (c e p : ℝ)
    (a b m v : ι → ℝ)
    (hm : ∀ i ∈ s, v i ≤ m i)
    (hb : ∀ i ∈ s, 0 ≤ a i-p*b i)
    (hp : c+e+∑ i ∈ s, a i*m i ≤ p*(1+∑ i ∈ s, b i*m i)) :
    c-p+e+∑ i ∈ s, (a i-p*b i)*v i ≤ 0 := by
  have hx := sum_le_sum (s:=s) (fun i hi => mul_le_mul_of_nonneg_left (hm i hi) (hb i hi))
  calc
    _ ≤ c-p+e+∑ i ∈ s, (a i-p*b i)*m i := add_le_add_right hx _
    _ = c+e+∑ i ∈ s, a i*m i-p*(1+∑ i ∈ s, b i*m i) := by
      simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
      ring
    _ ≤ 0 := sub_nonpos.mpr hp

theorem pressure_restore (num den p : ℝ) (hd : 0 < den) (hh : num-p*den ≤ 0) :
    num/den ≤ p := (div_le_iff₀ hd).mpr (sub_nonpos.mp hh)

theorem degree_step (v w r f : ℝ) (hv : 0 ≤ v) (hw : 0 < w)
    (hr : 0 < r) (h : v ≤ w*r)
    (j : ℕ) (hx : v^j*f ≤ w^j*r^(j-1)) (hj : 1 ≤ j) :
    v^(j+1)*f ≤ w^(j+1)*r^j := by
  have z : j-1+1=j := Nat.sub_add_cancel hj
  calc
    _ = v^j*f*v := by rw [pow_succ]; ring
    _ ≤ w^j*r^(j-1)*(w*r) := mul_le_mul hx h hv (by positivity)
    _ = w^(j+1)*r^(j-1+1) := by rw [pow_succ, pow_succ]; ring
    _ = _ := by rw [z]

theorem repeat_numerics :
    2*(1.024:ℝ)*1.145/3 < 0.782 ∧
    (2*(1.05:ℝ))^3*1.164^2/24 < 0.782^2 ∧
    2*(1.05:ℝ)*1.164/5 < 0.782 := by norm_num

theorem traversal_price : (0.116456:ℝ)*1.211861 < 0.14114 := by norm_num

theorem six_link_price :
    (1.080704:ℝ)/0.967086*864*(0.141353^6+3*0.126180^6) < 0.019392 := by norm_num

theorem allowance (B L C : ℝ) (hb : B ≤ 0.02562) (hp : 0 ≤ B)
    (hl : 1.67219 ≤ L) (hc : C ≤ 0.019392) :
    B/L+C < 0.05805/1.67219 := by
  have hx : B/L ≤ 0.02562/1.67219 := by
    calc
      _ ≤ B/1.67219 := div_le_div_of_nonneg_left hp (by norm_num) hl
      _ ≤ _ := div_le_div_of_nonneg_right hb (by norm_num)
  linarith

end UnifiedTheory.Audit.WilsonLinkDilation

