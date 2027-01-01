/-
  Deductions for centered products, variable mobility, and a Wilson shell rotation.
  These results concern finite identities and implications under stated inputs.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSelectedShellBounds
open Finset
open scoped RealInnerProductSpace

theorem weak_staple_margin (x : ℝ) (h : 5*(1-(1/10)^2/2)-1 ≤ x) :
    1 < x := by linarith

theorem untouched_face : (1:ℝ)/100+8*(1/1000)<1/10 := by norm_num

theorem variance_fourth (v m s : ℝ) (hv : 0 ≤ v) (hs : v ≤ s)
    (h : m-v^2 ≤ 4*s*v) : m ≤ 5*s*v := by
  linarith [mul_le_mul_of_nonneg_right hs hv]

theorem projection_correction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Q : E → E) (x y : E)
    (hp : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫)
    (hq : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫)
    (hpp : ∀ u, P (P u) = P u) (hqq : ∀ u, Q (Q u) = Q u)
    (hpq : ∀ u, P (Q u) = Q (P u)) :
    ⟪x-P x, y-Q y⟫ = ⟪x,y⟫ - ⟪P x,P y⟫ - ⟪Q x,Q y⟫ + ⟪P (Q x),P (Q y)⟫ := by
  have h₁ : ⟪P x,P y⟫ = ⟪P x,y⟫ := by rw [hp, hpp, hp]
  have h₂ : ⟪Q x,Q y⟫ = ⟪x,Q y⟫ := by rw [hq, hqq]
  have h₃ : ⟪P (Q x),P (Q y)⟫ = ⟪P x,Q y⟫ := by
    rw [hp, hpp, hpq y, hq, hqq, hp, hpq y]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h₁, h₂, h₃]
  ring

theorem far_projection_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Q : E → E) (x y : E) (hx : Q x = 0) (hy : P y = 0)
    (h : P 0 = 0) :
    ⟪P x,P y⟫ + ⟪Q x,Q y⟫ - ⟪P (Q x),P (Q y)⟫ = 0 := by
  simp only [hx,hy,h,inner_zero_left,inner_zero_right,add_zero,sub_zero]

theorem product_center (f p u z : ℝ) :
    f^2*(u+z)*z - (f-p)^2*u*z = f^2*z^2 + (2*f*u*p-u*p^2)*z := by ring

theorem mixed_identity (f g z u v p q : ℝ) :
    (f*z+u*p)*(g*z+v*q) -
      (f^2*z^2+(2*f*u*p-u*p^2)*z+g^2*z^2+(2*g*v*q-v*q^2)*z)/2 =
      -(f-g)^2*z^2/2 + (g-f)*z*(u*p-v*q) +
        u*p*(v*q)+z*(u*p^2+v*q^2)/2 := by ring

theorem adjacent_center (s r p h y g m : ℝ)
    (h₁ : r = s-2*m*p) (h₂ : h = g-m*y) :
    s*y/2-p*g = r*y/2-p*h := by rw [h₁,h₂]; ring

theorem common_shift (f g a b : ℝ) :
    f*g*a*b-(f^2*a*b+g^2*b*a)/2 = -(f-g)^2*a*b/2 := by ring

theorem mobility_difference (x y c : ℝ) :
    ((x^2+y^2)/2)*c = x*y*c+(x-y)^2*c/2 := by ring

theorem mixed_gradient (u v w : ℝ) :
    -(v-w)^2/4 ≤ (u+v)*(u+w) := by nlinarith [sq_nonneg (2*u+v+w)]

theorem weighted_pairing (b p g a d h r : ℝ)
    (hsq : 2*b*g+2*a-d ≤ b^2*p)
    (h₁ : -r*g ≤ a) (h₂ : -(b+h+r)*g ≤ a-d) :
    (b-h-2*r)*g ≤ b^2*p := by linarith

theorem smoothing_error (b p g a d : ℝ) (hb : 1 ≤ b) (hg : 0 ≤ g)
    (hsq : 2*b*g+2*a-d ≤ b^2*p) (h : d ≤ a+(b+1/12)*g) :
    a ≤ b^2*p := by linarith [mul_le_mul_of_nonneg_right hb hg]

theorem relative_frame_bound (dist contact correction t : ℝ)
    (hd : 0 ≤ dist) (ht : t ≤ 1/2)
    (h : dist ≤ contact+t*dist+correction) :
    dist ≤ 2*(contact+correction) := by
  linarith [mul_le_mul_of_nonneg_right ht hd]

theorem anchor_accumulation (u : ℕ → ℝ) (d : ℝ)
    (h : ∀ j, u (j+1) ≤ u j + d) (n : ℕ) :
    u n ≤ u 0 + (n : ℝ)*d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [h n]

theorem partition_velocity (a b f g x y : ℝ) :
    f*(a*x+(1-a)*y)-g*(b*x+(1-b)*y) =
      (f-g)*(a*x+(1-a)*y)+g*(a-b)*(x-y) := by ring

theorem projection_margin :
    (998:ℝ)/1000+1/200000<1 ∧ (-1:ℝ)+1/128 < -(991/1000) := by norm_num

theorem shell_margins (n : ℝ) (hn : n ≤ 33/25) :
    2*(33:ℝ)/100-991/1000 ≤ -(1/1000) ∧
    2*(33:ℝ)/100+n-2*(991/1000) ≤ -(1/1000) ∧
    3*(33:ℝ)/100-991/1000 ≤ -(1/1000) ∧
    n-991/1000-33/100 ≤ -(1/1000) ∧
    n-2+2*(33/100) ≤ -(1/50) := by
  constructor
  · norm_num
  constructor
  · linarith
  constructor
  · norm_num
  constructor <;> linarith

theorem trace_cost (a d p g : ℝ) (hp : 0 < p)
    (h : 64*(d-a) ≤ 8*12*p^2*g) :
    2*(d-a)/(3*p^2) ≤ g := by
  rw [div_le_iff₀ (by positivity : 0 < 3*p^2)]
  linarith

theorem combined_floor (p γ : ℝ) (hp : 0 < p) :
    (1-γ)*(4*(1/2)+2*(33/50-1/2))/(3*p^2) = 58*(1-γ)/(75*p^2) := by
  field_simp
  ring

theorem relative_gain (p γ : ℝ) (hp : 0 < p) :
    58*(1-γ)/(75*p^2) = (1+16/100)*(2*(1-γ)/(3*p^2)) := by
  field_simp
  ring

theorem symmetry_margins (n : ℝ) (hn : n ≤ 661/500) :
    -1+(1:ℝ)/128 < -(992/1000) ∧
    2*(661:ℝ)/2000-992/1000 ≤ -(1/2000) ∧
    2*(661:ℝ)/2000+n-2*(992/1000) ≤ -(1/2000) ∧
    3*(661:ℝ)/2000-992/1000 ≤ -(1/2000) ∧
    n-992/1000-661/2000 ≤ -(1/2000) ∧
    n-2+2*(661/2000) ≤ -(17/1000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem tilted_square (b p g a d h r z τ : ℝ)
    (hsq : z+2*τ*b*g+2*a-d ≤ (τ*b)^2*p)
    (h₁ : -r*g ≤ a) (h₂ : -(b+h+r)*g ≤ a-d) :
    z+((2*τ-1)*b-h-2*r)*g ≤ (τ*b)^2*p := by linarith

theorem transpose_decomposition {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (h : ⟪x,x⟫ = ⟪y,y⟫) :
    ⟪x+y,x-y⟫ = 0 ∧ ⟪x+y,x+y⟫ = 2*⟪x,x⟫ + 2*⟪x,y⟫ := by
  simp only [inner_add_left, inner_sub_right, inner_add_right, real_inner_comm y x, h]
  constructor <;> ring

theorem residual_control (g p q z loss : ℝ) (h : loss ≤ 4/5)
    (hg : p+q ≤ g) (hr : q ≤ z) :
    (4/5-loss)*p+(9/5-loss)*q ≤ (4/5-loss)*g+z := by
  linarith [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr h)]

theorem exchange_budget (s c d : ℝ) (hs : s ≤ d) (hc : c ≤ d/4) :
    (s+c)/2 ≤ 5*d/8 := by linarith

theorem exchange_cost (p q d : ℝ) (hs : p+q ≤ d) (hp : p ≤ 5*d/8) :
    (9/10)^2*(p/(4/5)+q/(9/5)) ≤ (513/640)*d := by linarith

theorem improved_trace (a d p g : ℝ) (hp : 0 < p)
    (h : 64*(d-a) ≤ 6*16*(513/640)*p^2*g) :
    (640/513)*2*(d-a)/(3*p^2) ≤ g := by
  rw [div_le_iff₀ (by positivity : 0 < 3*p^2)]
  linarith

theorem twenty_percent_gain (p γ : ℝ) (hp : 0 < p) (hγ : γ < 1) :
    (1+20/100)*(2*(1-γ)/(3*p^2)) = 4*(1-γ)/(5*p^2) ∧
    4*(1-γ)/(5*p^2) < (1-γ)*(2+2*(661/1000-1/2)*(640/513))/(3*p^2) := by
  constructor
  · field_simp
    ring
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_pos (sub_pos.mpr hγ) (pow_pos hp 2)]

theorem polynomial_block (w : ℝ) (ht : w < 1/2) :
    let η := (1/2-w)/4
    let u := (w+2*η+1/2)/2
    0 < η ∧ η < 1/2-w ∧ w+η < 1/2 ∧ w+2*η < u ∧ 2*u < 1 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem color_and_reading (c p m n : ℝ) (hc : 0 ≤ c) (hp : p ≤ m)
    (hm : c*m ≤ n) : c*p ≤ n := (mul_le_mul_of_nonneg_left hp hc).trans hm

theorem split_cost (x y z d a ε p : ℝ) (hp : 0 < p)
    (h₁ : 4*(1/2-a)/(3*p^2)-ε ≤ x)
    (h₂ : (640/513)*2*(d-1/2)/(3*p^2)-ε ≤ y)
    (h : x+y ≤ z) :
    (2+(1280/513)*(d-1/2))/(3*p^2) - 4*a/(3*p^2)-2*ε ≤ z := by
  have heq : (2+(1280/513)*(d-1/2))/(3*p^2) - 4*a/(3*p^2)-2*ε =
            4*(1/2-a)/(3*p^2)-ε + ((640/513)*2*(d-1/2)/(3*p^2)-ε) := by
    field_simp
    ring
  rw [heq]
  exact (add_le_add h₁ h₂).trans h

theorem force_range_constraint (s n t : ℝ)
    (h₁ : n-t-s < 0) (h₂ : n+2*s-2*t < 0) : 3*n < 4*t := by linarith

end UnifiedTheory.Audit.WilsonSelectedShellBounds
