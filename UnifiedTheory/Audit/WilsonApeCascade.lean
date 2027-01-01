/-
Local stencil identities and propagation bounds in WILSON_APE_CASCADE
and WILSON_PIN_CASCADE. The analytic estimates are outside this module.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonApeCascade

theorem parity_zero (a r x y : ℝ) :
    (a*x-r*(x-y))^2+(a*y+r*(x-y))^2 =
    a^2*(x^2+y^2)-2*r*(a-r)*(x-y)^2 := by ring

theorem parity_one (b c x y z : ℝ) :
    (b*x-c*((x-y)+z))^2+(b*y+c*((x-y)+z))^2 =
    2*((b*(x+y)/2)^2 + ((b/2-c)*(x-y)-c*z)^2) := by ring

theorem abutting (x y : ℝ) :
    (x+y)^2 = 2*(x^2+y^2)-(x-y)^2 := by ring

theorem ordered_pairs (p q r s : ℝ) :
    (p+3*q)^2+(p+3*r)^2+(p+3*s)^2+
    (q+3*p)^2+(q+3*r)^2+(q+3*s)^2+
    (r+3*p)^2+(r+3*q)^2+(r+3*s)^2+
    (s+3*p)^2+(s+3*q)^2+(s+3*r)^2 =
    24*(p^2+q^2+r^2+s^2)+6*(p+q+r+s)^2 := by ring

theorem ordered_pairs_cancel (z a b c d : ℝ)
    (h : a+b+c+d=0)
    (hz : z=24*(a^2+b^2+c^2+d^2)+6*(a+b+c+d)^2) :
    z=24*(a^2+b^2+c^2+d^2) := by rw [hz,h]; ring

theorem parity_two (x y : ℝ)
    (h : 0 ≤ x) (k : 0 ≤ y) (hu : x ≤ 4) (ku : y ≤ 4) :
    2*(x+y) ≤ 16-(4-x)*(4-y) := by
  linarith only [mul_nonneg h (sub_nonneg.mpr ku),
                  mul_nonneg k (sub_nonneg.mpr hu)]

theorem ape2_cost (u v w : ℝ) :
    (32*u-6*v+24*u-2*w)/100=14/25*u-(6*v+2*w)/100 := by ring

theorem sym19_odd (u v : ℝ) :
    8*(16*(3*u-3*v/4)+24*v)=384*u+96*v := by ring

theorem sym19_two (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ux : x ≤ 4) (uy : y ≤ 4) (uz : z ≤ 4) :
    72*((4-x)*(4-y)+(4-x)*(4-z)+(4-y)*(4-z)) ≤
      3456-288*(x+y+z) := by
  linarith only [parity_two x y hx hy ux uy, parity_two x z hx hz ux uz,
                 parity_two y z hy hz uy uz]

theorem sym19_cost (u v w : ℝ) :
    ((3200*u-768*v)+(384*u+96*v)+(3456*u-288*w))/18496 =
      110/289*u-(672*v+288*w)/18496 := by ring

theorem sym19_gradient (u v w : ℝ) (hv : 0 ≤ v) :
    110/289*u-(672*v+288*w)/18496 ≤
        (14/25)*u - 9/578*(v+w) + (110/289-14/25)*u := by
  linarith

theorem common_constants :
    (110:ℝ)/289 < 14/25 ∧ (14:ℝ)/25 < 1 ∧ (9:ℝ)/578 < 2/100 := by
  norm_num

theorem recursion_upper (c q b t y : ℝ)
    (ht : 0 ≤ t) (h : 1+(q+14/25*c+b)*t ≥ y)
    (hc : q+b ≤ 11/25*c) : y ≤ 1+c*t := by
  linarith only [h,mul_le_mul_of_nonneg_right hc ht]

theorem recursion_lower (c q b t y : ℝ)
    (ht : 0 ≤ t) (h : c*(1-q*t)+b*t ≤ y)
    (hc : c*q ≤ b) : c ≤ y := by
  linarith only [h,mul_le_mul_of_nonneg_right hc ht]

theorem exponential_group (a b c : ℝ) (j : ℕ)
    (h : 0 ≤ a) (k : a ≤ c) (g : 0 ≤ b) (t : b ≤ (14/25)^j) :
    a*b ≤ c*(14/25)^j := by exact mul_le_mul k t g (h.trans k)

theorem parent_chain (x : ℕ → ℝ) (e : ℝ)
    (h : ∀ n : ℕ, x (n+1) ≤ x n+e) (n : ℕ) :
    x n ≤ x 0+(n:ℝ)*e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [h n,ih]

theorem prefix_norm (N a t : ℝ) (h : 0 ≤ N)
    (ht : t ≤ 1/2) (hn : N ≤ a+t*N) :
    N ≤ 2*a := by
  linarith only [hn,mul_le_mul_of_nonneg_right ht h]

theorem power_budget (D k : ℝ) :
    D^4*(k^4*(k^4*(D^2*k^2))^3+k^16*(k^2*(D^2*k^2))*(D^2*k^2)^2)=
    D^10*(k^22+k^24) := by ring

theorem shape_budget (D k : ℝ) :
    D^4*k^16*(D^2*k^2)^2=D^8*k^20 := by ring

theorem witness_charge (d M : ℝ) (hd : 0 < d) (hi : d ≤ M) :
    d ≤ M^2*(1/d) := by
  rw [← div_eq_mul_one_div,le_div_iff₀ hd]
  nlinarith

theorem active_bound (p f g : ℝ) (hf : 0 < f) (hg : (1-p)*f ≤ g) :
    1-g/f ≤ p := by
  rw [sub_le_comm,le_div_iff₀ hf]
  exact hg

end UnifiedTheory.Audit.WilsonApeCascade
