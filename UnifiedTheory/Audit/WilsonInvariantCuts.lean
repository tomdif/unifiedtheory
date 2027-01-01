/-
Finite algebra in the frame, heat propagation and alternating cut tests.
The Wilson integral estimates, Schatten bounds, spectral projection,
matrix dilations, word limits, and analytic translation arguments are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonInvariantCuts

theorem shells (d : ℝ) :
    (2*d+1)^4-(2*d-1)^4=64*d^3+16*d := by ring

theorem signed_difference (x : ℝ) (hx : 0 < x) :
    (1-x)^3 * (1-1/x)^3 = -(1-x)^6/x^3 := by
  field_simp
  ring

theorem pair_lower (e f r z : ℝ)
    (h : (1-r)*(e+f) ≤ e+f+2*z) :
    -(2*z) ≤ r*(e+f) := by linarith

theorem square_expansion (w v z : ℝ) :
    -(w^2+v^2)*z = -(2*w*v)*z-(w-v)^2*z := by ring

theorem weighted_pair (w v e f r z : ℝ)
    (h : -(2*z) ≤ r*(e+f)) :
    -(2*(w-v)^2*z) ≤ (w-v)^2*r*(e+f) := by
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (w-v))]

theorem balance (a d t m : ℝ) (ht : (m+a/2)*t=d) :
    -d+a*t/2 = -m*t := by linarith

theorem mixed_product (a b c d : ℝ) :
    a*b-c*d = (a-c)*b+c*(b-d) := by ring

theorem little_filter (a m p z c e : ℝ)
    (h1 : e ≤ m*z) (h2 : m*z < p*a) (h3 : p*a-e ≤ c) :
    0 < c := by linarith

theorem tangent_nonnegative (t c : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ c) (n : ℕ) :
    c^(n+1)+((n:ℝ)+1)*c^n*(t-c) ≤ t^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih ht
    have he : 0 ≤ ((n:ℝ)+1)*c^n*(t-c)^2 := by positivity
    rw [Nat.cast_succ, pow_succ t (n+1)]
    rw [pow_succ c (n+1), pow_succ c n] at *
    nlinarith only [h,he]

theorem tangent_even_or_linear (t c : ℝ) (hc : 0 ≤ c) (n : ℕ)
    (hp : 0 ≤ t^(n+1) ∨ 0 ≤ t ∨ n=0) :
    c^(n+1)+((n:ℝ)+1)*c^n*(t-c) ≤ t^(n+1) := by
  by_cases ht : 0 ≤ t
  · exact tangent_nonnegative t c ht hc n
  have ht' := lt_of_not_ge ht
  rcases hp with hp | h | h
  · refine le_trans ?_ hp
    have hb : 0 ≤ (n:ℝ)*c^n*c := by positivity
    have hn : 0 ≤ ((n:ℝ)+1)*c^n := by positivity
    rw [pow_succ]
    nlinarith only [hb,mul_nonpos_of_nonneg_of_nonpos hn ht'.le]
  · exact (ht h).elim
  · subst n
    simp

theorem cosine_step (t c : ℝ) (hc : 0 ≤ c) (n : ℕ)
    (hp : 0 ≤ t^(n+1) ∨ 0 ≤ t ∨ n=0) :
    ((n:ℝ)+1)*c^n*t - (n:ℝ)*c^(n+1) ≤ t^(n+1) := by
  have h := tangent_even_or_linear t c hc n hp
  rw [pow_succ c n] at *
  linarith

theorem averaged_cosine (n : ℕ) (c z N r L : ℝ) (hc : 0 ≤ c)
    (hz : c*N ≤ z) (hr : r ≤ N)
    (h : ((n:ℝ)+1)*c^n*z-(n:ℝ)*c^(n+1)*r ≤ L) :
    c^(n+1)*N ≤ L := by
  have h1 := mul_le_mul_of_nonneg_left hz (show 0 ≤ ((n:ℝ)+1)*c^n by positivity)
  have h2 := mul_le_mul_of_nonneg_left hr (show 0 ≤ (n:ℝ)*c^(n+1) by positivity)
  rw [pow_succ c n] at *
  linarith

theorem small_norm_loss (r e M : ℝ) (hr : 0 ≤ r) (hh : r ≤ e*M) :
    r^2 ≤ e^2*M^2 := by nlinarith

theorem counting_contradiction (N z c s e : ℝ) (hN : 0 < N)
    (hc : s+e < c) (hl : c*N ≤ z) (hu : z ≤ s*N+e*N) : False := by
  linarith [mul_lt_mul_of_pos_right hc hN]

theorem two_stage_squares (m a b x y : ℝ)
    (hb : 0 ≤ b) (hx : x^2 ≤ a*b)
    (hy : a ≤ m) (hz : y ≤ x^2) : y ≤ m*b := by
  exact le_trans hz (le_trans hx (mul_le_mul_of_nonneg_right hy hb))

theorem invariant_count (m a t d r x : ℝ) (hm : 0 < m) (ha : 0 ≤ a)
    (h : m*a ≤ x) (hh : x^2 ≤ m*(t*m+d*(1-t)*r)) :
    (a^2-t)*m ≤ d*(1-t)*r := by
  apply le_of_mul_le_mul_left _ hm
  have he : (m*a)^2 ≤ x^2 := by nlinarith only [h,show 0 ≤ m*a by positivity]
  nlinarith only [hh,he]

theorem positive_part (m a d h x : ℝ) (hm : 0 < m)
    (hx : x^2 ≤ m*(a^2*m+d*h)) :
    2*a*(x-m*a) ≤ d*h := by
  apply le_of_mul_le_mul_left _ hm
  nlinarith only [hx,sq_nonneg (x-a*m)]

theorem threshold_envelope (a x : ℝ) :
    2*a*(x-a) ≤ x^2-a^2 := by
  nlinarith only [sq_nonneg (x-a)]

theorem moment_ratio (r X Y d : ℝ) (h : 2 < r)
    (hi : 2*X/((r-1)*r) ≤ d*(2*Y/((r-2)*r))) :
    X ≤ d*((r-1)/(r-2))*Y := by
  have h1 : 0 < r-1 := by linarith
  have h2 : 0 < r-2 := by linarith
  have hr : 0 < r := by linarith
  field_simp at hi ⊢
  linarith

theorem three_axes (a b c : ℝ) (ha : 1/2 ≤ a) (hb : 1/2 ≤ b)
    (hc : 1/2 ≤ c) : 1/8 ≤ a*b*c := by
  have h : (1:ℝ)/4 ≤ a*b := by nlinarith
  nlinarith only [mul_le_mul h hc (by norm_num) (by linarith : 0 ≤ a*b)]

theorem fejer_retention (w x : ℝ) (hw : 1/8 ≤ w) (hx : 0 ≤ x) :
    x ≤ 64*(w^2*x) := by
  have h : 1 ≤ 64*w^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right h hx]

theorem powered_count (a s t : ℝ) (n : ℕ) (hs : 0 ≤ s)
    (ha : s ≤ a) (ht : a^n ≤ t) : s^n ≤ t := by
  exact le_trans (pow_le_pow_left₀ hs ha n) ht

end UnifiedTheory.Audit.WilsonInvariantCuts
