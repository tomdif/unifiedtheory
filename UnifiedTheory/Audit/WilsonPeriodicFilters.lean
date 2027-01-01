/-
Scalar bounds for the finite clock and sampled edge notes.
No assertion on the Wilson limit, spectral reconstruction or the
Fourier approximation is assumed as a new axiom.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonPeriodicFilters

def fold (s : ℝ) := 1-(1-s)^2

theorem fold_product (s : ℝ) : fold s = s*(2-s) := by unfold fold; ring

theorem fold_unit (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 2) :
    0 ≤ fold s ∧ fold s ≤ 1 := by
  constructor
  · rw [fold_product]
    exact mul_nonneg hs (by linarith)
  · unfold fold
    linarith [sq_nonneg (1-s)]

theorem fold_strict (s u : ℝ) (h : s < u) (hu : u ≤ 1) : fold s < fold u := by
  unfold fold
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 2-s-u by linarith)]

theorem fold_interval (s a : ℝ) (hs : s ≤ 1) (ha : 0 ≤ a) :
    1-a^2 < fold s ↔ 1-a < s := by
  unfold fold
  constructor
  · intro h
    by_contra! h'
    nlinarith
  · intro h
    nlinarith [mul_pos (show 0 < s-(1-a) by linarith)
      (show 0 < a+1-s by linarith)]

theorem fold_outside (s x : ℝ) (hs : 2 ≤ s) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1-2*fold s*x ≤ 2*(s-1)^2-1 ∧ 1 ≤ 1-2*fold s*x := by
  have hf : fold s ≤ 0 := by rw [fold_product]; nlinarith
  have ha := mul_nonneg_of_nonpos_of_nonpos hf (show x-1 ≤ 0 by linarith)
  have hb := mul_nonpos_of_nonpos_of_nonneg hf hx
  unfold fold at *
  constructor <;> linarith

theorem difference (s : ℝ) (j : ℕ) :
    s^(j+1)-2*s^(j+2)+s^(j+3) = s*(1-s)^2*s^j := by
  simp only [pow_add]
  ring

theorem coefficient (s : ℝ) (j : ℕ) :
    s*(1-s)^2*(fold s)^j =
    (s^(j+1)-2*s^(j+2)+s^(j+3))*(2-s)^j := by
  rw [fold_product,mul_pow, difference]
  ring

theorem window_pos (s p : ℝ) (hs : 0 ≤ s) : 0 ≤ s*p^2 :=
  mul_nonneg hs (sq_nonneg p)

theorem zero_mode (p : ℝ) : (1:ℝ)*(p-p)^2 = 0 := by ring

theorem clock (N n : ℕ) (hn : 2 ≤ n) (hN : 6*n ≤ N) :
    2*(2*n-2)+3 < N ∧ 4*n+1 < N ∧ 27+48*(n-1)+N ≤ 9*N := by omega

theorem fourier_clock (N : ℕ) (hN : 12 ≤ N) :
    4*(N/6)+1 < N ∧ N ≤ 12*(N/6) ∧ 48*(N/6)+N ≤ 9*N := by omega

theorem backward_cube (s : ℝ) (h : 2 ≤ s) : (2*(s-1))^3 ≤ s^4 := by
  have id : 27*s^4-256*(s-1)^3 = (s-4)^2*(27*s^2-40*s+16) := by ring
  have a : 0 ≤ 27*s^2-40*s+16 := by nlinarith
  have b := mul_nonneg (sq_nonneg (s-4)) a
  have c := pow_nonneg (show 0 ≤ s-1 by linarith) 3
  linarith

theorem backward_power (s : ℝ) (h : 2 ≤ s) (n : ℕ) :
    ((2*(s-1))^(4*n))^3 ≤ s^(16*n) := by
  have hm : 0 ≤ s-1 := by linarith
  rw [← pow_mul, show 4*n*3=3*(4*n) by omega, pow_mul,
       show 16*n=4*(4*n) by omega, pow_mul s]
  exact pow_le_pow_left₀ (by positivity) (backward_cube s h) _

theorem backward_bound (s : ℝ) (hs : 2 ≤ s) (N n : ℕ)
    (hn : 2 ≤ n) (hN : 6*n ≤ N) :
    (s^3*(2*(s-1))^(4*(n-1)))^9 * s^N ≤ (s^N)^9 := by
  have a := (clock N n hn hN).2.2
  have h := backward_power s hs (n-1)
  have hm : 0 ≤ s-1 := by linarith
  have b : ((2*(s-1))^(4*(n-1)))^9 ≤ s^(48*(n-1)) := by
    rw [show (9:ℕ) = 3*3 by decide, pow_mul]
    have h' := pow_le_pow_left₀ (show 0 ≤ ((2*(s-1))^(4*(n-1)))^3 by positivity) h 3
    rw [← pow_mul s,show 16*(n-1)*3=48*(n-1) by omega] at h'
    exact h'
  rw [mul_pow,← pow_mul,← pow_mul s N]
  have h' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left b (show 0 ≤ s^(3*9) by positivity))
    (show 0 ≤ s^N by positivity)
  apply h'.trans
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by omega)

theorem small_backward (s t : ℝ) (hs : 1 ≤ s) (hu : s ≤ 2) (ht : s-1 ≤ 2*t) :
    2*s*(1-s)^2 ≤ 16*t^2 := by
  have h₀ : (1-s)^2 ≤ 4*t^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (1-s))]

theorem near_backward (s l u : ℝ) (hs : 1 ≤ s) (hu : s ≤ 3/2)
    (hl : s-1 ≤ s*l) (ht : u ≤ 2*(s-1)) : u ≤ 3*l := by
  have hp : 0 ≤ l := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ s*l) (by linarith)
  nlinarith

theorem spectral_price (a b d s e : ℝ) (ha : 0 < a) (h : a*b ≤ d)
    (he : d-s ≤ e) : b ≤ (s+e)/a := by
  rw [le_div_iff₀ ha]
  linarith

theorem lower_moment (M N U r v : ℝ) (hv : 0 < v)
    (ht : r*M ≤ N) (hu : N ≤ v*(M-U)) :
    U ≤ (1-r/v)*M := by
  field_simp
  linarith

theorem upper_moment (M N U r v : ℝ) (hv : 0 < v)
    (ht : v*(M-U) ≤ N) (hu : N ≤ r*M) :
    (1-r/v)*M ≤ U := by
  field_simp
  linarith

theorem dilation_price (p u v : ℝ) (d : ℕ) (hv : 0 < v)
    (hp : 0 ≤ p) (h : p ≤ u) :
    ((p/v)^d)^2 ≤ (u/v)^(2*d) := by
  rw [mul_comm 2 d,pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h hv.le) d) 2

theorem pointwise_cost (p d u v : ℝ) (hp : p^2 ≤ u) (hd : d^2 ≤ v) :
    (p*d)^2 ≤ u*v := by
  rw [mul_pow]
  exact mul_le_mul hp hd (sq_nonneg _) ((sq_nonneg _).trans hp)

theorem trace_trim (n l x : ℝ) (hn : 0 < n) (hl : l < n)
    (h : (n-l)*x ≤ 2*n) : x ≤ 2/(1-l/n) := by
  rw [le_div_iff₀ (by rw [sub_pos,div_lt_one hn]; exact hl)]
  field_simp
  linarith


theorem shifted_tangent (x r s : ℝ) :
    (max (x-r) 0)^2 ≤ (max (s-r) 0)^2+2*max (s-r) 0*(x-s)+(x-s)^2 := by
  rcases le_total x r with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith [sq_nonneg (max (s-r) 0+(x-s))]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    rcases le_total s r with g | g
    · rw [max_eq_right (sub_nonpos.mpr g)]
      nlinarith
    · rw [max_eq_left (sub_nonneg.mpr g)]
      exact le_of_eq (by ring)

theorem bernstein_lower (s r z : ℝ) (hz : 0 ≤ z) (hle : s-r ≤ z) :
    (max (s-r) 0)^2 ≤ z^2 := by
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le hle hz) 2

theorem backward_ramp (s : ℝ) (n : ℕ) (hs : 1 ≤ s) :
    (2*s-1)^n ≤ s^(2*n) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by linarith) (by nlinarith [sq_nonneg (s-1)]) n

theorem backward_price (s t B : ℝ) (n : ℕ) (hs : 1 ≤ s)
    (hs' : s-1 ≤ s*t) (hB : B^2 ≤ s^(4*n)) :
    s*(1-s)^2*B^2 ≤ t^2*s^(4*n+3) := by
  have a : (1-s)^2 ≤ (s*t)^2 := by nlinarith
  have b := mul_le_mul a hB (sq_nonneg _) (sq_nonneg _)
  have c := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ s)
  rw [pow_add]
  linarith

theorem variance_cost (s : ℝ) (h : 0 ≤ s) (u : s ≤ 1) :
    s*(1-s)^2*(s*(1-s)) ≤ 1/4 := by
  have a := mul_le_mul (show s ≤ 1 from u)
    (show (1-s)^2 ≤ 1 by nlinarith) (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have b : 0 ≤ s*(1-s) := mul_nonneg h (by linarith)
  linarith [mul_le_mul_of_nonneg_right a b,sq_nonneg (s-1/2)]

theorem finite_band (s lo hi r z : ℝ) (hr : r ≤ lo) (hl : 0 ≤ lo)
    (hlo : lo ≤ s) (hhi : s ≤ hi) (hh : hi ≤ 1) (h : s-r ≤ z) :
    lo*(1-hi)^2*(lo-r)^2 ≤ s*(1-s)^2*z^2 := by
  have a := pow_le_pow_left₀ (by linarith : 0 ≤ 1-hi) (by linarith : 1-hi ≤ 1-s) 2
  have b := pow_le_pow_left₀ (by linarith : 0 ≤ lo-r) (by linarith : lo-r ≤ z) 2
  exact mul_le_mul (mul_le_mul hlo a (sq_nonneg _) (by linarith)) b (sq_nonneg _)
    (mul_nonneg (by linarith) (sq_nonneg _))

end UnifiedTheory.Audit.WilsonPeriodicFilters
