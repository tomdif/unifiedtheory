/-
   Single reversal, affine cancellation, clock feedback and propagation.
   The Wilson event estimate is not among the conclusions of this file.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonFeedbackChecks

theorem cost_telescopes (a b c d : ℝ) : (a-b)+(c-d) = (a-d)-(b-c) := by ring

theorem affine_cancel (s a b L : ℝ) :
    (2*a-s)*L+(s-2*b)*L+(b-a)*(2*L) = 0 := by ring

theorem centered_cost (C a b s L x y h H e : ℝ) (hab : a ≤ b)
    (hc : C ≤ x+y+(b-a)*h)
    (hx : x ≤ (2*a-s)*L+H) (hy : y ≤ (s-2*b)*L+H)
    (hh : h ≤ 2*L+e) :
    C ≤ 2*H+(b-a)*e := by
  nlinarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hab)]

theorem square_root_cost (x y z : ℝ) (h : x^2 ≤ y*z) (hy : 0 ≤ y) (hz : z ≤ 1) :
    x^2 ≤ y := by nlinarith

theorem short_ring (a b c d e : ℝ) (h : a ≤ b+d) (hk : d ≤ c+e)
    (ht : c ≤ e) : a ≤ b+2*e := by linarith

theorem chi_identity (u v w : ℝ) (hv : 0 < v) :
    (u/v)^2*w/u-1 = u*w/v^2-1 := by field_simp

theorem derivative_cost (r a b w : ℝ) (hr : 0 < r)
    (hw : 0 ≤ w) (ha : a^2 ≤ 64*r^2*w^2/(3/4)^2) (hb : b ≤ w) :
    a/r+2*b ≤ 13*w := by
  have hs : a ≤ 11*r*w := by
    have ht : 0 ≤ 11*r*w := by positivity
    have hsq : a^2 ≤ (11*r*w)^2 := by
      have hm := (le_div_iff₀ (by norm_num : (0:ℝ) < (3/4)^2)).mp ha
      nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg w)]
    nlinarith
  have h : a/r ≤ 11*w := (div_le_iff₀ hr).mpr (by linarith)
  linarith

theorem common_mass (w L : ℝ) (hL : 0 < L) (h : 128*w ≤ L) :
    7/8 ≤ 1-13*w/(2*L) := by
  have ht : 13*w/(2*L) ≤ 1/8 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

theorem balanced (D V s : ℝ) (hd : 0 ≤ D) (hs : 7/8 ≤ s) (hv : 0 ≤ V)
    (h : s^2*V ≤ 16*D) : V ≤ 21*D := by
  have he : (7/8 : ℝ)^2 ≤ s^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right he hv]

theorem clock_cost (V L d B : ℝ) (hd : 0 ≤ d) (hb : 0 ≤ B)
    (he : L^2 = 128^2 * B)
    (h : V ≤ 4*338*(189*d)*16*L^2) : V ≤ 10^11*d*B := by
  rw [he] at h
  nlinarith [mul_nonneg hd hb]

theorem variance_bound (y M : ℝ) (h : 0 ≤ y) (hm : y ≤ M) (hm1 : 1 ≤ M) :
    4*y^2+8*y+8 ≤ 20*M^2 := by nlinarith

theorem steps (W : ℕ → ℝ) (q b : ℝ) (hq : 0 ≤ q)
    (hd : 16*q < 1) (n : ℕ)
    (hs : ∀ i < n, W i ≤ q*(b*16^i+W (i+1))) :
    W 0 ≤ b*q*(1-(16*q)^n)/(1-16*q)+q^n*W n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    have hb := mul_le_mul_of_nonneg_left (hs n (Nat.lt_succ_self n))
      (pow_nonneg hq n)
    have hc : 0 < 1-16*q := by linarith
    calc
      _ ≤ b*q*(1-(16*q)^n)/(1-16*q)+q^n*(q*(b*16^n+W (n+1))) :=
        ha.trans (add_le_add le_rfl hb)
      _ = _ := by
        rw [pow_succ, pow_succ, mul_pow]
        apply mul_right_cancel₀ hc.ne'
        rw [add_mul, add_mul, div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ hc.ne']
        ring

theorem quartic_step (n : ℕ) : ((n:ℝ)+1)^4 ≤ (16:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ (16:ℝ) n]
    calc
      _ ≤ (2*((n:ℝ)+1))^4 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [(show 0 ≤ (n:ℝ) by positivity)]
      _ ≤ _ := by rw [mul_pow]; linarith

theorem inner_curvature (W : ℕ → ℝ) (n : ℕ)
    (hs : ∀ i < n, W i ≤ 1/10^25 * (10^4*((i:ℝ)+1)^4+W (i+1)))
    (he : (1/10^25:ℝ)^n * W n ≤ 1/10^45) :
    W 0 < 2/10^21 := by
  have h := steps W (1/10^25) (10^4) (by norm_num)
    (by norm_num) n (fun i hi => by linarith [hs i hi, quartic_step i])
  have hp : 0 ≤ ((16:ℝ)*(1/10^25))^n := by positivity
  calc
    W 0 ≤ _ := h
    _ ≤ (10:ℝ)^4 * (1/10^25) * 1 /(1-16*(1/10^25)) + 1/10^45 := by
      apply add_le_add _ he
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sub_le_self _ hp
    _ < _ := by norm_num

theorem tangent_error (V e : ℝ) (hv : V < 2/10^21)
    (he : e ≤ 45/10*V) : e < 1/10^20 := by linarith

theorem vacuum_weight (p d x u : ℝ)
    (h : 1-p ≤ 4*x+2*d+300*u) (hd : d ≤ 1/10^36)
    (hx : x ≤ 1/10^18) (hu : u ≤ 1/10^5) :
    1-p < 31/10000 := by linarith

theorem earlier_clock (x u y z : ℝ) (hy : 0 ≤ y) (hx : x ≤ 63/10000)
    (ht : y ≤ x+3/4*u+1/10^20) (hs : z ≤ x-1/2*u+1/10^20) :
    z < 11/1000 := by linarith

theorem purity_log (a b : ℝ) (ha : 0 ≤ a) (hb : b < 11/1000) :
    -(22/1000) < a-2*b := by linarith

end UnifiedTheory.Audit.WilsonFeedbackChecks
