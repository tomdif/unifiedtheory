/-
Finite deductions for WILSON_SPARSE_PURITY.md.
The spectral, integral and entropy estimates are inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSparsePurity

theorem clock_window {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    a ≤ 2*a-b ∧ 2*a-b ≤ 2*a := by constructor <;> linarith

theorem density_cancel {t v : ℝ} (ht : 0 < t) (hv : 0 < v) (a b : ℝ) :
    2*t*v*(a/(t*v)-b/(2*t*v))=2*a-b := by field_simp

theorem moment_step {g h u v : ℝ} (hu : u ≤ g) (hv : h ≤ v) :
    u-2*v ≤ g-2*h := by linarith

theorem moment_identity (a b c v : ℝ) :
    (2*v*a-c)-2*(v*a-b)=2*b-c := by ring

theorem small_binary {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/2) :
    r ≤ 2*(r-r^2/2)-r^2 := by nlinarith

theorem slope {r y : ℝ} (hr' : r ≤ 1/20000) (hy : y*r ≤ 1/2000) :
    1+y*r ≤ (1001/1000)*(1-3*r) := by linarith

theorem spatial_comparison {x m d e p q r : ℝ}
    (he : 0 ≤ e) (hr : 0 ≤ r)
    (hp : p-x ≤ 2*e*r*(1+m))
    (hq : 2*e*r*(1001/1000)*(1-3*d) ≤ q-x)
    (hs : 1+m ≤ (1001/1000)*(1-3*d)) : p ≤ q := by
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*e*r by positivity)
  linarith only [h,hp,hq]

theorem three_changes {x a b c e : ℝ}
    (ha : x-1001/1000*e ≤ a) (hb : a-1001/1000*e ≤ b)
    (hc : b-1001/1000*e ≤ c) : x-3003/1000*e ≤ c := by linarith

theorem room {x e : ℝ} (hx : 11 ≤ x) (he : e ≤ 1/1000) :
    10 ≤ x-3003/1000*e := by linarith

theorem scalar_enlargement (x : ℝ) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/1000) :
    301/100+(1+e)*(x-301/100) ≤ (1+e)*(x-3003/1000*e) := by
  nlinarith only [mul_le_mul_of_nonneg_left he' he,he]

theorem one_step {x y t : ℝ} (ht : 1000 ≤ t)
    (h : (1+1/t)*(x-3003/1000*(1/t)) ≤ y) :
    301/100+(1+1/t)*(x-301/100) ≤ y := by
  have ht' : 0 < t := by linarith
  exact le_trans (scalar_enlargement x (by positivity)
    ((div_le_div_iff₀ ht' (by norm_num : (0:ℝ)<1000)).mpr (by linarith))) h

theorem preserves_affine {t x y c : ℝ} (ht : 1000 ≤ t)
    (hx : 301/100+t*c ≤ x) (hy : (1+1/t)*(x-3003/1000*(1/t)) ≤ y) :
    301/100+(t+1)*c ≤ y := by
  have hp : 0 < t := by linarith
  have ha : (1+1/t)*t = t+1 := by field_simp
  have hb := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1+1/t by positivity)
  linarith only [hb, one_step ht hy, congrArg (fun z : ℝ => z*c) ha]

theorem propagate (x : ℕ → ℝ) {t c : ℝ} (ht : 1000 ≤ t)
    (h0 : 301/100+t*c ≤ x 0)
    (hs : ∀ n : ℕ, (1+1/(t+n))*(x n-3003/1000*(1/(t+n))) ≤ x (n+1)) :
    ∀ n : ℕ, 301/100+(t+n)*c ≤ x n := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have he : 1000 ≤ t+n := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [Nat.cast_succ, ← add_assoc]
    exact preserves_affine he ih (hs n)

theorem odd_side {x t c e : ℝ} (hx : 301/100+t*c ≤ x)
    (he : e ≤ 1/1000) : t*c ≤ x-3003/1000*e := by linarith

theorem permitted_tilt {a d c : ℝ} (ha : 0 < a) (hc : a^2 ≤ c)
    (hd : d ≤ a^2) : d/(2*c*a^2)*a^2 ≤ 1/2 := by
  have h : 0 < c := lt_of_lt_of_le (by positivity) hc
  field_simp
  linarith

theorem variational {a d c i m : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : m*(d/(2*c*a^2)*d - c*a^2*(d/(2*c*a^2))^2) ≤ i) :
    m*d^2 ≤ 4*c*a^2*i := by
  have he : d/(2*c*a^2)*d-c*a^2*(d/(2*c*a^2))^2=d^2/(4*c*a^2) := by
    field_simp
    ring
  rw [he, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 4*c*a^2)] at h
  linarith

theorem clock_factor {c a d p : ℝ} (h : c*d^2 ≤ 4*a*(2*p)) :
    c*d^2 ≤ 8*a*p := by linarith

theorem square_compression {x y r : ℝ} (h1 : r*x=y) (h2 : r*y=x)
    (h0 : 0 ≤ r) (h : r < 1) : x = 0 := by
  have ha : (1-r^2)*x=0 := by rw [sub_mul, one_mul, sq, mul_assoc, h1,h2,sub_self]
  exact (mul_eq_zero.mp ha).resolve_left (by nlinarith)

theorem positive_projection {e a d : ℝ} (he : 0 < e) (ha : 0 ≤ a)
    (h : a*e ≤ d) : a^2*e^2 ≤ d^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h 2

theorem collar_swap (m n w v b : ℝ) (hv : v ≠ 0) :
    m*w*b*n = n*v*(b*w/v)*m := by field_simp

theorem collar_involution (w v b : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    (b*w/v)*v/w=b := by field_simp

end UnifiedTheory.Audit.WilsonSparsePurity
