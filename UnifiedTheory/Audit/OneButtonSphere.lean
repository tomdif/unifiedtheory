/-
The group-coordinate calculation for ONE_BUTTON_SPHERE.md. The
Samelson product computation and the geometric interpretation are
external. We keep integral lifts of the last coordinate until the end.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace UnifiedTheory.Audit.OneButtonSphere

structure Form where
  x : ℤ
  y : ℤ
  z : ℤ

def combine (u v : Form) : Form :=
  ⟨u.x+v.x, u.y+v.y, u.z+v.z-u.y*v.x⟩

def power (u : Form) : ℕ → Form
  | 0 => ⟨0,0,0⟩
  | k+1 => combine (power u k) u

def pairs : ℕ → ℤ
  | 0 => 0
  | k+1 => pairs k + k

def inputs (u : Form) (k : ℕ) : Form := ⟨k*u.x,k*u.y,(k:ℤ)^2*u.z⟩

theorem assoc_rule (u v w : Form) :
    combine (combine u v) w = combine u (combine v w) := by
  simp only [combine,Form.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem two_pairs (k : ℕ) : 2*pairs k = (k:ℤ)*(k-1:ℤ) := by
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    rw [pairs,Nat.cast_succ]
    linarith

theorem power_rule (u : Form) (k : ℕ) :
    power u k = ⟨k*u.x,k*u.y,k*u.z-pairs k*u.x*u.y⟩ := by
  induction k with
  | zero => simp [power,pairs]
  | succ k ih =>
    rw [power,ih,pairs,Nat.cast_succ]
    simp only [combine,Form.mk.injEq]
    constructor
    · ring
    constructor <;> ring

theorem order_difference (u : Form) (k : ℕ) :
    (power u k).z - (inputs u k).z = -pairs k*(u.x*u.y+2*u.z) := by
  rw [power_rule]
  simp only [inputs]
  linarith only [congrArg (fun a => a*u.z) (two_pairs k)]

theorem odd_difference (a b c : ℤ) :
    (2*a+1)*(2*b+1)+2*c = 2*(2*a*b+a+b+c)+1 := by ring

theorem double_obstruction (a b c : ℤ) :
    ¬ (12:ℤ) ∣ (power ⟨2*a+1,2*b+1,c⟩ 2).z -
      (inputs ⟨2*a+1,2*b+1,c⟩ 2).z := by
  rw [order_difference]
  simp only [pairs,odd_difference]
  rintro ⟨d,h⟩
  omega

theorem odd_multiple_of_four (p s : ℤ) (h : ¬ (4:ℤ) ∣ p) :
    ¬ (12:ℤ) ∣ -p*(2*s+1) := by
  rintro ⟨d,hd⟩
  apply h
  refine ⟨p*s^2 + 3*d*(2*s-1),?_⟩
  linarith only [congrArg (fun v => v*(2*s-1)) hd]

theorem button_obstruction (a b c : ℤ) (k : ℕ) (hk : ¬ (4:ℤ) ∣ pairs k) :
    ¬ (12:ℤ) ∣ (power ⟨2*a+1,2*b+1,c⟩ k).z -
      (inputs ⟨2*a+1,2*b+1,c⟩ k).z := by
  rw [order_difference]
  simp only [odd_difference]
  exact odd_multiple_of_four _ _ hk

theorem first_six (k : ℕ) (h : 2 ≤ k) (h' : k ≤ 7) :
    ¬ (4:ℤ) ∣ pairs k := by
  have H : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem eighth_limit : (12:ℤ) ∣ (power ⟨1,1,1⟩ 8).z - (inputs ⟨1,1,1⟩ 8).z := by
  decide

theorem sampling_bound {a b k L r : ℝ} (h : a ≤ b + k*L*r+k*(L*r)) :
    a-2*k*L*r ≤ b := by linarith

theorem pole_iteration (x e E m : ℝ) (h : x ≤ (m-1)*e+m*E) :
    2*x+e ≤ (2*m-1)*e+2*m*E := by linarith

theorem sharp_lower {d t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (h : t/(1+t^2) ≤ 2*d*(1+t/(1+t^2))) : t/8 ≤ d := by
  have hp : 0 < 1+t^2 := by nlinarith
  have hx : t ≤ 2*d*(1+t^2+t) := by
    have he : 1+t/(1+t^2) = (1+t^2+t)/(1+t^2) := by
      rw [add_div,div_self hp.ne']
    rw [he,← mul_div_assoc] at h
    exact (div_le_div_iff_of_pos_right hp).mp h
  have hd : 0 ≤ d := by
    have := pos_of_mul_pos_left (ht.trans_le hx) (by nlinarith : 0 ≤ 1+t^2+t)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left (show t^2+t ≤ 2 by nlinarith) hd]
end UnifiedTheory.Audit.OneButtonSphere
