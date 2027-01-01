/-
Real canonical flow for an exact three-swap protocol. No truncation in shell index.
Quantum lifting and the physical choice of Hamiltonian are separate written steps.
-/
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.OscillatorExchange

variable {R : Type*} [Ring R] [Algebra ℝ R]

def pulse (x s : ℝ) (A : R) : R := x • (1 : R) + s • A

theorem word (A B : R) (c : ℝ) (hA : A*A = -1)
    (h : A*B+B*A = (-2*c) • (1 : R)) :
    A*B*A = B + (-2*c) • A := by
  have h' := congrArg (fun z => z * A) h
  change (A*B+B*A)*A = _ at h'
  simp only [add_mul, mul_assoc B, hA, mul_neg, mul_one, smul_mul_assoc, one_mul] at h'
  rw [← sub_eq_add_neg] at h'
  rw [sub_eq_iff_eq_add.mp h', add_comm]

theorem general (A B : R) (c x s : ℝ)
    (hA : A*A = -1) (h : A*B+B*A = (-2*c) • (1 : R))
    (ht : x^2+s^2=1) :
    pulse x s A * pulse x s B * pulse x s A =
      s • (A+B) + (1-2*(1+c)*s^2) • pulse x s A := by
  have hw := word A B c hA h
  have h' : B*A = (-2*c) • (1 : R) - A*B := by
    rw [← h, add_sub_cancel_left]
  unfold pulse
  conv =>
    lhs
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      hw, hA, h', smul_neg, smul_sub, smul_add, smul_smul]
  rw [show (1:ℝ)-2*(1+c)*s^2 = x^2+s^2-2*(1+c)*s^2 by rw [ht]]
  conv =>
    rhs
    lhs
    rw [show s = (x^2+s^2)*s by rw [ht,one_mul]]
  module

theorem three_swaps (A B : R) (c x h : ℝ)
    (hA : A*A = -1) (hab : A*B+B*A = (-2*c) • (1 : R))
    (hc : (1+c)*h^2=2) (ht : x^2+(h/2)^2=1) :
    pulse x (h/2) A * pulse x (h/2) B * pulse x (h/2) A = (h/2) • (A+B) := by
  rw [general A B c x (h/2) hA hab ht,
    show 1-2*(1+c)*(h/2)^2 = 0 by linarith, zero_smul,add_zero]

theorem midpoint_square (A B : R) (c h : ℝ)
    (hA : A*A = -1) (hB : B*B = -1)
    (hab : A*B+B*A = (-2*c) • (1 : R)) (hc : (1+c)*h^2=2) :
    ((h/2) • (A+B))*((h/2) • (A+B)) = -1 := by
  have hv : (A+B)*(A+B) = (-2*(1+c)) • (1 : R) := by
    rw [show (A+B)*(A+B) = A*A+B*B+(A*B+B*A) by noncomm_ring, hA,hB,hab]
    module
  rw [smul_mul_assoc,mul_smul_comm,hv,smul_smul,smul_smul,
    show h/2*(h/2)*(-2*(1+c)) = -1 by linarith,neg_one_smul]

/-- Scalar selection and timing sensitivity of a packet on any shell. -/
theorem only_positive_timing {u : ℝ} (hu : 0 < u) (h : 1-u^2=0) : u=1 := by
  nlinarith

theorem alpha_beta (u d z : ℝ) (h : z^2 = d-u^2/4) :
    (u*(3-u^2)/2)^2 + ((1-u^2)*z)^2 - (1-u^2)^2*(d-1) = 1 := by
  linarith only [congrArg (fun t => (1-u^2)^2*t) h]

theorem echo_scaling (v y : ℝ) :
    (1+v*y)*(3-(1+v*y)^2)/2 - 1 = -v^2*y^2*(3+v*y)/2 := by ring

end UnifiedTheory.Audit.OscillatorExchange
