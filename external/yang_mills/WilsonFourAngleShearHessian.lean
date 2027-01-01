import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! The original four-link price along an opposite-polarization shear.
The last theorem differentiates the quaternion product itself twice. -/

noncomputable section

namespace WilsonFourAngleShear

open Real

def axisI (x : ℝ) : Quaternion ℝ := ⟨cos x, sin x, 0, 0⟩
def axisJ (x : ℝ) : Quaternion ℝ := ⟨cos x, 0, sin x, 0⟩

theorem face_trace (a b c d : ℝ) :
    (axisI a * axisJ b * axisI (-c) * axisJ (-d)).re =
      cos (a-c) * cos (b-d) - 2 * sin a * sin c * sin b * sin d := by
  simp [axisI, axisJ, Real.cos_sub]
  ring

private structure Curve where
  val : ℝ → ℝ
  vel : ℝ → ℝ
  acc : ℝ → ℝ
  dval : ∀ t, HasDerivAt val (vel t) t
  dvel : ∀ t, HasDerivAt vel (acc t) t

private def Curve.const (a : ℝ) : Curve where
  val := fun _ => a
  vel := fun _ => 0
  acc := fun _ => 0
  dval := fun t => hasDerivAt_const t a
  dvel := fun t => hasDerivAt_const t 0

private def Curve.sub (p q : Curve) : Curve where
  val := fun t => p.val t - q.val t
  vel := fun t => p.vel t - q.vel t
  acc := fun t => p.acc t - q.acc t
  dval := fun t => (p.dval t).sub (q.dval t)
  dvel := fun t => (p.dvel t).sub (q.dvel t)

private def Curve.mul (p q : Curve) : Curve where
  val := fun t => p.val t * q.val t
  vel := fun t => p.vel t * q.val t + p.val t * q.vel t
  acc := fun t => (p.acc t * q.val t + p.vel t * q.vel t) +
    (p.vel t * q.vel t + p.val t * q.acc t)
  dval := fun t => (p.dval t).mul (q.dval t)
  dvel := fun t => ((p.dvel t).mul (q.dval t)).add ((p.dval t).mul (q.dvel t))

private theorem affine_deriv (a k t : ℝ) :
    HasDerivAt (fun x : ℝ => a + x * k) k t := by
  simpa using ((hasDerivAt_id t).mul_const k).const_add a

private def sinCurve (a k : ℝ) : Curve where
  val := fun t => sin (a+t*k)
  vel := fun t => cos (a+t*k) * k
  acc := fun t => ((-sin (a+t*k)) * k) * k
  dval := fun t => (affine_deriv a k t).sin
  dvel := fun t => ((affine_deriv a k t).cos).mul_const k

private def cosCurve (a k : ℝ) : Curve where
  val := fun t => cos (a+t*k)
  vel := fun t => -sin (a+t*k) * k
  acc := fun t => -(cos (a+t*k)*k) * k
  dval := fun t => (affine_deriv a k t).cos
  dvel := fun t => ((affine_deriv a k t).sin.neg).mul_const k

private def priceCurve (s a b c d : ℝ) : Curve :=
  (Curve.const 1).sub (((cosCurve 0 (a-c)).mul (cosCurve 0 (d-b))).sub
    (((((Curve.const 2).mul (sinCurve s a)).mul (sinCurve s c)).mul
      (sinCurve s (-b))).mul (sinCurve s (-d))))

def price (s a b c d t : ℝ) : ℝ :=
  1 - (axisI (s+t*a) * axisJ (s-t*b) * axisI (-(s+t*c)) * axisJ (-(s-t*d))).re

private theorem price_eq_curve (s a b c d : ℝ) :
    price s a b c d = (priceCurve s a b c d).val := by
  funext t
  simp only [price, face_trace, priceCurve, Curve.sub, Curve.mul, Curve.const,
    cosCurve, sinCurve, zero_add]
  ring_nf

theorem second_derivative_price (s a b c d : ℝ) :
    deriv (deriv (price s a b c d)) 0 =
      (a-c)^2 + (b-d)^2 - 2 * sin s ^ 2 * (a^2+b^2+c^2+d^2) +
      2 * sin s ^ 2 * cos s ^ 2 * (a+c-b-d)^2 := by
  let p := priceCurve s a b c d
  have first : deriv p.val = p.vel := funext fun t => (p.dval t).deriv
  rw [price_eq_curve]
  change deriv (deriv p.val) 0 = _
  rw [first, (p.dvel 0).deriv]
  simp [p, priceCurve, Curve.sub, Curve.mul, Curve.const, cosCurve, sinCurve]
  linear_combination (norm := ring_nf)
    (-2 * sin s ^ 2 * (a^2+b^2+c^2+d^2)) * (sin_sq_add_cos_sq s)

theorem one_passive_trace (x y : ℝ) (q : Quaternion ℝ) :
    (axisI x * q * axisI (-y)).re =
      q.re * cos (x-y) - q.imI * sin (x-y) := by
  simp [axisI, Real.cos_sub, Real.sin_sub]
  ring

private def mixedCurve (q : Quaternion ℝ) (a c : ℝ) : Curve :=
  (Curve.const 1).sub (((Curve.const q.re).mul (cosCurve 0 (a-c))).sub
    ((Curve.const q.imI).mul (sinCurve 0 (a-c))))

/-- Exact contribution of a face with one arbitrary passive link. -/
theorem second_derivative_one_passive (q : Quaternion ℝ) (s a c : ℝ) :
    deriv (deriv (fun t : ℝ =>
      1 - (axisI (s+t*a) * q * axisI (-(s+t*c))).re)) 0 =
      (a-c)^2 * q.re := by
  let p := mixedCurve q a c
  have h : (fun t : ℝ => 1 - (axisI (s+t*a) * q * axisI (-(s+t*c))).re) =
      p.val := by
    funext t
    simp only [one_passive_trace, p, mixedCurve, Curve.sub, Curve.mul, Curve.const,
      sinCurve, cosCurve, zero_add]
    ring_nf
  rw [h, show deriv p.val = p.vel from funext fun t => (p.dval t).deriv,
    (p.dvel 0).deriv]
  simp [p, mixedCurve, Curve.sub, Curve.mul, Curve.const, sinCurve, cosCurve]
  ring

end WilsonFourAngleShear
