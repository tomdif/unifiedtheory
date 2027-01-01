import Mathlib.Tactic

/-! Downstream normalization identities. The Wilson trace asymptotic is an input. -/
namespace KFTensorYMResponse
open Filter Topology

theorem curvatureTraceLimit {ι : Type*} {l : Filter ι} (K weight : ι → ℝ)
    (dimG newton : ℝ)
    (h : Tendsto (fun x => K x * weight x) l (𝓝 (3*dimG / Real.pi^4))) :
    Tendsto (fun x => (8*Real.pi*newton)^2*K x*weight x) l
      (𝓝 (192*dimG*newton^2 / Real.pi^2)) := by
  have hc : (8*Real.pi*newton)^2 * (3*dimG / Real.pi^4) =
      192*dimG*newton^2 / Real.pi^2 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [← hc]
  simpa only [mul_assoc] using
    (tendsto_const_nhds (x := (8*Real.pi*newton)^2) (f := l)).mul h

theorem cumulativeSpectralCoefficient (dimG newton : ℝ) :
    (8*Real.pi*newton)^2 * (3*dimG / Real.pi^4) * (Real.pi^2/8) / 120 =
      dimG*newton^2/5 := by
  field_simp [Real.pi_ne_zero]
  ring

/-- Real reflected two-source data. The first summand is the unexplained norm. -/
theorem jointResidual (rr yy ry k : ℝ) (positive : 0 < yy) :
    rr+2*k*ry+k^2*yy = (rr*yy-ry^2)/yy + yy*(k+ry/yy)^2 := by
  field_simp [ne_of_gt positive]
  ring

/-- The scalar energy shift after the joint strain displacement. -/
theorem loadedShearShift (k q j : ℝ) (hk : 0 < k) :
    k / 2 * (q + j / k)^2 - j * (q + j / k) =
      k / 2 * q^2 - j^2 / (2*k) := by
  field_simp [ne_of_gt hk]
  ring

/-- One transition's contribution to a strain orbit's Euclidean kernel. -/
theorem orbitKernel (d ν w : ℝ) (hd : 0 < d) :
    2*w/d - 2*d*w/(d^2+ν^2) = 2*w*ν^2/(d*(d^2+ν^2)) := by
  have h : 0 < d^2+ν^2 := by positivity
  field_simp [ne_of_gt hd, ne_of_gt h]
  ring

/-- Three load differences remove every state-dependent contraction of a cube. -/
theorem cubicLoadDifference (q a b c : ℝ) :
    (q+a+b+c)^3 - (q+a+b)^3 - (q+a+c)^3 - (q+b+c)^3
      + (q+a)^3 + (q+b)^3 + (q+c)^3 - q^3 = 6*a*b*c := by
  ring

/-- The finite soft/hard difference for the first derivative of one x bond. -/
theorem softHardBond (t q b j ell : ℝ) :
    -ell*(t+b)*((q+j)^2+(q-j)^2-2*q^2)
      +ell*(t-b)*((q+j)^2+(q-j)^2-2*q^2) = -4*ell*b*j^2 := by
  ring

/-- Positive trace weight bounds the spin-two tidal contribution near the cone.
    u is |k|², s the mass squared, a the spin-two weight, b the trace weight. -/
theorem tidalBound (u s a b g : ℝ) (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ b) :
    g^2*((u+s/2)/s)^2*a ≤
      (3/2 : ℝ)*g^2*(1+s/(2*u))^2*(u/s)^2*(2*a/3+b/9) := by
  have identity : (3/2 : ℝ)*g^2*(1+s/(2*u))^2*(u/s)^2*(2*a/3+b/9)
      - g^2*((u+s/2)/s)^2*a = (g*((u+s/2)/s))^2*b/6 := by
    field_simp [ne_of_gt hu, ne_of_gt hs]
    ring
  apply sub_nonneg.mp
  rw [identity]
  positivity

end KFTensorYMResponse
