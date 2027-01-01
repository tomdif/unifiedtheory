import Mathlib

namespace DiamondRadialMass

/-- The part of the radial conformal generator which changes between channels. -/
theorem relative_potential (j l p : ℝ) (hp : p ≠ 0) :
    p * (((j + 1/2)^2 - (l + 1/2)^2) / p) = j*(j+1) - l*(l+1) := by
  field_simp
  ring

/-- The boost-invariant shell of the two reconstructed null translations. -/
theorem mass_shell (p q : ℝ) :
    ((p+q)/2)^2 - ((p-q)/2)^2 = p*q := by ring

/-- The fourth jet of the measured spherical wave excludes a constant frequency
even if its initial slope is freely re-prepared. C is its angular Casimir. -/
theorem spherical_jet_obstruction (C k b : ℝ) (hc : 0 < C)
    (h₂ : b^2 = k^2+C) : b^4 ≠ (k^2+C)^2 + 2*C := by
  have h₄ : b^4 = (k^2+C)^2 := by rw [← h₂]; ring
  linarith

/-- Parity invariance of a marginal with vacuum coefficient matrix W.
The two intertwining identities follow from the parity of the vacuum and
self-adjointness of its two local parity factors. -/
theorem marginal_parity {m n : Type*} [Fintype m] [Fintype n]
    (ZA : Matrix m m ℂ) (ZB : Matrix n n ℂ) (W : Matrix m n ℂ)
    (h : ZA*W = W*ZB) (hs : ZB*W.conjTranspose = W.conjTranspose*ZA) :
    ZA*(W*W.conjTranspose) = (W*W.conjTranspose)*ZA := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hs, Matrix.mul_assoc]

/-- An arbitrary even operation U between two odd insertions preserves
vacuum parity. The unnormalized odd projection kills the output exactly. -/
theorem absent_odd_exchange {A : Type*} [Ring A] (z x u y v : A)
    (hx : z*x = -(x*z)) (hu : z*u = u*z) (hy : z*y = -(y*z))
    (hv : z*v=v) : (1-z)*(x*(u*(y*v))) = 0 := by
  have hxy : z*(x*(u*(y*v))) = x*(u*(y*v)) := by
    calc
      _ = (z*x)*(u*(y*v)) := (mul_assoc ..).symm
      _ = -(x*(z*(u*(y*v)))) := by rw [hx, neg_mul, mul_assoc]
      _ = -(x*(u*(z*(y*v)))) := by rw [← mul_assoc z u, hu, mul_assoc u z]
      _ = x*(u*(y*v)) := by rw [← mul_assoc z y, hy, neg_mul, mul_assoc, hv]; simp
  rw [sub_mul, one_mul, hxy, sub_self]

/-- The oriented flow and its inverse have identical matrix elements inside
the fixed sector of a swap that reverses the flow. -/
theorem swap_erases_orientation {A : Type*} [Semigroup A] (p s u v : A)
    (hL : p*s=p) (hR : s*p=p) (h : s*u*s=v) : p*v*p = p*u*p := by
  calc
    _ = p*(s*u*s)*p := by rw [h]
    _ = (p*s)*u*(s*p) := by simp only [mul_assoc]
    _ = _ := by rw [hL, hR]

/-- A nearly resolved quarter-phase requires nearly equal swap weights.
The contrast hypothesis is squared after the matrix-element estimate. -/
theorem quarter_phase_weights (w ε : ℝ)
    (h : (1-ε)^2 ≤ 4*w*(1-w)) :
    (1-2*w)^2 ≤ 2*ε-ε^2 := by nlinarith

/-- Idempotence of the complementary support projector used in the exact
live-weight formula, when the visible marginal has a left inverse. -/
theorem row_support_idempotent {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (w : Matrix m n ℂ) (j : Matrix m m ℂ)
    (h : j*(w*w.conjTranspose)=1) :
    (w.conjTranspose*j*w)*(w.conjTranspose*j*w)=w.conjTranspose*j*w := by
  calc
    _ = w.conjTranspose*(j*(w*w.conjTranspose))*j*w := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]

end DiamondRadialMass
