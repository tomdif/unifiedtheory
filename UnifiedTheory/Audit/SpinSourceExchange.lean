import Mathlib.Tactic

namespace SpinSourceExchange

/-- Testing a positive two-source residue on the difference of the two
    beams bounds the best simultaneous error in its three entries. -/
theorem nullStreamsError (aa ab bb ε : ℝ)
    (positive : ∀ x y : ℝ, 0 ≤ aa*x^2+2*ab*x*y+bb*y^2)
    (left : aa ≤ ε) (right : bb ≤ ε) (cross : 4-ε ≤ ab) :
    2 ≤ ε := by
  have hd := positive 1 (-1)
  norm_num at hd
  linarith

/-- Static comparison using positive beam intensities alone. A concave
    energy cannot realize zero parallel and negative crossed energy. -/
theorem positiveBeamMidpoint (left middle right : ℝ)
    (concave : (left+right)/2 ≤ middle) (l : left=0) (r : right=0) :
    0 ≤ middle := by linarith

/-- The constrained scalar register and three momentum fluxes have four
    independent gains. Lorentz exchange fixes all four in TT units. -/
theorem localOriginGains (electric current clock inertia : ℝ)
    (density : 2*(clock-electric)=1/2) (pressure : 2*clock=1)
    (flux : 2*current=2) (rate : 2*(clock-current+inertia)= -(1/2)) :
    electric=1/4 ∧ current=1 ∧ clock=1/2 ∧ inertia=1/4 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The transverse stress trace and transverse current give the entire
    instantaneous part of the two-helicity exchange. The other two
    components have already been fixed by source conservation. -/
theorem conservedExchange (w rho sig jt tt : ℝ) :
    rho^2-2*(jt^2+w^2*rho^2)+tt^2+sig^2/2+2*w^2*jt^2+w^4*rho^2
      -(sig-(1-w^2)*rho)^2/2 =
    tt^2+(1-w^2)*((1-w^2)*rho^2/2+rho*sig-2*jt^2) := by ring

/-- Eliminating the finite-stiffness clock adds just the square of its
    residual source at each nonresonant Fourier mode. -/
theorem clockSquare (a u f : ℝ) (ha : a ≠ 0) :
    -(a/2)*u^2 + f*u =
    -(a/2)*(u-f/a)^2 + f^2/(2*a) := by
  field_simp
  ring

/-- The transverse entries of a symmetric tracefree flux are free to
    minimize only their shear; its row normal to the screen is fixed. -/
theorem symmetricFluxSplit (jx jy jz a b : ℝ) :
    (-(jz/2)+a)^2+(-(jz/2)-a)^2+jz^2+2*b^2+2*jx^2+2*jy^2 =
    2*(jx^2+jy^2)+3*jz^2/2+2*(a^2+b^2) := by ring

/-- Changing what a rod carries from a vector flux to symmetric shear
    flux removes the independent clock inertia at the selected pole. -/
theorem symmetricOriginGains (electric shear clock inertia : ℝ)
    (density : 2*(clock-electric)=1/2) (pressure : 2*clock=1)
    (flux : 4*shear=2) (rate : 2*(clock-3*shear/2+inertia)= -(1/2)) :
    electric=1/4 ∧ shear=1/2 ∧ clock=1/2 ∧ inertia=0 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Conformal scalar curvature and the adjoint readout in a nonflat
    reference frame. D and W are the two reference Laplacians. -/
theorem nonlinearClockReadouts (p g E S F N R D W : ℝ) (hp : p ≠ 0)
    (charge : D=R*p/8-g*p^5*E/4-g^2*F/(8*p^7))
    (clock : W=(R/8+g*p^4*(E+2*S)/4+7*g^2*F/(8*p^8))*p*N) :
    (R*p-8*D)/p^5 = 2*g*E+g^2*F/p^12 ∧
    (W-N*D)/p^5 = N*(g*(E+S)/2+g^2*F/p^12) := by
  rw [charge, clock]
  constructor <;> field_simp <;> ring

/-- A fixed-area monopole's boundary lapse and areal radius obey the
    Schwarzschild relation in the exterior chart. -/
theorem fixedAreaMonopole (r a : ℝ) (hr : 0 < r) (ha : 0 < a) :
    ((1-a/r)/(1+a/r))^2 = 1-4*a/(r*(1+a/r)^2) := by
  have hn : 0 < 1+a/r := by positivity
  field_simp
  ring

/-- The seven directions remove an arbitrary even quartic in planar slope. -/
theorem sevenStressNative (u v w : ℝ) :
    -10*u + 15*(u+v+w) - 6*(u+4*v+16*w) + (u+9*v+81*w) = 0 := by ring

/-- The same weights measure a nonzero anisotropic Green function. -/
theorem sevenStressEinstein (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    -10/a + 15*8/(a+b) - 6*125/(a+4*b) + 1000/(a+9*b) =
    360*(a-b)^3/(a*(a+b)*(a+4*b)*(a+9*b)) := by
  have h1 : 0 < a+b := by positivity
  have h4 : 0 < a+4*b := by positivity
  have h9 : 0 < a+9*b := by positivity
  field_simp
  ring

/-- Error floor in residues multiplied by the squared Euclidean wave number. -/
theorem sevenStressError (e₀ e₁ e₂ e₃ δ : ℝ)
    (z : |e₀| ≤ δ) (o : |e₁| ≤ δ) (t : |e₂| ≤ δ) (th : |e₃| ≤ δ)
    (contrast : -10*e₀ + 60*e₁ - 150*e₂ + 100*e₃ = 3888/629) :
    243/12580 ≤ δ := by
  rw [abs_le] at z o t th
  linarith

/-- Regional averages of two branch values have collinear two-component readings. -/
theorem twoBranchRegionalArea (x₀ x₁ y₀ y₁ a b c : ℝ) :
    let x := fun t => (1-t)*x₀+t*x₁
    let y := fun t => (1-t)*y₀+t*y₁
    (x a-x c)*(y b-y c) - (y a-y c)*(x b-x c) = 0 := by
  dsimp
  ring

/-- At fixed first occupation moment, changing branches adds exactly the
    occupation variance times the mean in the dimensionless guard. -/
theorem branchGuardExcess (ν p : ℝ) :
    let m := (1-p)*ν+p*(1-ν)
    ν*(1-ν)+(1-p)*ν^3+p*(1-ν)^3 - (m*(1-m)+m^3) =
      m*p*(1-p)*(1-2*ν)^2 := by
  dsimp
  ring

/-- Normal vacuum plus the two squeezed soft polarizations. -/
theorem branchModeEnergy (ω j s : ℝ) :
    (1+ω^2)*(j-s)/4 + ω*s/2 = (1+ω^2)*j/4-(ω-1)^2*s/4 := by ring

/-- Saturation of the local vacuum bound at strictly positive mean and
    guard strength eliminates any conditional occupation variance. -/
theorem minimizingBranchVariance (E G κ m v : ℝ)
    (bound : E+κ*m*v ≤ G) (minimal : G ≤ E)
    (hk : 0 < κ) (hm : 0 < m) (hv : 0 ≤ v) : v = 0 := by
  by_contra h
  have hp : 0 < κ*m*v := mul_pos (mul_pos hk hm) (lt_of_le_of_ne hv (Ne.symm h))
  linarith

/-- The two positive polarization speeds split whenever the ordered tensor
    has a nonzero transverse-traceless projection onto the chosen screen. -/
theorem orderedPolarizationSpeeds (d e ν γ : ℝ)
    (hd : 0 < d) (he : 0 < e) (hν : 0 < ν) (hγ : 0 < γ) :
    0 < d*e/(e+ν*γ) ∧ d*e/(e+ν*γ) < d := by
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < e+ν*γ)).2
    have h : 0 < d*(ν*γ) := mul_pos hd (mul_pos hν hγ)
    linarith [mul_add d e (ν*γ)]

/-- With both trace overlaps zero the difference from the saturated trace
    trial factors into two occupation costs. -/
theorem traceVacuumEnergyDifference (κ b n : ℝ) :
    n*(κ*(1-n+n^2)-b)-(3*κ/4-b)/2 =
      κ*n*(1/2-n)^2 + (1/2-n)*(b-3*κ/4) := by ring

/-- The strict endpoint selection on the trace-ordered side. -/
theorem traceVacuumStrictMinimum (κ b n : ℝ) (hκ : 0 ≤ κ)
    (hn : 0 ≤ n) (hhalf : n < 1/2) (hphase : 3*κ/4 < b) :
    (3*κ/4-b)/2 < n*(κ*(1-n+n^2)-b) := by
  have h := traceVacuumEnergyDifference κ b n
  have hs : 0 ≤ κ*n*(1/2-n)^2 := by positivity
  have hp : 0 < (1/2-n)*(b-3*κ/4) := mul_pos (sub_pos.mpr hhalf) (sub_pos.mpr hphase)
  linarith

/-- Positive cost away from the two endpoints at coexistence. -/
theorem traceVacuumDoubleWell (κ n : ℝ) :
    n*(κ*(1-n+n^2)-3*κ/4) = κ*n*(n-1/2)^2 := by ring

/-- Normal scalar Schur determinant including partial trace mixing. -/
theorem normalTraceDeterminant (x η : ℝ) :
    ((4*x+4*x^2)/3)*((8*x+2*x^2)/3)-η^2*(2*(4*x-2*x^2)^2/9) =
      8*x^3+(1-η^2)*(2*(4*x-2*x^2)^2/9) := by ring

/-- The one-quantum CMC Fourier signal costs positive density at R proportional to L^4. -/
theorem cmcFastDensity (L K u g : ℝ) (hL : 0 < L) (hg : 0 < g) :
    (K*L^4)^2*(4*(2*Real.pi/L)^2)^2/L^3 *
      (u^2/(32*Real.pi*g*Real.sqrt L))^2 =
      K^2*u^4*Real.pi^2/(4*g^2) := by
  have hs : (Real.sqrt L)^2 = L := Real.sq_sqrt hL.le
  have hp := Real.pi_pos
  have hn : Real.sqrt L ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hL)
  field_simp [ne_of_gt hL, ne_of_gt hg, ne_of_gt hp, hn]
  ring_nf
  all_goals simp_all [Real.sq_sqrt hL.le]
  all_goals ring

/-- The local clock matrix stays positive for arbitrarily large flip gain. -/
theorem hoppingClockRateSquare (x y gain : ℝ) :
    x^2+2*gain*x*y+(1+gain^2)*y^2 = (x+gain*y)^2+y^2 := by ring

/-- Exact remainder after the leading attraction between two point clocks. -/
theorem twoDressedClocks (a b z : ℝ) (h : 1-z^2*a*b ≠ 0) :
    (a+b-2*z*a*b)/(1-z^2*a*b)-(a+b-2*z*a*b) =
       z^2*a*b*(a+b-2*z*a*b)/(1-z^2*a*b) := by
  apply (eq_div_iff h).2
  rw [sub_mul, div_mul_cancel₀ _ h]
  ring

/-- Unnormalized signed insertion response under weighted matching deletion.
    Z,A are the partition sum and weighted free count with the root absent.
    z,m are the corresponding sums after additionally deleting its partner. -/
theorem matchingRootDeletion {ι : Type*} [Fintype ι]
    (Z A : ℝ) (w z m : ι → ℝ) :
    (A+Z+∑ i, w i*m i)*Z-A*(Z+∑ i, w i*z i) =
       Z^2-∑ i, w i*(A*z i-m i*Z) := by
  simp only [mul_sub, add_mul, mul_add, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_sub_distrib]
  simp only [mul_comm, mul_left_comm]
  ring

/-- Circumference and clock frequency agree with the Schwarzschild invariant. -/
theorem matchingArealClock (u : ℝ) (h : 1+u ≠ 0) :
    ((1-u)/(1+u))^2 = 1-4*u/(1+u)^2 := by
  field_simp [h]
  ring

/-- The transverse rate at a binary midpoint has a nonzero quadratic term. -/
theorem matchingMidpointForce (x ν : ℝ) (h : ν*(1+2*x)=1) :
    ν-1+8*ν*x=6*x*ν := by linarith only [h]

/-- The nontrace component after the conformal connection is differentiated.
    a,b,c,d are the first derivatives of psi and w in two directions;
    p,q their mixed second derivatives. -/
theorem matchingConformalForce (s w a b c d p q : ℝ) (hs : s ≠ 0) :
    s^2*((w/s)*(-2*p/s+6*a*b/s^2)-
      (q/s-(w*p+a*d+b*c)/s^2+2*w*a*b/s^3-
       2/s*(a*(d/s-w*b/s^2)+b*(c/s-w*a/s^2)))) =
    -(s*q+w*p+a*d+b*c)+4*(a*d+b*c) := by
  field_simp [hs]
  ring

/-- The inverse seventh-power source has at most one positive solution for a
    strictly positive stiffness, including on a non-diagonal finite graph. -/
theorem excursionSaddleUnique {ι : Type*} [Fintype ι]
    (K : (ι → ℝ) → (ι → ℝ)) (z q s t : ι → ℝ)
    (strict : ∀ a b, a ≠ b → 0 < ∑ i, (a i-b i)*(K a i-K b i))
    (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (left : ∀ i, K s i = z i + q i/(s i)^7)
    (right : ∀ i, K t i = z i + q i/(t i)^7) : s=t := by
  by_contra hn
  have h := strict s t hn
  have each (i : ι) : (s i-t i)*(K s i-K t i) ≤ 0 := by
    rw [left, right, add_sub_add_left_eq_sub]
    rcases le_total (s i) (t i) with hst | hts
    · apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hst)
      apply sub_nonneg.mpr
      apply div_le_div_of_nonneg_left (hq i) (pow_pos (hs i) 7)
      exact pow_le_pow_left₀ (hs i).le hst 7
    · apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hts)
      apply sub_nonpos.mpr
      apply div_le_div_of_nonneg_left (hq i) (pow_pos (ht i) 7)
      exact pow_le_pow_left₀ (ht i).le hts 7
  exact (not_lt_of_ge (Finset.sum_nonpos (fun i _ => each i))) h

/-- The positive stationary time-sharing variable gives the massive dispersion
    by the difference and sum of its two real Gaussian expenses. -/
theorem movingMarkerDispersion (a b m : ℝ) (stationary : (a-b)/2=m) :
    ((a+b)/2)^2=m^2+a*b := by rw [←stationary]; ring

/-- The count bracket fixes the canonical shear coefficient once the matter
    velocity and binding scale are calibrated. -/
theorem excursionSpeedCalibration (a l : ℝ) (ha : a ≠ 0) :
    3*l/(8*a^2)=1 ↔ l=8*a^2/3 := by
  constructor <;> intro h
  · field_simp [ha] at h
    linarith
  · rw [h]
    field_simp [ha]

/-- Polarized second-derivative cancellation in the nonlinear clock bracket,
    at a point in a reference normal frame. -/
theorem excursionClockWronskian (s ds dds f df ddf g dg ddg : ℝ) :
    8*(g*df-f*dg)*ds -
      (g*(ddf*s+2*df*ds+f*dds)-f*(ddg*s+2*dg*ds+g*dds)) =
      s*(f*ddg-g*ddf)-6*ds*(f*dg-g*df) := by ring

/-- The diagonal potential of a self-adjoint adjoint equation drops out of
    its antisymmetric flux. This includes the local clock susceptibility. -/
theorem volumeClockFlux (f g w z Δw Δz V a s : ℝ)
    (left : -Δw+V*w=6*a*f*s^5) (right : -Δz+V*z=6*a*g*s^5) :
    w*Δz-z*Δw=6*a*s^5*(f*z-g*w) := by
  linear_combination z*left - w*right

/-- A twice differentiable response with the measured constant susceptibility
    is globally quadratic in the normalized clock coordinate. -/
theorem volumeClockQuadratic (U slope : ℝ → ℝ) (a : ℝ)
    (h₁ : ∀ t, HasDerivAt U (slope t) t)
    (h₂ : ∀ t, HasDerivAt slope (2*a^2) t) (t : ℝ) :
    U t = a^2*t^2+slope 0*t+U 0 := by
  have flat {F : ℝ → ℝ} (h : ∀ x, HasDerivAt F 0 x) (x : ℝ) : F x=F 0 :=
    is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt)
      (fun y => (h y).deriv) x 0
  have line (x : ℝ) : slope x=2*a^2*x+slope 0 := by
    have h (y : ℝ) : HasDerivAt (fun z => slope z-(2*a^2)*z) 0 y := by
      convert (h₂ y).sub ((hasDerivAt_id y).const_mul (2*a^2)) using 1
      simp
    have := flat h x
    linarith
  have h (y : ℝ) : HasDerivAt (fun z => U z-(a^2*z^2+slope 0*z)) 0 y := by
    have H := (h₁ y).sub ((((hasDerivAt_pow 2 y).const_mul (a^2))).add
      ((hasDerivAt_id y).const_mul (slope 0)))
    convert H using 1
    simp [line y]
    ring
  have := flat h t
  linarith

/-- Counting coincident excited detectors at unit gain selects arity two,
    once the same balanced detector has set the trace and matter clock. -/
theorem volumeClockCoincidence (k : ℕ) (hk : 0 < k) :
    (1/2 : ℝ)^k*(1-(1/2 : ℝ)^k)=3/16 ↔ k=2 := by
  have anti : StrictAnti (fun j : ℕ => (1/2 : ℝ)^j) :=
    strictAnti_nat_of_succ_lt fun j => by
      rw [pow_succ]
      have : (0:ℝ) < (1/2 : ℝ)^j := by positivity
      linarith
  constructor
  · intro h
    have low := anti.antitone (show 1 ≤ k by omega)
    change (1/2 : ℝ)^k ≤ (1/2 : ℝ)^1 at low
    rw [pow_one] at low
    have roots : ((1/2 : ℝ)^k-1/4)*((1/2 : ℝ)^k-3/4)=0 := by nlinarith
    rcases mul_eq_zero.mp roots with h₁ | h₂
    · apply anti.injective
      dsimp
      norm_num
      linarith
    · linarith
  · rintro rfl
    norm_num

/-- The nonzero spectator Schmidt component forbids a fractional eigenvalue
    of a sharp measurement, even allowing an arbitrary complex pair operator. -/
theorem sharpDetectorSpectator {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : V →ₗ[ℂ] V) (hD : ∀ v, D (D v) = D v) (s : V) (hs : s ≠ 0)
    (p : ℂ) (spectator : D s = p • s) : p = 0 ∨ p = 1 := by
  have h := hD s
  rw [spectator, map_smul, spectator, smul_smul] at h
  have hzero : (p*p-p) • s = 0 := by rw [sub_smul, h, sub_self]
  have scalar := (smul_eq_zero.mp hzero).resolve_right hs
  have hp : p*(p-1)=0 := by linear_combination scalar
  exact (mul_eq_zero.mp hp).imp_right sub_eq_zero.mp

/-- Conjugating a sharp port by a switch supported on the measured subsystem
    preserves sharpness and transfers its entire centered transition. -/
theorem switchedNativeDetector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P S : V →ₗ[ℂ] V) (hP : ∀ x, P (P x)=P x) (hS : ∀ x, S (S x)=x)
    (Ω η χ : V) (fixVac : S Ω=Ω) (transfer : S η=χ)
    (p c : ℂ) (source : P Ω=p • Ω+c • η) :
    let D := S.comp (P.comp S)
    (∀ x, D (D x)=D x) ∧ D Ω-p • Ω=c • χ := by
  dsimp only [LinearMap.comp_apply]
  constructor
  · intro x
    rw [hS, hP]
  · rw [fixVac, source, map_add, map_smul, map_smul, fixVac, transfer]
    abel

/-- Counting the incidences at one hinge gives its full Regge deficit after
    subtracting the glued faces. The constant is pi for a boundary hinge. -/
theorem spectralHingeGluing {ι : Type*} [Fintype ι]
    (angles : ι → ℝ) (circle baseline size : ℝ) :
    size * (∑ i, (circle-angles i)) -
      size * ((Fintype.card ι:ℝ)*circle-baseline) =
        size*(baseline-∑ i, angles i) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The four-point spectral inequality on a quartered great circle
    gives an operational lower bound on any rescaled distortion. -/
theorem spectralThroatDistortion (r d : ℝ) (hr : 0 < r)
    (fourPoint : 2*(2*r)^2 ≤ 4*(d*r)^2) : 2 ≤ d^2 := by
  by_contra! h
  have small := mul_lt_mul_of_pos_right h (show 0 < r^2 by positivity)
  nlinarith

/-- Averaging the resolvent denominator preserves the factor four bound
    between the two conditioned passive detector responses. -/
theorem passiveOverlapRatio {ι : Type*} [Fintype ι]
    (w t s : ι → ℝ) (mass : ∀ i, 0 ≤ w i)
    (ht : ∀ i, 0 < t i) (hs : ∀ i, 0 < s i)
    (kinematic : ∀ i, s i ≤ 4*t i) :
    (∑ i, w i/t i) ≤ 4*∑ i, w i/s i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_div_assoc']
  apply (div_le_div_iff₀ (ht i) (hs i)).2
  have h := mul_le_mul_of_nonneg_left (kinematic i) (mass i)
  linarith

/-- Pair penalties control departures from the entire neighbor law using
    only unnormalized conductances and conservation of the total charge. -/
theorem transportMarginalPenalty {ι : Type*} [Fintype ι]
    (w s : ι → ℝ) (mass : ∑ i, s i = 1) :
    ∑ i, |(∑ j, w j) * s i - w i| ≤
      ∑ i, ∑ j, |w j * s i - w i * s j| := by
  apply Finset.sum_le_sum
  intro i _
  have difference : ∑ j, (w j * s i - w i * s j) =
      (∑ j, w j) * s i - w i := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mass, mul_one]
  rw [← difference]
  exact Finset.abs_sum_le_sum_abs _ _

/-- The tree four-point inequality applied to the diagonal sum of a
    Euclidean square gives a scale-independent absolute distance error. -/
theorem squareOnTreeError (side err diagSum sideSum₁ sideSum₂ : ℝ)
    (tree : diagSum ≤ max sideSum₁ sideSum₂)
    (diagonals : 2 * Real.sqrt 2 * side - 2 * err ≤ diagSum)
    (sides₁ : sideSum₁ ≤ 2 * side + 2 * err)
    (sides₂ : sideSum₂ ≤ 2 * side + 2 * err) :
    (Real.sqrt 2 - 1) * side / 2 ≤ err := by
  have h := le_trans diagonals (le_trans tree (max_le sides₁ sides₂))
  linarith

/-- If two physical charges intertwine with commuting flux charges, a
    double-commutator identity can force the first current off the code.
    In the lattice application the generators have unit normalization. -/
theorem commutingCompensatorsKillCurrent {R : Type*} [Ring R]
    (a b e f x : R) (ha : a*x = x*e) (hb : b*x = x*f)
    (flat : e*f = f*e)
    (localBracket : b*(b*a-a*b)-(b*a-a*b)*b = a) : a*x = 0 := by
  have first : (b*a-a*b)*x = 0 := by
    rw [sub_mul, mul_assoc, mul_assoc, ha, hb, ← mul_assoc, ← mul_assoc, hb, ha,
      mul_assoc, mul_assoc, flat, sub_self]
  calc
    a*x = (b*(b*a-a*b)-(b*a-a*b)*b)*x := by rw [localBracket]
    _ = 0 := by rw [sub_mul, mul_assoc, first, mul_zero, mul_assoc, hb,
                    ← mul_assoc, first, zero_mul, sub_zero]

end SpinSourceExchange
