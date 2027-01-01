import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace KFTriangleVacuum

def secular (x y : ℝ) : ℝ :=
  4096*x^4-33792*x^3+98560*x^2-116096*x+42336
  +72*y^4+y^3*(864-448*x)+y^2*(-256*x^2+512*x-72)
  +y*(-1024*x^3+5376*x^2-8384*x+3456)

theorem rootBracket :
    0 < secular (652/1000) (1/2) ∧ secular (654/1000) (1/2) < 0 := by
  norm_num [secular]

def energySlope (x : ℝ) := 16384*x^3-102912*x^2+202368*x-120216
def cosineSlope (x : ℝ) := -1024*x^3+5120*x^2-8208*x+4068

theorem exactTaylor (x h : ℝ) :
    secular (x+h) (1/2)-secular x (1/2) =
      h*energySlope x+h^2*(4096*h^2+(16384*x-34304)*h+24576*x^2-102912*x+101184) ∧
    secular x (1/2+h)-secular x (1/2) =
      h*cosineSlope x+h^2*(72*h^2+(1008-448*x)*h+1332-160*x-256*x^2) := by
  constructor <;> unfold secular <;> simp only [energySlope, cosineSlope] <;> ring

theorem responseSign (x : ℝ) (lo : 652/1000 ≤ x) (hi : x ≤ 654/1000) :
    energySlope x < 0 ∧ 0 < cosineSlope x := by
  have h0 : 0 ≤ x := by linarith
  have h2 : (65/100:ℝ)^2 ≤ x^2 := by gcongr; linarith
  have h3 : x^3 ≤ (2/3:ℝ)^3 := by gcongr; linarith
  constructor <;> simp only [energySlope, cosineSlope] <;> nlinarith

theorem midpointCalibration (k area : ℝ) :
    3*(k*area/3-(1/2:ℝ)^2*k*area/3) = 3/4*k*area := by ring

/-- In an orthonormal frame the contraction of the three Lorentzian Gauss
sections includes the mixed principal curvatures with their signs. -/
theorem spatialGauss (r₁ r₂ r₃ a b c xy yz zx : ℝ) :
    2*((r₁+a*b-xy^2)+(r₂+b*c-yz^2)+(r₃+c*a-zx^2)) =
    2*(r₁+r₂+r₃)+(a+b+c)^2-(a^2+b^2+c^2+2*(xy^2+yz^2+zx^2)) := by ring

theorem axisReadouts (a b c : ℝ)
    (rest : a=0)
    (pos : (5/4)^2*a+2*(5/4)*(3/4)*b+(3/4)^2*c=0)
    (neg : (5/4)^2*a-2*(5/4)*(3/4)*b+(3/4)^2*c=0) :
    b=0 ∧ c=0 := by constructor <;> linarith

theorem mixedReadout (off : ℝ) (h : 2*(10/23)^2*off=0) : off=0 := by linarith

theorem occupiedSquare (e gap level : ℝ) (hg : 0<gap) (he : |e|<gap/2)
    (excited : e+gap≤level) : e^2<level^2 := by
  have he' := (abs_lt.mp he).1
  nlinarith [mul_pos (show 0<level-e by linarith) (show 0<level+e by linarith)]

noncomputable def turningDet (g e y : ℝ) :=
  (3*g-e)*((2+2*g-e)^2-g^2)-3*g^2/2*(2+2*g-e)-3*g^3/2*y

theorem turningEnergyIdentity (g blank lowest middle highest angleCos : ℝ)
    (calibration : turningDet g blank 1=0)
    (spectrum : turningDet g blank angleCos=(lowest-blank)*(middle-blank)*(highest-blank)) :
    (lowest-blank)*(middle-blank)*(highest-blank)=3*g^3/2*(1-angleCos) := by
  rw [← spectrum]
  unfold turningDet at *
  linear_combination calibration

theorem exactTurningBlank (s : ℝ) (hs : s^2=42) :
    turningDet (1/4) (3/2-s/8) 1=0 := by
  unfold turningDet
  linear_combination ((s+10)/512)*hs

theorem accelerationCoercivity (a b c xy yz zx : ℝ) :
    (a-(a+b+c))^2+(b-(a+b+c))^2+(c-(a+b+c))^2+2*(xy^2+yz^2+zx^2)
    = (a^2+b^2+c^2+2*(xy^2+yz^2+zx^2))+(a+b+c)^2 := by ring

open MeasureTheory

/-- The projection onto a Fourier direction under the angular and positional
    measure of the comparator has second moment 1/40 for a unit triangle. -/
theorem triangleFourierLower (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ)
    (hs : Integrable (fun x : ℝ => x^2) μ)
    (hc : Integrable (fun x : ℝ => Real.cos (z*x)) μ)
    (moment : ∫ x : ℝ, x^2 ∂μ = 1/40) :
    1-z^2/80 ≤ ∫ x : ℝ, Real.cos (z*x) ∂μ := by
  have hb := integral_mono ((integrable_const (1 : ℝ)).sub (hs.const_mul (z^2/2))) hc
    (fun x => show 1 - z^2/2*x^2 ≤ Real.cos (z*x) by
      linarith only [Real.one_sub_sq_div_two_le_cos (x := z*x),
        show (z*x)^2/2 = z^2/2*x^2 by ring])
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (integrable_const _) (hs.const_mul _), integral_const_mul,
    integral_const, moment] at hb
  simp only [probReal_univ, one_smul] at hb
  linarith

theorem projectedBoxMargin (z : ℝ)
    (box : z^2 ≤ (2+(47/23)^2)*Real.pi^2) : 238/1000 < 1-z^2/80 := by
  have hp : Real.pi^2 ≤ (3.1416:ℝ)^2 := by
    exact pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
  linarith

/-- Zero integrated squared mismatch identifies a continuous path on a
    full-support measure, also when its values are matrices. -/
theorem pathMismatchRigidity {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) [μ.IsOpenPosMeasure]
    (f g : X → E) (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable (fun x => ‖f x - g x‖^2) μ)
    (hzero : ∫ x, ‖f x - g x‖^2 ∂μ = 0) : f = g := by
  have h := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖f x - g x‖) hi).mp hzero
  apply Measure.eq_of_ae_eq (μ := μ) _ hf hg
  filter_upwards [h] with x hx
  simpa [sub_eq_zero] using hx

/-- Entrywise double commutator for arbitrary transfer between geometry labels. -/
theorem geometryTransferEntry {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (q : ι → R) (K : Matrix ι ι R) (i j : ι) :
    (Matrix.diagonal q * (K * Matrix.diagonal q - Matrix.diagonal q * K) -
      (K * Matrix.diagonal q - Matrix.diagonal q * K) * Matrix.diagonal q) i j
      = -(q i-q j)^2 * K i j := by
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Exact elimination of one internal spring, in its principal strain axis. -/
theorem serialSpringSquare (stiff terminal factor grad inside : ℝ) :
    (stiff+terminal)*(stiff*(inside-factor*grad)^2+terminal*inside^2)
      = ((stiff+terminal)*inside-stiff*factor*grad)^2 +
        stiff*terminal*(factor*grad)^2 := by ring

theorem serialSpringRecursion (stiff p d a : ℝ) (hs : 0 < stiff)
    (hd : 0 < d) (hp : 0 ≤ p) :
    stiff*a^2*(p/d)/(stiff+p/d) = (a^2*p)/(d+p/stiff) := by
  have h₁ : 0 < stiff+p/d := add_pos_of_pos_of_nonneg hs (div_nonneg hp hd.le)
  have h₂ : 0 < d+p/stiff := add_pos_of_pos_of_nonneg hd (div_nonneg hp hs.le)
  field_simp [ne_of_gt hs, ne_of_gt hd, ne_of_gt h₁, ne_of_gt h₂]

/-- A parity-even isotropic, self-adjoint metric symbol at order k^2.
    The three coordinate-change identities fix the two transverse eigenvalues. -/
theorem staticGaugeStiffness (a b c d : ℝ)
    (vector : a+d=0) (trace₁ : b+c=0) (trace₂ : c+d=0)
    (tt : 0 ≤ a) (scalar : 0 ≤ a+2*b) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- In the transverse two-plane the traceless symmetric curl rotates the
    two tensor polarizations and annihilates the scalar. -/
theorem transverseCurlNorm (hxx hxy hyy k : ℝ) :
    (-k*hxy)^2+(k*hxy)^2+2*(k*(hxx-hyy)/2)^2 =
    k^2*((hxx-(hxx+hyy)/2)^2+(hyy-(hxx+hyy)/2)^2+2*hxy^2) := by ring

/-- The flat-frame tests with the derivative outside and inside the rotation
    plane determine the three four-dimensional torsion channel responses. -/
theorem flatFrameChannelWeights (hook axial vector : ℝ)
    (outside : 4/3*hook+8/3*axial=0) (inside : 4/3*hook+2/3*vector=0) :
    axial = -hook/2 ∧ vector = -2*hook := by constructor <;> linarith

theorem irreducibleTorsionScalar (u a v : ℝ) :
    (u+a+v)/4+((u+v)/2-a)/2-3*v/2 = u/2-a/4-v := by ring

theorem covariancePole (delta : ℝ) (positive : 0 < delta) :
    1-delta/(delta^2-delta*(delta-1))=0 ∧
    2*delta/(delta^2-delta*(delta-1))^2=2/delta := by
  rw [show delta^2-delta*(delta-1)=delta by ring]
  constructor
  · rw [div_self (ne_of_gt positive), sub_self]
  · field_simp [ne_of_gt positive]

/-- Eliminating the conformal variation and its boundary derivative gives
    the physical lapse source after clearing positive powers of phi. -/
theorem conformalBoundaryLapse (s phi lapse lapPhi lapU : ℝ)
    (dressing : -8*phi^7*lapPhi=s)
    (jacobi : 8*phi^7*lapU=7*s*lapse) :
    phi^7*(lapU-lapse*lapPhi)=s*lapse := by
  linear_combination (jacobi + lapse*dressing)/8

/-- Mechanical work vanishes for a smooth sum of squares in its common
    kernel. Here rows are the constraint amplitudes and slopes their
    boundary derivatives at fixed state. -/
theorem darkBoundaryWork {ι : Type*} [Fintype ι] (rows slopes : ι → ℝ)
    (dark : ∀ i, rows i=0) : ∑ i, 2*rows i*slopes i=0 := by
  simp [dark]

/-- The measured shape and momentum Hessians give the discrete Rayleigh
    quotient in the canonical frequency squared. -/
theorem boundaryModeDispersion (stiff norm : ℝ) (h : 0 < norm) :
    (4*stiff)*(1/(4*norm))=stiff/norm := by
  field_simp [ne_of_gt h]

/-- On a flat slice a bend confined to one axis must leave the transverse
    rod still. A single nonzero lapse Hessian fixes the squared matrix element. -/
theorem transverseRodCalibration (gainSq lap : ℝ) (h : lap ≠ 0) :
    -2*(1-2*gainSq)*lap=0 ↔ gainSq=1/2 := by
  constructor
  · intro zero
    rcases mul_eq_zero.mp zero with first | last
    · linarith
    · exact (h last).elim
  · intro set
    rw [set]
    ring

/-- With x = sqrt(1+2 p^2/Omega), the exact trace energy above its
    minimum is a square. It is measured in units Omega times cell volume. -/
theorem volumeCurrentTraceWell (x t : ℝ) (root : x^2=1+2*t^2) :
    t^2/3+(1-x)/2+1/24=(2*x-3)^2/24 := by
  nlinarith

/-- Both diagonal momentum seeds kill the scalar constraint. The x-directed
    momentum divergence distinguishes them when f varies only along x. -/
theorem scalarNullSeed (f : ℝ) :
    0^2+f^2+f^2-(0+f+f)^2/2=0 ∧
    f^2+f^2+0^2-(f+f+0)^2/2=0 := by constructor <;> ring

/-- A terminal uniform-clock reading after a nonzero clamped-cell kick. -/
theorem clockRecordSelectsGain (gainSq p v : ℝ) (hp : p ≠ 0) (hv : v ≠ 0) :
    v*(p^2/2-gainSq*p^2)=0 ↔ gainSq=1/2 := by
  rw [show v*(p^2/2-gainSq*p^2) = (v*p^2)*(1/2-gainSq) by ring,
    mul_eq_zero]
  have h : v*p^2 ≠ 0 := mul_ne_zero hv (pow_ne_zero _ hp)
  constructor
  · intro hz
    rcases hz with hz | hz
    · contradiction
    · linarith
  · intro hg
    right
    linarith

/-- Distinct propagation angles in the two vacuum covariance probes
    separately identify the kinetic and gradient density slopes. -/
theorem scalarDensitySlopes (r s u : ℝ) (angle : u ≠ 1)
    (parallel : r+1=s-1) (oblique : r+1=u*(s-1)) : r = -1 ∧ s=1 := by
  have hz : (1-u)*(s-1)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · exact (angle (by linarith)).elim
  · constructor <;> linarith

/-- Exact factorization of the Gaussian pair source into the lapse Hessian.
    The squared-frequency and bond identities also hold for edge oscillators. -/
theorem bentVacuumPair (w k massProduct qSq vDotQ : ℝ)
    (bond : w^2+k^2-2*massProduct=qSq)
    (velocity : w-k=vDotQ) :
    massProduct-w*k=-(qSq-vDotQ^2)/2 := by
  rw [← velocity]
  linarith only [bond, show (w-k)^2=w^2-2*(w*k)+k^2 by ring]

/-- On a flat periodic slice the two rotating TT seed columns have unit
    norm. A single differentiable scalar trace cannot square to that
    rank-two form in every direction at the origin. -/
theorem noLinearTorusTrace (p q : ℝ) :
    ¬ (∀ a b : ℝ, 2*(p*a+q*b)^2=a^2+b^2) := by
  intro h
  have hp : 2*p^2=1 := by simpa using h 1 0
  have hq : 2*q^2=1 := by simpa using h 0 1
  have hpq : p*q=0 := by nlinarith [h 1 1]
  rcases mul_eq_zero.mp hpq with h | h
  · rw [h] at hp
    norm_num at hp
  · rw [h] at hq
    norm_num at hq

/-- Conjugating the discrete conformal Hessian leaves a scalar Laplacian
    with symmetric edge conductances w_ij p_i p_j. -/
theorem periodicLapseRow {n : ℕ} (w neighbor f : Fin n → ℝ)
    (p u s bias : ℝ) (positive : 0 < p)
    (eqn : 8*(∑ j, w j*(p-neighbor j))=s/p^7-bias*p^5) :
    8*(∑ j, w j*(p*u-neighbor j*f j))+(7*s/p^8+5*bias*p^4)*(p*u)
      = 8/p*(∑ j, w j*p*neighbor j*(u-f j))+
        8*p^5*(s/p^12+bias/2)*u := by
  have split : (∑ j, w j*(p*u-neighbor j*f j)) =
      (∑ j, w j*(p-neighbor j))*u + ∑ j, w j*neighbor j*(u-f j) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have factor : (∑ j, w j*p*neighbor j*(u-f j)) =
      p*(∑ j, w j*neighbor j*(u-f j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [split, factor, mul_add, ← mul_assoc, eqn]
  field_simp [ne_of_gt positive]
  ring

/-- For a polarized flat slice, stationarity of the scalar volume reading
    and cancellation of longitudinal relabeling phase determine its clock. -/
theorem spatialClockFromShear (a y shear : ℝ) (flux : a ≠ 0) :
    shear+3/2*(y/2-a)^2=3/8*y^2 ↔ y=a+2*shear/(3*a) := by
  constructor
  · intro h
    field_simp [flux]
    nlinarith
  · intro h
    field_simp [flux] at h
    nlinarith

/-- The two polarization equations of the projected translation loop
    constrain the losses at both intermediate momenta. x and z are
    squared cosines of the two angles. -/
theorem equalTensorTranslationWeights (a b x z d : ℝ)
    (crossPol : a*x-b*z=2*d)
    (plusPol : a*(1+x)^2-b*(1+z)^2=8*d) :
    a*(1-x)^2=b*(1-z)^2 := by
  linarith only [show a*(1-x)^2-b*(1-z)^2 =
    (a*(1+x)^2-b*(1+z)^2)-4*(a*x-b*z) by ring, crossPol, plusPol]


/-- Six axial null directions and three oblique null directions determine
    a Lorentzian quadratic form on four coordinates up to scale. -/
theorem flatConeForm (time : ℝ) (shift spatial : Fin 3 → ℝ)
    (cross : Fin 3 → Fin 3 → ℝ)
    (plus : ∀ i, time+2*shift i+spatial i=0)
    (minus : ∀ i, time-2*shift i+spatial i=0)
    (oblique : ∀ i j, i < j → 25*time+30*shift i+40*shift j+
      9*spatial i+24*cross i j+16*spatial j=0) :
    (∀ i, shift i=0 ∧ spatial i= -time) ∧ (∀ i j, i < j → cross i j=0) := by
  constructor
  · intro i
    constructor <;> linarith [plus i, minus i]
  · intro i j hij
    linarith [plus i, minus i, plus j, minus j, oblique i j hij]

/-- In cylindrical area radius the flux integrability and wave equation
    give the final second-derivative combination of the vacuum equations.
    a,b are the time and radial derivatives of the logarithmic axial rod. -/
theorem cylindricalEnergyFlux (r a b att atr arr : ℝ) (wave : r*(att-arr)=b) :
    2*r*(a*att+b*atr) = 2*a*b+2*r*(atr*b+a*arr) ∧
    2*r*(att*b+a*atr)-(a^2+b^2+2*r*(a*atr+b*arr))=b^2-a^2 := by
  constructor
  · linear_combination 2*a*wave
  · linear_combination 2*b*wave

/-- A single change of speed for all three rods agrees with the
    cylindrical metric in every direction only at the flat rod values. -/
theorem cylindricalDirectionalSpeeds (s g total : ℝ)
    (axial : Real.exp (-total)=Real.exp (g-total-2*s))
    (angular : Real.exp (-total)=Real.exp (g-total)) : g=0 ∧ s=0 := by
  have ha := Real.exp_injective axial
  have hb := Real.exp_injective angular
  constructor <;> linarith


/-- The curvature-gradient volume vanishes when all three gradients
    belong to a common two-dimensional span. -/
theorem twoDirectionCurvatureVolume (a b c d e f x y z u v w : ℝ) :
    (a*x+b*u)*((c*y+d*v)*(e*z+f*w)-(c*z+d*w)*(e*y+f*v))
    -(a*y+b*v)*((c*x+d*u)*(e*z+f*w)-(c*z+d*w)*(e*x+f*u))
    +(a*z+b*w)*((c*x+d*u)*(e*y+f*v)-(c*y+d*v)*(e*x+f*u))=0 := by
  ring


/-- Six Lorentz pulses read the tracefree part of a symmetric four-tensor.
    The off-diagonal entries each have squared coefficient sixteen. -/
theorem lorentzWardTightFrame (t x y z offDiagSquared : ℝ) :
    let u := (-t+x+y+z)/4
    2*((t+x)^2+(t+y)^2+(t+z)^2+(x-y)^2+(x-z)^2+(y-z)^2)+16*offDiagSquared =
    8*((t+u)^2+(x-u)^2+(y-u)^2+(z-u)^2+2*offDiagSquared) := by
  dsimp
  ring

/-- Polarization of the extrinsic form for a freely bent simultaneity graph.
    f,k are the traces of the trial bend and of the physical rate;
    ff,kk,fk are Frobenius contractions. -/
theorem sampledSpatialRods (scalar f k ff kk fk : ℝ) :
    scalar+ff-f^2+2*(f*k-fk) =
    scalar+(k^2-kk)-((k-f)^2-(kk-2*fk+ff)) := by
  ring

/-- Demanding that the measured volume rate agree with the rate generated
    by its vacuum Hamiltonian determines the trace gain. -/
theorem clockRateTraceGain (gain : ℝ) :
    (∀ a tr : ℝ, a-(1+2*gain)*tr=a) ↔ gain= -(1/2) := by
  constructor
  · intro h
    linarith [h 0 1]
  · intro h a tr
    rw [h]
    ring

/-- The tracefree Ricci data respond isometrically, up to 1/2, to the
    six spatial accelerations in normal coordinates. -/
theorem sixAccelerationNorm (a b c offDiagSquared : ℝ) :
    let s := a+b+c
    (-s/2+s/4)^2+(a/2-s/4)^2+(b/2-s/4)^2+(c/2-s/4)^2+offDiagSquared/2 =
      (a^2+b^2+c^2+2*offDiagSquared)/4 := by
  dsimp
  ring


private def frameTensor (t a b c d e f g h j : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![t,a,b,c; a,d,e,f; b,e,g,h; c,f,h,j]

private def framePulseX : Matrix (Fin 4) (Fin 4) ℝ :=
  !![5,4,0,0; 4,5,0,0; 0,0,0,-3; 0,0,3,0]

private def framePulseY : Matrix (Fin 4) (Fin 4) ℝ :=
  !![5,0,4,0; 0,3,0,0; 4,0,5,0; 0,0,0,3]

/-- With denominator three understood for each pulse, two finite frame
    changes detect every tracefree component, without an infinitesimal
    angle limit. -/
theorem twoFiniteFramePulses (t a b c d e f g h j : ℝ)
    (hx : framePulseX.transpose * frameTensor t a b c d e f g h j * framePulseX =
      (9:ℝ) • frameTensor t a b c d e f g h j)
    (hy : framePulseY.transpose * frameTensor t a b c d e f g h j * framePulseY =
      (9:ℝ) • frameTensor t a b c d e f g h j) :
    a=0 ∧ b=0 ∧ c=0 ∧ d= -t ∧ e=0 ∧ f=0 ∧ g= -t ∧ h=0 ∧ j= -t := by
  have z0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) hx
  have z1 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) hx
  have z2 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 2) hx
  have z3 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 3) hx
  have z4 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 1 2) hx
  have z5 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 1 3) hx
  have z6 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 2) hx
  have z7 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 3) hx
  have z8 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) hy
  norm_num [framePulseX, framePulseY, frameTensor, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.transpose_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail] at z0 z1 z2 z3 z4 z5 z6 z7 z8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [z0,z1,z2,z3,z4,z5,z6,z7,z8]

/-- The native lattice frequency admits a quadratic lower bound in its
    squared frequency. Use x = sqrt(ell/6) before averaging the modes. -/
theorem boxFrequencyMinorant (x : ℝ) (hx : 0 ≤ x) :
    3*x^2/2-x^4/2 ≤ x := by
  nlinarith [mul_nonneg (mul_nonneg hx (sq_nonneg (x-1))) (show 0 ≤ x+2 by linarith)]

/-- At uniform spin capacity the local guard and coordinate variance
    pay for occupancy up to the squared macroscopic order. -/
theorem occupancyGuardOrder (n : ℝ) (lo : 0 ≤ n) :
    n - n*(1-n) ≤ n^3+n*(1-n) := by
  nlinarith [mul_nonneg lo (sq_nonneg (1-n))]

/-- The finite capacity product branch approaches this density of the
    slow energy when the occupied fraction approaches one half. -/
theorem denseSpinTrialCeiling :
    (7:ℝ)/4*(6-7*(1/2)) + (45/4)*((1/2)*(1-1/2)+(1/2)^3) = 275/32 := by
  norm_num

/-- The two independent limiting energy estimates force a macroscopic
    variance. The operator and limit estimates are proved in section 135. -/
theorem unforcedSpinOrder (e s : ℝ)
    (floor : 7+11*Real.sqrt 6/12-45*s/4 ≤ e) (trial : e ≤ 275/32) :
    579/10000 < s := by
  have hs : (24494/10000:ℝ) < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (show (0:ℝ) ≤ 24494/10000 by norm_num)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by norm_num)
  linarith

open scoped InnerProduct

/-- The operator step in the smeared scalar-row bound works on every
    complex Hilbert space, using a commutator estimate in the tested state. -/
theorem scalarRowHermitianBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (X : E →L[ℂ] E) (ψ : E)
    (ε : ℝ) (hε : 0 ≤ ε)
    (comm : (inner ℂ ψ (X ((X†) ψ) - (X†) (X ψ))).re ≤ ε^2) :
    ‖X ψ + (X†) ψ‖ ≤ 2*‖X ψ‖ + ε := by
  have ha := (X.adjoint_inner_left ((X†) ψ) ψ).symm
  have hb := X.adjoint_inner_right ψ (X ψ)
  have hs (v : E) : (inner ℂ v v).re = ‖v‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [inner_sub_right, ha, hb, Complex.sub_re, hs, hs] at comm
  have bound : ‖(X†) ψ‖ ≤ ‖X ψ‖ + ε := by
    apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) hε)
    nlinarith [mul_nonneg (norm_nonneg (X ψ)) hε]
  linarith [norm_add_le (X ψ) ((X†) ψ)]

end KFTriangleVacuum
