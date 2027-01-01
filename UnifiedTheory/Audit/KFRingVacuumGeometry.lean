import Mathlib.Tactic

/-! Algebraic steps for the stationary-ring calculation. The continuum curvature
identity and the semiclassical limit are derived separately in the manuscript. -/

namespace KFRingVacuumGeometry

def secular (energy cosine pin : ℝ) : ℝ :=
  energy^4 - 4*energy^2 + 2 - 2*cosine + pin*(energy^3 - 2*energy)

def energySlope (energy pin : ℝ) : ℝ :=
  4*energy^3 - 8*energy + pin*(3*energy^2 - 2)

theorem signedCurrent :
    secular (-3) 0 (47/21) = 0 ∧
    -2 / energySlope (-3) (47/21) = 42/589 := by
  norm_num [secular, energySlope]

theorem unbiasedSusceptibility :
    secular (-3) 1 (15/7) = 0 ∧
    -1 / energySlope (-3) (15/7) = 7/213 ∧ (0:ℝ) < 7/213 := by
  norm_num [secular, energySlope]

/-- The two signs of the off-diagonal compact rotation give the trace reversal. -/
theorem compactVelocitySum (a b c u v w : ℝ) :
    2*((u^2-a*b)+(v^2-a*c)+(w^2-b*c)) =
    (a^2+b^2+c^2+2*(u^2+v^2+w^2))-(a+b+c)^2 := by ring

/-- The coefficient at order two in U V U⁻¹ V⁻¹. The inverse quadratic
coefficients have been expressed in terms of the forward jets. -/
theorem loopJet {R : Type*} [Ring R] (a b a₂ b₂ : R) :
    (a₂+b₂+a*b)+(a*a-a₂)+(a+b)*(-a)+(b*b-b₂)+(a+b-a)*(-b)
    = a*b-b*a := by noncomm_ring

theorem signedSmearingSpan (f : ℝ) :
    ((f+1)/2)^2 - ((f-1)/2)^2 = f := by ring

theorem sineCosineSmear (a da s c : ℝ) (h : s^2+c^2=1) :
    (a*c)*(da*s+a*c) - (a*s)*(da*c-a*s) = a^2 := by
  calc
    _ = a^2*(s^2+c^2) := by ring
    _ = _ := by rw [h, mul_one]

/-- A zero value of the classical finite collection of squared sensor readings
forces each reading to vanish, even when their signs differ. -/
theorem commonZero {ι : Type*} [Fintype ι] (readout : ι → ℝ) :
    (∑ i, (readout i)^2) = 0 ↔ ∀ i, readout i = 0 := by
  constructor
  · intro total i
    have h : (readout i)^2 ≤ ∑ j, (readout j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (readout j)) (Finset.mem_univ i)
    rw [total] at h
    nlinarith [sq_nonneg (readout i)]
  · intro h
    simp [h]

theorem twoEndpointPin (x a b k : ℝ) :
    k/2*((x-a)^2+(x-b)^2) =
    k*(x-(a+b)/2)^2+k/4*(a-b)^2 := by ring

/-- Diagonal weights in the exact zero-flux ring ground-state transform. -/
theorem unbiasedGroundWeights :
    (3/7:ℝ) + 3/7 + 15/7 = 3 ∧ (7/3:ℝ)+2/3=3 ∧
    (3/2:ℝ)+3/2=3 ∧ (7*3:ℝ)/(7^2+3^2+2^2+3^2)=21/71 := by
  norm_num

/-- Removing the unitary transport on one edge of the path clock preserves
the entire positive edge energy, for arbitrary vectors at the two ends. -/
theorem clockEdge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T U : V ≃ₗᵢ[ℂ] V) (x y : V) :
    ‖(T (U y) - T (U x))‖^2 = ‖y-x‖^2 := by
  rw [← map_sub, ← map_sub, T.norm_map, U.norm_map]

/-- An odd one-particle state is orthogonal to an even pair after any
parity-preserving propagation, at a fixed regulator. -/
theorem forbiddenResidue {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Z U : V →ₗ[ℂ] V) (one pair : V)
    (isometry : ∀ x y, inner ℂ (Z x) (Z y) = inner ℂ x y)
    (commutes : ∀ x, Z (U x) = U (Z x))
    (odd : Z one = -one) (even : Z pair = pair) :
    inner ℂ one (U pair) = 0 := by
  have h := isometry one (U pair)
  rw [odd, commutes, even, inner_neg_left] at h
  linear_combination -(1/2:ℂ)*h

end KFRingVacuumGeometry
