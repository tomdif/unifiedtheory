import Mathlib

/-! Relative modular boosts on a positive null-momentum port. -/
namespace CornerNullMomentum

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, mul_add, Complex.exp_add]

/-- Haar gluing of one fixed radial seed selects a momentum power at the
frequency given by the signed corner population gap. -/
theorem normal_frame_average (f : ℝ → ℂ) (x b : ℝ) :
    (∫ t : ℝ, phase (-b*t) * f (x+t)) =
      phase (b*x) * (∫ y : ℝ, phase (-b*y) * f y) := by
  have h (t : ℝ) : phase (-b*t) = phase (b*x) * phase (-b*(x+t)) := by
    rw [← phase_add]
    congr 1
    ring
  calc
    _ = ∫ t : ℝ, phase (b*x) * (phase (-b*(x+t)) * f (x+t)) := by
      apply MeasureTheory.integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change phase (-b*t)*f (x+t) = phase (b*x)*(phase (-b*(x+t))*f (x+t))
      rw [h t, mul_assoc]
    _ = _ := by
      rw [MeasureTheory.integral_const_mul]
      rw [MeasureTheory.integral_add_left_eq_self (fun y : ℝ => phase (-b*y)*f y) x]

/-- Exact remainder after matching the half-integer offset in the Casimir. -/
theorem casimir_half_shift (j : ℝ) (hj : 0 ≤ j) :
    Real.sqrt (j*(j+1)) - (j+1/2) =
      -(1 / (4*(Real.sqrt (j*(j+1)) + j + 1/2))) := by
  have hs := Real.sq_sqrt (show 0 ≤ j*(j+1) by positivity)
  have hd : 0 < 4*(Real.sqrt (j*(j+1)) + j + 1/2) := by positivity
  field_simp
  nlinarith

/-- Uniform relative variation of the Fourier transform of the Laplace seed. -/
theorem laplace_seed_ratio (b u : ℝ) :
    |(1+b^2)/(1+(b-u)^2)-1| ≤ |u|+u^2 := by
  have hd : 0 < 1+(b-u)^2 := by positivity
  have h : (1+b^2)/(1+(b-u)^2)-1 = (2*(b-u)*u+u^2)/(1+(b-u)^2) := by
    field_simp; ring
  rw [h, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have hk : 2*|b-u| ≤ 1+(b-u)^2 := by
    nlinarith [sq_nonneg (|b-u|-1), sq_abs (b-u)]
  have ht := mul_le_mul_of_nonneg_right hk (abs_nonneg u)
  have htri := abs_add_le (2*(b-u)*u) (u^2)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u)] at htri
  norm_num at htri
  nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg (b-u))]

/-- Scaling a positive null momentum adds a scalar phase for every packet. -/
theorem null_scale_phase (b η p unit : ℝ) (hp : 0 < p) (hu : 0 < unit) :
    phase (b*Real.log ((Real.exp η*p)/unit)) =
      phase (b*η)*phase (b*Real.log (p/unit)) := by
  rw [mul_div_assoc, Real.log_mul (Real.exp_pos _).ne' (div_pos hp hu).ne',
    Real.log_exp, mul_add, phase_add]

/-- A normalized angular forward/reverse ratio fixes the character, including its sign. -/
theorem thermal_character {β b s : ℝ} (hβ : 0 < β)
    (h : Real.exp (-β*b) = Real.exp (-s)) : b = s/β := by
  have hr := Real.exp_injective h
  apply (eq_div_iff hβ.ne').mpr
  linarith

/-- Two displaced modular flows recover null translations by the affine group law. -/
theorem displaced_boost_product {G : Type*} [Group G] (T U : ℝ → G) (a η : ℝ)
    (hadd : ∀ x y, T (x+y) = T x * T y)
    (haff : U η*T (-a)*(U η)⁻¹ = T (Real.exp η*(-a))) :
    (T a*U η*T (-a))*(U η)⁻¹ = T (a*(1-Real.exp η)) := by
  rw [show a*(1-Real.exp η) = a+(Real.exp η*(-a)) by ring, hadd, ← haff]
  group

/-- Decorating only the endpoints preserves ordered, unmeasured composition. -/
theorem join_endpoints {G : Type*} [Group G] (l m r g h : G) :
    (r⁻¹*h*m)*(m⁻¹*g*l) = r⁻¹*(h*g)*l := by group

def normalBoost : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,0,0,1; 0,0,0,0; 0,0,0,0; 1,0,0,0]

def nullX : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,1,0,0; 1,0,0,-1; 0,0,0,0; 0,1,0,0]

def nullY : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,0,1,0; 0,0,0,0; 1,0,0,-1; 0,0,1,0]

/-- Intrinsic null rotations around (1,0,0,1). Both scale with the same boost. -/
theorem screen_affine_algebra :
    nullX*nullY=nullY*nullX ∧ normalBoost*nullX-nullX*normalBoost=nullX ∧
      normalBoost*nullY-nullY*normalBoost=nullY := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [normalBoost, nullX, nullY, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Exchanging the two null rays reverses the orientation even when the
two endpoint operations fail to commute. -/
theorem oriented_pair_inverse {G : Type*} [Group G] (plus minus : G) :
    (plus*minus⁻¹)⁻¹ = minus*plus⁻¹ := by group

/-- On a frame orbit every scalar transport cocycle is determined up to
endpoint phases by its restriction to the stabilizer of a single frame datum. -/
theorem orbit_cocycle {G X C : Type*} [Group G] [MulAction G X] [CommGroup C]
    (c : G → X → C) (hcomp : ∀ g h x, c (g*h) x = c g (h • x) * c h x)
    (o : X) (s : X → G) (hs : ∀ x, s x • o = x) (g : G) (x : X) :
    let k := (s (g • x))⁻¹ * g * s x
    k • o = o ∧ c g x = c (s (g • x)) o * c k o * (c (s x) o)⁻¹ := by
  dsimp only
  have hk : ((s (g • x))⁻¹ * g * s x) • o = o := by
    calc
      _ = (s (g • x))⁻¹ • (g • (s x • o)) := by rw [mul_smul, mul_smul]
      _ = (s (g • x))⁻¹ • (g • x) := by rw [hs x]
      _ = (s (g • x))⁻¹ • (s (g • x) • o) := congrArg (fun y : X => (s (g • x))⁻¹ • y) (hs _).symm
      _ = o := inv_smul_smul (s (g • x)) o
  refine ⟨hk, ?_⟩
  have hh : s (g • x) * ((s (g • x))⁻¹ * g * s x) = g*s x := by group
  apply eq_mul_inv_iff_mul_eq.mpr
  calc
    _ = c (g*s x) o := by rw [hcomp g (s x) o, hs x]
    _ = _ := by
      conv_lhs => rw [← hh]
      rw [hcomp, hk]

/-- A scalar additive charge on two nonparallel boost axes vanishes
on the copy of so(1,2) they generate. -/
theorem two_boost_character_zero {g : Type*} [LieRing g] [LieAlgebra ℝ g]
    (χ : g →ₗ[ℝ] ℝ) (x y j : g) (hab : ∀ a b : g, χ ⁅a,b⁆ = 0)
    (hxy : ⁅j,x⁆ = y) (hyx : ⁅j,y⁆ = -x) : χ x = 0 ∧ χ y = 0 := by
  constructor
  · have hh := hab j y
    simpa [hyx] using hh
  · simpa [hxy] using hab j x

/-- Algebraic maximum for the squared real-time defect of the strip inner factor. -/
theorem strip_defect_denominator (a p : ℝ) :
    (1+p^2)*(1+a^2*p^2) - (a+1)^2*p^2 = (1-a*p^2)^2 := by ring

/-- The bounded, strictly positive C*-algebra version of the thermal comparison.
The two forms may be noncommuting. No smallest-eigenvalue factor enters. -/
theorem thermal_form_log_sandwich {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (a d : A) (x ε : ℝ) (ha : IsStrictlyPositive a)
    (hlo : Real.exp (x-ε) • a ≤ d) (hhi : d ≤ Real.exp (x+ε) • a) :
    algebraMap ℝ A (x-ε) + CFC.log a ≤ CFC.log d ∧
    CFC.log d ≤ algebraMap ℝ A (x+ε) + CFC.log a := by
  have hpos := ha.smul (Real.exp_pos (x-ε))
  have lower := CFC.log_le_log hlo hpos
  have upper := CFC.log_le_log hhi (hpos.of_le hlo)
  simpa only [CFC.log_smul' a (Real.exp_pos _) ha, Real.log_exp] using And.intro lower upper

/-- In equal finite dimension the trace test prevents a uniformly nonzero
thermal shift on all inputs. -/
theorem finite_trace_obstruction {r ε T : ℝ} (hT : 0 < T) (hr : 0 < r)
    (lo : r*Real.exp (-ε)*T ≤ T) (hi : T ≤ r*Real.exp ε*T) : |Real.log r| ≤ ε := by
  have hlo : r*Real.exp (-ε) ≤ 1 := by nlinarith
  have hhi : 1 ≤ r*Real.exp ε := by nlinarith
  have lp := Real.log_le_log (mul_pos hr (Real.exp_pos _)) hlo
  have hp := Real.log_le_log (by norm_num : (0 : ℝ) < 1) hhi
  rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one] at lp hp
  rw [abs_le]
  constructor <;> linarith

#print axioms null_scale_phase
#print axioms normal_frame_average
#print axioms casimir_half_shift
#print axioms laplace_seed_ratio
#print axioms thermal_character
#print axioms displaced_boost_product
#print axioms join_endpoints
#print axioms screen_affine_algebra
#print axioms oriented_pair_inverse
#print axioms orbit_cocycle
#print axioms two_boost_character_zero
#print axioms strip_defect_denominator
#print axioms thermal_form_log_sandwich
#print axioms finite_trace_obstruction

end CornerNullMomentum
