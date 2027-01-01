/-
Selected algebra and the Fourier-mode generator limit for SHAPE_PLANE_MAXWELL.md.
The probability laws, dynamics and their physical interpretation are separate inputs.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.ShapeLoopTransfer
open Filter Topology

/-- Real diagonal d, radius rho and cosine u of a disk hinge angle. -/
theorem same_overlap (d rho u : ℝ) (h : d*(1+rho^2)=2*rho*u) :
    1-2*d*rho*u+d^2*rho^2 = 1-d^2 := by
  linarith only [congrArg (fun x => d*x) h]

theorem hinge_components (d rho u v : ℝ) (h : d*(1+rho^2)=2*rho*u)
    (h' : u^2+v^2=1) :
    (1-d*rho*u)*(1+rho^2) = 1-rho^2*(u^2-v^2) ∧
    d*rho*v*(1+rho^2) = rho^2*(2*u*v) := by
  constructor
  · linarith only [congrArg (fun x => rho*u*x) h,congrArg (fun x => rho^2*x) h']
  · linarith only [congrArg (fun x => rho*v*x) h]

theorem phase_norm (a b : ℝ) :
    (a^2-b^2)^2+(2*a*b)^2=(a^2+b^2)^2 := by ring

/-- The inductive bound on the binomial coefficients divided by 4^j. -/
theorem moment_step {j t : ℝ} (hj : 0 ≤ j) (h : t^2*(j+1) ≤ 1) :
    (t*((2*j+1)/(2*(j+1))))^2*(j+2) ≤ 1 := by
  field_simp
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ (2*j+1)^2*(j+2) by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < j+1 by positivity)
  linarith only [hh, hj]

def binRatio : ℕ → ℝ
  | 0 => 1
  | j+1 => binRatio j * ((2*(j:ℝ)+1)/(2*((j:ℝ)+1)))

theorem moment_bound (j : ℕ) : (binRatio j)^2*((j:ℝ)+1) ≤ 1 := by
  induction j with
  | zero => simp [binRatio]
  | succ j ih =>
    rw [binRatio, Nat.cast_succ, add_assoc, one_add_one_eq_two]
    exact moment_step (by positivity) ih

theorem kernel (k c : ℝ) (h : 1-4*k^2 ≠ 0) :
    1-4*k^2+2*k^4*(1-c) = (1-4*k^2)*(1+2*k^4/(1-4*k^2)*(1-c)) := by
  field_simp

theorem fourier_param (r c : ℝ) (h : r ≠ 1) :
    (1-r)^2*(1+2*r/(1-r)^2*(1-c)) = 1-2*r*c+r^2 := by
  have hh : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  field_simp
  ring

def weight (n : ℕ) (r : ℝ) : ℝ := r^n*(1+(n:ℝ)*((1-r^2)/(1+r^2)))
def poly : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, r => poly n r + r^n*(1+(n:ℝ)*(1+r))

theorem factor (n : ℕ) (r : ℝ) :
    1+r^2-r^n*(1+r^2+(n:ℝ)*(1-r^2))=(1-r)^2*poly n r := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly, mul_add ((1-r)^2), ← ih, pow_succ]
    push_cast
    ring

theorem square (n : ℕ) : poly n 1 = (n:ℝ)^2 := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly, ih]
    push_cast
    simp only [one_pow]
    ring

theorem continuous_poly (n : ℕ) : Continuous (poly n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun r : ℝ => poly n r + r^n*(1+(n:ℝ)*(1+r)))
    fun_prop

theorem generator (n : ℕ) :
    Tendsto (fun r : ℝ => (1-weight n r)/(1-r)^2) (𝓝[≠] 1) (𝓝 ((n:ℝ)^2/2)) := by
  have hc := ((continuous_poly n).continuousAt (x := (1:ℝ))).tendsto
  have hd : Continuous (fun r : ℝ => 1+r^2) := by fun_prop
  have ht := hc.div (hd.continuousAt.tendsto) (by norm_num)
  rw [square] at ht
  norm_num at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm (show r ≠ 1 from hr))
  have d : 1+r^2 ≠ 0 := by positivity
  change poly n r / (1 + r^2) = _
  unfold weight
  field_simp
  linarith only [factor n r]

theorem one_copy_ratio (r : ℝ) (hr : r ≠ 1) :
    (1-r^2)/(1-r) = 1+r := by
  have h : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  field_simp
  ring

end UnifiedTheory.Audit.ShapeLoopTransfer
