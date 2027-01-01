/-
Algebra at the detector and the limit of the two explicit bounds.
The operator limit and the disk integrals in the research note are on paper.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace UnifiedTheory.Audit.ShapeClockReadout

/-- Four non-normalized probabilities. The variables x,y are the two
components of the unnormalized interference inner product. -/
theorem four_ports (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let pa := a^2/32
    let pb := b^2/32
    let pz := (a^2+b^2+2*x)/64
    let py := (a^2+b^2+2*y)/64
    let mid := (pa+pb)/2
    (pz-mid)/Real.sqrt (pa*pb) = x/(a*b) ∧
    (py-mid)/Real.sqrt (pa*pb) = y/(a*b) := by
  dsimp only
  have e : a^2/32*(b^2/32) = (a*b/32)^2 := by ring
  rw [e, Real.sqrt_sq (by positivity : 0 ≤ a*b/32)]
  constructor <;> field_simp <;> ring

theorem half_signal (a b p : ℝ) (pa : p = (a^2+b^2)/2) :
    p-a*b = (a-b)^2/2 := by rw [pa]; ring

/-- The real (helicity-even) diagonal terms cancel in the odd response. -/
theorem packet (u v x y a r s : ℝ) :
    let signal (k : ℝ) :=
      a*(u*a+x*r+k*y*s)+r*(x*a+v*r)+s*(k*y*a+v*s)
    (signal 1-signal (-1))/2 = 2*a*s*y := by
  dsimp only
  ring

/-- Recenter disk at the receiver z>0. The imaginary part of the source
is (1-z^2) Im(a) / |1+z a|^2. -/
theorem recenter (z a b : ℝ) :
    let D := (1+z*a)^2+(z*b)^2
    let X := (z+a)*(1+z*a)+b*z*b
    let Y := b*(1+z*a)-(z+a)*z*b
    Y=(1-z^2)*b ∧ D^2-(X^2+Y^2)=(1-z^2)*(1-(a^2+b^2))*D := by
  dsimp only
  constructor <;> ring

theorem phase_odd (a b u v : ℝ) :
    (a*u-(-b)*v)-(a*u-b*v) = 2*b*v := by ring

theorem covariant_square (n s : ℝ) (k : ℝ) (hk : k^2=1) :
    (n+k*(s-1)/2)^2 - n^2 = k*n*(s-1)+(s-1)^2/4 := by
  linarith only [congrArg (fun t => t*(s-1)^2) hk]

theorem odd_weight {s : ℝ} (hs : 1 < s) (n : ℝ) :
    ((n+(s-1)/2)^2-(n-(s-1)/2)^2)/(2*(s^2-1)) = n/(1+s) := by
  have h : 0 < s^2-1 := by nlinarith
  have k : 0 < 1+s := by linarith
  field_simp
  ring

/-- An exact ground-ray overlap deficit expressed through a squared
path difference, summed component by component in real coordinates. -/
theorem deficit {I : Type} [Fintype I] (a b c d : I → ℝ)
    (h : ∑ i, (a i ^2 + b i ^2) = 1)
    (k : ∑ i, (c i ^2 + d i ^2) = 1) :
    1 - (∑ i, (a i*c i+b i*d i)) =
      (∑ i, ((a i-c i)^2+(b i-d i)^2))/2 := by
  have e : (∑ i, ((a i-c i)^2+(b i-d i)^2)) =
      (∑ i, (a i ^2+b i ^2)) + (∑ i, (c i ^2+d i ^2)) -
        2*(∑ i, (a i*c i+b i*d i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e,h,k]
  ring

/-- Angular integration by parts, written algebraically after multiplying
by the denominator cubed. Here p=sqrt(x*y) and c=cos(theta). -/
theorem angular_identity (p c : ℝ) :
    let D := 1+2*p*c+p^2
    (1+p^2)*D - D^2 = 8*p^2*(1-c^2)-2*p*(c*D+4*p*(1-c^2)) := by
  dsimp only
  ring

/-- Pointwise domination used after averaging over the relative angle. -/
theorem disk_bound {x y : ℝ} (hx : 0 ≤ x) (x1 : x ≤ 1) (hy : 0 ≤ y)
    (y1 : y < 1) :
    1 ≤ 1/(1-x*y)^3 ∧ 1/(1-x*y)^3 ≤ 1/(1-y)^3 := by
  have h : x*y ≤ y := by nlinarith
  have s : 0 < 1-y := by linarith
  have a : 0 < 1-x*y := by linarith
  have b : 1-x*y ≤ 1 := by nlinarith
  constructor
  · apply (one_le_div (by positivity : 0 < (1-x*y)^3)).mpr
    exact pow_le_one₀ a.le b
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ s.le (by linarith) _)

def density (t : ℝ) := (3*(1-t))*(3*(1-t)-1)
def low (t : ℝ) := density t*(1-t)/(24*(1+t)*(1+2*t))
def high (t : ℝ) := density t/(24*(1-2*t))

theorem response_limit (R : ℝ → ℝ)
    (bound : ∀ t : ℝ, 0 < t → t < 1/2 → low t ≤ R t ∧ R t ≤ high t) :
    Tendsto R (𝓝[>] 0) (𝓝 (1/4)) := by
  have hL : ContinuousAt low 0 := by unfold low density; fun_prop (disch := norm_num)
  have hH : ContinuousAt high 0 := by unfold high density; fun_prop (disch := norm_num)
  have l : Tendsto low (𝓝[>] 0) (𝓝 (1/4)) := by
    rw [show (1:ℝ)/4 = low 0 by norm_num [low,density]]
    exact hL.continuousWithinAt
  have h : Tendsto high (𝓝[>] 0) (𝓝 (1/4)) := by
    rw [show (1:ℝ)/4 = high 0 by norm_num [high,density]]
    exact hH.continuousWithinAt
  have both : ∀ᶠ t in 𝓝[>] (0:ℝ), low t ≤ R t ∧ R t ≤ high t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with t ht ht'
    exact bound t ht ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l h
    (both.mono fun _ b => b.1) (both.mono fun _ b => b.2)

end UnifiedTheory.Audit.ShapeClockReadout
