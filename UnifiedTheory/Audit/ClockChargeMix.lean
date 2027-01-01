/-
The first two nonzero Fourier modes of the mixed clock. The coefficient formula
comes from a geometric series in SHAPE_PLANE_MAXWELL.md, section 6.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.ClockChargeMix
open Filter Topology

/-- Coefficient times a common factor. a,b flag the repeated charge. -/
def coeff (n : ℕ) (a b r : ℝ) :=
  (1+r^2)*(1-r^3)*(r^n+r^(3-n)) + (1-r^2)*
  (a*(r^n*(2*r^3+n*(1-r^3))+r^(3-n)*(2-n*(1-r^3)))+b*(r^n*r^3+r^(3-n)))

def gap (n : ℕ) (a b r : ℝ) := coeff 0 a b r - coeff n a b r

theorem equal_cost (r : ℝ) : coeff 1 0 0 r = coeff 2 0 0 r := by
  norm_num [coeff]
  left
  ring

theorem twice_one (r : ℝ) :
    gap 1 1 0 r = ((1+r)*(1-r)^3)*(r^4-r^2+1) ∧
    gap 2 1 0 r = ((1+r)*(1-r)^3)*(r+1)^2*(r^2-r+1) := by
  constructor <;> norm_num [gap,coeff] <;> ring

theorem twice_two (r : ℝ) :
    gap 1 0 1 r = ((1+r)*(1-r)^3)*(r^4+r^3+r^2+r+1) ∧
    gap 2 0 1 r = ((1+r)*(1-r)^3)*(r^4+1) := by
  constructor <;> norm_num [gap,coeff] <;> ring

theorem limit_twice_one :
    Tendsto (fun r => gap 2 1 0 r / gap 1 1 0 r) (𝓝[≠] 1) (𝓝 4) := by
  have hn : Continuous (fun r : ℝ => (r+1)^2*(r^2-r+1)) := by fun_prop
  have hd : Continuous (fun r : ℝ => r^4-r^2+1) := by fun_prop
  have ht := (hn.continuousAt (x := (1:ℝ))).tendsto.div hd.continuousAt.tendsto (by norm_num)
  norm_num at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  have hpos : ∀ᶠ r : ℝ in 𝓝[≠] 1, 0 < r :=
    (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hpos] with r hr hp
  have h : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm (show r ≠ 1 from hr))
  change (r+1)^2*(r^2-r+1)/(r^4-r^2+1) = _
  rw [(twice_one r).1, (twice_one r).2, mul_assoc ((1+r)*(1-r)^3),
    mul_div_mul_left _ _ (mul_ne_zero (by linarith : 1+r ≠ 0) (pow_ne_zero 3 h))]

theorem limit_twice_two :
    Tendsto (fun r => gap 2 0 1 r / gap 1 0 1 r) (𝓝[≠] 1) (𝓝 (2/5)) := by
  have hn : Continuous (fun r : ℝ => r^4+1) := by fun_prop
  have hd : Continuous (fun r : ℝ => r^4+r^3+r^2+r+1) := by fun_prop
  have ht := (hn.continuousAt (x := (1:ℝ))).tendsto.div hd.continuousAt.tendsto (by norm_num)
  norm_num at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  have hpos : ∀ᶠ r : ℝ in 𝓝[≠] 1, 0 < r :=
    (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hpos] with r hr hp
  have h : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm (show r ≠ 1 from hr))
  change (r^4+1)/(r^4+r^3+r^2+r+1) = _
  rw [(twice_two r).1, (twice_two r).2, mul_div_mul_left _ _ (mul_ne_zero (by linarith : 1+r ≠ 0) (pow_ne_zero 3 h))]

end UnifiedTheory.Audit.ClockChargeMix
