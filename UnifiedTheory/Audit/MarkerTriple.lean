/-
The b=3 Fourier coefficient and generator. The character trace and the
identification with physical transfer are explained in SHAPE_PLANE_MAXWELL.md.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.MarkerTriple
open Filter Topology

def denom (r : ℝ) := 2*(1+4*r^2+r^4)
def numer (n : ℕ) (r : ℝ) :=
  denom r + 3*(n:ℝ)*(1-r^4) + (n:ℝ)^2*(1-r^2)^2
def step (n : ℕ) (r : ℝ) :=
  2*(r^2-r+1)+(r+1)*(r^2-2*r+3)*(n:ℝ)+(1-r)*(r+1)^2*(n:ℝ)^2
def aux : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, r => aux n r + r^n*step n r
def weight (n : ℕ) (r : ℝ) : ℝ := r^n*numer n r/denom r

theorem difference (n : ℕ) (r : ℝ) :
    numer n r-r*numer (n+1) r=(1-r)^2*step n r := by
  unfold numer denom step
  push_cast
  ring

theorem factor (n : ℕ) (r : ℝ) :
    denom r - r^n*numer n r = (1-r)^2*aux n r := by
  induction n with
  | zero => simp [aux,numer]
  | succ n ih =>
    rw [aux,mul_add ((1-r)^2),← ih,pow_succ]
    linarith only [congrArg (fun t => r^n*t) (difference n r)]

theorem square (n : ℕ) : aux n 1 = 2*(n:ℝ)^2 := by
  induction n with
  | zero => simp [aux]
  | succ n ih =>
    rw [aux, ih, one_pow]
    unfold step
    push_cast
    ring

theorem continuous_aux (n : ℕ) : Continuous (aux n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun r : ℝ => aux n r + r^n*step n r)
    unfold step
    fun_prop

theorem generator (n : ℕ) :
    Tendsto (fun r : ℝ => (1-weight n r)/(1-r)^2) (𝓝[≠] 1) (𝓝 ((n:ℝ)^2/6)) := by
  have hc := ((continuous_aux n).continuousAt (x := (1:ℝ))).tendsto
  have hd : Continuous denom := by unfold denom; fun_prop
  have ht := hc.div (hd.continuousAt.tendsto) (by norm_num [denom])
  rw [square, show denom 1 = 12 by norm_num [denom],
    show 2*(n:ℝ)^2/12 = (n:ℝ)^2/6 by ring] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm (show r ≠ 1 from hr))
  have d : denom r ≠ 0 := by unfold denom; positivity
  change aux n r/denom r = _
  unfold weight
  field_simp
  linarith only [factor n r]

/-- A fixed lost amplitude gives strict bias even when the phase is exactly right. -/
theorem gap_from_loss {r : ℝ} (h' : r < 1) :
    weight 1 r < 1 := by
  have d : 0 < denom r := by unfold denom; positivity
  unfold weight
  rw [div_lt_iff₀ d,one_mul]
  have p : 0 < aux 1 r := by
    rw [aux, aux]
    norm_num [step]
    nlinarith [sq_nonneg (r-1/2)]
  exact sub_pos.mp ((factor 1 r).symm ▸ (mul_pos (pow_pos (sub_pos.mpr h') 2) p)
      : 0 < denom r - r^1*numer 1 r)

end UnifiedTheory.Audit.MarkerTriple
