/-
Scaling checks for the thermal echo and stable oscillator ring.
These are scalar transfer identities. Quantized oscillator traces and the Fourier
bound for the regular part of the free energy are derived in the accompanying note.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.OscillatorThermal
open Filter Topology

def realPart (u : ℝ) := u*(3-u^2)/2
def imagPart (u z : ℝ) := (1-u^2)*z
def echoDen (r u z : ℝ) :=
  ((1+r^2)*realPart u-2*r)^2+((1-r^2)*imagPart u z)^2
def scaled (d v z : ℝ) :=
  (1-(1+(1-d)^2)*v^2*(3+d*v)/2)^2+((2-d)*v*(2+d*v)*z)^2

theorem echo_factor (d v z : ℝ) :
    echoDen (1-d) (1+d*v) z = d^4*scaled d v z := by
  unfold echoDen scaled realPart imagPart
  ring

theorem echo_limit {v z : ℝ → ℝ} {V Z : ℝ}
    (hv : Tendsto v (𝓝[≠] 0) (𝓝 V)) (hz : Tendsto z (𝓝[≠] 0) (𝓝 Z)) :
    Tendsto (fun d : ℝ => echoDen (1-d) (1+d*v d) (z d)/d^4)
      (𝓝[≠] 0) (𝓝 ((1-3*V^2)^2+(4*V*Z)^2)) := by
  have hc : Continuous (fun x : ℝ × ℝ × ℝ => scaled x.1 x.2.1 x.2.2) := by
    unfold scaled
    fun_prop
  have hd : Tendsto (fun d : ℝ => d) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := (hc.tendsto (0,V,Z)).comp (hd.prodMk_nhds (hv.prodMk_nhds hz))
  change Tendsto (fun d => scaled d (v d) (z d)) _ (𝓝 (scaled 0 V Z)) at ht
  rw [show scaled 0 V Z = (1-3*V^2)^2+(4*V*Z)^2 by unfold scaled; ring] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d h
  have hn : d ≠ 0 := h
  rw [echo_factor, mul_div_cancel_left₀ _ (pow_ne_zero 4 hn)]

theorem critical_defect {q k : ℝ} (hq : 3 ≤ q) (hk : k ≠ 0) :
    1 < (1-3*q*k^2)^2+4*q^2*k^2 := by
  have hh : 0 < q*k^2*(4*q-6+9*q*k^2) := by
    have h : 0 < q := by linarith
    have h' : 0 < 4*q-6 := by linarith
    positivity
  linarith only [hh]

theorem balance_margin {q e : ℝ} (hq : 0 < q) :
    (0 < 1-(1+|e|)/q) ↔ |e| < q-1 := by
  rw [sub_pos, div_lt_iff₀ hq]
  constructor <;> intro hh <;> linarith

theorem positive_mode {q x : ℝ} (hq : 1 < q) (hx : x ≤ 1) :
    0 < 1-x/q := by
  rw [sub_pos,div_lt_iff₀ (by linarith : 0 < q)]
  linarith

/-- Twisted recurrence for products of oscillator modes, with u and v inverse roots. -/
theorem cycle_factor (u v c : ℝ) (n : ℕ) (h : u*v=1) :
    (1-u^n*c)*(1-v^n*c) = 1-(u^n+v^n)*c+c^2 := by
  have h' : u^n*v^n = 1 := by rw [← mul_pow,h,one_pow]
  linarith only [congrArg (fun t => t*c^2) h']

theorem transfer_ratio (r c : ℝ) (hr : 0 < r) :
    (((1+r^2)/(2*r)-1)/((1+r^2)/(2*r)-c))^2 =
      (((1-r)^2)/(1-2*r*c+r^2))^2 := by
  rw [show (1+r^2)/(2*r)-1 = (1-r)^2/(2*r) by field_simp; ring,
      show (1+r^2)/(2*r)-c = (1-2*r*c+r^2)/(2*r) by field_simp; ring,
      div_div_div_cancel_right₀ (by positivity : 2*r ≠ 0)]

/-- A vanishing error after dividing by the time step leaves the generator unchanged. -/
theorem generator_error {f g e : ℝ → ℝ} {a : ℝ}
    (hf : Tendsto (fun t => (1-f t)/t) (𝓝[>] 0) (𝓝 a))
    (he : Tendsto e (𝓝[>] 0) (𝓝 0))
    (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), |g t-f t| ≤ t*e t) :
    Tendsto (fun t => (1-g t)/t) (𝓝[>] 0) (𝓝 a) := by
  have hl := hf.sub he
  have hu := hf.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hb,self_mem_nhdsWithin] with t H ht
    have h : 0 < t := ht
    change (1-f t)/t-e t ≤ (1-g t)/t
    field_simp
    linarith [(abs_le.mp H).2]
  · filter_upwards [hb,self_mem_nhdsWithin] with t H ht
    have h : 0 < t := ht
    change (1-g t)/t ≤ (1-f t)/t+e t
    field_simp
    linarith [(abs_le.mp H).1]

end UnifiedTheory.Audit.OscillatorThermal
