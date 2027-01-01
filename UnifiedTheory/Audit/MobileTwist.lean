/-
Scalar steps in the old-exchange obstruction. The normalized heat bounds
and the concentration inequality are separate written arguments.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.MobileTwist
open Filter Topology

theorem arc_mass {r M : ℝ} (hm : 0<M) (hr : r=1/(4*M)) :
    1-2*r*M=1/2 := by
  rw [hr]
  field_simp
  ring

theorem spread {r M z : ℝ} (hm : 0<M) (hr : r=1/(4*M))
    (h : (1-2*r*M)*r^2 ≤ z) : 1/(32*M^2) ≤ z := by
  rw [arc_mass hm hr,hr] at h
  apply le_trans _ h
  apply le_of_eq
  field_simp
  ring

theorem local_balance {s d a t : ℝ} (hs : 0<s) (hd : 0≤d)
    (ht : a=t*t) (hp : a ≤ d*(s+d)) :
    min (a/(2*s)) (t/2) ≤ d := by
  by_cases h : d≤s
  · apply le_trans (min_le_left _ _)
    rw [div_le_iff₀ (by positivity : 0<2*s)]
    nlinarith only [hp,mul_le_mul_of_nonneg_left h hd]
  · apply le_trans (min_le_right _ _)
    have he : s≤d := le_of_not_ge h
    have h2 : t^2 ≤ 2*d^2 := by
      nlinarith only [ht,hp,mul_le_mul_of_nonneg_left he hd]
    by_contra! bad
    nlinarith

theorem occupation_tail {g L m t A : ℝ} (hg : 1≤g) (hl : 1≤L) (ha : 1≤A)
    (hm : A^2*g*L^4≤m) (ht : 0≤t) (he : t^2=m/L^2) :
    A*L/2 ≤ min ((m/L^2)/(2*g)) (t/2) := by
  have hp : 0<L := by linarith
  have hq : 0<g := by linarith
  have hr : 0<A := by linarith
  have h₁ : A^2*g*L^2 ≤ m/L^2 := by
    rw [le_div_iff₀ (by positivity : 0<L^2)]
    linarith only [hm]
  apply le_min
  · rw [le_div_iff₀ (by positivity : 0<2*g)]
    have h₂ : 1 ≤ A*L := one_le_mul_of_one_le_of_one_le ha hl
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0≤A*L*g by positivity)
    linarith only [h₁,h₃]
  · have h₂ : (A*L)^2≤t^2 := by
      rw [he]
      linarith only [h₁,mul_le_mul_of_nonneg_right hg (show 0≤A^2*L^2 by positivity)]
    nlinarith

theorem tilt_diverges {x g L e : ℕ → ℝ} {c : ℝ} (hc : 0<c)
    (hp : ∀ n, 0 < x n * g n * L n^2)
    (hz : Tendsto (fun n => x n*g n*L n^2) atTop (𝓝 0))
    (h : ∀ n, c/(x n*g n*L n^2) ≤ e n) :
    Tendsto e atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  have hb : 0 < |b|+1 := by positivity
  filter_upwards [hz.eventually (gt_mem_nhds (show (0:ℝ)<c/(|b|+1) by positivity))] with n hn
  apply le_trans _ (h n)
  rw [le_div_iff₀ (hp n)]
  linarith only [(lt_div_iff₀ hb).mp hn, hp n,
    mul_le_mul_of_nonneg_right (le_abs_self b) (hp n).le]

theorem window_bound {L g x e : ℝ} (hx : 0<x)
    (he : e=L^2/(g*x)) : e*x = L^2/g := by
  rw [he]
  field_simp

end UnifiedTheory.Audit.MobileTwist
