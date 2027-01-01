/-
Implications of the integrated two-sided thermal estimates.
p = sqrt(x), q = sqrt(x+mobility*L), z = sqrt(q^2+4).
The operator inequalities which supply these hypotheses are written arguments.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.MarkerFluxScale
open Filter Topology

theorem double_defect (c : ℝ) :
    1-(2*c^2-1) = 4*(1-c)-2*(1-c)^2 := by ring

theorem first_moment {q z : ℝ} (hq : 0 < q) (hz : 0 < z) (he : z^2=q^2+4) :
    (1/(q*z)-q^2*((q^2+2)/(q*z)^3))/2=1/(q*z^3) := by
  field_simp
  linarith only [he]

theorem ratio_identity {M D S : ℝ} (hm : 0 < M) (hd : 0 < D) :
    ((4*D-2*S)/M)/(D/M) = 4-2*S/D := by
  field_simp

theorem cost_bound {c C p q z D M : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hp : 0 < p) (hq : 0 < q) (hz : 0 < z)
    (hm : 0 < M) (h1 : c/(q*z^3) ≤ D) (h2 : M ≤ C/(p*q^2)) :
    c/C / (p*z^3/q) ≤ (D/M)/p^2 := by
  have hd : 0 < D := lt_of_lt_of_le (by positivity) h1
  calc
    c/C / (p*z^3/q) = (c/(q*z^3) / (C/(p*q^2)))/p^2 := by field_simp
    _ ≤ (D/M)/p^2 := by
      exact div_le_div_of_nonneg_right
        (div_le_div₀ hd.le h1 hm h2) (by positivity)

theorem ratio_bound {c C q z D S : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hq : 0 < q) (hz : 0 < z)
    (h1 : c/(q*z^3) ≤ D) (hs : 0 ≤ S) (h2 : S ≤ C) :
    |(4-2*S/D)-4| ≤ 2*C/c * (q*z^3) := by
  have hd : 0 < D := lt_of_lt_of_le (by positivity) h1
  rw [show (4-2*S/D)-4= -(2*S/D) by ring, abs_neg, abs_of_nonneg (by positivity)]
  calc
    2*S/D ≤ 2*C/(c/(q*z^3)) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) h1
    _ = 2*C/c * (q*z^3) := by field_simp

theorem cost_diverges {a : ℝ} (ha : 0 < a) {r E : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ n, 0 < r n)
    (hE : ∀ n, a/r n ≤ E n) : Tendsto E atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  have hb : 0 < |b|+1 := by positivity
  filter_upwards [hr.eventually (gt_mem_nhds (show (0:ℝ) < a/(|b|+1) by positivity))] with n hn
  have h := (lt_div_iff₀ hb).mp hn
  apply le_trans _ (hE n)
  rw [le_div_iff₀ (hp n)]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self b) (hp n).le, hp n]

theorem false_positive {c : ℝ} {e R : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ n, |R n-4| ≤ c*e n) :
    Tendsto R atTop (𝓝 4) := by
  have hh := he.const_mul c
  rw [mul_zero] at hh
  have hl := hh.neg
  rw [neg_zero] at hl
  have ht : Tendsto (fun n => R n - 4) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl hh
      (fun n => (abs_le.mp (h n)).1) (fun n => (abs_le.mp (h n)).2)
  simpa using ht.add_const 4

theorem fixed_mobility {p q z : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hz : 0 < z)
    (he : z^2=q^2+4) :
    p*z^3/q ≤ 15*p*q^2 := by
  have h : z ≤ 3*q := by nlinarith
  rw [div_le_iff₀ (by linarith : 0 < q)]
  have h2 : z^2 ≤ 5*q^2 := by nlinarith
  have h3 := mul_le_mul h h2 (sq_nonneg z) (by linarith : 0 ≤ 3*q)
  linarith only [mul_le_mul_of_nonneg_left h3 hp.le]

end UnifiedTheory.Audit.MarkerFluxScale
