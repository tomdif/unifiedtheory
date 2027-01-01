/-
  Scalar bounds for the direct time argument and localization of the
  three-slice entropy defect. Information identities and analytic inputs
  are detailed in WILSON_DIRECT_SLICE_DECAY.md and its linked notes.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSpatialEntropyBounds
open Finset

theorem circle_correction (p x y b c d : ℝ) :
    p-y-b+d = (p-x-c+d)+(x-y-c+d)-(b-c-c+d) := by ring

theorem directional_score {x y b c l e : ℝ} (hl : 0 ≤ l)
    (he : x-l*b ≤ e) (hb : b = y+x-c) (hc : 0 ≤ c) :
    (1-l)*x ≤ l*y+e := by
  rw [hb] at he
  linarith [mul_nonneg hl hc]

theorem ratio_below_one {l : ℝ} (hl : l < 1/2) :
    l/(1-l) < 1 := by
  exact (div_lt_iff₀ (by linarith : 0 < 1-l)).2 (by linarith)

theorem subtract_floor {l e x y : ℝ} (hl : l < 1/2)
    (hh : (1-l)*x ≤ l*y+e) :
    x - e/(1-2*l) ≤ l/(1-l)*(y - e/(1-2*l)) := by
  have h : 0 < 1-l := by linarith
  have hu : 0 < 1-2*l := by linarith
  field_simp
  linarith [mul_le_mul_of_nonneg_right hh hu.le]

theorem geometric_excess (f : ℕ → ℝ) {r b c : ℝ}
    (hr : 0 ≤ r) (hi : f 0 ≤ c) (hb : 0 ≤ b)
    (step : ∀ i, f (i+1) - b ≤ r*(f i-b)) :
    ∀ i : ℕ, f i ≤ r^i*c+b := by
  intro i
  induction i with
  | zero => rw [pow_zero]; linarith
  | succ i ih =>
    rw [pow_succ]
    linarith [step i, mul_le_mul_of_nonneg_left ih hr]

theorem gaussian_ratio {t : ℝ} (ht : 0 < t) :
    (1-t^2/(1+t^2))/(t^2/(1+t^2)) = 1/t^2 := by
  have hd : 0 < 1+t^2 := by positivity
  field_simp
  ring

theorem gaussian_slack {l w k : ℝ} (hl : w < l)
    (hk : l*(1-l)/(l-w) ≤ k) : k*w ≤ l*(l+k-1) := by
  linarith [(div_le_iff₀ (sub_pos.mpr hl)).1 hk]

theorem log_ratio_second_moment (p q : ℝ) :
    (p-q)^2 ≤ 2*p^2 + 2*q^2 := by nlinarith [sq_nonneg (p+q)]

theorem entropy_tail {t m s r z : ℝ}
    (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hs : s ≤ 2*t) (hr : r^2 ≤ m*s) (hz : z ≤ 2*t+r) :
    z ≤ 2*t+Real.sqrt (2*m*t) := by
  have hv : r^2 ≤ 2*m*t := by linarith [mul_le_mul_of_nonneg_left hs hm]
  have hq : 0 ≤ 2*m*t := by positivity
  have hp : r ≤ Real.sqrt (2*m*t) := by
    nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg (2*m*t)]
  linarith

theorem chain_budget (n : ℕ) (p c : ℕ → ℝ) (e : ℝ)
    (h : ∀ i < n, p (i+1) ≤ p i + c i)
    (he : ∑ i ∈ range n, c i ≤ e) :
    p n ≤ p 0 + e := by
  have hh : ∑ i ∈ range n, (p (i+1) - p i) ≤ ∑ i ∈ range n, c i :=
    sum_le_sum fun i hi => by linarith [h i (mem_range.mp hi)]
  rw [sum_range_sub] at hh
  linarith

theorem two_sided_cost {m j b e u : ℝ}
    (hk : m ≤ b+e) (hf : b ≤ j+u) :
    m-b ≤ e ∧ m-j ≤ e+u := by constructor <;> linarith

theorem reverse_cost_sum (n : ℕ) (m j e : ℕ → ℝ)
    (h : ∀ i < n, m i - j i ≤ e i) :
    ∑ i ∈ range n, (m i - j (i+1)) ≤ j 0 - j n + ∑ i ∈ range n, e i := by
  have hh : ∑ i ∈ range n, (m i-j (i+1)+(j (i+1)-j i)) ≤ ∑ i ∈ range n, e i :=
    sum_le_sum fun i hi => by linarith [h i (mem_range.mp hi)]
  rw [sum_add_distrib, sum_range_sub] at hh
  linarith

theorem cap_bound {t e b u v : ℝ}
    (h : t ≤ u+v) (hc : u ≤ e) (hf : v ≤ b) :
    t ≤ e+b := by linarith

theorem replacement_cost {l k u t v w e : ℝ}
    (hl : 0 ≤ l) (hk : 0 ≤ k) (ht : t ≤ e)
    (hu : u ≤ e) (hv : v ≤ e) (hw : w ≤ e) :
    (1+k)*t+(l+k)*u+v+k*w ≤ (2+l+3*k)*e := by
  linarith [mul_le_mul_of_nonneg_left ht hk, mul_le_mul_of_nonneg_left hu hk,
    mul_le_mul_of_nonneg_left hu hl, mul_le_mul_of_nonneg_left hw hk]

theorem product_upper {a b c x y z l k t u : ℝ}
    (hl : 0 ≤ l) (hk : 0 ≤ k)
    (ha : a ≤ x) (hb : b ≤ y) (hc : z = c+t-u) (hu : 0 ≤ u) :
    a+k*b-(l+k)*c ≤ x+k*y-(l+k)*z+(l+k)*t := by
  rw [hc]
  linarith [mul_le_mul_of_nonneg_left hb hk, mul_nonneg (add_nonneg hl hk) hu]

theorem product_lower {a b c x y z l k t : ℝ}
    (hl : 0 ≤ l) (hk : 0 ≤ k)
    (ha : x ≤ a+t) (hb : y ≤ b+t) (hc : c ≤ z) :
    x+k*y-(l+k)*z ≤ a+k*b-(l+k)*c+(1+k)*t := by
  linarith [mul_le_mul_of_nonneg_left hb hk, mul_le_mul_of_nonneg_left hc (add_nonneg hl hk)]

theorem total_correlation_cost {l k g d f b t : ℝ}
    (hl : 0 ≤ l) (hk : 0 ≤ k) (ht : 0 ≤ t) (htb : t ≤ b)
    (hg : g ≤ d+(l+k)*t) (hd : d ≤ g+(1+k)*t)
    (hf : |d-f| ≤ (1+k)*b) : |g-f| ≤ (2+l+2*k)*b := by
  have hb := ht.trans htb
  have hkt := mul_le_mul_of_nonneg_left htb hk
  have hlt := mul_le_mul_of_nonneg_left htb hl
  rcases abs_le.mp hf with ⟨h₁, h₂⟩
  apply abs_le.mpr
  constructor <;> linarith [mul_nonneg hl hb]

end UnifiedTheory.Audit.WilsonSpatialEntropyBounds
