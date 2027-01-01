/-
  Finite capacity, charge transport and scalar estimates for the radial Wilson walk.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonRadialWalkBounds
open Finset
open scoped RealInnerProductSpace


theorem radial_coefficient (n : ℝ) (h : 0 ≤ n) :
    2*(n+1) / (4*(n+1)*(n+2)) = (1/4:ℝ)*(4/(2*n+4)) := by
  have h1 : 0 < n+1 := by linarith
  have h2 : 0 < n+2 := by linarith
  have h3 : 0 < 2*n+4 := by linarith
  field_simp
  ring

theorem arrival_count (n i e : ℕ) (hi : i ≤ n) :
    (n-i)+(n-i+e)=2*n-2*i+e := by omega

theorem vertex_monotone (n b u : ℝ) (hn : 1 ≤ n)
    (hb : 0 < b) (hc : b ≤ 107/100) (hu : u ≤ b/4) :
    0 < n/b-3*u := by
  rw [sub_pos, lt_div_iff₀ hb]
  nlinarith [mul_le_mul_of_nonneg_right hu hb.le]

theorem plus_block (a b c f : ℝ) :
    (a+f)^2+(b-c)^2=a^2+b^2+c^2+f^2+2*(a*f-b*c) := by ring

theorem minus_block (a b c f : ℝ) :
    (a-f)^2+(b+c)^2=a^2+b^2+c^2+f^2-2*(a*f-b*c) := by ring

theorem matrix_block (a b c f u v z : ℝ)
    (h1 : 0 ≤ z) (h2 : u^2+v^2=a^2+b^2+c^2+f^2)
    (h3 : u*v=|a*f-b*c|)
    (hp : (a+f)^2+(b-c)^2 ≤ z^2) (hm : (a-f)^2+(b+c)^2 ≤ z^2) :
    u+v ≤ z := by
  by_contra! h
  have hh := mul_pos (sub_pos.mpr h)
    (show 0 < u+v+z by linarith)
  rcases le_total 0 (a*f-b*c) with hi|hi
  · rw [abs_of_nonneg hi] at h3
    nlinarith only [hp, h2, h3, hh]
  · rw [abs_of_nonpos hi] at h3
    nlinarith only [hm, h2, h3, hh]

theorem pair_tail : (368:ℝ)/1000*(108/100)^16 ≥ 1 := by norm_num

theorem pair_restore (d a b x e : ℝ) (hd : 0 ≤ d)
    (he : e ≤ 1/10^11) (ha : a ≤ (1+e)*d)
    (hb : b ≤ 368/1000*a) (hx : x ≤ b+e*d) :
    x ≤ 368001/1000000*d := by
  linarith [mul_le_mul_of_nonneg_right he hd]

theorem delete_mark (s k : ℝ) (hk : 2 ≤ k) :
    s + 1 - k/2 ≤ s := by linarith

theorem pair_exponent (s d p : ℝ) :
    (s-d-2*p)+3/2*p=s-(d+p/2) := by ring

theorem continuation {J : Type*} [Fintype J] (a b : ℝ) (q : J → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hq : ∑ j, q j ≤ a*b) :
    ∑ j, q j/(a*b) ≤ 1 := by
  rw [← sum_div, div_le_iff₀ (mul_pos ha hb), one_mul]
  exact hq

theorem first_hit {X J : Type*} [Fintype J] (stop : X → Prop)
    (p : X → J → ℝ) (go : X → J → X) (U : ℕ → X → ℝ)
    (p0 : ∀ x j, 0 ≤ p x j) (ps : ∀ x, ∑ j, p x j ≤ 1)
    (u0 : ∀ x, U 0 x ≤ 1)
    (absorb : ∀ n x, stop x → U (n+1) x ≤ 1)
    (step : ∀ n x, ¬stop x → U (n+1) x ≤ ∑ j, p x j*U n (go x j)) :
    ∀ n x, U n x ≤ 1 := by
  intro n
  induction n with
  | zero => exact u0
  | succ n ih =>
    intro x
    by_cases h : stop x
    · exact absorb n x h
    apply (step n x h).trans
    apply le_trans _ (ps x)
    exact sum_le_sum fun j _ => mul_le_of_le_one_right (p0 x j) (ih (go x j))

theorem transport_product (n : ℕ) (p t d : ℕ → ℝ)
    (h : ∀ i < n, p i*t i=d i*t (i+1)) :
    (∏ i ∈ range n, p i)*t 0=(∏ i ∈ range n, d i)*t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, mul_right_comm _ (p n)]
    rw [ih (fun i hi => h i (by omega)), mul_assoc, mul_comm (t n), h n (by omega)]
    ring

theorem vertex_change (p a f t g z m : ℝ) (h : p*(t*f)=z*a*g) :
    p*(m*t*f)=(m*z)*a*g := by
  nlinarith only [congrArg (fun x : ℝ => m*x) h]

theorem tail_ratio (l h B R t : ℝ) (hR : 0 < R) (ht : 0 < t)
    (hh : 6 ≤ h) (hb : B*l < 2*R*(6+2)*t) :
    B*l/(2*R*(h+2)*t) < 1 := by
  have hx : 0 < h+2 := by linarith
  rw [div_lt_iff₀ (by positivity), one_mul]
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*R*t by positivity)]

theorem path_budget {I : Type*} (s : Finset I) (v p : I → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (h : ∀ i ∈ s, v i ≤ a*p i)
    (hp : ∑ i ∈ s, p i ≤ 1) : ∑ i ∈ s, v i ≤ a := by
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  exact mul_le_of_le_one_right ha hp

theorem signed_weights {I : Type*} (s : Finset I) (w u v : I → ℝ)
    (a c : ℝ) (hc : 0 < c)
    (h : ∀ i ∈ s, 2*c*w i ≤ u i+v i)
    (hu : ∑ i ∈ s, u i ≤ a) (hv : ∑ i ∈ s, v i ≤ a) :
    ∑ i ∈ s, w i ≤ a/c := by
  have hs := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum] at hs
  rw [le_div_iff₀ hc]
  linarith

theorem two_axes (a b u q : ℝ) (hq : 0 ≤ q) (h : q*a ≤ b) (hh : q*b ≤ u) :
    q^2*a ≤ u := by
  nlinarith only [mul_le_mul_of_nonneg_left h hq, hh]

theorem remove_ends (w A D : ℝ)
    (h : ∀ q : ℕ, 0 < q → (q:ℝ)*w ≤ q*A + D) : w ≤ A := by
  by_contra! hn
  obtain ⟨q,hq⟩ := exists_nat_gt (max (D/(w-A)) 0)
  have h1 : (0:ℝ) < q := (le_max_right _ _).trans_lt hq
  have h2 : 0 < q := by exact_mod_cast h1
  have hd : D/(w-A) < q := (le_max_left _ _).trans_lt hq
  rw [div_lt_iff₀ (sub_pos.mpr hn)] at hd
  linarith [h q h2]

end UnifiedTheory.Audit.WilsonRadialWalkBounds
