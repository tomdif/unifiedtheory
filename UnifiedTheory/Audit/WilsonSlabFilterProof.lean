import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Finite inequalities in the alternating return and physical-window arguments.
Analytic estimates, regularity, compactness and Wilson window inputs are
not asserted by this module.
-/

namespace UnifiedTheory.Audit.WilsonSlabFilterProof

theorem bounded_score (r second H z : ℝ) (hr : 0 < r)
    (hs : second ≤ H*r) (hz : r*z = second-r^2) :
    z ≤ H-r := by
  apply le_of_mul_le_mul_left _ hr
  linarith

theorem polynomial_pair {ι : Type} [Fintype ι]
    (a val : ι → ℝ) (pair : ℝ)
    (ha : ∑ i, a i = 1) (h : ∀ i, val i = pair) :
    ∑ i, a i * val i = pair := by
  simp_rw [h]
  rw [← Finset.sum_mul, ha, one_mul]

theorem moment_pair {ι : Type} [Fintype ι] (a u : ι → ℝ) :
    (∑ i, a i * u i)^2 = ∑ i, ∑ j, a i * a j * (u i * u j) := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem scaled_prediction (a b r u s e : ℝ)
    (ha : a*b^2 ≤ r+u*b^2+s*b)
    (hu : 2*u ≤ a) (hs : 4*s*b ≤ a*b^2+e) :
    a*b^2 ≤ 4*r+e := by
  have hh := mul_le_mul_of_nonneg_right hu (sq_nonneg b)
  linarith

theorem surface_order (N area density cost v : ℝ)
    (hN : area*density ≤ N) (hv : 0 ≤ v)
    (hI : N*v ≤ area*cost) (ha : 0 < area) :
    density*v ≤ cost := by
  apply le_of_mul_le_mul_left _ ha
  have h := mul_le_mul_of_nonneg_right hN hv
  linarith

theorem four_dimension (c : ℝ) :
    1-c^2+8*(c-c^2) = (1-c)*(1+9*c) := by ring

theorem face_overlap (c d s : ℝ) (hs : s = 1-c^2)
    (h : d ≤ s) : 2*c^2-1+d ≤ c^2 := by linarith

theorem sine_example : let x := (31416/10000:ℝ)^2/(2*65^2)
    x*(10-9*x)<1167/100000 ∧ x<1169/1000000 := by
  norm_num

theorem class_matrix (x y : ℝ) :
    (12*x+8*y)^2 + (12*y)^2 ≤ 17^2*(x^2+y^2) := by
  linarith [sq_nonneg (12*x-8*y), sq_nonneg x, sq_nonneg y]

theorem window_lower (d e h w err : ℝ) (c lam : ℝ)
    (h₁ : lam*h ≤ w+err) (h₂ : w ≤ c*d+e*h) :
    (lam-e)*h ≤ c*d+err := by linarith

theorem geometric_sweep (v w h m lam : ℝ)
    (hu : lam*w ≤ h) (hs : h ≤ m*(v-w)) :
    (lam+m)*w ≤ m*v := by linarith

theorem truncate_weight (w b : ℝ) (hl : b ≤ w) :
    0 ≤ w-b ∧ w ≤ w-b+b := by
  constructor <;> linarith

theorem reverse_probability (d p q u : ℝ)
    (h : d*(p-q) ≤ u) : d*p ≤ u+d*q := by linarith

theorem independent_difference (x y a b v w : ℝ)
    (h : v=x-a^2) (k : w=y-b^2) :
    x+y-2*a*b = v+w+(a-b)^2 := by
  rw [h,k]
  ring

theorem parity_estimate (a u v z lam e h₁ h₂ : ℝ)
    (h : lam*((1+2*a)*z+a^2*v) ≤ h₁+a^2*h₂+e)
    (hr : h₁ ≤ 2*(v-z)) (hg : h₂ ≤ 2*(u-v)) :
    lam*((1+2*a)*z+a^2*v) ≤ 2*(v-z+a^2*(u-v))+e := by
  have h₃ := mul_le_mul_of_nonneg_left hg (sq_nonneg a)
  linarith

theorem parity_specialization (z lam : ℝ)
    (hz : 0 < z)
    (h : lam*((1+2*z)*(z^2)^2+z^2*z^2) ≤
       2*(z^2+z^2)*(1-z^2)) :
    lam*z^2 ≤ 2*(1-z) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*z^2*(1+z) from
    mul_pos (mul_pos (by norm_num) (pow_pos hz 2)) (by linarith))
  linarith

theorem solve_parity (z lam s : ℝ)
    (hl : 0 ≤ lam) (h : lam*z^2 ≤ 2*(1-z)) (h₁ : s^2=1+2*lam) :
    (1+s)*z ≤ 2 := by
  have h₂ := congrArg (fun r : ℝ => r*z^2) h₁
  dsimp at h₂
  have hv : (s*z)^2 ≤ (2-z)^2 := by linarith
  have hz' : z ≤ 1 := by linarith [mul_nonneg hl (sq_nonneg z)]
  by_contra! he
  have hh := mul_pos (show 0 < s*z-(2-z) by linarith)
    (show 0 < s*z+(2-z) by linarith)
  linarith

theorem local_ratio (c lam t : ℝ)
    (h : (1-lam)*t < c) :
    0 < c-(1-lam)*t := by linarith

theorem sine_adjacency (x y z a b d : ℝ)
    (h₁ : x+y = 2*a) (h₂ : y+z=2*b)
    (h₃ : a+b=2*d) : 4*d=x+2*y+z := by linarith

theorem tilt_absorption (x y a t : ℝ) (h₁ : 0 ≤ x)
    (h₂ : x ≤ a*y) (h₃ : t*x ≤ x*y) (ha : 0 ≤ a) :
    t*x ≤ a*y^2 := by
  have h : 0 ≤ a*y := h₁.trans h₂
  rcases eq_or_lt_of_le ha with he|hp
  · rw [← he] at h₂ ⊢
    have hx : x = 0 := by linarith
    rw [hx]
    simp
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_right h hp
  linarith [mul_le_mul_of_nonneg_right h₂ hy]

theorem ising_slope (a p w : ℝ) (h : a*(1+p^2)=p) (hb : w^2 = 1) :
    (1+p*w)*(1+p*w) - (1-p*w)*(1-p*w) =
    a*(w+w)*((1+p*w)*(1+p*w) + (1-p*w)*(1-p*w)) := by
  have h₁ := congrArg (fun u : ℝ => u * w) h
  have h₂ := congrArg (fun u : ℝ => u * (a*w*p^2)) hb
  dsimp at h₁ h₂
  linarith

theorem ising_threshold (p r : ℝ) (hp : p < 1) (h : r*(1+p^2)=p) :
    2*r < 1 := by
  have hh := sq_pos_of_pos (sub_pos.mpr hp)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1+p^2 by linarith [sq_nonneg p])
  linarith

theorem positive_tilt (r t : ℝ) (h : 2*r*t < 1) :
    0 < 1-2*r*t := by linarith

theorem cosine_weight (x y c₀ c₁ t : ℝ) (h : x^2+y^2 ≤ 2*t*x*y)
    (hp : 0 ≤ c₀) (hq : 0 ≤ c₁) :
    (x^2+y^2)*(c₀*c₁) ≤ t*((x*c₀)^2+(y*c₁)^2) + (|t|-t)*((x*c₀)^2+(y*c₁)^2) := by
  have h₁ := mul_le_mul_of_nonneg_right h (mul_nonneg hp hq)
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg (x*c₀+y*c₁))
  have h₃ := mul_le_mul_of_nonneg_right (neg_le_abs t) (sq_nonneg (x*c₀-y*c₁))
  linarith

end UnifiedTheory.Audit.WilsonSlabFilterProof
