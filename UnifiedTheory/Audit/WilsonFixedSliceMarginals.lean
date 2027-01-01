/-
  Finite steps for WILSON_FIXED_SLICE_MARGINALS.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonFixedSliceMarginals
open Real Finset


theorem relative_entropy {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (h : ∑ i, p i = ∑ i, q i) :
    0 ≤ ∑ i, p i * log (p i / q i) := by
  calc
    0 = ∑ i, (p i - q i) := by rw [Finset.sum_sub_distrib, h, sub_self]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have hx := hp i
      have hy := hq i
      have hh := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
      rw [Real.log_div hy.ne' hx.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at hh
      rw [Real.log_div hx.ne' hy.ne']
      linarith

theorem common_multiplier {F G x y : ℝ} (he : y = G)
    (hd : y ≤ x) (hf : F = x) : 0 ≤ F-G := by linarith

theorem marginal_penalty {J K F G penalty : ℝ}
    (h1 : F = J) (h2 : G+penalty = K) (hp : 0 ≤ penalty) :
    J-K ≤ F-G ∧ F-G = J-K+penalty := by
  constructor <;> linarith

theorem cut_entropy_split {a h f j i : ℝ} (hh : h = 2*j+i)
    (hf : f = 2*a-h) : f = 2*(a-j)-i := by linarith

theorem open_chain {m a r w z : ℝ} (hm : 0 < m)
    (h : (2*m-1)*a+2*m*r+w ≤ m*z) :
    2*(a+r)+(w-a)/m ≤ z := by
  rw [← le_sub_iff_add_le', div_le_iff₀ hm]
  linarith only [h]

theorem two_arc_bound {F G E J R A I : ℝ}
    (h1 : F = 2*R + 2*E - I) (h2 : 2*A + 2*R ≤ G)
    (h3 : E + J ≤ 0) :
    F-G ≤ 2*(-J-A)-I := by linarith

theorem diagonal_comparison {F G X W Y V p q : ℝ}
    (h1 : F-G ≤ 2*(X-W)) (h2 : X ≤ Y)
    (h3 : W = p-q) (h4 : q ≤ V) :
    F-G ≤ 2*(Y+V-p) := by linarith

theorem conditional_endpoint {F G C Y : ℝ}
    (h1 : F = Y) (h2 : 2*(Y-C) ≤ G) : F-G ≤ 2*C-Y := by linarith

theorem cut_chord {X Y Z W : ℝ} (h : X^2 ≤ Y*Z)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (hw : W = (log Y+log Z)/2) : log X ≤ W := by
  have he := Real.log_le_log (by positivity : 0 < X^2) h
  rw [Real.log_mul hy.ne' hz.ne', Real.log_pow] at he
  norm_num at he
  linarith

theorem lower_cutoff {F G l u r p : ℝ}
    (h1 : F ≤ r + 2*u) (h2 : r + 2*l ≤ G)
    (h3 : p = 2*(u-l)) : F-G ≤ p := by linarith

theorem compensated_integral {L D E c I : ℝ}
    (h1 : D ≤ L) (h2 : L-E = c*I) :
    D ≤ c*I+E := by linarith

theorem signed_window {s g h D L a : ℝ}
    (hs : 0 < s) (h1 : 0 ≤ L) (h2 : L ≤ a)
    (h3 : 0 ≤ D) (h4 : D ≤ a) (h5 : s*(g-h) = L-D) :
    |g-h| ≤ a/s := by
  have he : |g-h| * s = |s*(g-h)| := by rw [abs_mul, abs_of_pos hs, mul_comm]
  rw [le_div_iff₀ hs, he, h5, abs_le]
  constructor <;> linarith

theorem entropy_endpoint {k Y E H U F : ℝ} (hk : 0 < k)
    (hs : H = Y-E) (h : k*F + 4*k*U ≥ k*E+4*k*U+H) :
    Y-F ≤ (1-1/k)*H := by
  apply le_of_mul_le_mul_left _ hk
  have he : k*((1-1/k)*H) = k*H-H := by
    field_simp
  rw [he,hs] at ⊢
  rw [hs] at h
  linarith

theorem entropy_diagonal_cost {k Y H Z D : ℝ} (hk : 0 < k)
    (he : D = Z-k*Y+(k-1)*H) :
    (1-1/k)*H-(Y-Z/k) = D/k := by
  rw [he]
  field_simp
  ring

end UnifiedTheory.Audit.WilsonFixedSliceMarginals
