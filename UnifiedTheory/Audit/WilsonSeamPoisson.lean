/-
Finite block localization and scalar reductions for WILSON_LOCALIZED_POISSON
and WILSON_SEAM_POISSON. The operator identities, conditional integrals,
and the Wilson input itself are separate analytic arguments.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSeamPoisson

section Localization

variable {ι : Type*} [Fintype ι]

/-- Mᵢⱼ represents the integrated inner product of vᵢ and Mᵢⱼvⱼ. -/
theorem block_identity (M : ι → ι → ℝ) (hM : ∀ i j, M i j = M j i)
    (a : ι → ℝ) :
    (∑ i, ∑ j, (a i*a j)*M i j) =
      (∑ i, ∑ j, (a i)^2*M i j) -
        (∑ i, ∑ j, ((a i-a j)^2/2)*M i j) := by
  have hs : (∑ i, ∑ j, (a j)^2*M i j) = (∑ i, ∑ j, (a i)^2*M i j) := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [hM j i]))
  have he : (∑ i, ∑ j, (a i*a j)*M i j) =
        (∑ i, ∑ j, (a i)^2*M i j)/2 +
        (∑ i, ∑ j, (a j)^2*M i j)/2 -
        (∑ i, ∑ j, ((a i-a j)^2/2)*M i j) := by
    simp only [div_eq_mul_inv, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
  rw [he, hs]
  ring

theorem block_cost (a t x y w : ℝ) (ha : a^2 ≤ w)
    (ht : -t ≤ x*y) :
    -(a^2/2)*t ≤ w/4*(x^2+y^2) := by
  have k : -2*t ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]
  nlinarith only [mul_le_mul_of_nonneg_left k (sq_nonneg a),
    mul_le_mul_of_nonneg_right ha (add_nonneg (sq_nonneg x) (sq_nonneg y))]

/-- C includes the squared Lipschitz factor in the commutator bound. -/
theorem symmetric_row_cost (C : ι → ι → ℝ) (h : ∀ i j, C i j = C j i)
    (J : ℝ) (hr : ∀ i, ∑ j, C i j ≤ J) (x : ι → ℝ) :
    (∑ i, ∑ j, C i j/4*((x i)^2+(x j)^2)) ≤ J/2*∑ i, (x i)^2 := by
  have k : (∑ i, ∑ j, C i j/4*(x j)^2) = (∑ i, ∑ j, C i j/4*(x i)^2) := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [h j i]))
  have bound : (∑ i, ∑ j, C i j/4*(x i)^2) ≤ J/4*∑ i, (x i)^2 := by
    rw [mul_sum]
    refine sum_le_sum (fun i _ => ?_)
    rw [← sum_mul]
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hr i) (by norm_num)) (sq_nonneg _)
  simp only [mul_add, sum_add_distrib]
  rw [k]
  linarith

theorem source_split {Y2 YF YU F2 U2 FU A N E C t : ℝ}
    (hid : YF = F2+C-t*FU) (he : Y2+t*N ≤ YF+E)
    (hs : 2*YF-t*YU-(F2-t*FU+t^2*U2/4) ≤ Y2)
    (hg : t*(YU-N) ≤ A) :
    C ≤ t^2*U2/4+A+E := by linarith

theorem second_cut {Z u J e : ℝ} (hu : 0 ≤ u) (he : 0 ≤ e)
    (h : Z^2 ≤ u^2*(e^2+2*J*Z)) (hj : 0 ≤ J) :
    Z ≤ 2*J*u^2+e*u := by
  by_contra! hn
  have hz : e*u < Z := by
    linarith [mul_nonneg hj (sq_nonneg u)]
  have hp : 0 < Z := (mul_nonneg he hu).trans_lt hz
  nlinarith only [h, mul_lt_mul_of_pos_left hn hp,
    mul_le_mul_of_nonneg_left hz.le (mul_nonneg he hu)]

/-- j stands for J/H and z for the weighted energy divided by H.
    b is the product of the endpoint factor with the reading norm divided by H. -/
theorem localized_square {C j t z u b : ℝ} (hj : 0 ≤ j) (ht : 0 ≤ t)
    (hcut : C ≤ t^2*u^2/4+(2*t+8*j)*z)
    (henergy : z ≤ 2*j*u^2+b*u) :
    C ≤ (t/2+4*j)^2*u^2+(2*t+8*j)*b*u := by
  nlinarith only [hcut,
    mul_le_mul_of_nonneg_left henergy (show 0 ≤ 2*t+8*j by positivity)]

theorem completed_square {C j t u b c d : ℝ}
    (hc : c = t/2+4*j) (hd : c*d = (t+4*j)*b)
    (h : C ≤ (t/2+4*j)^2*u^2+(2*t+8*j)*b*u) :
    C ≤ (c*u+d)^2 := by
  rw [← hc] at h
  nlinarith only [h, congrArg (fun a : ℝ => 2*a*u) hd, sq_nonneg d]

theorem trial_bound {C j z u b r f : ℝ}
    (hj : 0 < j) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hcut : C ≤ (8*j)^2*u^2/4+(2*(8*j)+8*j)*z)
    (henergy : z ≤ 2*j*u^2+b*u)
    (htrial : 8*j*u ≤ 8*j*f+r) :
    C ≤ (8*j*f+r+3*b/2)^2 := by
  have h := localized_square hj.le (show 0 ≤ 8*j by positivity) hcut henergy
  have h' := completed_square (c := 8*j) (d := 3*b/2) (by ring) (by ring) h
  apply h'.trans
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

end Localization

theorem inner_cutoff {x y : ℝ} (h : (x-y)^2 ≤ 1) :
    (x+y)^4 ≤ 16*(1/4+x^2)*(1/4+y^2) := by
  have k : (x+y)^2 ≤ 4*(x*y+1/4) := by linarith
  nlinarith only [mul_self_le_mul_self (sq_nonneg (x+y)) k, sq_nonneg (x-y)]

theorem straddling_cutoff {u v c : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u)
    (h : u+v ≤ 1) (hc : 1-u ≤ c) (hd : 1/2 ≤ c) :
    v^2+u/2 ≤ (u+v)*c := by
  nlinarith only [mul_le_mul_of_nonneg_left h hv, mul_le_mul_of_nonneg_left hc hv,
    mul_le_mul_of_nonneg_left hd hu]

theorem triangle_area (R : ℝ) : 4*((R/2-1)^2+2*(R/2-1))=R^2-4 := by ring

theorem buffer : ((3:ℝ)^4-1)/2 = 40 := by norm_num

theorem half_steps : 12*(1/2:ℝ)^2=3 ∧ 4*(1/2:ℝ)^2+2=3 := by norm_num


/-- On each spectral value B=x(x+2t). The zero moment is the endpoint
    energy difference after integration. -/
theorem trial_identity (x t y f : ℝ) :
    y^2-(2*x*(x+2*t)*y*f-x*(x+2*t)*(x+t)^2*f^2)
      = (y-x*(x+2*t)*f)^2+t^2*x*(x+2*t)*f^2 := by ring

theorem optimal_identity {x t y f h : ℝ} (hh : (x+t)^2*h=y) :
    (y-x*(x+2*t)*f)^2+t^2*x*(x+2*t)*f^2
      = (t*(x+t)*h)^2+x*(x+2*t)*(x+t)^2*(f-h)^2 := by
  rw [← hh]
  ring

theorem optimal_lower {x t y f h : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hh : (x+t)^2*h=y) :
    (t*(x+t)*h)^2 ≤ y^2-(2*x*(x+2*t)*y*f-x*(x+2*t)*(x+t)^2*f^2) := by
  rw [trial_identity,optimal_identity hh]
  exact le_add_of_nonneg_right (by positivity)

theorem trial_poly (x t p : ℝ) :
    2*x*(x+2*t)*p-x*(x+2*t)*(x+t)^2*p^2 =
      x*(x+2*t)*(2*p-(x+t)^2*p^2) := by ring

theorem cross_residual {x t f y e : ℝ} (hx : 0 ≤ x) (ht : 0 < t)
    (he : e=y-(t+x)*f) :
    |t/(t+x)*y| ≤ t*|f|+|e| := by
  have hp : 0 < t+x := by linarith
  have hq : 0 ≤ t/(t+x) := by positivity
  have hb : t/(t+x) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have eq : t/(t+x)*y = t*f+t/(t+x)*e := by
    rw [he]
    field_simp
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_nonneg hq]
  exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hb)

theorem conditional_remainder {V P Q : ℝ} (h : V=P+Q) (hQ : 0 ≤ Q) :
    P=V-Q ∧ P ≤ V := by constructor <;> linarith

theorem angle_budget :
    (94:ℝ)/100 < (1-(7/40)^2/2+(7/40)^4/24-(7/40)^6/720)^4 := by norm_num

theorem trace_purity {z a b : ℝ} (hz : 0 < z)
    (hb : 1 ≤ b) (hc : z*a^2 ≤ 1) :
    a^4 ≤ b/z^2 := by
  apply (le_div_iff₀ (by positivity : 0 < z^2)).mpr
  have h := mul_self_le_mul_self (by positivity : 0 ≤ z*a^2) hc
  nlinarith only [h,hb]

theorem per_site_obstruction {H J V u B : ℝ}
    (hh : 0 < H) (hj : 0 < J) (hv : 0 < V) (hb : 0 < B)
    (h : B < 8*J/H*u) :
    H^2*B^2/(64*J^2*V) < u^2/V := by
  have k : B*H < 8*J*u := by
    rw [div_mul_eq_mul_div] at h
    exact (lt_div_iff₀ hh).mp h
  have kk := mul_self_lt_mul_self (by positivity : 0 ≤ B*H) k
  rw [div_lt_div_iff₀ (by positivity) hv]
  nlinarith only [mul_lt_mul_of_pos_right kk hv]

end UnifiedTheory.Audit.WilsonSeamPoisson
