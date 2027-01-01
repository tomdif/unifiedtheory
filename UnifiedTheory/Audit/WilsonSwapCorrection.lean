/-
Finite deductions for WILSON_FRAME_BOUNDS.md, WILSON_CENTERED_WARD.md
and WILSON_SWAP_CORRECTION.md. The physical and analytic estimates
in the notes are separate mathematical arguments.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSwapCorrection

theorem crude_holder (N p : ℝ) (hn : 6 ≤ N) (hp : 2*N ≤ p) :
    (N-2)*p/(N*(p-1))+1/(4*N) ≤ 1 := by
  have a : 0 < N := by linarith
  have b : 0 < p-1 := by linarith
  field_simp
  linarith

theorem tensor_amplification (L R B : ℝ)
    (hl' : L ≤ 1) (hb : 0 < B)
    (hs : L^2*B^2 = R) (h : R^3 ≤ B^2) :
    L + L^2*R^2 ≤ 2 := by
  have q : L^2*R^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb)
    linarith [congrArg (fun x : ℝ => x * R^2) hs]
  linarith

theorem support_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (a : ι → κ → ℝ) (d : ℝ)
    (h : ∀ i, ∑ k, (a i k)^2 ≤ d) :
    (∑ k, ∑ i, (a i k * u i)^2) ≤ d * ∑ i, (u i)^2 := by
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i _
  simp only [mul_pow, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem moments_from_pairing (m a c : ℝ) (k : ℕ)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : m^(k+2) ≤ m^(k+1)*a + m^k*c^2) :
    m ≤ a + c := by
  by_contra! h'
  have h0 : 0 < m := by linarith
  have h1 : m^2 ≤ m*a + c^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos h0 k)
    rw [pow_add, pow_add m k 1, pow_one] at h
    linarith
  nlinarith

theorem frame_power (r : ℝ) (hr : r ≤ 13/25) :
    3*r - 2 ≤ -11/25 ∧
    (11/20 + 3)*r - 2 ≤ -77/500 ∧
    (11/20 + 2)*r - 2 ≤ -337/500 := by
  constructor
  · linarith
  constructor <;> linarith

theorem unit_real (realPart im2 chord2 : ℝ)
    (u : realPart^2 + im2 = 1)
    (v : chord2 = (1-realPart)^2 + im2) :
    realPart = 1 - im2/2 - chord2^2/8 := by
  have w : chord2 = 2-2*realPart := by linarith
  rw [w]
  linarith

theorem strip_product (a b x y : ℝ) :
    (a*y+x*b)-(x+y) = (a-1)*y+x*(b-1) := by ring

theorem five_steps (r : ℝ) (hr : r ≤ 13/25) :
    5*(3*r/2-1) ≤ -2*r - 3/50 ∧
    5*r/2-3 ≤ -2*r-33/50 ∧
    3*r/2-2 ≤ -2*r-9/50 ∧
    r-2 ≤ -2*r - 11/25 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem terminal_cost (x : ℝ) (h : 13/25 ≤ x) :
    -4*x ≤ -2 - 2/25 ∧ -2*x-1 ≤ -2-1/25 := by
  constructor <;> linarith

theorem incidence_gain (x r : ℝ) (hr : x ≤ r) (hr' : r ≤ 13/25) :
    x-1+x/2-5*x-1+5*x/2 ≤ -2-x ∧
    x-1+x/2-2*x-1 ≤ -2-x/2 ∧
    x/2-3 ≤ -2-37/50 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem small_radius (A s : ℝ) (ha : 0 ≤ A) (hs : 0 < s) :
    ∃ t : ℝ, 0 < t ∧ t ≤ s/2 ∧ A*t ≤ s/2 := by
  refine ⟨s / (2*(1+A)), by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < 2*(1+A))]
    nlinarith
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2*(1+A))]
    nlinarith

theorem disjoint_pair (first second rho tau fx gy mixed : ℝ)
    (h1 : first = second + tau*(rho+fx))
    (h2 : second = gy*(rho+fx) + mixed) :
    first = (rho+fx)*(tau+gy)+mixed := by linarith

theorem residual_exponents (j l s : ℝ) :
    -(j+l)+(j-4-s)+(l-4-s) = -8-2*s := by ring

theorem hessian_exponents (j l n m : ℝ)
    (hn : n ≤ (j-2)*13/25) (hm : m ≤ (l-2)*13/25)
    (h : 5 ≤ j+l) :
    -(j+l)-4+n+m ≤ -8-12/25 := by linarith

theorem single_exponent (j l s : ℝ) (h : 5 ≤ l) :
    -(j+l)+(j-4-s) ≤ -9-s := by linarith

theorem signed_pair (x₁ x₂ y₁ y₂ : ℝ) :
    x₁*y₁ + x₂*y₂ - x₁*y₂ - x₂*y₁ = (x₁-x₂)*(y₁-y₂) := by ring

theorem two_copies (a b c d v e : ℝ)
    (ha : -e ≤ a-v ∧ a-v ≤ e) (hd : -e ≤ d-v ∧ d-v ≤ e)
    (hb : b = v) (hc : c = v) :
    -2*e ≤ a+b+c+d-2*(a+d) ∧ a+b+c+d-2*(a+d) ≤ 2*e := by
  constructor <;> linarith [ha.1, ha.2, hd.1, hd.2]

theorem flow_sign (d a cost second remainder value : ℝ)
    (h : value = -d + a + (-cost-second)/2+remainder) :
    -value = d-a+cost/2 + second/2 - remainder := by linarith

theorem sum_pairing {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v err : ι → κ → ℝ) (s t : ℝ)
    (hs : ∀ e, (∑ i, v i e) ≤ s) (hn : ∀ i e, 0 ≤ err i e)
    (ht : ∀ i, ∑ e, err i e ≤ t) (h0 : 0 ≤ s) :
    (∑ i, ∑ e, (∑ j, v j e)*err i e) ≤ ∑ _i : ι, s*t := by
  apply sum_le_sum
  intro i _
  apply le_trans _ (mul_le_mul_of_nonneg_left (ht i) h0)
  rw [mul_sum]
  exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (hs e) (hn i e))

theorem swap_correction (d s a c u f e₁ e₂ e₃ e₄ : ℝ)
    (hd : d ≤ s+e₁) (ha : 2*s ≤ a + e₂)
    (hc : c ≤ a+e₃) (hu : u ≤ d-a+c/2+e₄) (hf : f ≤ u) :
    f ≤ e₁ + e₂/2 + e₃/2 + e₄ := by linarith

theorem local_ceiling (k p d : ℝ) (hp : 0 ≤ p) (hd : p ≤ d) (hk : k ≤ d-p) :
    0 ≤ d ∧ k+p ≤ d := by constructor <;> linarith

theorem physical_exponent (s : ℝ) :
    3*(4/3+s/6) = (8+s)/2 := by ring

end UnifiedTheory.Audit.WilsonSwapCorrection

