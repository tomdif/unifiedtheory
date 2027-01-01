/-
Finite shift estimates for WILSON_SIGNED_CLOCKS.md.
The signed power identity and the application to Wilson transfers are separate arguments.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSignedClocks

def shift : List ℝ → (ℕ → ℝ) → ℕ → ℝ
  | [], f, n => f n
  | r :: rs, f, n => shift rs f (n+1) - r * shift rs f n

def factors (rs : List ℝ) (x : ℝ) := (rs.map (fun r => x-r)).prod

theorem shift_add (rs : List ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    shift rs (fun j => f j + g j) n = shift rs f n + shift rs g n := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih => simp only [shift, ih]; ring

theorem shift_sum {ι : Type*} (s : Finset ι) (rs : List ℝ)
    (f : ι → ℕ → ℝ) (n : ℕ) :
    shift rs (fun j => ∑ i ∈ s, f i j) n = ∑ i ∈ s, shift rs (f i) n := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih =>
    simp only [shift, ih, Finset.mul_sum, Finset.sum_sub_distrib]

theorem shift_geo (rs : List ℝ) (a x : ℝ) (n : ℕ) :
    shift rs (fun j => a*x^j) n = a*x^n * factors rs x := by
  induction rs generalizing n with
  | nil => simp [shift, factors]
  | cons r rs ih =>
    simp only [shift, ih, factors, List.map_cons, List.prod_cons, pow_succ]
    ring

theorem factors_zero (rs : List ℝ) {x : ℝ} (hx : x ∈ rs) : factors rs x = 0 := by
  induction rs with
  | nil => simp at hx
  | cons r rs ih =>
    rcases List.mem_cons.mp hx with h|h
    · simp [factors, h]
    · have h' := ih h
      unfold factors at *
      simp [h']

theorem shift_kill (rs : List ℝ) {x : ℝ} (hx : x ∈ rs) (a : ℝ) (n : ℕ) :
    shift rs (fun j => a*x^j) n = 0 := by
  rw [shift_geo, factors_zero rs hx, mul_zero]

theorem shift_bound (rs : List ℝ) (f : ℕ → ℝ) (n : ℕ) (H : ℝ)
    (hr : ∀ x ∈ rs, |x| ≤ 1)
    (hf : ∀ j, n ≤ j → j ≤ n + rs.length → |f j| ≤ H) :
    |shift rs f n| ≤ 2^rs.length * H := by
  induction rs generalizing n with
  | nil => simpa [shift] using hf n le_rfl (by simp)
  | cons r rs ih =>
    have hb : |r| ≤ 1 := hr r (by simp)
    have ht : ∀ x ∈ rs, |x| ≤ 1 := fun x hx => hr x (List.mem_cons_of_mem r hx)
    rw [List.length_cons, pow_succ, shift]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h1 := ih (n+1) ht (fun j hl hu => hf j (by omega) (by simp; omega))
    have h0 := ih n ht (fun j hl hu => hf j hl (by simp; omega))
    have h2 := mul_le_mul_of_nonneg_right hb (abs_nonneg (shift rs f n))
    linarith

theorem factors_floor (rs : List ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hr : ∀ x ∈ rs, x ≤ 1-θ) :
    θ^rs.length ≤ factors rs 1 := by
  induction rs with
  | nil => simp [factors]
  | cons r rs ih =>
    have h := ih (fun x hx => hr x (List.mem_cons_of_mem r hx))
    have h' := hr r (by simp)
    rw [List.length_cons, pow_succ']
    exact mul_le_mul (show θ ≤ 1-r by linarith) h (by positivity) (by linarith)

theorem survivor_bound {ι : Type*} (s : Finset ι) (rs : List ℝ)
    (a : ℝ) (b x : ι → ℝ) (n : ℕ) {θ H : ℝ} (hθ : 0 ≤ θ)
    (hr : ∀ r ∈ rs, 0 ≤ r ∧ r ≤ 1-θ) (hx : ∀ i ∈ s, x i ∈ rs)
    (hf : ∀ j, n ≤ j → j ≤ n + rs.length →
      |a + ∑ i ∈ s, b i * x i ^ j| ≤ H) :
    |a| * θ^rs.length ≤ 2^rs.length * H := by
  have hb := factors_floor rs hθ (fun r h => (hr r h).2)
  have hp : 0 ≤ factors rs 1 := (by positivity : 0 ≤ θ^rs.length).trans hb
  have hu : ∀ r ∈ rs, |r| ≤ 1 := by
    intro r h
    rw [abs_of_nonneg (hr r h).1]
    linarith [(hr r h).2]
  have h := shift_bound rs (fun j => a * 1^j + ∑ i ∈ s, b i * x i ^ j) n H hu
     (by simpa using hf)
  rw [shift_add, shift_geo, shift_sum s rs (fun i j => b i * x i ^ j),
      Finset.sum_eq_zero (fun i hi => shift_kill rs (hx i hi) (b i) n),
      add_zero, one_pow, mul_one, abs_mul, abs_of_nonneg hp] at h
  exact le_trans (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) h

theorem anchor {ι : Type*} (s : Finset ι) (rs : List ℝ)
    (b x : ι → ℝ) {θ H : ℝ} (hθ : 0 ≤ θ)
    (hr : ∀ r ∈ rs, 0 ≤ r ∧ r ≤ 1-θ) (hx : ∀ i ∈ s, x i ∈ rs)
    (hf : ∀ j, 1 ≤ j → j ≤ 1 + rs.length →
      |1 + ∑ i ∈ s, b i * x i ^ j| ≤ H) :
    (θ/2)^rs.length ≤ H := by
  have h := survivor_bound s rs 1 b x 1 hθ hr hx hf
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
  simpa [mul_comm] using h

theorem doubled_factors (rs : List ℝ) (x : ℝ) :
    factors (rs ++ rs) x = (factors rs x)^2 := by
  simp [factors, pow_two]

theorem positive_survives (rs : List ℝ) {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    0 ≤ shift (rs ++ rs) (fun k => 1*x^k) j := by
  rw [shift_geo, doubled_factors]
  positivity

theorem doubled_floor (rs : List ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hr : ∀ r ∈ rs, r ≤ 1-θ) :
    θ^(2*rs.length) ≤ shift (rs ++ rs) (fun k => 1*1^k) 1 := by
  rw [shift_geo, one_pow, mul_one, one_mul, doubled_factors, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (factors_floor rs hθ hr) 2

theorem two_phase_margin : (16:ℝ)/100 < ((1-2/10)^2-2/100)^2 := by norm_num

theorem clip_margin : (16:ℝ)/100 < (1-2/10)^4 := by norm_num

theorem line_price : (1:ℝ)/200 * ((2-1/4)/(2*9*9-1/4)) - 10^(-14:ℤ) >
    1/1000000 := by norm_num

theorem earlier_clock_price :
    (1:ℝ)/(4*9*9) * (1/1000000 - 1/10^14) - 1/10^14 > 2/10^10 := by norm_num

end UnifiedTheory.Audit.WilsonSignedClocks
