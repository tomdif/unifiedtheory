/-
Orbit selection and time-scaling consequences. No graph counting or
operator convergence is assumed to be proved by these scalar lemmas.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.CollectiveSquares
open Filter Topology

/-- Three interior integrations already enforce the fourth balance. -/
theorem circulation {a b c d : ℤ} (h1 : a-b=0) (h2 : b-c=0) (h3 : c-d=0) :
    a=b ∧ b=c ∧ c=d ∧ d-a=0 := by
  exact ⟨sub_eq_zero.mp h1,sub_eq_zero.mp h2,sub_eq_zero.mp h3,by linarith⟩

theorem open_path {a b c : ℤ} (h1 : 0-a=0) (h2 : a-b=0) (h3 : b-c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Two adjacent squares. q is the current on their shared edge. -/
theorem shared_edge {a b q : ℤ} (h : a-b-q=0) :
    q=a-b ∧ (q=0 ↔ a=b) ∧ (b = -a → q=2*a) := by
  refine ⟨by linarith,⟨?_,?_⟩,?_⟩ <;> intro h' <;> linarith

theorem square_pair (d c : ℝ) :
    (d*d*d*d)*c+(d*d*d*d)*c=2*d^4*c := by ring

theorem rectangle_order (d : ℝ) :
    (d*d*d)*(d*d*d)=d^4*d^2 := by ring

theorem subtraction (d c : ℝ) :
    2*d^4-2*d^4*c=2*d^4*(1-c) := by ring

theorem temporal_square {d x g h : ℝ} (hx : 0 < x) (hg : 0 < g)
    (hclock : 2*d^4=x/g^2) (hh : 0 ≤ h) (hu : h ≤ g^2*x) :
    0 ≤ 2*d^4*h ∧ 2*d^4*h ≤ x^2 := by
  refine ⟨by positivity,?_⟩
  rw [hclock]
  calc
    _ ≤ (x/g^2)*(g^2*x) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by field_simp

theorem bulk_error {C T x d : ℝ} (hd : 0 ≤ d)
    (hn : T*x ≤ C) {g : ℝ} (hg : 0 < g) (he : x=2*g^2*d^4) :
    T*d^5 ≤ C*d/(2*g^2) := by
  rw [le_div_iff₀ (by positivity : 0 < 2*g^2)]
  have hm := mul_le_mul_of_nonneg_right hn hd
  rw [he] at hm
  linarith only [hm]

theorem effective_rate {a g : ℝ} (hg : 0 < g) (c : ℝ)
    (h : a=2*g^2) : 2/a*(1-c)=(1-c)/g^2 := by
  rw [h]
  field_simp

theorem vanishing_remainder {d E : ℕ → ℝ} {C : ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (h : ∀ n, |E n| ≤ C*d n) :
    Tendsto E atTop (𝓝 0) := by
  have hu := hd.const_mul C
  rw [mul_zero] at hu
  have hl := hu.neg
  rw [neg_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun n => (abs_le.mp (h n)).1) (fun n => (abs_le.mp (h n)).2)

def signFactor (p : ℝ) (m : ℕ) : ℝ := (1-p)+p*(-1:ℝ)^m

theorem sign_even (p : ℝ) (m : ℕ) : signFactor p (2*m)=1 := by
  unfold signFactor
  rw [pow_mul]
  norm_num

theorem sign_odd (p : ℝ) (m : ℕ) : signFactor p (2*m+1)=1-2*p := by
  unfold signFactor
  rw [pow_succ,pow_mul]
  norm_num
  ring

theorem hidden_odd (m : ℕ) : signFactor (1/2) (2*m+1)=0 := by
  rw [sign_odd]
  norm_num

theorem visible_square (d p : ℝ) :
    2*(signFactor p 1*d)^4=(1-2*p)^4*(2*d^4) := by
  unfold signFactor
  ring

theorem quarter_flip (d : ℝ) : 2*(signFactor (1/4) 1*d)^4=(2*d^4)/16 := by
  rw [visible_square]
  ring

theorem parity_chain {a b c d : ℤ} (h : 2 ∣ a-b) (i : 2 ∣ b-c) (j : 2 ∣ c-d) :
    (2 ∣ a-c) ∧ (2 ∣ a-d) := by
  have hx : 2 ∣ a-c := by
    rw [show a-c=(a-b)+(b-c) by ring]
    exact dvd_add h i
  refine ⟨hx,?_⟩
  rw [show a-d=(a-c)+(c-d) by ring]
  exact dvd_add hx j

end UnifiedTheory.Audit.CollectiveSquares
