/-
Finite checks for WILSON_REST_CHANNELS.md.
The spacelike limits, representation theory and moment density argument
in the note are analytic steps outside this file.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonRestChannels

section Words
variable {R : Type*} [Ring R]

def br (x y : R) := x*y-y*x

/-- Direct commutator, order correction, annihilator and exchange. -/
theorem direct_split (a b c d : R) :
    b*a*c*d = br a c * br b d + br b (br a c)*d +
        br a c*d*b + b*c*(a*d) := by
  unfold br
  noncomm_ring

theorem locality_error (a b c : R) :
    br b (br a c) = br (br b a) c + br a (br b c) := by
  unfold br
  noncomm_ring

theorem double_commutator (h a x : R) :
    br a (br h x) = a*h*x+x*h*a-a*x*h-h*x*a := by
  unfold br
  noncomm_ring
end Words

/-- Change to direct and exchange displacement coordinates. -/
theorem direct_coords {V : Type*} [AddCommGroup V] (x y z : V) :
    x + (y+z-x) - z = y := by abel

theorem crossed_coords {V : Type*} [AddCommGroup V] (x y z : V) :
    -x + (y+z) - (z-x) = y := by abel

theorem exchange (a b c d : ℝ) :
    a*c+b*d+(a*d+b*c) = (a+b)*(c+d) := by ring

def energy (w a b : ℝ) := (w^2+a^2-b^2)/(2*w)
def radialSq (w a b : ℝ) :=
    ((w^2-(a+b)^2)*(w^2-(a-b)^2))/(4*w^2)

theorem energy_sum (w a b : ℝ) (h : 0 < w) :
    energy w a b + energy w b a = w := by
  unfold energy
  field_simp
  ring

theorem energy_order (w a b : ℝ) (hw : 0 < w) (ha : b < a) (hb : 0 ≤ b) :
    energy w b a < energy w a b := by
  unfold energy
  exact (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2*w)).mpr
    (by nlinarith)

theorem energy_positive (w a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b < w) :
    a < energy w a b := by
  unfold energy
  rw [lt_div_iff₀ (by linarith)]
  nlinarith [mul_pos (show 0 < w-a-b by linarith) (show 0 < w-a+b by linarith)]

theorem energy_shell (w a b : ℝ) (hw : 0 < w) :
    (energy w a b)^2 = a^2 + radialSq w a b := by
  unfold energy radialSq
  field_simp
  ring

theorem radial_symm (w a b : ℝ) : radialSq w a b = radialSq w b a := by
  unfold radialSq
  ring

theorem radial_pos (w a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b < w) :
    0 < radialSq w a b := by
  have h₁ := energy_positive w a b ha hb h
  have h₂ := energy_shell w a b (by linarith)
  nlinarith

def occurs (S L J : ℕ) : Prop := S ≤ L+J ∧ L ≤ S+J ∧ J ≤ S+L

theorem allowed_max (s t J : ℕ) :
    occurs (s+t) (s+t+J) J := by unfold occurs; omega

theorem sign_preserved (s t J : ℕ) (h : s%2 = t%2) (hj : J%2 = 0) :
    (s+t+J)%2 = 0 := by omega

theorem odd_channel (J : ℕ) (h : J%2 = 1) :
    occurs 2 (J+1) J ∧ (J+1)%2 = 0 := by unfold occurs; omega

theorem gap_by_interval (m a b : ℝ) (S : ℝ → Prop)
    (hab : a < b) (full : ∀ r, 2*m < r → S r)
    (hole : ∀ r, a < r → r < b → ¬ S r) : b/2 ≤ m := by
  by_contra! h
  let c := max a (2*m)
  have h₁ : c < b := max_lt hab (by linarith)
  have h₂ : a ≤ c := le_max_left _ _
  have h₃ : 2*m ≤ c := le_max_right _ _
  exact hole ((b+c)/2) (by linarith) (by linarith)
    (full _ (by linarith))

theorem interval_inside (m a b : ℝ) (hab : a < b) (h : 2*m < b) :
    ∃ u v, a < u ∧ 2*m < u ∧ u < v ∧ v < b := by
  let c := max a (2*m)
  have h₁ : c < b := max_lt hab h
  have h₂ : a ≤ c := le_max_left _ _
  have h₃ : 2*m ≤ c := le_max_right _ _
  exact ⟨(b+c)/2,(3*b+c)/4,by linarith,by linarith,by linarith,by linarith⟩

section Moments

variable {ι : Type*}

def moments (s : Finset ι) (w x : ι → ℝ) (j : ℕ) := ∑ k ∈ s, w k * (x k)^j
def localize (a b : ℝ) (v : ℕ → ℝ) (i j : ℕ) :=
  v (i+j+2)-(a+b)*v (i+j+1)+a*b*v (i+j)
def pol (t : Finset ℕ) (c : ℕ → ℝ) (z : ℝ) := ∑ i ∈ t, c i * z^i

theorem local_entry (s : Finset ι) (w x : ι → ℝ) (a b : ℝ) (i j : ℕ) :
    localize a b (moments s w x) i j =
    ∑ k ∈ s, w k*(x k-a)*(x k-b)*(x k)^i*(x k)^j := by
  unfold localize moments
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [pow_add]
  ring

theorem local_form (s : Finset ι) (w x : ι → ℝ) (a b : ℝ)
    (t : Finset ℕ) (c : ℕ → ℝ) :
    (∑ i ∈ t, ∑ j ∈ t, c i*c j*localize a b (moments s w x) i j) =
    ∑ k ∈ s, w k*(x k-a)*(x k-b)*(pol t c (x k))^2 := by
  simp_rw [local_entry,Finset.mul_sum]
  calc
    _ = ∑ i ∈ t, ∑ k ∈ s, ∑ j ∈ t,
        c i*c j*(w k*(x k-a)*(x k-b)*(x k)^i*(x k)^j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      unfold pol
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem outside_psd (s : Finset ι) (w x : ι → ℝ) (a b : ℝ)
    (h : a ≤ b) (hw : ∀ k ∈ s, 0 ≤ w k)
    (hout : ∀ k ∈ s, x k ≤ a ∨ b ≤ x k) (t : Finset ℕ) (c : ℕ → ℝ) :
    0 ≤ ∑ i ∈ t, ∑ j ∈ t, c i*c j*localize a b (moments s w x) i j := by
  rw [local_form]
  apply Finset.sum_nonneg
  intro k hk
  have hp : 0 ≤ (x k-a)*(x k-b) := by
      rcases hout k hk with h' | h'
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
  rw [mul_assoc (w k) (x k-a)]
  exact mul_nonneg (mul_nonneg (hw k hk) hp) (sq_nonneg _)
end Moments
end UnifiedTheory.Audit.WilsonRestChannels
