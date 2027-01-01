import Mathlib

/-! Non-Gaussian fixed point of the rational *implemented* Einstein-Hilbert
flow in coordinates x = 1 - 2 lambda, y = g / pi. -/
noncomputable section
namespace ExactEinsteinHilbertFlow

def cubic (x : ℝ) := 14*x^3-41*x^2+59*x-24
def den (x y : ℝ) := 12*x^2+y*(5*x-6)
def eta (x y : ℝ) := 4*y*(5*x-9-7*x^2)/den x y
def speedY (x y : ℝ) := (2+eta x y)*y
def speedX (x y : ℝ) := (2-eta x y)*(1-x)-y*(5/x-4-5*eta x y/(6*x))
def scaleY (x : ℝ) := 12*x^2/(14*x^2-15*x+24)

theorem increasing : StrictMono cubic := by
  intro a b hab
  have h : 0 < 14*(b^2+a*b+a^2)-41*(a+b)+59 := by
    nlinarith [sq_nonneg (21*(a+b)-41), sq_nonneg (a-b)]
  unfold cubic
  nlinarith [mul_pos (sub_pos.mpr hab) h]

theorem root : ∃ x : ℝ, 613597/1000000 < x ∧ x < 613599/1000000 ∧
    cubic x = 0 ∧ ∀ z : ℝ, cubic z = 0 → z = x := by
  let a : ℝ := 613597/1000000
  let b : ℝ := 613599/1000000
  have h₁ : cubic a < 0 := by norm_num [a, cubic]
  have h₂ : 0 < cubic b := by norm_num [b, cubic]
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by norm_num [a,b] : a ≤ b)
    (by unfold cubic; fun_prop : ContinuousOn cubic (Set.Icc a b))
    (show (0:ℝ) ∈ Set.Icc (cubic a) (cubic b) from ⟨h₁.le,h₂.le⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, he, ?_⟩
  · rintro rfl; linarith
  · rintro rfl; linarith
  · intro z hz
    exact increasing.injective (hz.trans he.symm)

theorem fixed_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : den x y ≠ 0) :
    (speedY x y = 0 ∧ speedX x y = 0) ↔ (cubic x = 0 ∧ y = scaleY x) := by
  have kpos : 0 < 14*x^2-15*x+24 := by nlinarith [sq_nonneg (28*x-15)]
  constructor
  · rintro ⟨hY,hX⟩
    have he : eta x y = -2 := by
      unfold speedY at hY
      rcases mul_eq_zero.mp hY with h | h
      · linarith
      · exact (hy.ne' h).elim
    unfold speedX at hX
    rw [he] at hX
    field_simp [hx.ne'] at hX
    unfold eta at he
    have hd' := (div_eq_iff hd).mp he
    unfold den at hd'
    have h1 : y*(14*x^2-15*x+24)=12*x^2 := by nlinarith only [hd']
    have h2 : y*(5-3*x)=3*x*(1-x) := by nlinarith only [hX]
    refine ⟨?_, (eq_div_iff kpos.ne').mpr h1⟩
    have hc : x * cubic x = 0 := by
      unfold cubic
      linear_combination -(5-3*x)/3 * h1 + (14*x^2-15*x+24)/3 * h2
    exact (mul_eq_zero.mp hc).resolve_left hx.ne'
  · rintro ⟨hc,hs⟩
    have h1 := (eq_div_iff kpos.ne').mp hs
    unfold cubic at hc
    have he : eta x y = -2 := by
      apply (div_eq_iff hd).mpr
      unfold den
      nlinarith only [h1]
    have h2 : y*(5-3*x)=3*x*(1-x) := by
      apply (mul_left_cancel₀ kpos.ne')
      linear_combination (5-3*x)*h1 + 3*x*hc
    unfold speedY speedX
    rw [he]
    constructor
    · ring
    · field_simp [hx.ne']; nlinarith only [h2]

theorem physical_point : ∃ x y : ℝ, 613597/1000000 < x ∧ x < 613599/1000000 ∧
    0 < y ∧ den x y ≠ 0 ∧ speedY x y = 0 ∧ speedX x y = 0 := by
  obtain ⟨x, lo, hi, hc, _⟩ := root
  have hx : 0 < x := by linarith
  have kpos : 0 < 14*x^2-15*x+24 := by nlinarith [sq_nonneg (28*x-15)]
  have hy : 0 < scaleY x := div_pos (by positivity) kpos
  have hd : den x (scaleY x) ≠ 0 := by
    have h1 : scaleY x * (14*x^2-15*x+24) = 12*x^2 :=
      (div_mul_cancel₀ _ kpos.ne')
    have h : 0 < 14*x^2-10*x+18 := by nlinarith [sq_nonneg (14*x-5)]
    have id : den x (scaleY x) * (14*x^2-15*x+24)
        = 12*x^2*(14*x^2-10*x+18) := by
      unfold den
      linear_combination (5*x-6)*h1
    intro hz
    rw [hz, zero_mul] at id
    exact (ne_of_gt (mul_pos (by positivity : 0 < 12*x^2) h)) id.symm
  exact ⟨x, scaleY x, lo, hi, hy, hd, (fixed_iff hx hy hd).mpr ⟨hc,rfl⟩⟩

#print axioms physical_point
#print axioms fixed_iff
end ExactEinsteinHilbertFlow
