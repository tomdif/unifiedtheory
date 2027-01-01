import WilsonCylinderFloor

/-!
For a single fitted level the least residual occurs at the first
positive spacing. Only three prescribed physical lengths are needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology ComplexConjugate

variable (A : Cell)

theorem z_strict (n : ℕ) : 0 < z A n := zero_lt_one.trans_le (z_ge A n)

theorem successive_monotone : Monotone (fun n : ℕ => z A (n+1) / z A n) := by
  apply monotone_nat_of_le_succ
  intro n
  have hh := spread_nonneg A n 1
  rw [spreadLoss,minorLoss,mul_one,sub_nonneg,
    div_le_one (mul_pos (z_strict A n) (z_strict A (n+2)))] at hh
  rw [div_le_div_iff₀ (z_strict A _) (z_strict A _), ← sq, mul_comm (z A (n+1+1))]
  exact hh

theorem spread_monotone (p : ℕ) : Monotone (spreadLoss A p) := by
  apply monotone_nat_of_le_succ
  intro d
  let i := p+d
  let j := p+2*d
  have h : (z A (i+1)/z A i)^2 ≤ z A (j+2)/z A j := by
    rw [sq]
    refine (mul_le_mul (successive_monotone A (show i ≤ j by unfold i j; omega))
      (successive_monotone A (show i ≤ j+1 by unfold i j; omega))
      (div_pos (z_strict A _) (z_strict A _)).le
      (div_pos (z_strict A _) (z_strict A _)).le).trans_eq ?_
    dsimp only
    have hj := (z_strict A (j+1)).ne'
    rw [show j+1+1 = j+2 by omega]
    field_simp
  rw [div_pow, div_le_div_iff₀ (pow_pos (z_strict A i) _) (z_strict A j)] at h
  unfold spreadLoss minorLoss
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (mul_pos (z_strict A _) (z_strict A _))
    (mul_pos (z_strict A _) (z_strict A _)), show p+(d+1) = i+1 from rfl,
    show p+2*(d+1) = j+2 by unfold j; omega]
  change z A (i+1)^2 * (z A p * z A j) ≤ z A i^2 * (z A p * z A (j+2))
  linarith only [mul_le_mul_of_nonneg_left h (z_strict A p).le]

theorem cylinder_monotone (G : YM.Gauge) (β : ℝ) (D : Side) {p : ℕ} (hp : 0 < p) :
    Monotone (cylinderLoss G β D p) := by
  intro a b hab
  exact le_of_tendsto_of_tendsto (cylinderLoss_limit G β D p a hp)
    (cylinderLoss_limit G β D p b hp) (Eventually.of_forall fun _ => spread_monotone _ p hab)

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order)

def ThreeCylinders (a : ℝ) : Prop :=
  ∀ b : ℝ, Real.exp (-a) < b → b < 1 →
    ∃ᶠ v : ℕ in atTop, ∃ᶠ i : ℕ in atTop,
      cylinderAt C f v i 1 ≤ (b ^ halfPeriod C f v)^2

theorem unit_spacing (a : ℝ) : CylinderStarts C f a ↔ ThreeCylinders C f a := by
  constructor
  · intro h b hb hu
    refine (h b hb hu).mono fun v hv => hv.mono fun i hi => ?_
    obtain ⟨d,hd,hh⟩ := hi
    exact (cylinder_monotone G _ _ (clock_positive C f v) (show 1 ≤ d from hd)).trans hh
  · intro h b hb hu
    exact (h b hb hu).mono fun _ hv => hv.mono fun _ hi => ⟨1,one_pos,hi⟩

theorem three_cylinder_gap {S : YM.Table C.book} (F : Spec.Final C f S)
    (hs : G.Simple) {a : ℝ} (ha : 0 < a) (h : ThreeCylinders C f a) :
    Gapped F.action a ∧ Excited F.action a :=
  cylinder_gap C f F hs ha ((unit_spacing C f a).mpr h)

end UnifiedTheory.Clay.YangMills.WilsonBox
end
