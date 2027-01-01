import Mathlib

/-! Energy estimates for local defects and repeated cuts of a transfer operator. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonLocalActionEnergy

/-- Testing the local exponential-moment bound at the reciprocal probability
charges all disjoint events against the same energy. -/
theorem local_defect_energy {ι : Type*} [Fintype ι] (p q : ι → ℝ) (energy : ℝ)
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, p i ≤ 1)
    (h : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) →
      (∑ i, (u i * q i - Real.log (1 - p i + p i * Real.exp (u i)))) ≤ energy) :
    (∑ i, (Real.log ((p i)⁻¹) * q i - Real.log 2)) ≤ energy := by
  let u : ι → ℝ := fun i => Real.log ((p i)⁻¹)
  have hu (i : ι) : 0 ≤ u i := by
    dsimp [u]
    rw [Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos (hp i).le (hp' i))
  apply le_trans _ (h u hu)
  apply Finset.sum_le_sum
  intro i _
  have hfactor : p i * Real.exp (u i) = 1 := by
    change p i * Real.exp (Real.log ((p i)⁻¹)) = 1
    rw [Real.exp_log (inv_pos.mpr (hp i)), mul_inv_cancel₀ (hp i).ne']
  rw [hfactor]
  exact sub_le_sub_left (Real.log_le_log (by linarith [hp' i]) (by linarith [hp i])) _

/-- If a bad spatial projector has small norm on an energy band, removing
it at every tick costs at most twice the number of ticks times that norm.
Both endpoint and intermediate cuts are included. -/
theorem repeated_transfer_cuts {R : Type*} [NormedRing R] [NormOneClass R]
    (T G P : R) (hT : ‖T‖ ≤ 1) (hG : ‖G‖ ≤ 1) (hTP : Commute T P) (j : ℕ) :
    ‖(T ^ j - (G * T * G) ^ j) * P‖ ≤ 2 * (j : ℝ) * ‖(1 - G) * P‖ := by
  let W := G * T * G
  have hGT : ‖G * T‖ ≤ 1 := by
    calc
      _ ≤ ‖G‖ * ‖T‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul hG hT (norm_nonneg T) zero_le_one
      _ = 1 := one_mul _
  have hW : ‖W‖ ≤ 1 := by
    calc
      _ ≤ ‖G * T‖ * ‖G‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul hGT hG (norm_nonneg G) zero_le_one
      _ = 1 := one_mul _
  have hstep : ‖(T - W) * P‖ ≤ 2 * ‖(1 - G) * P‖ := by
    have hsplit : (T - W) * P = (1-G)*P*T + (G*T)*((1-G)*P) := by
      dsimp [W]
      calc
        _ = (1-G)*(T*P) + (G*T)*((1-G)*P) := by noncomm_ring
        _ = _ := by rw [hTP.eq, mul_assoc (1-G) P T]
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hleft := (norm_mul_le ((1-G)*P) T).trans
      (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
    have hright := (norm_mul_le (G*T) ((1-G)*P)).trans
      (mul_le_mul_of_nonneg_right hGT (norm_nonneg _))
    linarith
  change ‖(T ^ j - W ^ j) * P‖ ≤ _
  induction j with
  | zero => simp
  | succ j ih =>
    have hsplit : (T^(j+1)-W^(j+1))*P = (T^j-W^j)*P*T + W^j*((T-W)*P) := by
      rw [pow_succ, pow_succ]
      calc
        _ = (T^j-W^j)*(T*P) + W^j*((T-W)*P) := by noncomm_ring
        _ = _ := by rw [hTP.eq, mul_assoc (T^j-W^j) P T]
    have hj : ‖W^j‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hW)
    have hleft := (norm_mul_le ((T^j-W^j)*P) T).trans
      (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
    have hright := (norm_mul_le (W^j) ((T-W)*P)).trans
      (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    push_cast
    nlinarith only [hleft, hright, ih, hstep]

/-- Disks may share edges. Only the total plaquette cost of the disks enters
when their holonomy bounds are added. -/
theorem disk_holonomy_budget {ι κ : Type*} [Fintype ι] (faces : ι → Finset κ)
    (angle : κ → ℝ) (hol : ι → ℝ) (price : κ → ℝ) (area cost total : ℝ)
    (ha0 : 0 ≤ area) (hh : ∀ i, 0 ≤ hol i)
    (hbound : ∀ i, hol i ≤ ∑ f ∈ faces i, angle f)
    (harea : ∀ i, ((faces i).card : ℝ) ≤ area) (hc : 0 ≤ cost)
    (hp : ∀ f, angle f ^ 2 ≤ cost * price f)
    (ht : (∑ i, ∑ f ∈ faces i, price f) ≤ total) :
    (∑ i, hol i ^ 2) ≤ area * cost * total := by
  have hsingle (i : ι) : hol i ^ 2 ≤ area * ∑ f ∈ faces i, angle f ^ 2 := by
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (s := faces i)
      (r := angle) (f := fun _ => (1 : ℝ)) (g := fun f => angle f ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by ring)
    calc
      _ ≤ (∑ f ∈ faces i, angle f) ^ 2 := pow_le_pow_left₀ (hh i) (hbound i) _
      _ ≤ ((faces i).card : ℝ) * ∑ f ∈ faces i, angle f ^ 2 := by simpa using hcs
      _ ≤ _ := mul_le_mul_of_nonneg_right (harea i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ i, area * ∑ f ∈ faces i, angle f ^ 2 := Finset.sum_le_sum fun i _ => hsingle i
    _ ≤ ∑ i, area * (cost * ∑ f ∈ faces i, price f) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ ha0
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun f _ => hp f
    _ = (area * cost) * ∑ i, ∑ f ∈ faces i, price f := by
      simp only [mul_assoc, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (mul_nonneg ha0 hc)

end UnifiedTheory.Clay.YangMills.WilsonLocalActionEnergy
