import WilsonQuaternionTransfer

/-! The first correction to the single-link operator in units of inverse coupling. -/

noncomputable section
namespace WilsonGln
open QuaternionForms MeasureTheory Quaternion Filter Topology

theorem massAtLeastOne (b : ℝ) : 1 ≤ weight b 0 := by
  have m : (∫ q : S3, (b/2) * spinChar 1 q + 1 ∂haarOn ⊤) ≤
      (∫ q : S3, Real.exp (b * q.1.re) ∂haarOn ⊤) := by
    apply integral_mono integrable_haarOn integrable_haarOn
    intro q
    beta_reduce
    rw [spinChar_one]
    exact le_trans (le_of_eq (by ring)) (Real.add_one_le_exp (b * q.1.re))
  rw [integral_add integrable_haarOn integrable_haarOn, integral_const_mul, integral_spinChar] at m
  simpa [weight, link] using m

theorem cap {b x : ℝ} (hb : 0 < b) (hx : |x| ≤ 1) :
    b^2 * Real.exp (b*x) * (-(1-x)^2 * (1 + 2*x)) ≤ 32 := by
  by_cases t : 0 ≤ 1 + 2*x
  · have k := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (1-x))) t
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) k).trans (by norm_num)
  · have z : b^2 * Real.exp (b*x) ≤ 8 := by
      have m : b^2 ≤ 8 * Real.exp (b / 2) := by
        linarith only [Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ b / 2), hb]
      have w : b * x ≤ -(b / 2) := by nlinarith
      apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr w) (sq_nonneg b))
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr m
    have p : -(1-x)^2 * (1+2*x) ≤ 4 := by
      rw [neg_mul, ← mul_neg]
      obtain ⟨x1,x2⟩ := abs_le.mp hx
      have a : (1-x)^2 ≤ 4 := by nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith : -(1+2*x) ≤ 1)
        (sq_nonneg _)) (by simpa using a)
    exact le_trans (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ b^2 * Real.exp (b*x)))
      (by linarith only [z])

theorem fourth {b : ℝ} (hb : 0 < b) :
    b^2 * (-weight b 0 - 4 * weight b 1 + 9 * weight b 2 - 4 * weight b 3) ≤
      128 * weight b 0 := by
  let J := fun (n : ℕ) (q : S3) => Real.exp (b * q.1.re) * spinChar n q
  have cj (n : ℕ) : Continuous (J n) := by unfold J; fun_prop
  have r : (∫ q : S3, b^2 * ((-1) * J 0 q - 2 * J 1 q + 3 * J 2 q - J 3 q) ∂haarOn ⊤)
      ≤ (∫ _q : S3, (128:ℝ) ∂haarOn ⊤) := by
    apply integral_mono integrable_haarOn integrable_haarOn
    intro q
    beta_reduce
    unfold J
    have e : spinChar 2 q = 2*q.1.re*spinChar 1 q - spinChar 0 q := spinChar_add_two 0 q
    have u : spinChar 3 q = 2*q.1.re*spinChar 2 q - spinChar 1 q := spinChar_add_two 1 q
    rw [u,e,spinChar_zero,spinChar_one]
    linarith only [cap hb (Spin.abs_re_le q)]
  rw [integral_const_mul, integral_sub integrable_haarOn integrable_haarOn,
    integral_add integrable_haarOn integrable_haarOn, integral_sub integrable_haarOn integrable_haarOn,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const] at r
  unfold J at r
  simp only [← raw_weight, probReal_univ, one_smul] at r
  push_cast at r
  linarith only [r, massAtLeastOne b]

theorem scaledFirst {b : ℝ} (hb : 0 < b) :
    |b * (b * (1 - coeff b 1) - 3/2)| ≤ 28 := by
  have h := ladder hb
  have a := h.step 0
  have c := h.step 1
  have l := h.lower 0
  push_cast at a c l
  have z := vacuum b
  have j := mul_le_mul_of_nonneg_left (h.first) hb.le
  have v := mul_le_mul_of_nonneg_left (h.bound 1) hb.le
  have u := h.bound 1
  have aa := congrArg (fun t : ℝ => b * t) a
  have cc := congrArg (fun t : ℝ => b * t) c
  unfold coeff
  rw [abs_le]
  constructor
  · field_simp
    linarith only [j, l, u, z]
  · field_simp
    linarith only [fourth hb, aa, cc, a, v, u]

/-- The unit round three-sphere convention, with generator one half the Laplacian. -/
def energy (n : ℕ) : ℝ := (n:ℝ) * (n+2:ℝ) / 2

theorem exactStep {b : ℝ} (hb : 0 < b) (n : ℕ) :
    b * (1 - coeff b (n+2)) =
      b * (1 - coeff b n) + 2 * (n+2:ℝ) * coeff b (n+1) := by
  unfold coeff
  have z := vacuum b
  field_simp
  linarith only [(ladder hb).step n]

theorem energyStep (n : ℕ) :
    energy (n+2) = energy n + 2 * (n+2:ℝ) := by
  unfold energy
  push_cast
  ring

theorem rough {b : ℝ} (hb : 0 < b) (n : ℕ) :
    b * (1 - coeff b n) ≤ energy n + 5/2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [coeffVacuum, energy]
  | one =>
    have d := (ladder hb).lower 0
    push_cast at d
    unfold coeff energy
    push_cast
    have z := vacuum b
    field_simp
    linarith only [d, (ladder hb).bound 1]
  | more n ih _ =>
    rw [exactStep hb, energyStep]
    have t := coeffDecreasing hb (Nat.zero_le (n+1))
    rw [coeffVacuum] at t
    linarith only [ih, mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2 * (n+2:ℝ))]

/-- Uniform over b and the spin. The bound is informative also on growing spin windows. -/
theorem scaledAll {b : ℝ} (hb : 0 < b) (n : ℕ) :
    |b * (1 - coeff b n) - energy n| ≤ (28 + (energy n)^2) / b := by
  rw [le_div_iff₀ hb, mul_comm]
  rw [show b * |b * (1 - coeff b n) - energy n| = |b * (b * (1 - coeff b n) - energy n)| by
    rw [abs_mul, abs_of_pos hb]]
  induction n using Nat.twoStepInduction with
  | zero => norm_num [coeffVacuum, energy]
  | one =>
    have a : energy 1 = 3/2 := by norm_num [energy]
    rw [a]
    exact (scaledFirst hb).trans (le_add_of_nonneg_right (sq_nonneg _))
  | more n ih _ =>
    have u := rough hb (n+1)
    have v := coeffDecreasing hb (Nat.zero_le (n+1))
    rw [coeffVacuum] at v
    have t : energy (n+1) + 5/2 ≤ energy n + energy (n+2) := by
      unfold energy
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have s : 0 ≤ (energy (n+2))^2 - (energy n)^2 := by
      rw [energyStep]
      have a : 0 ≤ energy n := by unfold energy; positivity
      exact sub_nonneg.mpr (pow_le_pow_left₀ a (le_add_of_nonneg_right (by positivity)) _)
    have m := mul_le_mul_of_nonneg_left (u.trans t) (by positivity : 0 ≤ 2*(n+2:ℝ))
    rw [energyStep] at m s ⊢
    rw [exactStep hb]
    rw [abs_le] at ih ⊢
    constructor
    · linarith only [ih.1, m]
    · linarith only [ih.2, s, mul_le_mul_of_nonneg_left v
        (by positivity : 0 ≤ b * (2*(n+2:ℝ)))]

theorem scaledLimit (n : ℕ) :
    Tendsto (fun b : ℝ => b * (1 - coeff b n)) atTop (𝓝 (energy n)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop ((28 + energy n ^ 2) / ε)]
    with b hb h
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (scaledAll hb n)
  rw [div_lt_iff₀ hb]
  rw [mul_comm]
  exact (div_lt_iff₀ hε).mp h

end WilsonGln

#print axioms WilsonGln.scaledAll
#print axioms WilsonGln.scaledLimit

