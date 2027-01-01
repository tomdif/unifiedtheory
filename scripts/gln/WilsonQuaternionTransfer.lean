import WilsonPowerMoments
import WilsonSpinRecurrence
import GaussianModel.QuaternionForms.Position.UnitQuaternions.Casimir

/-!
Use the character theory of constantterm/gln at commit 9924a353b78b2920c20fdf585ae0e302d6206451.
No modified gln declarations. The integration measure is Haar probability.
-/

noncomputable section
namespace WilsonGln
open QuaternionForms MeasureTheory Quaternion Filter Topology

/-- Insert a polynomial and test against a translated character. -/
def poly (k m n : ℕ) (p : S3) :=
  ∫ q : S3, (q.1.re ^ k * spinChar m q) * spinChar n (p * q) ∂haarOn ⊤

theorem poly_zero (m n : ℕ) (p : S3) :
    poly 0 m n p = if n = m then spinChar m p / (m+1:ℝ) else 0 := by
  simpa only [poly, pow_zero, one_mul, mul_comm] using integral_spinChar_conv n m p

theorem poly_first (k n : ℕ) (p : S3) :
    poly (k+1) 0 n p = (2:ℝ)⁻¹ * poly k 1 n p := by
  unfold poly
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  beta_reduce
  rw [spinChar_zero, spinChar_one, pow_succ]
  ring

theorem poly_step (k m n : ℕ) (p : S3) :
    poly (k+1) (m+1) n p = (2:ℝ)⁻¹ * (poly k m n p + poly k (m+2) n p) := by
  unfold poly
  rw [← integral_add integrable_haarOn integrable_haarOn, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  beta_reduce
  rw [spinChar_add_two, pow_succ]
  ring

theorem poly_translate (k m n : ℕ) (p : S3) :
    poly k m n p = spinChar n p * (poly k m n 1 / (n+1 : ℝ)) := by
  induction k generalizing m with
  | zero =>
    rw [poly_zero, poly_zero]
    split
    · subst m
      rw [spinChar_at_one, div_self (by positivity)]
      ring
    · ring
  | succ k ih =>
    cases m with
    | zero =>
      rw [poly_first, poly_first k n 1, ih 1]
      ring
    | succ m =>
      rw [poly_step, poly_step k m n 1, ih m, ih (m+2)]
      ring

def mu (k n : ℕ) := poly k 0 n 1 / (n+1:ℝ)

theorem raw (k n : ℕ) : (n+1:ℝ) * mu k n =
    ∫ q : S3, q.1.re ^ k * spinChar n q ∂haarOn ⊤ := by
  unfold mu
  rw [mul_div_cancel₀ _ (by positivity : (n+1:ℝ) ≠ 0)]
  simp [poly]

theorem radial : Moments mu where
  base n := by
    rw [mu, poly_zero]
    split
    · subst n; norm_num
    · simp
  first k := by
    have j := raw k 1
    have u := raw (k+1) 0
    have t : (∫ q : S3, q.1.re ^ k * spinChar 1 q ∂haarOn ⊤) =
        2 * (∫ q : S3, q.1.re ^ (k+1) * spinChar 0 q ∂haarOn ⊤) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      beta_reduce
      rw [spinChar_one, spinChar_zero, pow_succ]
      ring
    rw [← j, ← u] at t
    push_cast at t
    linarith only [t]
  split k n := by
    have a := raw (k+1) (n+1)
    have z := raw k (n+2)
    have t : 2 * (∫ q : S3, q.1.re ^ (k+1) * spinChar (n+1) q ∂haarOn ⊤) =
        (∫ q : S3, q.1.re ^ k * spinChar n q ∂haarOn ⊤) +
        (∫ q : S3, q.1.re ^ k * spinChar (n+2) q ∂haarOn ⊤) := by
      rw [← integral_add integrable_haarOn integrable_haarOn, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      beta_reduce
      rw [spinChar_add_two, pow_succ]
      ring
    rw [← a, ← z, ← raw] at t
    push_cast at t
    linarith only [t]

/-- The unnormalised single-link transfer applied to an arbitrary real test. -/
def link (b : ℝ) (f : S3 → ℝ) (p : S3) :=
  ∫ q : S3, Real.exp (b * q.1.re) * f (p * q) ∂haarOn ⊤

def weight (b : ℝ) (n : ℕ) := link b (spinChar n) 1 / (n+1:ℝ)

theorem exp_series (t : ℝ) :
    HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ)) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

theorem link_series (b : ℝ) (n : ℕ) (p : S3) :
    HasSum (fun k : ℕ => b ^ k / (k.factorial : ℝ) * poly k 0 n p)
      (link b (spinChar n) p) := by
  simp only [poly, link, spinChar_zero, mul_one, ← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence
    (fun k (_ : S3) => |b| ^ k / (k.factorial : ℝ) * (n+1:ℝ)) (fun k => by fun_prop)
    (fun k => ae_of_all _ fun q => ?_)
    (ae_of_all _ fun _ => (exp_series |b|).summable.mul_right _) ?_
    (ae_of_all _ fun q => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_mul, abs_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (Spin.abs_re_le q)) (abs_spinChar_le n _)
      (abs_nonneg _) zero_le_one).trans (one_mul _).le
  · exact integrable_const _
  · refine ((exp_series (b * q.1.re)).mul_right (spinChar n (p*q))).congr_fun ?_
    intro k
    rw [mul_pow]
    ring

theorem weights_series (b : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ => b ^ k / (k.factorial : ℝ) * mu k n) (weight b n) := by
  refine ((link_series b n 1).div_const (n+1:ℝ)).congr_fun ?_
  intro k
  rw [mu]
  ring

theorem eigen (b : ℝ) (n : ℕ) (p : S3) :
    link b (spinChar n) p = spinChar n p * weight b n := by
  refine (link_series b n p).unique (((weights_series b n).mul_left (spinChar n p)).congr_fun ?_)
  intro k
  rw [poly_translate, mu]
  ring

theorem vacuum (b : ℝ) : 0 < weight b 0 := by
  have r : (∫ _q : S3, Real.exp (-|b|) ∂haarOn ⊤) ≤
      (∫ q : S3, Real.exp (b * q.1.re) ∂haarOn ⊤) := by
    apply integral_mono (integrable_const _) integrable_haarOn
    intro q
    apply Real.exp_le_exp.mpr
    apply le_trans _ (neg_abs_le _)
    rw [abs_mul]
    exact neg_le_neg (mul_le_of_le_one_right (abs_nonneg _) (Spin.abs_re_le q))
  simp [weight, link]
  simp only [integral_const, probReal_univ, one_smul] at r
  exact (Real.exp_pos _).trans_le r

theorem raw_weight (b : ℝ) (n : ℕ) :
    (n+1:ℝ) * weight b n =
      ∫ q : S3, Real.exp (b * q.1.re) * spinChar n q ∂haarOn ⊤ := by
  rw [weight, mul_div_cancel₀ _ (by positivity : (n+1:ℝ) ≠ 0)]
  simp [link]

theorem square (b : ℝ) : 0 ≤ 5 * weight b 0 - 8 * weight b 1 + 3 * weight b 2 := by
  have r : 0 ≤ (5:ℝ) * (∫ q : S3, Real.exp (b * q.1.re) * spinChar 0 q ∂haarOn ⊤) -
      4 * (∫ q : S3, Real.exp (b * q.1.re) * spinChar 1 q ∂haarOn ⊤) +
      (∫ q : S3, Real.exp (b * q.1.re) * spinChar 2 q ∂haarOn ⊤) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub integrable_haarOn integrable_haarOn,
      ← integral_add integrable_haarOn integrable_haarOn]
    apply integral_nonneg
    intro q
    dsimp only [Pi.zero_apply]
    have e : spinChar 2 q = 2*q.1.re*spinChar 1 q - spinChar 0 q := spinChar_add_two 0 q
    rw [e, spinChar_zero, spinChar_one]
    exact le_of_le_of_eq (mul_nonneg (Real.exp_pos (b * q.1.re)).le
      (sq_nonneg (2 - 2 * q.1.re))) (by ring)
  rw [← raw_weight, ← raw_weight, ← raw_weight] at r
  push_cast at r
  linarith only [r]

theorem ladder {b : ℝ} (hb : 0 < b) : Ladder b (weight b) where
  pos := hb
  nonneg := radial.seriesNonneg hb.le (weights_series b)
  first := by
    have e := radial.seriesStep (weights_series b) 0
    push_cast at e
    linarith only [mul_nonneg hb.le (square b), e]
  step := radial.seriesStep (weights_series b)

def coeff (b : ℝ) (n : ℕ) := weight b n / weight b 0

def transfer (b : ℝ) (f : S3 → ℝ) (p : S3) := link b f p / weight b 0

theorem normalizedEigen (b : ℝ) (n : ℕ) (p : S3) :
    transfer b (spinChar n) p = coeff b n * spinChar n p := by
  rw [transfer, eigen, coeff]
  ring

theorem coeffAtZero (n : ℕ) : coeff 0 n = if n = 0 then 1 else 0 := by
  cases n <;> simp [coeff, weight, link, integral_spinChar]

theorem coeffVacuum (b : ℝ) : coeff b 0 = 1 := div_self (vacuum b).ne'

theorem coeffPositive {b : ℝ} (hb : 0 < b) (n : ℕ) : 0 < coeff b n :=
  div_pos ((ladder hb).positive (vacuum b) n) (vacuum b)

theorem coeffDecreasing {b : ℝ} (hb : 0 < b) : Antitone (coeff b) := by
  apply antitone_nat_of_succ_le
  intro n
  exact div_le_div_of_nonneg_right ((ladder hb).mono n) (vacuum b).le

theorem coeffGeometric {b : ℝ} (hb : 0 < b) (n : ℕ) : coeff b n ≤ coeff b 1 ^ n :=
  (div_le_iff₀ (vacuum b)).mpr ((ladder hb).geometric (vacuum b) n)

theorem coeffRatio {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (b + (n:ℝ) + 1) * coeff b (n+1) ≤ b * coeff b n := by
  unfold coeff
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((ladder hb).ratio n) (vacuum b).le

theorem factorialStep {b : ℝ} (hb : 0 < b) (n : ℕ) :
    2 * (n+2 : ℝ) * coeff b (n+1) ≤ b * coeff b n := by
  unfold coeff
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((ladder hb).factorialStep n) (vacuum b).le

/-- Two-sided control of the normalized first-spin deficit. -/
theorem fundamentalGap {b : ℝ} (hb : 0 < b) :
    3 / (2*b+3) ≤ 1 - coeff b 1 ∧ 1 - coeff b 1 ≤ 4 / (b+4) := by
  have z := vacuum b
  have l := (ladder hb).lower 0
  push_cast at l
  unfold coeff
  constructor
  · field_simp
    linarith only [(ladder hb).first]
  · field_simp
    linarith only [l]

theorem allSpins {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    0 < coeff b n ∧ coeff b n ≤ coeff b 1 ∧ coeff b 1 < 1 := by
  refine ⟨coeffPositive hb _, coeffDecreasing hb hn, ?_⟩
  have r := lt_of_lt_of_le (by positivity : (0:ℝ) < 3 / (2 * b + 3)) (fundamentalGap hb).1
  exact sub_pos.mp r

end WilsonGln

#print axioms WilsonGln.normalizedEigen
#print axioms WilsonGln.coeffAtZero
#print axioms WilsonGln.coeffGeometric
#print axioms WilsonGln.coeffRatio
#print axioms WilsonGln.factorialStep
#print axioms WilsonGln.fundamentalGap
#print axioms WilsonGln.allSpins

