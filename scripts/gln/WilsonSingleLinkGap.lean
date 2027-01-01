import WilsonQuaternionTransfer

/-!
Sharp single-link quadratic form on arbitrary continuous real functions.
Only the group structure and character identities come from gln.
-/

noncomputable section
namespace WilsonGln
open QuaternionForms MeasureTheory Quaternion Set Filter Topology Function

local notation "σ" => haarOn ⊤

theorem switch {F : S3 → S3 → ℝ} (h : Continuous F.uncurry) :
    (∫ p, ∫ q, F p q ∂σ ∂σ) = ∫ q, ∫ p, F p q ∂σ ∂σ :=
  integral_integral_swap_of_hasCompactSupport h (.of_compactSpace _)

theorem contInt {F : S3 → S3 → ℝ} (h : Continuous F.uncurry) :
    Continuous (fun p => ∫ q, F p q ∂σ) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := σ) h isCompact_univ

def conv (k f : S3 → ℝ) (p : S3) := ∫ q, k (p⁻¹ * q) * f q ∂σ

@[fun_prop] theorem contConv {k f : S3 → ℝ} (ck : Continuous k) (cf : Continuous f) :
    Continuous (conv k f) := by
  unfold conv
  apply contInt
  unfold uncurry
  fun_prop

theorem convShift (k f : S3 → ℝ) (p : S3) :
    conv k f p = ∫ q, k q * f (p*q) ∂σ := by
  unfold conv
  rw [← integral_mul_left_eq_self _ p]
  simp

theorem adjoint {k f g : S3 → ℝ} (ck : Continuous k) (sym : ∀ q, k q⁻¹ = k q)
    (cf : Continuous f) (cg : Continuous g) :
    (∫ p, f p * conv k g p ∂σ) = ∫ q, conv k f q * g q ∂σ := by
  unfold conv
  simp only [← integral_const_mul, ← integral_mul_const]
  rw [switch (by unfold uncurry; fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  beta_reduce
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  beta_reduce
  have s := sym (p⁻¹ * q)
  rw [mul_inv_rev, inv_inv] at s
  rw [s]
  ring

theorem charSquare {f : S3 → ℝ} (cf : Continuous f) (n : ℕ) (p : S3) :
    conv (spinChar n) (conv (spinChar n) f) p = (n+1 : ℝ)⁻¹ * conv (spinChar n) f p := by
  unfold conv
  simp only [← integral_const_mul]
  rw [switch (by unfold uncurry; fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  beta_reduce
  rw [← integral_mul_left_eq_self _ r]
  simp only [← mul_assoc, mul_inv_rev, inv_mul_cancel_right, spinChar_inv]
  rw [integral_mul_const, integral_spinChar_conv]
  simp only [ite_true, div_eq_mul_inv]
  ring

theorem positiveChar {f : S3 → ℝ} (cf : Continuous f) (n : ℕ) :
    0 ≤ ∫ p, f p * conv (spinChar n) f p ∂σ := by
  have e := adjoint (continuous_spinChar n) (spinChar_inv n) cf (contConv (continuous_spinChar n) cf)
  simp only [charSquare cf, mul_left_comm _ ((n+1:ℝ)⁻¹), integral_const_mul] at e
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (n+1 : ℝ)⁻¹)
  rw [e]
  exact integral_nonneg fun _ => mul_self_nonneg _

/-- The right-shift autocorrelation. -/
def corr (f : S3 → ℝ) (q : S3) := ∫ p, f p * f (p * q) ∂σ

@[fun_prop] theorem contCorr {f : S3 → ℝ} (cf : Continuous f) : Continuous (corr f) := by
  unfold corr
  apply contInt
  unfold uncurry
  fun_prop

theorem corrTest {k f : S3 → ℝ} (ck : Continuous k) (cf : Continuous f) :
    (∫ q, k q * corr f q ∂σ) = ∫ p, f p * conv k f p ∂σ := by
  simp only [convShift, corr, ← integral_const_mul]
  rw [switch (by unfold uncurry; fun_prop)]
  simp only [mul_left_comm (k _) (f _)]

theorem corrPositive {f : S3 → ℝ} (cf : Continuous f) (n : ℕ) :
    0 ≤ ∫ q, spinChar n q * corr f q ∂σ := by
  rw [corrTest (continuous_spinChar n) cf]
  exact positiveChar cf n

theorem corrZero {f : S3 → ℝ} (cf : Continuous f) (mf : (∫ q, f q ∂σ) = 0) :
    (∫ q, spinChar 0 q * corr f q ∂σ) = 0 := by
  rw [corrTest (continuous_spinChar 0) cf]
  simp [conv, mf]

/-- Positivity of all central Fourier tests forces a nonnegative value at the identity. -/
theorem atIdentity {Y : S3 → ℝ} (cy : Continuous Y)
    (hy : ∀ n, 0 ≤ ∫ q, spinChar n q * Y q ∂σ) : 0 ≤ Y 1 := by
  have pos (k n : ℕ) : 0 ≤ ∫ q, spinChar n q * ((1 + q.1.re)^k * Y q) ∂σ := by
    induction k generalizing n with
    | zero => simpa using hy n
    | succ k ih =>
      have step (a b c : ℕ) {t : ℝ} (ht : 0 ≤ t) :
          0 ≤ ∫ q, (spinChar a q + (2:ℝ)⁻¹ * spinChar b q + t * spinChar c q) *
            ((1 + q.1.re)^k * Y q) ∂σ := by
        simp only [add_mul, mul_assoc]
        rw [integral_add integrable_haarOn integrable_haarOn,
          integral_add integrable_haarOn integrable_haarOn, integral_const_mul, integral_const_mul]
        exact add_nonneg (add_nonneg (ih _) (mul_nonneg (by norm_num) (ih _)))
          (mul_nonneg ht (ih _))
      cases n with
      | zero =>
        refine le_of_le_of_eq (step 0 1 0 le_rfl) ?_
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        beta_reduce
        rw [spinChar_zero, spinChar_one, pow_succ]
        ring
      | succ n =>
        refine le_of_le_of_eq (step (n+1) (n+2) n (by norm_num : (0:ℝ) ≤ 2⁻¹)) ?_
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        beta_reduce
        rw [spinChar_add_two, pow_succ]
        ring
  have hq (q : S3) : 0 ≤ 1 + q.1.re := by linarith [(abs_le.mp (Spin.abs_re_le q)).1]
  have peak := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := σ) (c := fun q : S3 => 1 + q.1.re) (x₀ := 1) isCompact_univ
    (by fun_prop) (fun q _ ne => by
      simpa using (GaussianFoundations.Lie.S3.re_le q).lt_of_ne
        (mt GaussianFoundations.Lie.S3.re_eq_one.mp ne))
    (fun q _ => hq q) (by simp) (by simp) cy.continuousOn
  refine ge_of_tendsto peak (Eventually.of_forall fun k => ?_)
  simp only [Measure.restrict_univ, smul_eq_mul]
  apply mul_nonneg (inv_nonneg.mpr (integral_nonneg fun q => pow_nonneg (hq q) _))
  simpa only [spinChar_zero, one_mul] using pos k 0

def kernel (b : ℝ) (q : S3) := Real.exp (b * q.1.re)

@[fun_prop] theorem contKernel (b : ℝ) : Continuous (kernel b) := by unfold kernel; fun_prop

theorem kernelInv (b : ℝ) (q : S3) : kernel b q⁻¹ = kernel b q := by
  have t := spinChar_inv 1 q
  rw [spinChar_one, spinChar_one] at t
  have r : (q⁻¹).1.re = q.1.re := by linarith only [t]
  unfold kernel
  rw [r]

theorem convKernel (b : ℝ) (f : S3 → ℝ) (q : S3) :
    conv (kernel b) f q = link b f q := convShift _ _ _

theorem transform (b : ℝ) {Y : S3 → ℝ} (cy : Continuous Y) (n : ℕ) :
    (∫ q, spinChar n q * conv (kernel b) Y q ∂σ) =
      weight b n * (∫ q, spinChar n q * Y q ∂σ) := by
  rw [adjoint (contKernel b) (kernelInv b) (continuous_spinChar n) cy, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  beta_reduce
  rw [convKernel, eigen]
  ring

theorem atCorr {f : S3 → ℝ} (cf : Continuous f) (b : ℝ) :
    conv (kernel b) (corr f) 1 = ∫ q, f q * link b f q ∂σ := by
  rw [convShift]
  simp only [one_mul, corrTest (contKernel b) cf, convKernel]

theorem linkPositive {b : ℝ} (hb : 0 < b) {f : S3 → ℝ} (cf : Continuous f) :
    0 ≤ ∫ q, f q * link b f q ∂σ := by
  rw [← atCorr cf]
  apply atIdentity (by fun_prop)
  intro n
  rw [transform b (contCorr cf)]
  exact mul_nonneg ((ladder hb).nonneg _) (corrPositive cf n)

/-- Also handles tests missing any prescribed initial segment of spins. -/
theorem linkUpper {b : ℝ} (hb : 0 < b) {f : S3 → ℝ} (cf : Continuous f) (N : ℕ)
    (cut : ∀ n < N, (∫ q, spinChar n q * corr f q ∂σ) = 0) :
    (∫ q, f q * link b f q ∂σ) ≤ weight b N * (∫ q, f q ^ 2 ∂σ) := by
  have h : 0 ≤ weight b N * corr f 1 - conv (kernel b) (corr f) 1 := by
    apply atIdentity (Y := fun q => weight b N * corr f q - conv (kernel b) (corr f) q)
      (by fun_prop)
    intro n
    simp only [mul_sub, mul_left_comm (spinChar n _) (weight b N)]
    rw [integral_sub integrable_haarOn integrable_haarOn, integral_const_mul,
      transform b (contCorr cf), ← sub_mul]
    obtain k | k := lt_or_ge n N
    · simp [cut n k]
    · have a : Antitone (weight b) := antitone_nat_of_succ_le (ladder hb).mono
      exact mul_nonneg (sub_nonneg.mpr (a k)) (corrPositive cf n)
  rw [atCorr cf] at h
  simpa only [corr, mul_one, sq] using sub_nonneg.mp h

theorem quadraticGap {b : ℝ} (hb : 0 < b) {f : S3 → ℝ} (cf : Continuous f)
    (mf : (∫ q, f q ∂σ) = 0) :
    0 ≤ (∫ q, f q * transfer b f q ∂σ) ∧
    (∫ q, f q * transfer b f q ∂σ) ≤ coeff b 1 * (∫ q, f q ^ 2 ∂σ) := by
  have h := linkUpper hb cf 1 (fun n hn => by
    have j := Nat.lt_one_iff.mp hn
    rw [j]
    exact corrZero cf mf)
  simp only [transfer, coeff, ← mul_div_assoc, integral_div, div_mul_eq_mul_div]
  exact ⟨div_nonneg (linkPositive hb cf) (vacuum b).le, div_le_div_of_nonneg_right h (vacuum b).le⟩

theorem attained (b : ℝ) :
    Continuous (spinChar 1) ∧ (∫ q, spinChar 1 q ∂σ) = 0 ∧
    (∫ q, spinChar 1 q ^ 2 ∂σ) = 1 ∧
    (∫ q, spinChar 1 q * transfer b (spinChar 1) q ∂σ) = coeff b 1 := by
  refine ⟨continuous_spinChar _, by rw [integral_spinChar]; simp, ?_, ?_⟩
  · simp only [sq, integral_spinChar_mul, ite_true]
  · simp only [normalizedEigen, mul_left_comm (spinChar 1 _) (coeff b 1), integral_const_mul,
      integral_spinChar_mul]
    simp

end WilsonGln

#print axioms WilsonGln.linkUpper
#print axioms WilsonGln.quadraticGap
#print axioms WilsonGln.attained

