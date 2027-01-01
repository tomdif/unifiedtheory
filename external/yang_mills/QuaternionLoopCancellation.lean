import QuaternionWeightedMean

/- Noncommutative covariance cancellation for four averaged unit quaternions.
The shared-sample loop is averaged before its norm is taken. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalQuaternionLoopCancellation
open ExternalQuaternionWeightedMean
open scoped Quaternion RealInnerProductSpace
variable {ι : Type*} [Fintype ι]

theorem mean_add (w : ι → ℝ) (Y Z : ι → ℍ) :
    mean w (fun i => Y i+Z i)=mean w Y+mean w Z := by simp [mean,smul_add,Finset.sum_add_distrib]
theorem mean_sub (w : ι → ℝ) (Y Z : ι → ℍ) :
    mean w (fun i => Y i-Z i)=mean w Y-mean w Z := by simp [mean,smul_sub,Finset.sum_sub_distrib]
theorem mean_const (w : ι → ℝ) (hm : ∑ i,w i=1) (z : ℍ) :
    mean w (fun _ => z)=z := by simp only [mean,← Finset.sum_smul,hm,one_smul]
theorem mean_mul_const (w : ι → ℝ) (Y : ι → ℍ) (z : ℍ) :
    mean w (fun i => Y i*z)=mean w Y*z := by
  unfold mean
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact (smul_mul_assoc (w i) (Y i) z).symm
theorem mean_const_mul (w : ι → ℝ) (Y : ι → ℍ) (z : ℍ) :
    mean w (fun i => z*Y i)=z*mean w Y := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (Algebra.mul_smul_comm (w i) z (Y i)).symm

theorem mean_star (w : ι → ℝ) (Y : ι → ℍ) : mean w (fun i => star (Y i))=star (mean w Y) := by
  simp [mean,star_sum]

theorem variance_star (w : ι → ℝ) (Y : ι → ℍ) :
    variance w (fun i => star (Y i))=variance w Y := by
  simp only [variance,mean_star,← star_sub,norm_star]

theorem norm_mean_le (w : ι → ℝ) (hw : ∀ i,0 ≤ w i) (Y : ι → ℍ) :
    ‖mean w Y‖ ≤ ∑ i,w i*‖Y i‖ := by
  calc
    _ ≤ ∑ i,‖w i • Y i‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw _)]

theorem norm_mul_le_one (a b : ℍ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ ha (norm_nonneg b) hb

theorem mean_pair_sandwich (w : ι → ℝ) (hw : ∀ i,0 ≤ w i)
    (Y Z A B C : ι → ℍ) (hA : ∀ i,‖A i‖ ≤ 1) (hB : ∀ i,‖B i‖ ≤ 1)
    (hC : ∀ i,‖C i‖ ≤ 1) :
    ‖mean w (fun i => A i*(Y i-mean w Y)*B i*(Z i-mean w Z)*C i)‖ ≤
      (variance w Y+variance w Z)/2 := by
  have hp (i : ι) : ‖A i*(Y i-mean w Y)*B i*(Z i-mean w Z)*C i‖ ≤
      (‖Y i-mean w Y‖^2+‖Z i-mean w Z‖^2)/2 := by
    calc
      _ = ‖A i‖*‖Y i-mean w Y‖*‖B i‖*‖Z i-mean w Z‖*‖C i‖ := by simp only [norm_mul]
      _ ≤ 1*‖Y i-mean w Y‖*1*‖Z i-mean w Z‖*1 := by gcongr <;> first | exact hA i | exact hB i | exact hC i
      _ ≤ _ := by nlinarith [sq_nonneg (‖Y i-mean w Y‖-‖Z i-mean w Z‖)]
  refine (norm_mean_le w hw _).trans ?_
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hp i) (hw i))
  apply hs.trans_eq
  simp only [variance,← mul_div_assoc,mul_add]
  rw [← Finset.sum_div,Finset.sum_add_distrib]

theorem mean_four_difference (w : ι → ℝ) (hm : ∑ i,w i=1) (a b c d : ι → ℍ) :
    mean w (fun i => a i*b i*c i*d i)-mean w a*mean w b*mean w c*mean w d =
      mean w (fun i => (a i-mean w a)*(b i-mean w b)*c i*d i)+
      mean w (fun i => (a i-mean w a)*mean w b*(c i-mean w c)*d i)+
      mean w (fun i => (a i-mean w a)*mean w b*mean w c*(d i-mean w d))+
      mean w (fun i => mean w a*(b i-mean w b)*(c i-mean w c)*d i)+
      mean w (fun i => mean w a*(b i-mean w b)*mean w c*(d i-mean w d))+
      mean w (fun i => mean w a*mean w b*(c i-mean w c)*(d i-mean w d)) := by
  simp only [sub_mul,mul_sub,mean_sub,mean_mul_const,mean_const_mul,mean_const w hm]
  noncomm_ring

theorem norm_add_six (a b c d e f : ℍ) :
    ‖a+b+c+d+e+f‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖+‖e‖+‖f‖ := by
  have h1 := norm_add_le a b
  have h2 := norm_add_le (a+b) c
  have h3 := norm_add_le (a+b+c) d
  have h4 := norm_add_le (a+b+c+d) e
  have h5 := norm_add_le (a+b+c+d+e) f
  linarith

theorem mean_four_bound (w : ι → ℝ) (hw : ∀ i,0 ≤ w i) (hm : ∑ i,w i=1)
    (a b c d : ι → ℍ) (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (hc : ∀ i,‖c i‖ ≤ 1) (hd : ∀ i,‖d i‖ ≤ 1) :
    ‖mean w (fun i => a i*b i*c i*d i)-mean w a*mean w b*mean w c*mean w d‖ ≤
      (3/2 : ℝ)*(variance w a+variance w b+variance w c+variance w d) := by
  have hma := mean_norm_le_one w hw hm a ha
  have hmb := mean_norm_le_one w hw hm b hb
  have hmc := mean_norm_le_one w hw hm c hc
  have h1 := mean_pair_sandwich w hw a b (fun _ => 1) (fun _ => 1) (fun i => c i*d i)
    (fun _ => le_of_eq (norm_one : ‖(1 : ℍ)‖=1)) (fun _ => le_of_eq norm_one)
    (fun i => norm_mul_le_one _ _ (hc i) (hd i))
  have h2 := mean_pair_sandwich w hw a c (fun _ => 1) (fun _ => mean w b) d
    (fun _ => le_of_eq norm_one) (fun _ => hmb) hd
  have h3 := mean_pair_sandwich w hw a d (fun _ => 1) (fun _ => mean w b*mean w c) (fun _ => 1)
    (fun _ => le_of_eq norm_one) (fun _ => norm_mul_le_one _ _ hmb hmc) (fun _ => le_of_eq norm_one)
  have h4 := mean_pair_sandwich w hw b c (fun _ => mean w a) (fun _ => 1) d
    (fun _ => hma) (fun _ => le_of_eq norm_one) hd
  have h5 := mean_pair_sandwich w hw b d (fun _ => mean w a) (fun _ => mean w c) (fun _ => 1)
    (fun _ => hma) (fun _ => hmc) (fun _ => le_of_eq norm_one)
  have h6 := mean_pair_sandwich w hw c d (fun _ => mean w a*mean w b) (fun _ => 1) (fun _ => 1)
    (fun _ => norm_mul_le_one _ _ hma hmb) (fun _ => le_of_eq norm_one) (fun _ => le_of_eq norm_one)
  simp only [one_mul,mul_one,← mul_assoc] at h1 h2 h3 h4 h5 h6
  rw [mean_four_difference w hm]
  have ht := norm_add_six
    (mean w (fun i => (a i-mean w a)*(b i-mean w b)*c i*d i))
    (mean w (fun i => (a i-mean w a)*mean w b*(c i-mean w c)*d i))
    (mean w (fun i => (a i-mean w a)*mean w b*mean w c*(d i-mean w d)))
    (mean w (fun i => mean w a*(b i-mean w b)*(c i-mean w c)*d i))
    (mean w (fun i => mean w a*(b i-mean w b)*mean w c*(d i-mean w d)))
    (mean w (fun i => mean w a*mean w b*(c i-mean w c)*(d i-mean w d)))
  linarith

theorem product_distance (a b c d : ℍ) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖a*b-c*d‖ ≤ ‖a-c‖+‖b-d‖ := by
  calc
    _ = ‖(a-c)*b+c*(b-d)‖ := by congr 1; noncomm_ring
    _ ≤ ‖(a-c)*b‖+‖c*(b-d)‖ := norm_add_le _ _
    _ ≤ ‖a-c‖*1+1*‖b-d‖ := by simp only [norm_mul]; gcongr
    _ = _ := by ring

theorem four_product_distance (a b c d p q r s : ℍ)
    (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hr : ‖r‖ ≤ 1) :
    ‖a*b*c*d-p*q*r*s‖ ≤ ‖a-p‖+‖b-q‖+‖c-r‖+‖d-s‖ := by
  have h1 := product_distance (a*b) (c*d) (p*q) (r*s)
    (norm_mul_le_one _ _ hc hd) (norm_mul_le_one _ _ hp hq)
  have h2 := product_distance a b p q hb hp
  have h3 := product_distance c d r s hd hr
  simp only [← mul_assoc] at h1
  linarith

theorem normalized_loop_bound (w : ι → ℝ) (hw : ∀ i,0 ≤ w i) (hm : ∑ i,w i=1)
    (a b c d : ι → ℍ) (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (hc : ∀ i,‖c i‖ ≤ 1) (hd : ∀ i,‖d i‖ ≤ 1)
    (p q r s : ℍ) (hp : ‖p‖=1) (hq : ‖q‖=1) (hr : ‖r‖=1)
    (hpa : ‖mean w a-p‖ ≤ variance w a) (hqb : ‖mean w b-q‖ ≤ variance w b)
    (hrc : ‖mean w c-r‖ ≤ variance w c) (hsd : ‖mean w d-s‖ ≤ variance w d) :
    ‖p*q*r*s-1‖^2 ≤ 2*‖mean w (fun i => a i*b i*c i*d i)-1‖^2+
      50*(variance w a^2+variance w b^2+variance w c^2+variance w d^2) := by
  let A := mean w (fun i => a i*b i*c i*d i)
  let M := mean w a*mean w b*mean w c*mean w d
  have h1 := mean_four_bound w hw hm a b c d ha hb hc hd
  have h2 := four_product_distance (mean w a) (mean w b) (mean w c) (mean w d) p q r s
    (mean_norm_le_one w hw hm b hb) (mean_norm_le_one w hw hm c hc)
    (mean_norm_le_one w hw hm d hd) hp.le hq.le hr.le
  have h3 : ‖p*q*r*s-1‖ ≤ ‖A-1‖+(5/2 : ℝ)*(variance w a+variance w b+variance w c+variance w d) := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (p*q*r*s) M 1
    have hu := norm_sub_le_norm_sub_add_norm_sub M A 1
    rw [norm_sub_rev (p*q*r*s) M] at ht
    rw [norm_sub_rev M A] at hu
    dsimp only [A,M] at *
    linarith
  have hB : 0 ≤ variance w a+variance w b+variance w c+variance w d := by
    have := variance_nonneg w hw a
    have := variance_nonneg w hw b
    have := variance_nonneg w hw c
    have := variance_nonneg w hw d
    linarith
  have hs : (variance w a+variance w b+variance w c+variance w d)^2 ≤
      4*(variance w a^2+variance w b^2+variance w c^2+variance w d^2) := by
    nlinarith [sq_nonneg (variance w a-variance w b),sq_nonneg (variance w a-variance w c),
      sq_nonneg (variance w a-variance w d),sq_nonneg (variance w b-variance w c),
      sq_nonneg (variance w b-variance w d),sq_nonneg (variance w c-variance w d)]
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖A-1‖+(5/2 : ℝ)*
    (variance w a+variance w b+variance w c+variance w d))).mpr h3
  dsimp only [A] at hsq
  nlinarith [sq_nonneg (‖mean w (fun i => a i*b i*c i*d i)-1‖-(5/2 : ℝ)*
    (variance w a+variance w b+variance w c+variance w d))]

end UnifiedTheory.Clay.YangMills.ExternalQuaternionLoopCancellation
