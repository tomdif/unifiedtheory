import PredictionLoopRemainder

/- Exact algebra for degree-two Taylor coefficients at the identity.
These identities eliminate second frame coefficients and retain the
original finite sampling covariance. They do not prove differentiability,
a uniform Taylor remainder, or a moment estimate for the actual law. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalPredictionQuadraticJet
open ExternalQuaternionWeightedMean ExternalQuaternionLoopCancellation
open scoped Quaternion RealInnerProductSpace

@[ext] structure Jet where
  linear : ℍ
  quadratic : ℍ

def mul (a b : Jet) : Jet :=
  ⟨a.linear+b.linear,a.quadratic+b.quadratic+a.linear*b.linear⟩

def inv (a : Jet) : Jet := ⟨-a.linear,a.linear*a.linear-a.quadratic⟩

def loop (a b c d : Jet) : Jet := mul (mul (mul a b) (inv c)) (inv d)

theorem mul_assoc (a b c : Jet) : mul (mul a b) c=mul a (mul b c) := by
  apply Jet.ext <;> simp only [mul] <;> first | noncomm_ring | abel

theorem inv_mul (a b : Jet) : inv (mul a b)=mul (inv b) (inv a) := by
  apply Jet.ext <;> simp only [mul,inv] <;> first | noncomm_ring | abel

theorem conjugation_linear (a b : Jet) : (mul (mul a b) (inv a)).linear=b.linear := by
  simp only [mul,inv]
  abel

theorem conjugation_quadratic (a b : Jet) :
    (mul (mul a b) (inv a)).quadratic=
      b.quadratic+a.linear*b.linear-b.linear*a.linear := by
  simp only [mul,inv]
  noncomm_ring

theorem connector_loop (s t u v p q r z : Jet) :
    loop (mul (mul s p) (inv t)) (mul (mul t q) (inv u))
      (mul (mul v r) (inv u)) (mul (mul s z) (inv v))=
      mul (mul s (loop p q r z)) (inv s) := by
  apply Jet.ext <;> simp only [loop,mul,inv] <;> first | noncomm_ring | abel

theorem loop_quadratic_add (a b c d : Jet) (A B C D : ℍ) :
    (loop ⟨a.linear,a.quadratic+A⟩ ⟨b.linear,b.quadratic+B⟩
      ⟨c.linear,c.quadratic+C⟩ ⟨d.linear,d.quadratic+D⟩).quadratic=
      (loop a b c d).quadratic+A+B-C-D := by
  simp only [loop,mul,inv]
  noncomm_ring

/-- Site differences of unknown second coefficients cancel. The remaining
four bond corrections appear with exactly the coarse-curl signs. -/
theorem loop_quadratic_curl (a b c d : Jet) (s t u v A B C D : ℍ) :
    (loop ⟨a.linear,a.quadratic+(s-t+A)⟩ ⟨b.linear,b.quadratic+(t-u+B)⟩
      ⟨c.linear,c.quadratic+(v-u+C)⟩ ⟨d.linear,d.quadratic+(s-v+D)⟩).quadratic=
      (loop a b c d).quadratic+A+B-C-D := by
  rw [loop_quadratic_add]
  abel

variable {ι : Type*} [Fintype ι]

def covariance (w : ι → ℝ) (a b : ι → ℍ) : ℍ :=
  mean w (fun i => (a i-mean w a)*(b i-mean w b))

theorem covariance_pair (w : ι → ℝ) (hm : ∑ i,w i=1) (a b : ι → ℍ) :
    covariance w a b=mean w (fun i => a i*b i)-mean w a*mean w b := by
  simp only [covariance,sub_mul,mul_sub,mean_sub,mean_mul_const,mean_const_mul,
    mean_const w hm]
  noncomm_ring

theorem covariance_add_constants (w : ι → ℝ) (hm : ∑ i,w i=1)
    (a b : ι → ℍ) (p q : ℍ) :
    covariance w (fun i => a i+p) (fun i => b i+q)=covariance w a b := by
  simp only [covariance,mean_add,mean_const w hm]
  congr 1
  funext i
  noncomm_ring

def quadFour (a b c d A B C D : ℍ) : ℍ :=
  A+B+C+D+a*b+a*c+a*d+b*c+b*d+c*d

def covarianceSix (w : ι → ℝ) (a b c d : ι → ℍ) : ℍ :=
  covariance w a b+covariance w a c+covariance w a d+
    covariance w b c+covariance w b d+covariance w c d

theorem averaged_quadratic_product (w : ι → ℝ) (hm : ∑ i,w i=1)
    (a b c d A B C D : ι → ℍ) :
    mean w (fun i => quadFour (a i) (b i) (c i) (d i) (A i) (B i) (C i) (D i))-
      quadFour (mean w a) (mean w b) (mean w c) (mean w d)
        (mean w A) (mean w B) (mean w C) (mean w D)=covarianceSix w a b c d := by
  simp only [quadFour,mean_add,covarianceSix,covariance_pair w hm]
  noncomm_ring

/-- The radial corrections are explicit hypotheses/inputs, not a claim that
the normalized-mean Taylor expansion has been proved here. Analytically they
are one half of each first-coefficient variance, times the real unit. -/
theorem normalized_quadratic_product (w : ι → ℝ) (hm : ∑ i,w i=1)
    (a b c d A B C D : ι → ℍ) (ra rb rc rd : ℍ) :
    quadFour (mean w a) (mean w b) (mean w c) (mean w d)
      (mean w A+ra) (mean w B+rb) (mean w C+rc) (mean w D+rd)=
      mean w (fun i => quadFour (a i) (b i) (c i) (d i) (A i) (B i) (C i) (D i))+
        (ra+rb+rc+rd)-covarianceSix w a b c d := by
  simp only [quadFour,mean_add,covarianceSix,covariance_pair w hm]
  noncomm_ring

end UnifiedTheory.Clay.YangMills.ExternalPredictionQuadraticJet
