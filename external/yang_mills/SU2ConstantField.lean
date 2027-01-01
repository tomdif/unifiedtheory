import WilsonExponentialObstruction

/- A concrete SU(2) matrix gauge and a constant noncommuting link field.
This module records exact group identities, without trigonometric or
floating-point approximations. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalSU2ConstantField
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalFrameTransportControl ExternalRoutePlaquetteControl ExternalWilsonConnectorMoments

private def detOne : Subgroup (GaugeU 1) where
  carrier := {u | u.val.det=1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (a.val*b.val).det=1
    rw [Matrix.det_mul,ha,hb,one_mul]
  inv_mem' := by
    intro a ha
    change a.val.det=1 at ha
    change (star a.val).det=1
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, ha, star_one]

def SU2 : Gauge where
  n := 1
  imageGroup := detOne
  closed_imageGroup := isClosed_eq continuous_subtype_val.matrix_det continuous_const

def matA : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I,0;0,-Complex.I]
def matB : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,0]

theorem matA_unitary : matA ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]

theorem matB_unitary : matB ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]

def a : SU2.El := ⟨⟨matA,matA_unitary⟩,by
  change matA.det=1
  norm_num [matA, Matrix.det_fin_two]⟩

def b : SU2.El := ⟨⟨matB,matB_unitary⟩,by
  change matB.det=1
  norm_num [matB, Matrix.det_fin_two]⟩

def z : SU2.El := a*a

@[simp] theorem mat_a : SU2.mat a=matA := rfl
@[simp] theorem mat_b : SU2.mat b=matB := rfl

theorem mat_z : SU2.mat z=-(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  change matA*matA=-(1 : Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matA, Matrix.mul_apply, Fin.sum_univ_two]

theorem z_square : z*z=1 := by
  apply SU2.mat_injective
  change (matA*matA)*(matA*matA)=(1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hz : matA*matA=-(1 : Matrix (Fin 2) (Fin 2) ℂ) := mat_z
  rw [hz]
  simp

theorem a_four : a^4=1 := by
  have hz : a^2*a^2=1 := by simpa only [pow_two,z] using z_square
  simpa only [← pow_add] using hz

theorem b_conjugates_a : b*a*b⁻¹=a⁻¹ := by
  apply SU2.mat_injective
  change (matB*matA)*star matB=star matA
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matA,matB,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_eq_conjTranspose]

theorem price_z : SU2.price z=2 := by
  change 1-(SU2.mat z).trace.re/(2 : ℝ)=2
  rw [mat_z]
  change 1-(-(1 : Matrix (Fin 2) (Fin 2) ℂ)).trace.re/(2 : ℝ)=2
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem chord_z_square : SU2.chord z^2=4 := by rw [SU2.chord_price,price_z]; norm_num

section ConstantLinks
variable {R K : Type*} [AddCommGroup R] [One R] [Group K]

def constantLinks (q : Axis → K) : Links R K := fun e => q e.2

theorem read_constant (q : Axis → K) (d : Step) (x : Four R) :
    d.read (constantLinks q) x=(if d.neg then (q d.dir)⁻¹ else q d.dir) := by
  cases hn : d.neg <;> simp [Step.read,Step.used,constantLinks,hn]

theorem travel_constant_replicate (q : Axis → K) (d : Step) (x : Four R) (m : ℕ) :
    travel (constantLinks q) x (List.replicate m d)=(if d.neg then (q d.dir)⁻¹ else q d.dir)^m := by
  induction m generalizing x with
  | zero => simp [travel]
  | succ m ih => rw [List.replicate_succ,travel,read_constant,ih,pow_succ']

theorem travel_constant_straight (q : Axis → K) (i : Axis) (x : Four R) (m : ℤ) :
    travel (constantLinks q) x (straight i m)=(q i)^m := by
  unfold straight
  rw [travel_constant_replicate]
  by_cases hm : m < 0
  · simp only [hm,decide_true,ite_true]
    have hn : m = -(m.natAbs : ℤ) := by omega
    conv_rhs => rw [hn,zpow_neg,zpow_natCast]
    rw [inv_pow]
  · simp only [hm,decide_false,Bool.false_eq_true,ite_false]
    have hn : m = (m.natAbs : ℤ) := by omega
    conv_rhs => rw [hn,zpow_natCast]

end ConstantLinks

def directions : Axis → SU2.El := ![a,b,1,1]

def field (n : Side) : Config SU2 n := constantLinks directions

def coverField : CoverConfig SU2 := constantLinks directions

theorem expand_field (n : Side) (x : Site n) : expandAt x (field n)=coverField := rfl

theorem travel_cover_route (x y : Cover) :
    travel coverField x (route x y 1)=a^(y 0-x 0)*b^(y 1-x 1) := by
  have hl : allAxes (1 : Lattice.Order)=[0,1,2,3] := rfl
  unfold route axisRoute
  rw [hl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp [travel_append,coverField,travel_constant_straight,directions]

theorem z_inv : z⁻¹=z := by
  apply SU2.mat_injective
  rw [SU2.mat_inv,mat_z]
  change star (-(1 : Matrix (Fin 2) (Fin 2) ℂ))= -1
  simp

theorem b_conjugates_zpow (k : ℤ) : b*a^k*b⁻¹=a^(-k) := by
  rw [← conj_zpow,b_conjugates_a,inv_zpow,zpow_neg]

theorem via_selected (P : Patch) (x y : P.Points) (k : ℤ)
    (hx0 : x.val 0=2*k) (hx1 : x.val 1=1) (hy0 : y.val 0=1) (hy1 : y.val 1=0) :
    P.via (P.axial coverField (P.center,1)) coverField x y 1=z := by
  unfold Patch.via Patch.axial
  rw [travel_cover_route,travel_cover_route,travel_cover_route]
  simp only [Patch.center, Pi.zero_apply, sub_zero,hx0,hx1,hy0,hy1,
    sub_self,zero_sub,zpow_zero,zpow_one,zpow_neg_one,mul_one]
  calc
    _ = a^(2*k)*(b*a^(1-2*k)*b⁻¹)*a⁻¹ := by group
    _ = a^(2*k)*a^(-(1-2*k))*a⁻¹ := by rw [b_conjugates_zpow]
    _ = a^(4*k-2) := by group
    _ = a^(-2 : ℤ) := by
      rw [show 4*k-2=4*k+(-2) by ring,zpow_add,zpow_mul,
        show a^(4 : ℤ)=1 from a_four,one_zpow,one_mul]
    _ = z := by
      rw [zpow_neg,zpow_two]
      exact z_inv

end UnifiedTheory.Clay.YangMills.ExternalSU2ConstantField
