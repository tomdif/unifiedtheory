import WilsonAtomicSum
import WilsonDiagonal

/-!
One temporal step of a Wilson model on an arbitrary finite oriented
spatial graph. Rows are initial spatial fields. Time reversal exchanges
the two fields and inverts the temporal links. Every entry of a positive
power is strictly positive and real, even if the spectrum has signs.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators Matrix ComplexConjugate
open YM Matrix MeasureTheory

variable (G : YM.Gauge) (k : ℕ)

instance letterDecidableEq : DecidableEq (Letter G k) := fun x y => Classical.propDecidable (x = y)

/-- x,y are the spatial link on the two slices. a,b are the temporal
links at its source and destination. -/
theorem temporal_price_reverse (x y a b : G.El) :
    G.price (y * b⁻¹ * x⁻¹ * (a⁻¹)⁻¹) = G.price (x * b * y⁻¹ * a⁻¹) := by
  calc
    _ = G.price (a * (y * b⁻¹ * x⁻¹ * (a⁻¹)⁻¹) * a⁻¹) := (G.price_conj a _).symm
    _ = G.price ((x * b * y⁻¹ * a⁻¹)⁻¹) := congrArg G.price (by simp [mul_assoc])
    _ = _ := G.price_inv _

variable {E S : Type} [Fintype E] (src dst : E → S)

def timeCost (X Y : E → Letter G k) (g : S → Letter G k) : ℝ :=
  ∑ e, G.price (fieldValue G k X e * fieldValue G k g (dst e) *
    (fieldValue G k Y e)⁻¹ * (fieldValue G k g (src e))⁻¹)

theorem timeCost_reverse (X Y : E → Letter G k) (g : S → Letter G k) :
    timeCost G k src dst Y X (inverseField G k g) = timeCost G k src dst X Y g := by
  apply Finset.sum_congr rfl
  intro e _
  rw [fieldValue_inverse, fieldValue_inverse]
  exact temporal_price_reverse G _ _ _ _

variable (β : ℝ) (V : (E → Letter G k) → ℝ)

/-- The square root of the spatial mass times the spatial half action. -/
def endWeight (X : E → Letter G k) : ℝ :=
  Real.sqrt (fieldWeight G k X) * Real.exp (-β * V X / 2)

theorem endWeight_pos (X : E → Letter G k) : 0 < endWeight G k β V X :=
  mul_pos (Real.sqrt_pos.mpr (fieldWeight_pos G k X)) (Real.exp_pos _)

theorem endWeight_sq (X : E → Letter G k) :
    endWeight G k β V X ^ 2 = fieldWeight G k X * Real.exp (-β * V X) := by
  rw [endWeight, mul_pow, Real.sq_sqrt (fieldWeight_pos G k X).le, sq, ← Real.exp_add, add_halves]

/-- Along a closed collection of paths the two half factors at each
slice produce its full mass and spatial Boltzmann factor exactly once. -/
theorem endWeight_cycle {I : Type} [Fintype I] (σ : Equiv.Perm I)
    (X : I → E → Letter G k) :
    (∏ i, endWeight G k β V (X i) * endWeight G k β V (X (σ i))) =
      ∏ i, fieldWeight G k (X i) * Real.exp (-β * V (X i)) := by
  rw [Finset.prod_mul_distrib, Equiv.prod_comp σ (fun i => endWeight G k β V (X i)),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (sq _).symm.trans (endWeight_sq G k β V (X i))

variable [Fintype S]

/-- Unsummed one-step weight, retaining the temporal links for insertions. -/
def tickAtom (X Y : E → Letter G k) (g : S → Letter G k) : ℝ :=
  endWeight G k β V X * endWeight G k β V Y *
    (fieldWeight G k g * Real.exp (-β * timeCost G k src dst X Y g))

theorem tickAtom_reverse (X Y : E → Letter G k) (g : S → Letter G k) :
    tickAtom G k src dst β V Y X (inverseField G k g) = tickAtom G k src dst β V X Y g := by
  rw [tickAtom, tickAtom, fieldWeight_inverse, timeCost_reverse,
    mul_comm (endWeight G k β V Y) (endWeight G k β V X)]

theorem tickAtom_pos (X Y : E → Letter G k) (g : S → Letter G k) :
    0 < tickAtom G k src dst β V X Y g :=
  mul_pos (mul_pos (endWeight_pos G k β V X) (endWeight_pos G k β V Y))
    (mul_pos (fieldWeight_pos G k g) (Real.exp_pos _))

/-- Equality at a fixed spatial and temporal link assignment, before
summing, so the same equality is available with any inserted observable. -/
theorem tickAtom_cycle {I : Type} [Fintype I] (σ : Equiv.Perm I)
    (X : I → E → Letter G k) (g : I → S → Letter G k) :
    (∏ i, tickAtom G k src dst β V (X i) (X (σ i)) (g i)) =
      (∏ i, fieldWeight G k (X i)) * (∏ i, fieldWeight G k (g i)) *
        Real.exp (-β * ∑ i, (V (X i) + timeCost G k src dst (X i) (X (σ i)) (g i))) := by
  unfold tickAtom
  rw [Finset.prod_mul_distrib, endWeight_cycle G k β V σ X, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.sum_add_distrib, mul_add, Real.exp_add,
    Finset.mul_sum, Finset.mul_sum, Real.exp_sum, Real.exp_sum]
  exact mul_mul_mul_comm _ _ _ _

variable {I : Type}

/-- Split a full assignment into a spatial tuple and a temporal tuple
for every time index. The inverse restores the same positive links. -/
def ringLetters : (I × (E ⊕ S) → Letter G k) ≃
    (I → E → Letter G k) × (I → S → Letter G k) where
  toFun z := (fun i e => z (i, .inl e), fun i s => z (i, .inr s))
  invFun p := fun i => Sum.elim (p.1 i.1) (p.2 i.1) i.2
  left_inv z := by
    funext i
    rcases i with ⟨i,e|s⟩ <;> rfl
  right_inv _ := rfl

theorem ringWeight [Fintype I] (X : I → E → Letter G k) (g : I → S → Letter G k) :
    fieldWeight G k ((ringLetters G k).symm (X, g)) =
      (∏ i, fieldWeight G k (X i)) * (∏ i, fieldWeight G k (g i)) := by
  rw [fieldWeight, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_sum_type]
  rfl

variable [DecidableEq S]

def tickReal (X Y : E → Letter G k) : ℝ := ∑ g, tickAtom G k src dst β V X Y g

theorem tickReal_factor (X Y : E → Letter G k) :
    tickReal G k src dst β V X Y = endWeight G k β V X * endWeight G k β V Y *
      ∑ g, fieldWeight G k g * Real.exp (-β * timeCost G k src dst X Y g) := by
  simp only [tickReal, tickAtom, Finset.mul_sum]

theorem tickReal_symm (X Y : E → Letter G k) :
    tickReal G k src dst β V Y X = tickReal G k src dst β V X Y := by
  symm
  exact Fintype.sum_equiv (inverseField G k (ι := S)) _ _
    fun g => (tickAtom_reverse G k src dst β V X Y g).symm

theorem tickReal_pos (X Y : E → Letter G k) : 0 < tickReal G k src dst β V X Y :=
  Finset.sum_pos (fun g _ => tickAtom_pos G k src dst β V X Y g) Finset.univ_nonempty

theorem tickReal_cycle {I : Type} [Fintype I] [DecidableEq I] (σ : Equiv.Perm I)
    (X : I → E → Letter G k) :
    (∏ i, tickReal G k src dst β V (X i) (X (σ i))) =
      ∑ g : I → S → Letter G k,
        (∏ i, fieldWeight G k (X i)) * (∏ i, fieldWeight G k (g i)) *
          Real.exp (-β * ∑ i, (V (X i) + timeCost G k src dst (X i) (X (σ i)) (g i))) := by
  unfold tickReal
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun g _ => tickAtom_cycle G k src dst β V σ X g

def tick : Matrix (E → Letter G k) (E → Letter G k) ℂ :=
  Matrix.of fun X Y => (tickReal G k src dst β V X Y : ℂ)

theorem tick_apply (X Y : E → Letter G k) :
    tick G k src dst β V X Y = (tickReal G k src dst β V X Y : ℂ) := rfl

theorem tick_apply_sum (X Y : E → Letter G k) :
    tick G k src dst β V X Y = ∑ g, (tickAtom G k src dst β V X Y g : ℂ) := by
  rw [tick_apply, tickReal, Complex.ofReal_sum]

theorem tick_hermitian : (tick G k src dst β V).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro X Y
  rw [tick_apply, tick_apply, Complex.star_def, Complex.conj_ofReal, tickReal_symm]

variable [DecidableEq E]

theorem tick_power_entry (D : ℕ) (hD : 0 < D) (X Y : E → Letter G k) :
    0 < ((tick G k src dst β V ^ D) X Y).re ∧
    ((tick G k src dst β V ^ D) X Y).im = 0 := by
  induction D, hD using Nat.le_induction generalizing X Y with
  | base =>
    rw [pow_one, tick_apply]
    exact ⟨tickReal_pos G k src dst β V X Y, rfl⟩
  | succ n _ ih =>
    rw [pow_succ, Matrix.mul_apply, Complex.re_sum, Complex.im_sum]
    constructor
    · refine Finset.sum_pos ?_ Finset.univ_nonempty
      intro Z _
      rw [tick_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_pos (ih X Z).1 (tickReal_pos G k src dst β V Z Y)
    · apply Finset.sum_eq_zero
      intro Z _
      rw [tick_apply, Complex.mul_im, Complex.ofReal_im, (ih X Z).2, mul_zero, zero_mul, add_zero]

theorem tick_power_live (D : ℕ) (hD : 0 < D) : tick G k src dst β V ^ D ≠ 0 := by
  obtain ⟨X⟩ := (inferInstance : Nonempty (E → Letter G k))
  intro h
  have hx := (tick_power_entry G k src dst β V D hD X X).1
  rw [h, Matrix.zero_apply, Complex.zero_re] at hx
  exact (lt_irrefl _) hx

def tickStrip (D : ℕ) (hD : 0 < D) : Strip where
  State := E → Letter G k
  fin := inferInstance
  dec := inferInstance
  Q := tick G k src dst β V ^ D
  herm := (tick_hermitian G k src dst β V).pow D
  live := tick_power_live G k src dst β V D hD

/-- The unnormalized integral with any insertion. The energy input is
only its decomposition on the actual link tuples of the quadrature. -/
theorem tick_integral [Fintype I] [DecidableEq I] (σ : Equiv.Perm I)
    (H : (I × (E ⊕ S) → G.El) → ℝ) (A : (I × (E ⊕ S) → G.El) → ℂ)
    (hH : ∀ (X : I → E → Letter G k) (g : I → S → Letter G k),
      H (fieldValue G k ((ringLetters G k).symm (X, g))) =
        ∑ i, (V (X i) + timeCost G k src dst (X i) (X (σ i)) (g i))) :
    (∫ z, (Real.exp (-β * H z) : ℂ) * A z ∂fieldLaw G (I × (E ⊕ S)) k) =
      ∑ X : I → E → Letter G k, ∑ g : I → S → Letter G k,
        ((∏ i, tickAtom G k src dst β V (X i) (X (σ i)) (g i) : ℝ) : ℂ) *
          A (fieldValue G k ((ringLetters G k).symm (X, g))) := by
  rw [integral_fieldLaw, ← Equiv.sum_comp
    (ringLetters G k (I := I) (E := E) (S := S)).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun g _ => ?_
  rw [ringWeight, hH, tickAtom_cycle, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]

/-- Removing the mark also permits summing the temporal variables
independently at every time step. -/
theorem tick_integral_real [Fintype I] [DecidableEq I] (σ : Equiv.Perm I)
    (H : (I × (E ⊕ S) → G.El) → ℝ)
    (hH : ∀ (X : I → E → Letter G k) (g : I → S → Letter G k),
      H (fieldValue G k ((ringLetters G k).symm (X, g))) =
        ∑ i, (V (X i) + timeCost G k src dst (X i) (X (σ i)) (g i))) :
    (∫ z, Real.exp (-β * H z) ∂fieldLaw G (I × (E ⊕ S)) k) =
      ∑ X : I → E → Letter G k, ∏ i, tickReal G k src dst β V (X i) (X (σ i)) := by
  rw [integral_fieldLaw, ← Equiv.sum_comp
    (ringLetters G k (I := I) (E := E) (S := S)).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [tickReal_cycle]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [ringWeight, hH, smul_eq_mul]

/-- The original torus labels can be changed to any chosen time-slice
coordinates by an equivalence. -/
theorem fieldLaw_reindex {J K : Type} [Fintype J] [Fintype K]
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (e : J ≃ K) (F : (J → G.El) → A) :
    (∫ x, F x ∂fieldLaw G J k) = ∫ y, F (y ∘ e) ∂fieldLaw G K k := by
  classical
  rw [integral_fieldLaw, integral_fieldLaw]
  symm
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl (Letter G k))) _ _ fun x => ?_
  have h : fieldWeight G k (x ∘ e) = fieldWeight G k x :=
    Fintype.prod_equiv e (fun j => letterWeight G k (x (e j)))
      (fun j => letterWeight G k (x j)) fun _ => rfl
  change fieldWeight G k x • F (fieldValue G k (x ∘ e)) =
    fieldWeight G k (x ∘ e) • F (fieldValue G k (x ∘ e))
  rw [h]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
