import WilsonPathAlgebra
import WilsonCircuit

/-!
The trace of the marked transfer matrix is the ordinary weighted sum
over successive spatial states and temporal bonds. Matrix units impose
the compatibility of adjacent slices, including across the closing cut.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

variable {I J T : Type}

abbrev SliceStep (I J : Type) := I × I × J
abbrev Weight (I J : Type) := I → I → J → ℝ

def flipStep (σ : Equiv.Perm J) : Equiv.Perm (SliceStep I J) where
  toFun e := (e.2.1,e.1,σ e.2.2)
  invFun e := (e.2.1,e.1,σ.symm e.2.2)
  left_inv e := by simp
  right_inv e := by simp

def arrangeSteps : ((T → I × I) × (T → J)) ≃ (T → SliceStep I J) where
  toFun u t := ((u.1 t).1,(u.1 t).2,u.2 t)
  invFun z := (fun i => ((z i).1,(z i).2.1), fun i => (z i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def cycleSteps (τ : T → T) (X : T → I) (g : T → J) (i : T) : SliceStep I J :=
  (X i, X (τ i), g i)

variable [DecidableEq I] (K : Weight I J)

def unitTick (z : SliceStep I J) : Matrix I I ℂ :=
  single z.1 z.2.1 (K z.1 z.2.1 z.2.2 : ℂ)

theorem flip_unit (σ : Equiv.Perm J) (hk : ∀ a b j, K b a (σ j) = K a b j)
    (z : SliceStep I J) :
    unitTick K (flipStep σ z) = (unitTick K z)ᴴ := by
  rw [unitTick, unitTick, conjTranspose_single, Complex.star_def, Complex.conj_ofReal]
  change single _ _ (K _ _ (σ z.2.2) : ℂ) = _
  rw [hk]
  rfl

variable [Fintype I] [Fintype J]

theorem sum_unit (a b : I) :
    (∑ z, unitTick K z) a b = ∑ g, (K a b g : ℂ) := by
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, unitTick, single_apply]
  simp [ite_and]

variable [Fintype T] [DecidableEq T]

omit [Fintype I] [Fintype J] [DecidableEq T] in
theorem compatible_weight (τ : T → T) (X : T → I) (g : T → J) (y : T → I × I) :
    (∏ i, unitTick K (arrangeSteps (y,g) i) (X i) (X (τ i))) =
      if y = (fun i => (X i,X (τ i))) then ((∏ i, K (X i) (X (τ i)) (g i) : ℝ) : ℂ)
      else (0 : ℂ) := by
  change (∏ i, single (y i).1 (y i).2 (K (y i).1 (y i).2 (g i) : ℂ) (X i) (X (τ i))) = _
  simp only [single_apply, Finset.prod_ite_zero]
  by_cases h : y = (fun i => (X i,X (τ i)))
  · subst y
    simp
  · rw [if_neg h, if_neg]
    exact fun hy => h (funext fun i => Prod.ext (hy i (Finset.mem_univ _)).1
      (hy i (Finset.mem_univ _)).2)

theorem collapse_edges (τ : T → T) (X : T → I) (F : (T → SliceStep I J) → ℂ) :
    (∑ z : T → SliceStep I J, F z * ∏ i, unitTick K (z i) (X i) (X (τ i))) =
      ∑ g : T → J, ((∏ i, K (X i) (X (τ i)) (g i) : ℝ) : ℂ) * F (cycleSteps τ X g) := by
  rw [← arrangeSteps.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [compatible_weight, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  exact mul_comm _ _

theorem path_trace (m : ℕ) [NeZero m] (F : TestWord (SliceStep I J)) :
    trace (propagate (unitTick K) m F) =
      ∑ X : Fin m → I, ∑ g : Fin m → J,
        ((∏ i, K (X i) (X (i+1)) (g i) : ℝ) : ℂ) *
          F (List.ofFn (cycleSteps (fun i => i + 1) X g)) := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [propagate, trace_sum]
    simp only [trace_smul, smul_eq_mul, pathMat, List.map_ofFn, ← circuit_trace,
      circuit, Function.comp_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun X _ => collapse_edges K (fun i => i + 1) X
      (fun z => F (List.ofFn z))

def shiftedPath {m : ℕ} [NeZero m] (s : Fin m) (X : Fin m → I) (g : Fin m → J) :=
  List.ofFn (fun i : Fin m => (X (s+i), X (s+i+1), g (s+i)))

def rotateStates {m : ℕ} [NeZero m] (s : Fin m) (U : Type) : Equiv.Perm (Fin m → U) :=
  (Equiv.addLeft s).symm.arrowCongr (Equiv.refl U)

theorem path_trace_shift {m : ℕ} [NeZero m] (s : Fin m) (F : TestWord (SliceStep I J)) :
    trace (propagate (unitTick K) m F) =
      ∑ X : Fin m → I, ∑ g : Fin m → J,
        ((∏ i, K (X i) (X (i+1)) (g i) : ℝ) : ℂ) * F (shiftedPath s X g) := by
  rw [path_trace]
  symm
  refine Fintype.sum_equiv (rotateStates s I) _ _ fun X => ?_
  refine Fintype.sum_equiv (rotateStates s J) _ _ fun g => ?_
  have h : (∏ i, K (X (s+i)) (X (s+i+1)) (g (s+i))) = ∏ i, K (X i) (X (i+1)) (g i) :=
    Equiv.prod_comp (Equiv.addLeft s) (fun i => K (X i) (X (i+1)) (g i))
  rw [← h]
  unfold cycleSteps shiftedPath
  simp only [show ∀ (A : Type) (x : Fin m → A) i,
      rotateStates s A x i = x (s+i) from fun _ _ _ => rfl, add_assoc]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
