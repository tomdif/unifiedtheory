import WilsonPathTrace

/-!
Real matrix-unit weights with time reversal. Two and four copies of one
observable are evaluated pointwise on a path, before any summation.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

variable {U I J : Type}

def watchTwo (ρ : Equiv.Perm U) (F : TestWord U) (w r : ℕ) :=
  splice w (backward ρ F) (splice r blank (splice w F blank))

def watchFour (ρ : Equiv.Perm U) (F : TestWord U) (w : ℕ) :=
  splice w (backward ρ F) (splice w F (splice w (backward ρ F) (splice w F blank)))

variable [Fintype I] [DecidableEq I] [Fintype J]
    (K : Weight I J) (σ : Equiv.Perm J) (F : TestWord (SliceStep I J))

def matrixTick := ∑ z, unitTick K z
def openMark (w : ℕ) := propagate (unitTick K) w F

variable (hk : ∀ a b j, K b a (σ j) = K a b j)
include hk

theorem two_matrix (w r m : ℕ) :
    propagate (unitTick K) (w+(r+(w+m))) (watchTwo (flipStep σ) F w r) =
      (openMark K F w)ᴴ * (matrixTick K)^r * openMark K F w * (matrixTick K)^m := by
  rw [watchTwo, propagate_splice, propagate_splice, propagate_splice,
    propagate_blank, propagate_blank, propagate_back _ _ (flip_unit K σ hk)]
  simp only [openMark, matrixTick, Matrix.mul_assoc]

theorem four_matrix (w m : ℕ) :
    propagate (unitTick K) (w+(w+(w+(w+m)))) (watchFour (flipStep σ) F w) =
      ((openMark K F w)ᴴ * openMark K F w)^2 * (matrixTick K)^m := by
  rw [watchFour, propagate_splice, propagate_splice, propagate_splice, propagate_splice,
    propagate_blank, propagate_back _ _ (flip_unit K σ hk)]
  simp only [openMark, matrixTick, sq, Matrix.mul_assoc]

theorem two_ticks {m : ℕ} (D P W n : ℕ) (h : m = D*P) (hn : 2*W+n ≤ P) :
    propagate (unitTick K) m (watchTwo (flipStep σ) F (D*W) (D*n)) =
      (openMark K F (D*W))ᴴ * ((matrixTick K)^D)^n * openMark K F (D*W) *
        ((matrixTick K)^D)^(P-2*W-n) := by
  have he : m = D*W+(D*n+(D*W+D*(P-2*W-n))) := by
    rw [h, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add,
      show W+(n+(W+(P-2*W-n))) = P by omega]
  rw [he, two_matrix K σ F hk, pow_mul, pow_mul]

theorem four_ticks {m : ℕ} (D P W : ℕ) (h : m = D*P) (hw : 4*W ≤ P) :
    propagate (unitTick K) m (watchFour (flipStep σ) F (D*W)) =
      ((openMark K F (D*W))ᴴ * openMark K F (D*W))^2 *
        ((matrixTick K)^D)^(P-4*W) := by
  have he : m = D*W+(D*W+(D*W+(D*W+D*(P-4*W)))) := by
    rw [h, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add,
      show W+(W+(W+(W+(P-4*W)))) = P by omega]
  rw [he, four_matrix K σ F hk, pow_mul]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
