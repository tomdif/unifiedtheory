import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace GramVacuumContact

noncomputable section

/-- The area element on a five-component unit vector parameterized by its first
three coordinates and the polar angle of the last two components. -/
theorem fiveSphereCoordinates (x y z d : ℝ) (h : d = 1 - x^2 - y^2 - z^2)
    (hd : d ≠ 0) :
    d * Matrix.det (!![1+x*x/d, x*y/d, x*z/d;
                       y*x/d, 1+y*y/d, y*z/d;
                       z*x/d, z*y/d, 1+z*z/d] : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  rw [Matrix.det_fin_three]
  simp
  field_simp [hd]
  rw [h]
  ring

/-- Solving the chiral chain at zero energy propagates one oriented
three-fold exterior product to the spectral payload. -/
theorem exteriorChain {U V W X Y : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup X] [AddCommGroup Y]
    (a : U →+ V) (b : V →+ W) (c : W →+ X) (l : X →+ Y)
    (x : U) (u : V) (v : W) (w : X) (y : Y)
    (h₁ : a x + u = 0) (h₂ : b u + v = 0)
    (h₃ : c v + w = 0) (h₄ : l w = y) :
    l (c (b (a x))) = -y := by
  have hu : u = -(a x) := eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using h₁)
  have hv : v = b (a x) := by
    rw [hu, map_neg] at h₂
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h₂)
  have hw : w = -(c (b (a x))) := by
    rw [hv] at h₃
    exact eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using h₃)
  rw [hw, map_neg] at h₄
  rw [← h₄, neg_neg]

private def tensor (x : Fin 4 → Fin 6 → ℝ) (a : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, x a 0, x a 1, x a 2;
    -(x a 0), 0, x a 3, x a 4;
    -(x a 1), -(x a 3), 0, x a 5;
    -(x a 2), -(x a 4), -(x a 5), 0]

private def exteriorSum (x : Fin 4 → Fin 6 → ℝ) (i j k : Fin 4) :=
  tensor x i j k + tensor x j k i + tensor x k i j

/-- Multiplying the direct, grade-one and grade-three Schur coefficients
by two gives the conventional full-index torsion scalar in all 24 inputs. -/
theorem cliffordTorsion (x : Fin 4 → Fin 6 → ℝ) :
    (∑ a, ∑ i, x a i ^ 2)
      - (∑ j, (∑ i, tensor x i i j)^2)
      - ((exteriorSum x 0 1 2)^2 + (exteriorSum x 0 1 3)^2 +
         (exteriorSum x 0 2 3)^2 + (exteriorSum x 1 2 3)^2)/2 =
    (∑ a, ∑ b, ∑ c, tensor x a b c ^ 2)/4 +
      (∑ a, ∑ b, ∑ c, tensor x a b c * tensor x c b a)/2
      - (∑ j, (∑ i, tensor x i i j)^2) := by
  simp [Fin.sum_univ_succ, exteriorSum, tensor]
  ring

end

end GramVacuumContact
