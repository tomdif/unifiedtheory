import Mathlib

/-! The finite quaternion averages implementing the singlet coefficient
of two Wilson rectangles. Antipodal signs cancel in both quadratic
averages. Haar invariance lets one perform these finite averages inside
the two independent vertex-gauge integrals. -/

open scoped Quaternion
namespace WilsonRectangleColorContraction

private def qi : ℍ := ⟨0, 1, 0, 0⟩
private def qj : ℍ := ⟨0, 0, 1, 0⟩
private def qk : ℍ := ⟨0, 0, 0, 1⟩

def fourSum {A : Type*} [Add A] (f : ℍ → A) : A :=
  f 1 + f qi + f qj + f qk

theorem conjugate_sum (x : ℍ) :
    fourSum (fun h => h * x * star h) = ((4*x.re : ℝ) : ℍ) := by
  ext <;> simp [fourSum, qi, qj, qk, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

theorem real_pair_sum (x y : ℍ) :
    fourSum (fun k => (x * star k).re * (y * star k).re) = (x * star y).re := by
  simp [fourSum, qi, qj, qk, Quaternion.re_mul]

/-- Exact normalization for arbitrary signed real linear combinations
of fundamental Wilson path matrices at either end. -/
theorem two_rail_sum (a b c d : ℍ) :
    fourSum (fun h => fourSum (fun k =>
      (a*h*star c*star k).re * (b*h*star d*star k).re)) =
      4 * (a*star b).re * (c*star d).re := by
  simp_rw [real_pair_sum]
  have gather (h : ℍ) :
      a*h*star c*star (b*h*star d) =
        a*(h*(star c*d)*star h)*star b := by
    simp [star_mul, mul_assoc]
  simp_rw [gather]
  have distribute (x : ℍ) :
      fourSum (fun h => (a*(h*x*star h)*star b).re) =
        (a*fourSum (fun h => h*x*star h)*star b).re := by
    simp only [fourSum, mul_add, add_mul, Quaternion.re_add]
  rw [distribute, conjugate_sum]
  have scaling (z : ℝ) (u v : ℍ) :
      (u*(z:ℍ)*v).re = z*(u*v).re := by
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe]
    ring
  rw [scaling]
  have hreal : (star c*d).re = (c*star d).re := by
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring
  rw [hreal]
  ring

#print axioms two_rail_sum
end WilsonRectangleColorContraction
