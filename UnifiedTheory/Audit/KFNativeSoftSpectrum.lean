import Mathlib.Tactic

/-! Finite-momentum convolution bound for the inclusive microscopic spectral test.
The index n in convTail counts legs after the first one. -/

namespace KFNativeSoftSpectrum
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def convTail (w : G → ℝ) : ℕ → G → ℝ
  | 0 => w
  | n + 1 => fun k => ∑ p, w (k-p) * convTail w n p

theorem convTail_nonneg (w : G → ℝ) (hw : ∀ p, 0 ≤ w p) (n : ℕ) (k : G) :
    0 ≤ convTail w n k := by
  induction n generalizing k with
  | zero => exact hw k
  | succ n ih => exact Finset.sum_nonneg fun p _ => mul_nonneg (hw _) (ih _)

theorem convTail_mass (w : G → ℝ) (n : ℕ) :
    ∑ k, convTail w n k = (∑ k, w k)^(n+1) := by
  induction n with
  | zero => simp [convTail]
  | succ n ih =>
    have shift (p : G) : (∑ i, w (i-p)) = ∑ i, w i := (Equiv.subRight p).sum_comp w
    simp only [convTail]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext p
      rw [← Finset.sum_mul, shift p]
    rw [← Finset.mul_sum, ih, pow_succ (∑ k, w k) (n+1), mul_comm]

theorem soft_spectral_convolution (energy w : G → ℝ)
    (wpos : ∀ p, 0 ≤ w p)
    (oneLeg : ∀ p, energy p * w p ≤ 1)
    (triangle : ∀ k p, energy k ≤ energy (k-p) + energy p)
    (n : ℕ) (k : G) :
    energy k * convTail w n k ≤ (n+1 : ℝ) * (∑ p, w p)^n := by
  induction n generalizing k with
  | zero => simpa [convTail] using oneLeg k
  | succ n ih =>
    have reflected : (∑ i, w (k-i)) = ∑ i, w i := (Equiv.subLeft k).sum_comp w
    simp only [convTail, Finset.mul_sum]
    calc
      _ ≤ ∑ p, (convTail w n p + w (k-p) * ((n+1 : ℝ) * (∑ q, w q)^n)) := by
        apply Finset.sum_le_sum
        intro p _
        have h := mul_le_mul_of_nonneg_right (triangle k p)
          (mul_nonneg (wpos (k-p)) (convTail_nonneg w wpos n p))
        have a := mul_le_mul_of_nonneg_right (oneLeg (k-p)) (convTail_nonneg w wpos n p)
        have b := mul_le_mul_of_nonneg_left (ih p) (wpos (k-p))
        linarith only [h, a, b]
      _ = _ := by
        rw [Finset.sum_add_distrib, convTail_mass, ← Finset.sum_mul,
          reflected, pow_succ]
        push_cast
        ring

end KFNativeSoftSpectrum

#print axioms KFNativeSoftSpectrum.soft_spectral_convolution
