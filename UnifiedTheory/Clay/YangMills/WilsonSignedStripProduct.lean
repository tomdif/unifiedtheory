/-
The operator product step in sections 8--9 of
external/yang_mills/CoherentlyObservedWilsonStripAndWindingRegression.txt.

There are k copies of L and k+1 near-identity factors M_i. The estimates
hold in any unital normed ring with norm of the identity at most one;
commutativity, positivity, and a Hilbert-space realization are unnecessary.
This file does not prove that an actual Wilson readout has these operator
bounds or identify this signed observable with the physical heat operator.
-/
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonSignedStripProduct

variable {A : Type*} [NormedRing A]

/-- M_0 L M_1 L ... L M_k, with the displayed order retained. -/
def stripProduct (L : A) (M : ℕ → A) : ℕ → A
  | 0 => M 0
  | k + 1 => stripProduct L M k * L * M (k + 1)

/-- The near-identity hypothesis bounds the full insertion norm. -/
theorem near_identity_norm_le (M : A) (ζ : ℝ)
    (hunit : ‖(1 : A)‖ ≤ 1) (hM : ‖M - 1‖ ≤ ζ) :
    ‖M‖ ≤ 1 + ζ := by
  calc
    ‖M‖ = ‖(M - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖M - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
    _ ≤ ζ + 1 := add_le_add hM hunit
    _ = 1 + ζ := add_comm _ _

/-- With no insertions, the ordered strip product is the ordinary power. -/
theorem stripProduct_one (L : A) (k : ℕ) :
    stripProduct L (fun _ => 1) k = L ^ k := by
  induction k with
  | zero => simp [stripProduct]
  | succ k ih => simp [stripProduct, ih, pow_succ]

/-- The signed-strip amplitude has a multiplicative bound for every length.
The nonnegativity of q and ζ already follows from the norm hypotheses. -/
theorem stripProduct_norm_le (L : A) (M : ℕ → A) (q ζ : ℝ)
    (hunit : ‖(1 : A)‖ ≤ 1) (hL : ‖L‖ ≤ q)
    (hM : ∀ i, ‖M i - 1‖ ≤ ζ) (k : ℕ) :
    ‖stripProduct L M k‖ ≤ (1 + ζ) ^ (k + 1) * q ^ k := by
  have hnormM (i : ℕ) : ‖M i‖ ≤ 1 + ζ :=
    near_identity_norm_le (M i) ζ hunit (hM i)
  induction k with
  | zero => simpa [stripProduct] using hnormM 0
  | succ k ih =>
      calc
        ‖stripProduct L M (k + 1)‖ ≤
            ((1 + ζ) ^ (k + 1) * q ^ k) * q * (1 + ζ) :=
          norm_mul_le_of_le (norm_mul_le_of_le ih hL) (hnormM (k + 1))
        _ = (1 + ζ) ^ (k + 1 + 1) * q ^ (k + 1) := by
          simp only [pow_succ]
          ring

/-- The replacement error retains the same q^k factor as the main product.
There is no additive error independent of the number of signed transitions. -/
theorem stripProduct_sub_pow_norm_le (L : A) (M : ℕ → A) (q ζ : ℝ)
    (hunit : ‖(1 : A)‖ ≤ 1) (hL : ‖L‖ ≤ q)
    (hM : ∀ i, ‖M i - 1‖ ≤ ζ) (k : ℕ) :
    ‖stripProduct L M k - L ^ k‖ ≤
      ((1 + ζ) ^ (k + 1) - 1) * q ^ k := by
  induction k with
  | zero => simpa [stripProduct] using hM 0
  | succ k ih =>
      have hnorm := stripProduct_norm_le L M q ζ hunit hL hM k
      calc
        ‖stripProduct L M (k + 1) - L ^ (k + 1)‖ =
            ‖stripProduct L M k * L * (M (k + 1) - 1) +
              (stripProduct L M k - L ^ k) * L‖ := by
          simp only [stripProduct, pow_succ, mul_sub, sub_mul, mul_one,
            sub_add_sub_cancel]
        _ ≤ ‖stripProduct L M k * L * (M (k + 1) - 1)‖ +
            ‖(stripProduct L M k - L ^ k) * L‖ := norm_add_le _ _
        _ ≤ ((1 + ζ) ^ (k + 1) * q ^ k) * q * ζ +
            (((1 + ζ) ^ (k + 1) - 1) * q ^ k) * q :=
          add_le_add
            (norm_mul_le_of_le (norm_mul_le_of_le hnorm hL) (hM (k + 1)))
            (norm_mul_le_of_le ih hL)
        _ = ((1 + ζ) ^ (k + 1 + 1) - 1) * q ^ (k + 1) := by
          simp only [pow_succ]
          ring

end UnifiedTheory.Clay.YangMills.WilsonSignedStripProduct
