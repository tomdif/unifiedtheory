/-
  CheckTelescoping322.lean — Standalone Zero-Mathlib Lean 4.28.0 Verification Cores
  Route E (Agent 5): Wave 171 — Exact Zero-Coarse-RP RG-to-#322 Dyadic Telescoping Bridge

  6 Standalone Zero-Sorry, Zero-Custom-Axiom Lean 4.28.0 Theorems:
    1. dyadic_telescoping_identity:
         Exact cleared-denominator finite-N dyadic telescoping identity
         sum_{j=0}^{N-1} 2^{N-1-j} (2*Y(j) - Y(j+1)) + Y(N) = 2^N * Y(0) for ALL N >= 0.
    2. projected_le_two_full_and_one_line_322:
         Exact finite-lattice monotonicity B_V(u) <= 2 Y_V(u) <= 2 Y_full(u),
         nonnegativity B_full(u) >= 0, and 1-line zero-tail #322 L79 bridge B_V(u) <= 2 B_full(u).
    3. finite_N_telescoping_upper_bound:
         Finite-N upper bound 2^{N-1} B_V(0) <= sum_{j=0}^{N-1} 2^{N-1-j} B(j) + Y(0)
         (NO Fatou trap, exact for every finite lattice and every N >= 1!).
    4. psd_trace_b_full_nonneg:
         Exact list-induction proof that (sum l_i)^2 >= sum l_i^2 for any finite list of
         nonnegative eigenvalues l_i >= 0 (bare OS-RP T >= 0 => B_full(u) >= 0!).
    5. non_rp_negative_b_full_counterexample:
         Explicit non-PSD counterexample T = diag(10, -8) where (10 + (-8))^2 < 10^2 + (-8)^2
         (4 < 164), proving bare OS-RP is genuinely necessary for B_full(u) >= 0.
    6. dyadic_exp_rate_preservation:
         Exact sharper bound sum_{j=0}^{N-1} 2^{N-1-j} f(j) <= 2^{N-1} a + (2^{N-1} - 1) b
         for f(0) <= a and f(j) <= b (j >= 1), giving sum_{j=0}^{N-1} 2^{-j} e^{-m* 2^j u}
         <= e^{-m* u} + (1 - 2^{1-N}) e^{-2 m* u} <= 2 e^{-m* u} with ZERO exponential-rate loss!
-/

namespace RedTeamW171

/-- Exact integer powers of 2: pow2 n = 2^n. -/
def pow2 : Nat → Int
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_nonneg (n : Nat) : 0 ≤ pow2 n := by
  induction n with
  | zero => simp [pow2]
  | succ k ih => simp [pow2]; omega

/-- Cleared-denominator dyadic sum S(f, N) = sum_{j=0}^{N-1} 2^{N-1-j} * f(j). -/
def dyadicSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => 2 * dyadicSum f n + f n

/-- Theorem 1: Exact finite-N dyadic telescoping identity (NO Fatou trap!).
    For B(j) = 2 * Y(j) - Y(j+1):
      dyadicSum B N + Y N = pow2 N * Y 0.
    Dividing by 2^{N-1} yields sum_{j=0}^{N-1} 2^{-j} B(j) + 2^{1-N} Y(N) = 2 Y(0). -/
theorem dyadic_telescoping_identity (Y : Nat → Int) :
    ∀ N : Nat, dyadicSum (fun j => 2 * Y j - Y (j + 1)) N + Y N = pow2 N * Y 0 := by
  intro N
  induction N with
  | zero =>
    simp [dyadicSum, pow2]
  | succ n ih =>
    simp only [dyadicSum, pow2]
    have hmul : 2 * (dyadicSum (fun j => 2 * Y j - Y (j + 1)) n + Y n) = 2 * (pow2 n * Y 0) :=
      congrArg (2 * ·) ih
    have hassoc : (2 * pow2 n) * Y 0 = 2 * (pow2 n * Y 0) := Int.mul_assoc 2 (pow2 n) (Y 0)
    omega

/-- Theorem 2: Exact finite-lattice monotonicity, nonnegativity, & 1-line zero-tail #322 L79 bridge. -/
theorem projected_le_two_full_and_one_line_322
    (yv1 yv2 yf1 yf2 : Int)
    (hyv2 : 0 ≤ yv2) (hyv_le : yv1 ≤ yf1)
    (hyf2 : 0 ≤ yf2) (hyf_mono : yf2 ≤ yf1) :
    (2 * yv1 - yv2 ≤ 2 * yv1 ∧ 2 * yv1 ≤ 2 * yf1) ∧
    (0 ≤ 2 * yf1 - yf2 ∧ yf1 ≤ 2 * yf1 - yf2) ∧
    (2 * yv1 - yv2 ≤ 2 * (2 * yf1 - yf2)) := by
  omega

/-- Theorem 3: Finite-N dyadic upper bound on B_V(0) with tail 2^{1-N} Y(0) (exact for every N >= 1). -/
theorem finite_N_telescoping_upper_bound
    (Y : Nat → Int) (BV0 : Int) (N : Nat)
    (hN : 1 ≤ N)
    (hBV : BV0 ≤ 2 * Y 0)
    (hmono : Y N ≤ Y 0) :
    pow2 (N - 1) * BV0 ≤ dyadicSum (fun j => 2 * Y j - Y (j + 1)) N + Y 0 := by
  have htel := dyadic_telescoping_identity Y N
  have hpow : pow2 N = 2 * pow2 (N - 1) := by
    cases N with
    | zero => omega
    | succ k => simp [pow2]
  have hpos : 0 ≤ pow2 (N - 1) := pow2_nonneg (N - 1)
  have hmul : pow2 (N - 1) * BV0 ≤ pow2 (N - 1) * (2 * Y 0) :=
    Int.mul_le_mul_of_nonneg_left hBV hpos
  have h2 : pow2 (N - 1) * (2 * Y 0) = pow2 N * Y 0 := by
    rw [hpow]
    calc
      pow2 (N - 1) * (2 * Y 0) = (pow2 (N - 1) * 2) * Y 0 := (Int.mul_assoc _ _ _).symm
      _ = (2 * pow2 (N - 1)) * Y 0 := by rw [Int.mul_comm (pow2 (N - 1)) 2]
  omega

/-- Helper sum and sum-of-squares on finite lists of Ints. -/
def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def listSumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + listSumSq xs

def listAllNonneg : List Int → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ listAllNonneg xs

theorem listSum_nonneg (l : List Int) (h : listAllNonneg l) : 0 ≤ listSum l := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listAllNonneg] at h
    simp only [listSum]
    have hxs := ih h.2
    omega

/-- Theorem 4: Bare OS-RP (all eigenvalues >= 0) => (Tr T^u)^2 >= Tr(T^{2u}), i.e. B_full(u) >= 0! -/
theorem psd_trace_b_full_nonneg (l : List Int) (h : listAllNonneg l) :
    listSumSq l ≤ listSum l * listSum l := by
  induction l with
  | nil => simp [listSum, listSumSq]
  | cons x xs ih =>
    simp only [listAllNonneg] at h
    simp only [listSum, listSumSq]
    have hxs_sq := ih h.2
    have hxs_nn := listSum_nonneg xs h.2
    have hprod : 0 ≤ x * listSum xs := Int.mul_nonneg h.1 hxs_nn
    have hexp : (x + listSum xs) * (x + listSum xs) =
        x * x + 2 * (x * listSum xs) + listSum xs * listSum xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (listSum xs) x]
      omega
    omega

/-- Theorem 5: Explicit non-PSD counterexample T = diag(10, -8) => (Tr T)^2 < Tr(T^2) (B_full < 0!). -/
theorem non_rp_negative_b_full_counterexample :
    listSum [10, -8] * listSum [10, -8] < listSumSq [10, -8] := by
  decide

/-- Theorem 6: Sharp exponential-rate preservation for the dyadic telescoping sum.
    If f(0) <= a and f(j) <= b for all j >= 1 (here a = C e^{-m* u}, b = C e^{-2 m* u}),
    then for ALL N = k + 1 >= 1:
      dyadicSum f (k + 1) <= 2^k * a + (2^k - 1) * b.
    Dividing by 2^k gives sum_{j=0}^k 2^{-j} f(j) <= a + (1 - 2^{-k}) b <= a + b <= 2 a! -/
theorem dyadic_exp_rate_preservation
    (f : Nat → Int) (a b : Int)
    (h0 : f 0 ≤ a)
    (hrest : ∀ j : Nat, 1 ≤ j → f j ≤ b) :
    ∀ k : Nat, dyadicSum f (k + 1) ≤ pow2 k * a + (pow2 k - 1) * b := by
  intro k
  induction k with
  | zero =>
    simp [dyadicSum, pow2]
    omega
  | succ m ih =>
    have hstep : dyadicSum f (m + 1 + 1) = 2 * dyadicSum f (m + 1) + f (m + 1) := rfl
    have hpow : pow2 (m + 1) = 2 * pow2 m := rfl
    have hfm : f (m + 1) ≤ b := hrest (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    have ha : (2 * pow2 m) * a = 2 * (pow2 m * a) := Int.mul_assoc 2 (pow2 m) a
    have hb : (2 * pow2 m - 1) * b = 2 * ((pow2 m - 1) * b) + b := by
      rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.mul_assoc 2 (pow2 m) b]
      omega
    rw [hstep, hpow, ha, hb]
    omega

#print axioms dyadic_telescoping_identity
#print axioms projected_le_two_full_and_one_line_322
#print axioms finite_N_telescoping_upper_bound
#print axioms psd_trace_b_full_nonneg
#print axioms non_rp_negative_b_full_counterexample
#print axioms dyadic_exp_rate_preservation

end RedTeamW171
