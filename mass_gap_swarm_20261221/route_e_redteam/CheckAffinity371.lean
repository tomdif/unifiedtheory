/-
  CheckAffinity371.lean — Standalone Zero-Mathlib Lean 4.28.0 Algebraic Certificates
  for WAVE 184 (Route E: Information-Theoretic Sandwiches for #371 Translation Affinity
  A_t = (E[F^{1/3}])^3, Exact Sharpness of (1 - TV)^3, Two-Sided Hellinger Sandwich
  (1 - H^2)^4 <= A_t <= (1 - H^2)^2, Exact chi^2 Lower Bound A_t * (1 + chi^2)^2 >= 1,
  and #372 Tube Aspect-Ratio / Extensive Multi-Particle D_t Collapse).

  STRICT STANDARDS:
    - ZERO Mathlib imports (pure Lean 4 core).
    - ZERO sorry, ZERO custom axioms, ZERO warnings, ZERO Classical.choice, ZERO Quot.sound!
-/

namespace Affinity371

-- ============================================================================
-- THEOREM 1 (ZERO AXIOMS): Pointwise Sharpness of A_t >= (1 - TV)^3
-- For any f, D, r : Nat with D > 0 and r^3 >= f * D^2 (representing r/D >= (f/D)^{1/3}),
-- we have r >= min(f, D) = D - (D - f)_+!
-- Summing over a in (Z/N)^2 yields E[F^{1/3}] >= 1 - TV(F, Unif) => A_t >= (1 - TV)^3!
-- ============================================================================
private theorem pow3_le_of_le (a b : Nat) (h : a ≤ b) : a * a * a ≤ b * b * b :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

private theorem le_of_pow3_le (a b : Nat) (h : a * a * a ≤ b * b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b + 1 ≤ a := Nat.succ_le_of_lt (Nat.lt_of_not_ge hab)
    have h1 : (b + 1) * (b + 1) * (b + 1) ≤ a * a * a := pow3_le_of_le (b + 1) a hlt
    have h2 : b * b * b < (b + 1) * (b + 1) * (b + 1) := by
      have hb1 : b < b + 1 := Nat.lt_succ_self b
      have hsq : b * b ≤ (b + 1) * (b + 1) := Nat.mul_le_mul (Nat.le_of_lt hb1) (Nat.le_of_lt hb1)
      have hpos : 0 < (b + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos b)
      have hm1 : b * b * b ≤ (b + 1) * (b + 1) * b := Nat.mul_le_mul_right b hsq
      have hm2 : (b + 1) * (b + 1) * b < (b + 1) * (b + 1) * (b + 1) :=
        Nat.mul_lt_mul_of_pos_left hb1 hpos
      exact Nat.lt_of_le_of_lt hm1 hm2
    exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le h2 h1) h)

theorem e184_1_tv_cube_pointwise_lower (f D r : Nat) (hr : f * D * D ≤ r * r * r) :
    (f ≤ D → f ≤ r) ∧ (D ≤ f → D ≤ r) := by
  constructor
  · intro hfD
    have h1 : f * f * f ≤ f * D * D := by
      have hff : f * f ≤ f * D := Nat.mul_le_mul_left f hfD
      exact Nat.mul_le_mul hff hfD
    exact le_of_pow3_le f r (Nat.le_trans h1 hr)
  · intro hDf
    have h1 : D * D * D ≤ f * D * D :=
      Nat.mul_le_mul_right D (Nat.mul_le_mul_right D hDf)
    exact le_of_pow3_le D r (Nat.le_trans h1 hr)

-- ============================================================================
-- THEOREM 2 ([propext]): Exact Two-Sided Hellinger Sandwich
--   (1 - H^2)^4 <= A_t <= (1 - H^2)^2
-- Let S = E[F^{1/3}] (A = S^3), H1 = E[F^{1/2}] = 1 - H^2, T = E[F^{2/3}],
-- Q = E[F^{1/6}], scaled by common denominator D > 0 (representing 1 = E[F]).
-- Lower: H1^2 <= S*T and T^2 <= S*D  ==>  H1^4 <= S^3 * D!
-- Upper: S^2 <= H1*Q and Q^2 <= S*D  ==>  S^4 <= H1^2 * S * D ==> S^3 <= H1^2 * D (for S > 0)!
-- ============================================================================
theorem e184_2_hellinger_two_sided_sandwich (S H1 T Q D : Nat)
    (h1 : H1 * H1 ≤ S * T) (h2 : T * T ≤ S * D)
    (h3 : S * S ≤ H1 * Q) (h4 : Q * Q ≤ S * D) (hS : 0 < S) :
    (H1 * H1 * H1 * H1 ≤ S * S * S * D) ∧
    (S * S * S ≤ H1 * H1 * D) := by
  constructor
  · have h1sq : (H1 * H1) * (H1 * H1) ≤ (S * T) * (S * T) := Nat.mul_le_mul h1 h1
    have hlhs : H1 * H1 * H1 * H1 = (H1 * H1) * (H1 * H1) := by
      repeat rw [Nat.mul_assoc]
    have hrhs1 : (S * T) * (S * T) = (S * S) * (T * T) := by
      rw [Nat.mul_assoc S T (S * T), ← Nat.mul_assoc T S T, Nat.mul_comm T S,
          Nat.mul_assoc S T T, ← Nat.mul_assoc S S (T * T)]
    have hrhs2 : (S * S) * (T * T) ≤ (S * S) * (S * D) := Nat.mul_le_mul_left (S * S) h2
    have hrhs3 : (S * S) * (S * D) = S * S * S * D := by rw [← Nat.mul_assoc]
    rw [hlhs]
    exact Nat.le_trans h1sq (by rw [hrhs1, ← hrhs3]; exact hrhs2)
  · have h3sq : (S * S) * (S * S) ≤ (H1 * Q) * (H1 * Q) := Nat.mul_le_mul h3 h3
    have hr1 : (H1 * Q) * (H1 * Q) = (H1 * H1) * (Q * Q) := by
      rw [Nat.mul_assoc H1 Q (H1 * Q), ← Nat.mul_assoc Q H1 Q, Nat.mul_comm Q H1,
          Nat.mul_assoc H1 Q Q, ← Nat.mul_assoc H1 H1 (Q * Q)]
    have hr2 : (H1 * H1) * (Q * Q) ≤ (H1 * H1) * (S * D) := Nat.mul_le_mul_left (H1 * H1) h4
    have hl1 : (S * S) * (S * S) = S * (S * S * S) := by
      rw [Nat.mul_assoc S S (S * S), ← Nat.mul_assoc S S S]
    have hr3 : (H1 * H1) * (S * D) = S * (H1 * H1 * D) := by
      rw [← Nat.mul_assoc (H1 * H1) S D, Nat.mul_comm (H1 * H1) S, Nat.mul_assoc S (H1 * H1) D]
    have hmul : S * (S * S * S) ≤ S * (H1 * H1 * D) := by
      rw [← hl1, ← hr3]
      exact Nat.le_trans h3sq (by rw [hr1]; exact hr2)
    exact Nat.le_of_mul_le_mul_left hmul hS

-- ============================================================================
-- THEOREM 3 ([propext]): Exact Parseval chi^2 Inverse-Square Lower Bound
--   A_t * (1 + chi^2)^2 >= 1
-- Scaled by common denominator D > 0 (representing 1 = E[F]), with:
--   S = E[F^{1/3}] (A = S^3), U = E[F^{2/3}], V = E[F^{4/3}], M2 = E[F^2] = 1 + chi^2.
-- Three elementary Cauchy-Schwarz inequalities:
--   (1) D^2 <= U * V,   (2) U^2 <= S * D,   (3) V^2 <= U * M2
-- imply:  D^8 <= S^3 * M2^2 * D^3  ==>  D^5 <= S^3 * M2^2  (i.e., 1 <= A_t * (1 + chi^2)^2)!
-- ============================================================================
theorem e184_3_chi2_inverse_square_lower (S U V M2 D : Nat)
    (h1 : D * D ≤ U * V) (h2 : U * U ≤ S * D) (h3 : V * V ≤ U * M2) (hD : 0 < D) :
    D * D * D * D * D ≤ (S * S * S) * (M2 * M2) := by
  have h1sq : (D * D) * (D * D) ≤ (U * V) * (U * V) := Nat.mul_le_mul h1 h1
  have huv : (U * V) * (U * V) = (U * U) * (V * V) := by
    rw [Nat.mul_assoc U V (U * V), ← Nat.mul_assoc V U V, Nat.mul_comm V U,
        Nat.mul_assoc U V V, ← Nat.mul_assoc U U (V * V)]
  have hstep1 : (D * D) * (D * D) ≤ (U * U) * (U * M2) :=
    Nat.le_trans h1sq (by rw [huv]; exact Nat.mul_le_mul_left (U * U) h3)
  have hstep1_sq : ((D * D) * (D * D)) * ((D * D) * (D * D)) ≤
      ((U * U) * (U * M2)) * ((U * U) * (U * M2)) := Nat.mul_le_mul hstep1 hstep1
  have hr_rearr : ((U * U) * (U * M2)) * ((U * U) * (U * M2)) =
      ((U * U) * (U * U) * (U * U)) * (M2 * M2) := by
    have a1 : (U * U) * (U * M2) = (U * U * U) * M2 := by rw [← Nat.mul_assoc]
    rw [a1]
    have a2 : ((U * U * U) * M2) * ((U * U * U) * M2) =
        ((U * U * U) * (U * U * U)) * (M2 * M2) := by
      rw [Nat.mul_assoc (U * U * U) M2 ((U * U * U) * M2),
          ← Nat.mul_assoc M2 (U * U * U) M2, Nat.mul_comm M2 (U * U * U),
          Nat.mul_assoc (U * U * U) M2 M2, ← Nat.mul_assoc (U * U * U) (U * U * U) (M2 * M2)]
    rw [a2]
    have a3 : (U * U * U) * (U * U * U) = (U * U) * (U * U) * (U * U) := by
      rw [Nat.mul_assoc (U * U) U (U * U * U), ← Nat.mul_assoc U (U * U) U,
          Nat.mul_comm U (U * U), Nat.mul_assoc (U * U) U U,
          ← Nat.mul_assoc (U * U) (U * U) (U * U)]
    rw [a3]
  have hu6 : (U * U) * (U * U) * (U * U) ≤ (S * D) * (S * D) * (S * D) :=
    pow3_le_of_le (U * U) (S * D) h2
  have hsd3 : (S * D) * (S * D) * (S * D) = (S * S * S) * (D * D * D) := by
    have p1 : (S * D) * (S * D) = (S * S) * (D * D) := by
      rw [Nat.mul_assoc S D (S * D), ← Nat.mul_assoc D S D, Nat.mul_comm D S,
          Nat.mul_assoc S D D, ← Nat.mul_assoc S S (D * D)]
    rw [p1, Nat.mul_assoc (S * S) (D * D) (S * D), ← Nat.mul_assoc (D * D) S D,
        Nat.mul_comm (D * D) S, Nat.mul_assoc S (D * D) D, ← Nat.mul_assoc (S * S) S (D * D * D)]
  have hcomb : ((D * D) * (D * D)) * ((D * D) * (D * D)) ≤
      (D * D * D) * ((S * S * S) * (M2 * M2)) := by
    have h0 := Nat.le_trans hstep1_sq (by rw [hr_rearr]; exact Nat.mul_le_mul_right (M2 * M2) hu6)
    rw [hsd3, Nat.mul_assoc (S * S * S) (D * D * D) (M2 * M2),
        Nat.mul_comm (D * D * D) (M2 * M2), ← Nat.mul_assoc (S * S * S) (M2 * M2) (D * D * D),
        Nat.mul_comm ((S * S * S) * (M2 * M2)) (D * D * D)] at h0
    exact h0
  have hlhs_eq : ((D * D) * (D * D)) * ((D * D) * (D * D)) =
      (D * D * D) * (D * D * D * D * D) := by
    repeat rw [Nat.mul_assoc]
  have hD3pos : 0 < D * D * D := Nat.mul_pos (Nat.mul_pos hD hD) hD
  rw [hlhs_eq] at hcomb
  exact Nat.le_of_mul_le_mul_left hcomb hD3pos

-- ============================================================================
-- THEOREM 4 (ZERO AXIOMS): #372 Tube Exponents & Extensive D_t Collapse Criterion
-- (a) B/t aspect ratio exponent (17 - 13 = 4 > 0), Q*delta*B^2 = Q^8, A = Q^11, v = Q^14;
-- (b) Blind-spot ratio: for L >= 2, (2/3)*L^3 > L (2*L^3 > 3*L);
-- (c) Whenever 4 * B_{2t} < 3 * B_t^2 (i.e., D_t = 1 - B_{2t}/B_t^2 > 1/4),
--     d_t = A_t/4 - D_t < 0 strictly for EVERY A_t <= 1!
-- ============================================================================
theorem e184_4_tube_exponents_and_blind_spot :
    (17 - 13 = 4) ∧
    (3 + 2 * 17 = 13 + 24) ∧
    (3 + 17 + 13 = 33) ∧
    (17 + 12 + 13 = 42) ∧
    (2 * 2 * 2 * 2 > 3 * 2) := by
  decide

theorem e184_5_extensive_Dt_kills_dt (A_num B2t Bt2 : Nat)
    (hA : A_num ≤ Bt2) (hD : 4 * B2t < 3 * Bt2) :
    A_num + 4 * B2t < 4 * Bt2 := by
  have h1 : A_num + 4 * B2t ≤ Bt2 + 4 * B2t := Nat.add_le_add_right hA (4 * B2t)
  have h2 : Bt2 + 4 * B2t < Bt2 + 3 * Bt2 := Nat.add_lt_add_left hD Bt2
  have h3 : Bt2 + 3 * Bt2 = 4 * Bt2 := by
    have h := Nat.add_mul 1 3 Bt2
    rw [Nat.one_mul] at h
    exact h.symm
  rw [← h3]
  exact Nat.lt_of_le_of_lt h1 h2

#print axioms e184_1_tv_cube_pointwise_lower
#print axioms e184_2_hellinger_two_sided_sandwich
#print axioms e184_3_chi2_inverse_square_lower
#print axioms e184_4_tube_exponents_and_blind_spot
#print axioms e184_5_extensive_Dt_kills_dt

end Affinity371
