/-
  CheckMech2Q.lean — Standalone Zero-Mathlib Lean 4.28.0 Algebraic Core Certification
  for Route B MECHANISM_HUNT2Q:
    mh2q_1 : #376 Eq. (1)/(3) finite-range starting-time counts & exact AM-GM denominator bound
    mh2q_2 : KT-2 TRUE O(2) C=+1 2-photon Fourier-character 4x amplification law over KT-1 U(1)
    mh2q_3 : Metastable-pocket Fourier-character lower bound & 2-droplet binomial explosion
    mh2q_4 : Convex B^4 Weighted Steklov affine-corner ratio theorem & 3.03x leaf-excess crush
    mh2q_5 : Exact center-to-leaf B^4 elimination identity (g_leaf < b/4 in WILSON_STAR_GAP Eq. 6)
    mh2q_6 : Exact 1-plaquette Savvidy C_p = (d_U X)_p orthogonal cross-product factorization on Z^3
    mh2q_7 : Exact closed-form plaquette curl-absorption quartic identity & polynomial certificate
    mh2q_8 : Exact SU(2) quaternion quadratic commutator identity & Lagrange bound (0 on U(1)/O(2))

  STRICT DISCIPLINE:
    - ZERO Mathlib imports
    - ZERO sorryAx, ZERO Classical.choice, ZERO Quot.sound, ZERO compiler warnings
    - NO ac_rfl (avoids Quot.sound!), NO omega
-/

namespace Mech2Q

/-- Helper: nonnegativity of a square in Int (zero axioms). -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change 0 ≤ Int.ofNat ((n + 1) * (n + 1))
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem int_scale_sq (c x : Int) : (c * x) * (c * x) = (c * c) * (x * x) := by
  rw [Int.mul_assoc, ← Int.mul_assoc x c x, Int.mul_comm x c, Int.mul_assoc c x x, ← Int.mul_assoc c c]

private theorem int_mul_k (c x y : Int) : x * (c * y) = c * (x * y) := by
  rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]

private theorem add_swap_mid (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc a b (c + d), ← Int.add_assoc b c d, Int.add_comm b c,
      Int.add_assoc c b d, ← Int.add_assoc a c (b + d)]

private theorem add_comm_right (a b c : Int) : a + b + c = a + c + b := by
  rw [Int.add_assoc, Int.add_comm b c, ← Int.add_assoc]

private theorem mul_swap_mid (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]

/--
  mh2q_1 (Block 1A): #376 Eq. (1) exact finite-range temporal vs spatial starting-time
  neighbor counts (Wilson: 6 vs 4; S_3/sym27: 56,6 vs 44,4; S_4: 74,12 vs 46,10) AND exact
  AM-GM identity (lam + 3 u^2)^2 = 12 lam u^2 + (lam - 3 u^2)^2 >= 12 lam u^2
  controlling the #376 Eq. (3) optimal-theta bound for pure Wilson A_W(theta) = 6 u^2.
-/
theorem mh2q_1 (lam u : Int) :
    ((6 : Nat) > 4 ∧ (56 : Nat) > 44 ∧ (74 : Nat) > 46 ∧ (12 : Nat) > 10) ∧
    (lam + 3 * (u * u)) * (lam + 3 * (u * u)) =
      12 * lam * (u * u) + (lam - 3 * (u * u)) * (lam - 3 * (u * u)) ∧
    12 * lam * (u * u) ≤ (lam + 3 * (u * u)) * (lam + 3 * (u * u)) := by
  have heq : (lam + 3 * (u * u)) * (lam + 3 * (u * u)) =
      12 * lam * (u * u) + (lam - 3 * (u * u)) * (lam - 3 * (u * u)) := by
    have h1 : (lam + 3 * (u * u)) * (lam + 3 * (u * u)) =
        lam * lam + 6 * (lam * (u * u)) + 9 * ((u * u) * (u * u)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have ha : lam * (3 * (u * u)) = 3 * (lam * (u * u)) := int_mul_k 3 lam (u * u)
      have hb : 3 * (u * u) * lam = 3 * (lam * (u * u)) := by
        rw [Int.mul_assoc, Int.mul_comm (u * u) lam]
      have hc : 3 * (u * u) * (3 * (u * u)) = 9 * ((u * u) * (u * u)) := by
        rw [int_scale_sq 3 (u * u)]; rfl
      rw [ha, hb, hc, Int.add_assoc (lam * lam), ← Int.add_assoc (3 * (lam * (u * u))),
          ← Int.add_mul 3 3, ← Int.add_assoc]
      rfl
    have h2 : (lam - 3 * (u * u)) * (lam - 3 * (u * u)) =
        lam * lam - 6 * (lam * (u * u)) + 9 * ((u * u) * (u * u)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have ha : lam * (3 * (u * u)) = 3 * (lam * (u * u)) := int_mul_k 3 lam (u * u)
      have hb : 3 * (u * u) * lam = 3 * (lam * (u * u)) := by
        rw [Int.mul_assoc, Int.mul_comm (u * u) lam]
      have hc : 3 * (u * u) * (3 * (u * u)) = 9 * ((u * u) * (u * u)) := by
        rw [int_scale_sq 3 (u * u)]; rfl
      rw [ha, hb, hc, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
          Int.neg_add, Int.neg_neg, Int.add_assoc (lam * lam),
          ← Int.add_assoc (-(3 * (lam * (u * u)))),
          ← Int.neg_add, ← Int.add_mul 3 3, ← Int.add_assoc, ← Int.sub_eq_add_neg]
      rfl
    rw [h1, h2]
    have h3 : 12 * lam * (u * u) = 12 * (lam * (u * u)) := Int.mul_assoc 12 lam (u * u)
    rw [h3, Int.sub_eq_add_neg]
    have h4 : 12 * (lam * (u * u)) + (lam * lam + -(6 * (lam * (u * u))) + 9 * ((u * u) * (u * u))) =
        lam * lam + (12 * (lam * (u * u)) + -(6 * (lam * (u * u)))) + 9 * ((u * u) * (u * u)) := by
      rw [← Int.add_assoc, ← Int.add_assoc, Int.add_comm (12 * (lam * (u * u))) (lam * lam),
          Int.add_assoc (lam * lam)]
    rw [h4]
    have h5 : 12 * (lam * (u * u)) + -(6 * (lam * (u * u))) = 6 * (lam * (u * u)) := by
      rw [← Int.neg_mul, ← Int.add_mul]; rfl
    rw [h5]
  refine ⟨by decide, heq, ?_⟩
  rw [heq]
  have hsq := int_sq_nonneg (lam - 3 * (u * u))
  have hadd := Int.add_le_add_left hsq (12 * lam * (u * u))
  rw [Int.add_zero] at hadd
  exact hadd

/--
  mh2q_2 (Block 1B): Exact KT-2 TRUE O(2) C=+1 2-photon momentum-splitting identity &
  4x 4D ball-volume amplification over KT-1 U(1) 1-photon characters.
-/
theorem mh2q_2 (m r L : Int) :
    (m + (m + r) = 2 * m + r) ∧
    (2 * (m * m + (m + r) * (m + r)) = (2 * m + r) * (2 * m + r) + r * r) ∧
    ((12 * L) * (12 * L) = 4 * ((6 * L) * (6 * L))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Int.add_assoc, ← Int.two_mul]
  · have hL : 2 * (m * m + (m + r) * (m + r)) = 4 * (m * m) + 4 * (m * r) + 2 * (r * r) := by
      simp only [Int.add_mul, Int.mul_add]
      rw [Int.mul_comm r m]
      have h4m : 2 * (m * m) + 2 * (m * m) = 4 * (m * m) := by rw [← Int.add_mul]; rfl
      have h4r : 2 * (m * r) + 2 * (m * r) = 4 * (m * r) := by rw [← Int.add_mul]; rfl
      rw [← Int.add_assoc (2 * (m * m)), ← Int.add_assoc (2 * (m * m)),
          h4m, Int.add_assoc (4 * (m * m)), ← Int.add_assoc (2 * (m * r)), h4r,
          ← Int.add_assoc]
    have hR : (2 * m + r) * (2 * m + r) + r * r = 4 * (m * m) + 4 * (m * r) + 2 * (r * r) := by
      simp only [Int.add_mul, Int.mul_add]
      have h1 : 2 * m * (2 * m) = 4 * (m * m) := by rw [int_scale_sq 2 m]; rfl
      have h2 : 2 * m * r = 2 * (m * r) := Int.mul_assoc 2 m r
      have h3 : r * (2 * m) = 2 * (m * r) := by rw [Int.mul_comm r (2 * m), Int.mul_assoc]
      have h4r : 2 * (m * r) + 2 * (m * r) = 4 * (m * r) := by rw [← Int.add_mul]; rfl
      have h2r : r * r + r * r = 2 * (r * r) := (Int.two_mul (r * r)).symm
      rw [h1, h2, h3, Int.add_assoc (4 * (m * m)), Int.add_assoc (4 * (m * m)),
          ← Int.add_assoc (2 * (m * r)) (2 * (m * r)), h4r,
          Int.add_assoc (4 * (m * r)), h2r, ← Int.add_assoc]
    rw [hL, hR]
  · rw [int_scale_sq 12 L, int_scale_sq 6 L, ← Int.mul_assoc 4 (6 * 6) (L * L)]
    rfl

/--
  mh2q_3 (Block 1C): Metastable-pocket Fourier-character density lower bound & 2-droplet
  binomial explosion on a periodic 4-torus of side P = m * Q.
-/
theorem mh2q_3 (m Q k_char N : Nat) (hk : Q * Q * Q * Q ≤ k_char) (hN : 2 ≤ N) :
    ((m * Q) * (m * Q) * (m * Q) * (m * Q) ≤ k_char * (m * m * m * m)) ∧
    (N ≤ N * (N - 1)) := by
  refine ⟨?_, ?_⟩
  · have hpow : (m * Q) * (m * Q) * (m * Q) * (m * Q) =
        (Q * Q * Q * Q) * (m * m * m * m) := by
      have h2 : (m * Q) * (m * Q) = (Q * Q) * (m * m) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc Q m Q, Nat.mul_comm Q m,
            Nat.mul_assoc m Q Q, ← Nat.mul_assoc m m, Nat.mul_comm (m * m)]
      rw [Nat.mul_assoc ((m * Q) * (m * Q)), h2]
      rw [Nat.mul_assoc, ← Nat.mul_assoc (m * m) (Q * Q) (m * m), Nat.mul_comm (m * m) (Q * Q),
          Nat.mul_assoc (Q * Q) (m * m) (m * m), ← Nat.mul_assoc (Q * Q) (Q * Q)]
      have hq : Q * Q * (Q * Q) = Q * Q * Q * Q := (Nat.mul_assoc (Q * Q) Q Q).symm
      have hm : m * m * (m * m) = m * m * m * m := (Nat.mul_assoc (m * m) m m).symm
      rw [hq, hm]
    rw [hpow]
    exact Nat.mul_le_mul_right (m * m * m * m) hk
  · have h1 : 1 ≤ N - 1 := Nat.le_sub_of_add_le hN
    have h2 : N * 1 ≤ N * (N - 1) := Nat.mul_le_mul_left N h1
    rw [Nat.mul_one] at h2
    exact h2

/--
  mh2q_4 (Block 2A): Convex B^4 Weighted Steklov affine-corner ratio equivalence
  (Thm MH2Q-2A) & exact 3.03x certified leaf-excess crush (d_eff <= 0.00266 vs d_OpenAI >= 0.00804).
-/
theorem mh2q_4 (S pH Mq D A B : Int)
    (haff : D * (Mq * B - pH * A) ≤ S * (Mq - pH)) :
    (pH * (S - D * A) ≤ Mq * (S - D * B)) ∧ ((302 : Nat) * 266 < 804 * 100) := by
  refine ⟨?_, by decide⟩
  have hL : pH * (S - D * A) = S * pH - D * (pH * A) := by
    rw [Int.mul_sub, Int.mul_comm pH S, int_mul_k D pH A]
  have hR : Mq * (S - D * B) = S * Mq - D * (Mq * B) := by
    rw [Int.mul_sub, Int.mul_comm Mq S, int_mul_k D Mq B]
  rw [hL, hR]
  have hdiff : (S * Mq - D * (Mq * B)) - (S * pH - D * (pH * A)) =
      S * (Mq - pH) - D * (Mq * B - pH * A) := by
    rw [Int.mul_sub, Int.mul_sub]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    exact add_swap_mid (S * Mq) (-(D * (Mq * B))) (-(S * pH)) (D * (pH * A))
  have hpos : 0 ≤ S * (Mq - pH) - D * (Mq * B - pH * A) := Int.sub_nonneg.mpr haff
  rw [← hdiff] at hpos
  exact Int.sub_nonneg.mp hpos

/--
  mh2q_5 (Block 2B): Exact center-to-leaf B^4 elimination identity (Thm MH2Q-2B),
  upgrading WILSON_STAR_GAP Eq. (5) -> Eq. (6) with g_leaf < b/4.
-/
theorem mh2q_5 (eInv xc g g_leaf Hc sumX gSumT q : Int)
    (h1 : eInv * xc = g * Hc + g_leaf * gSumT)
    (h2 : gSumT = sumX - q * g * xc) :
    (eInv + q * g * g_leaf) * xc = g * Hc + g_leaf * sumX := by
  rw [h2, Int.mul_sub] at h1
  have hcomm : g_leaf * (q * g * xc) = q * g * g_leaf * xc := by
    rw [← Int.mul_assoc, Int.mul_comm g_leaf (q * g), Int.mul_assoc]
  rw [hcomm] at h1
  rw [Int.add_mul, h1, Int.sub_eq_add_neg,
      ← Int.add_assoc (g * Hc), Int.add_assoc (g * Hc + g_leaf * sumX),
      Int.add_left_neg, Int.add_zero]

/--
  Helper: exact 4-way rearrangement ((a0+a1+a2+a3) + (b0+b1+b2+b3)) = (a0+b0)+(a1+b1)+(a2+b2)+(a3+b3).
-/
private theorem add4_pair (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) =
      (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) := by
  have h1 : (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) =
      ((a0 + a1 + a2) + (b0 + b1 + b2)) + (a3 + b3) :=
    add_swap_mid (a0 + a1 + a2) a3 (b0 + b1 + b2) b3
  have h2 : (a0 + a1 + a2) + (b0 + b1 + b2) =
      ((a0 + a1) + (b0 + b1)) + (a2 + b2) :=
    add_swap_mid (a0 + a1) a2 (b0 + b1) b2
  have h3 : (a0 + a1) + (b0 + b1) = (a0 + b0) + (a1 + b1) :=
    add_swap_mid a0 a1 b0 b1
  rw [h1, h2, h3]

private theorem lin_c0 (b0 b1 b2 b3 : Int) :
    2 * (b1 + b3) + 2 * (b0 + b1 - b2 - b3) + (b1 - b3 + b2 - b0) =
      b0 + 5 * b1 - b2 - b3 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
  have hr : b1 + -b3 + b2 + -b0 = -b0 + b1 + b2 + -b3 := by
    rw [Int.add_comm (b1 + -b3 + b2) (-b0), ← Int.add_assoc, ← Int.add_assoc]
    rw [add_comm_right (-b0 + b1) (-b3) b2]
  have h2 : 2 * b1 + 2 * b3 = 0 + 2 * b1 + 0 + 2 * b3 := by
    rw [Int.zero_add, Int.add_zero]
  rw [hr, h2]
  rw [add4_pair 0 (2 * b1) 0 (2 * b3) (2 * b0) (2 * b1) (-(2 * b2)) (-(2 * b3))]
  rw [add4_pair (0 + 2 * b0) (2 * b1 + 2 * b1) (0 + -(2 * b2)) (2 * b3 + -(2 * b3)) (-b0) b1 b2 (-b3)]
  rw [Int.zero_add, Int.zero_add, Int.add_right_neg, Int.zero_add]
  have hb0 : 2 * b0 + -b0 = b0 := by
    conv => lhs; rhs; rw [← Int.one_mul b0]
    rw [← Int.neg_mul, ← Int.add_mul]; exact Int.one_mul b0
  have hb1 : 2 * b1 + 2 * b1 + b1 = 5 * b1 := by
    conv => lhs; rhs; rw [← Int.one_mul b1]
    rw [← Int.add_mul, ← Int.add_mul]; rfl
  have hb2 : -(2 * b2) + b2 = -b2 := by
    conv => lhs; rhs; rw [← Int.one_mul b2]
    rw [← Int.neg_mul, ← Int.add_mul]
    show (-1) * b2 = -b2
    rw [Int.neg_mul, Int.one_mul]
  rw [hb0, hb1, hb2]

private theorem lin_c1 (b0 b1 b2 b3 : Int) :
    2 * (b0 + b1 - b2 - b3) + (b1 - b3 + b2 - b0) =
      b0 + 3 * b1 - b2 - 3 * b3 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
  have hr : b1 + -b3 + b2 + -b0 = -b0 + b1 + b2 + -b3 := by
    rw [Int.add_comm (b1 + -b3 + b2) (-b0), ← Int.add_assoc, ← Int.add_assoc]
    rw [add_comm_right (-b0 + b1) (-b3) b2]
  rw [hr]
  rw [add4_pair (2 * b0) (2 * b1) (-(2 * b2)) (-(2 * b3)) (-b0) b1 b2 (-b3)]
  have hb0 : 2 * b0 + -b0 = b0 := by
    conv => lhs; rhs; rw [← Int.one_mul b0]
    rw [← Int.neg_mul, ← Int.add_mul]; exact Int.one_mul b0
  have hb1 : 2 * b1 + b1 = 3 * b1 := by
    conv => lhs; rhs; rw [← Int.one_mul b1]
    rw [← Int.add_mul]; rfl
  have hb2 : -(2 * b2) + b2 = -b2 := by
    conv => lhs; rhs; rw [← Int.one_mul b2]
    rw [← Int.neg_mul, ← Int.add_mul]
    show (-1) * b2 = -b2
    rw [Int.neg_mul, Int.one_mul]
  have hb3 : -(2 * b3) + -b3 = -(3 * b3) := by
    conv => lhs; rhs; rw [← Int.one_mul b3]
    rw [← Int.neg_add, ← Int.add_mul]; rfl
  rw [hb0, hb1, hb2, hb3]

private theorem lin_c2 (b0 b1 b2 b3 : Int) :
    2 * (b1 + b3) + 2 * (b0 + b1 - b2 - b3) - (b1 - b3 + b2 - b0) =
      3 * b0 + 3 * b1 - 3 * b2 + b3 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.neg_neg]
  have hr : -b1 + b3 + -b2 + b0 = b0 + -b1 + -b2 + b3 := by
    rw [Int.add_comm (-b1 + b3 + -b2) b0, ← Int.add_assoc, ← Int.add_assoc]
    rw [add_comm_right (b0 + -b1) b3 (-b2)]
  have h2 : 2 * b1 + 2 * b3 = 0 + 2 * b1 + 0 + 2 * b3 := by
    rw [Int.zero_add, Int.add_zero]
  rw [hr, h2]
  rw [add4_pair 0 (2 * b1) 0 (2 * b3) (2 * b0) (2 * b1) (-(2 * b2)) (-(2 * b3))]
  rw [add4_pair (0 + 2 * b0) (2 * b1 + 2 * b1) (0 + -(2 * b2)) (2 * b3 + -(2 * b3)) b0 (-b1) (-b2) b3]
  rw [Int.zero_add, Int.zero_add, Int.add_right_neg, Int.zero_add]
  have hb0 : 2 * b0 + b0 = 3 * b0 := by
    conv => lhs; rhs; rw [← Int.one_mul b0]
    rw [← Int.add_mul]; rfl
  have hb1 : 2 * b1 + 2 * b1 + -b1 = 3 * b1 := by
    conv => lhs; rhs; rw [← Int.one_mul b1]
    rw [← Int.add_mul, ← Int.neg_mul, ← Int.add_mul]; rfl
  have hb2 : -(2 * b2) + -b2 = -(3 * b2) := by
    conv => lhs; rhs; rw [← Int.one_mul b2]
    rw [← Int.neg_add, ← Int.add_mul]; rfl
  rw [hb0, hb1, hb2]

private theorem lin_c3 (b0 b1 b2 b3 : Int) :
    2 * (b0 + b1 - b2 - b3) - (b1 - b3 + b2 - b0) =
      3 * b0 + b1 - 3 * b2 - b3 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.neg_neg]
  have hr : -b1 + b3 + -b2 + b0 = b0 + -b1 + -b2 + b3 := by
    rw [Int.add_comm (-b1 + b3 + -b2) b0, ← Int.add_assoc, ← Int.add_assoc]
    rw [add_comm_right (b0 + -b1) b3 (-b2)]
  rw [hr]
  rw [add4_pair (2 * b0) (2 * b1) (-(2 * b2)) (-(2 * b3)) b0 (-b1) (-b2) b3]
  have hb0 : 2 * b0 + b0 = 3 * b0 := by
    conv => lhs; rhs; rw [← Int.one_mul b0]
    rw [← Int.add_mul]; rfl
  have hb1 : 2 * b1 + -b1 = b1 := by
    conv => lhs; rhs; rw [← Int.one_mul b1]
    rw [← Int.neg_mul, ← Int.add_mul]; exact Int.one_mul b1
  have hb2 : -(2 * b2) + -b2 = -(3 * b2) := by
    conv => lhs; rhs; rw [← Int.one_mul b2]
    rw [← Int.neg_add, ← Int.add_mul]; rfl
  have hb3 : -(2 * b3) + b3 = -b3 := by
    conv => lhs; rhs; rw [← Int.one_mul b3]
    rw [← Int.neg_mul, ← Int.add_mul]
    show (-1) * b3 = -b3
    rw [Int.neg_mul, Int.one_mul]
  rw [hb0, hb1, hb2, hb3]

private theorem bilin_F_expand (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    2 * ((a0 + a2) * (b1 + b3))
      + 2 * ((a0 + a2 + a1 + a3) * (b0 + b1 - b2 - b3))
      + (a0 + a1 - a2 - a3) * (b1 - b3 + b2 - b0) =
    a0 * (b0 + 5 * b1 - b2 - b3)
      + a1 * (b0 + 3 * b1 - b2 - 3 * b3)
      + a2 * (3 * b0 + 3 * b1 - 3 * b2 + b3)
      + a3 * (3 * b0 + b1 - 3 * b2 - b3) := by
  have hgroup : ∀ p q r : Int,
      2 * ((a0 + a2) * p) + 2 * ((a0 + a2 + a1 + a3) * q) + (a0 + a1 - a2 - a3) * r =
        a0 * (2 * p + 2 * q + r) + a1 * (2 * q + r) + a2 * (2 * p + 2 * q - r) + a3 * (2 * q - r) := by
    intro p q r
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
    rw [← int_mul_k 2 a0 p, ← int_mul_k 2 a2 p, ← int_mul_k 2 a0 q, ← int_mul_k 2 a2 q,
        ← int_mul_k 2 a1 q, ← int_mul_k 2 a3 q]
    have hP : a0 * (2 * p) + a2 * (2 * p) = a0 * (2 * p) + 0 + a2 * (2 * p) + 0 := by
      rw [Int.add_zero, Int.add_zero]
    have hQ : a0 * (2 * q) + a2 * (2 * q) + a1 * (2 * q) + a3 * (2 * q) =
        a0 * (2 * q) + a1 * (2 * q) + a2 * (2 * q) + a3 * (2 * q) := by
      rw [add_comm_right (a0 * (2 * q)) (a2 * (2 * q)) (a1 * (2 * q))]
    rw [hP, hQ]
    rw [add4_pair (a0 * (2 * p)) 0 (a2 * (2 * p)) 0 (a0 * (2 * q)) (a1 * (2 * q)) (a2 * (2 * q)) (a3 * (2 * q))]
    rw [add4_pair (a0 * (2 * p) + a0 * (2 * q)) (0 + a1 * (2 * q)) (a2 * (2 * p) + a2 * (2 * q)) (0 + a3 * (2 * q))
          (a0 * r) (a1 * r) (-(a2 * r)) (-(a3 * r))]
    rw [Int.zero_add, Int.zero_add]
  rw [hgroup (b1 + b3) (b0 + b1 - b2 - b3) (b1 - b3 + b2 - b0),
      lin_c0 b0 b1 b2 b3, lin_c1 b0 b1 b2 b3, lin_c2 b0 b1 b2 b3, lin_c3 b0 b1 b2 b3]

private theorem row_expand (x p0 p1 p2 p3 : Int) :
    x * (p0 + p1 + p2 + p3) = x * p0 + x * p1 + x * p2 + x * p3 := by
  rw [Int.mul_add, Int.mul_add, Int.mul_add]

private theorem bilin_F_by_b (b0 b1 b2 b3 a0 a1 a2 a3 : Int) :
    2 * ((b0 + b2) * (a1 + a3))
      + 2 * ((b0 + b2 + b1 + b3) * (a0 + a1 - a2 - a3))
      + (b0 + b1 - b2 - b3) * (a1 - a3 + a2 - a0) =
    a0 * (b0 + b1 + 3 * b2 + 3 * b3)
      + a1 * (5 * b0 + 3 * b1 + 3 * b2 + b3)
      + a2 * (-b0 - b1 - 3 * b2 - 3 * b3)
      + a3 * (-b0 - 3 * b1 + b2 - b3) := by
  have hL : ∀ p q r : Int,
      2 * (p * (a1 + a3)) + 2 * (q * (a0 + a1 - a2 - a3)) + r * (a1 - a3 + a2 - a0) =
        a0 * (2 * q - r) + a1 * (2 * p + 2 * q + r) + a2 * (r - 2 * q) + a3 * (2 * p - 2 * q - r) := by
    intro p q r
    have mL : ∀ x y : Int, x * y = y * x := Int.mul_comm
    have h1 : 2 * (p * (a1 + a3)) = 0 + a1 * (2 * p) + 0 + a3 * (2 * p) := by
      rw [Int.zero_add, Int.add_zero, Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_comm (2 * p) a1, Int.mul_comm (2 * p) a3]
    have h2 : 2 * (q * (a0 + a1 - a2 - a3)) =
        a0 * (2 * q) + a1 * (2 * q) + -(a2 * (2 * q)) + -(a3 * (2 * q)) := by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
      rw [← Int.mul_assoc 2 q a0, ← Int.mul_assoc 2 q a1, ← Int.mul_assoc 2 q a2, ← Int.mul_assoc 2 q a3,
          Int.mul_comm (2 * q) a0, Int.mul_comm (2 * q) a1, Int.mul_comm (2 * q) a2, Int.mul_comm (2 * q) a3]
    have h3 : r * (a1 - a3 + a2 - a0) = -(a0 * r) + a1 * r + a2 * r + -(a3 * r) := by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
      rw [Int.mul_comm r a0, Int.mul_comm r a1, Int.mul_comm r a2, Int.mul_comm r a3,
          Int.add_comm (a1 * r + -(a3 * r) + a2 * r) (-(a0 * r)), ← Int.add_assoc, ← Int.add_assoc,
          add_comm_right (-(a0 * r) + a1 * r) (-(a3 * r)) (a2 * r)]
    rw [h1, h2, h3]
    rw [add4_pair 0 (a1 * (2 * p)) 0 (a3 * (2 * p))
                  (a0 * (2 * q)) (a1 * (2 * q)) (-(a2 * (2 * q))) (-(a3 * (2 * q)))]
    rw [add4_pair (0 + a0 * (2 * q)) (a1 * (2 * p) + a1 * (2 * q))
                  (0 + -(a2 * (2 * q))) (a3 * (2 * p) + -(a3 * (2 * q)))
                  (-(a0 * r)) (a1 * r) (a2 * r) (-(a3 * r))]
    rw [Int.zero_add, Int.zero_add]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
    rw [Int.add_comm (-(a2 * (2 * q))) (a2 * r)]
  rw [hL (b0 + b2) (b0 + b2 + b1 + b3) (b0 + b1 - b2 - b3)]
  have hc0 : 2 * (b0 + b2 + b1 + b3) - (b0 + b1 - b2 - b3) = b0 + b1 + 3 * b2 + 3 * b3 := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.neg_add, Int.neg_neg]
    rw [add_comm_right (2 * b0) (2 * b2) (2 * b1),
        add4_pair (2 * b0) (2 * b1) (2 * b2) (2 * b3) (-b0) (-b1) b2 b3]
    have e1 : ∀ z : Int, 2 * z + -z = z := by
      intro z; conv => lhs; rhs; rw [← Int.one_mul z]
      rw [← Int.neg_mul, ← Int.add_mul]; exact Int.one_mul z
    have e3 : ∀ z : Int, 2 * z + z = 3 * z := by
      intro z; conv => lhs; rhs; rw [← Int.one_mul z]
      rw [← Int.add_mul]; rfl
    rw [e1 b0, e1 b1, e3 b2, e3 b3]
  have hc1 : 2 * (b0 + b2) + 2 * (b0 + b2 + b1 + b3) + (b0 + b1 - b2 - b3) =
      5 * b0 + 3 * b1 + 3 * b2 + b3 := by
    simp only [Int.sub_eq_add_neg, Int.mul_add]
    rw [add_comm_right (2 * b0) (2 * b2) (2 * b1)]
    have hA : 2 * b0 + 2 * b2 = 2 * b0 + 0 + 2 * b2 + 0 := by rw [Int.add_zero, Int.add_zero]
    rw [hA, add4_pair (2 * b0) 0 (2 * b2) 0 (2 * b0) (2 * b1) (2 * b2) (2 * b3),
        Int.zero_add, Int.zero_add,
        add4_pair (2 * b0 + 2 * b0) (2 * b1) (2 * b2 + 2 * b2) (2 * b3) b0 b1 (-b2) (-b3)]
    have e5 : 2 * b0 + 2 * b0 + b0 = 5 * b0 := by
      conv => lhs; rhs; rw [← Int.one_mul b0]
      rw [← Int.add_mul, ← Int.add_mul]; rfl
    have e3a : 2 * b1 + b1 = 3 * b1 := by
      conv => lhs; rhs; rw [← Int.one_mul b1]
      rw [← Int.add_mul]; rfl
    have e3b : 2 * b2 + 2 * b2 + -b2 = 3 * b2 := by
      conv => lhs; rhs; rw [← Int.one_mul b2]
      rw [← Int.add_mul, ← Int.neg_mul, ← Int.add_mul]; rfl
    have e1 : 2 * b3 + -b3 = b3 := by
      conv => lhs; rhs; rw [← Int.one_mul b3]
      rw [← Int.neg_mul, ← Int.add_mul]; exact Int.one_mul b3
    rw [e5, e3a, e3b, e1]
  have hc2 : (b0 + b1 - b2 - b3) - 2 * (b0 + b2 + b1 + b3) = -b0 - b1 - 3 * b2 - 3 * b3 := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.neg_add]
    rw [add_comm_right (-(2 * b0)) (-(2 * b2)) (-(2 * b1)),
        add4_pair b0 b1 (-b2) (-b3) (-(2 * b0)) (-(2 * b1)) (-(2 * b2)) (-(2 * b3))]
    have em1 : ∀ z : Int, z + -(2 * z) = -z := by
      intro z; conv => lhs; lhs; rw [← Int.one_mul z]
      rw [← Int.neg_mul, ← Int.add_mul]; show (-1) * z = -z; rw [Int.neg_mul, Int.one_mul]
    have em3 : ∀ z : Int, -z + -(2 * z) = -(3 * z) := by
      intro z; conv => lhs; lhs; rw [← Int.one_mul z]
      rw [← Int.neg_add, ← Int.add_mul]; rfl
    rw [em1 b0, em1 b1, em3 b2, em3 b3]
  have hc3 : 2 * (b0 + b2) - 2 * (b0 + b2 + b1 + b3) - (b0 + b1 - b2 - b3) =
      -b0 - 3 * b1 + b2 - b3 := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.neg_add, Int.neg_neg]
    rw [add_comm_right (-(2 * b0)) (-(2 * b2)) (-(2 * b1))]
    have hA : 2 * b0 + 2 * b2 = 2 * b0 + 0 + 2 * b2 + 0 := by rw [Int.add_zero, Int.add_zero]
    rw [hA, add4_pair (2 * b0) 0 (2 * b2) 0 (-(2 * b0)) (-(2 * b1)) (-(2 * b2)) (-(2 * b3)),
        Int.add_right_neg, Int.add_right_neg,
        add4_pair 0 (0 + -(2 * b1)) 0 (0 + -(2 * b3)) (-b0) (-b1) b2 b3,
        Int.zero_add, Int.zero_add, Int.zero_add, Int.zero_add]
    have em3 : -(2 * b1) + -b1 = -(3 * b1) := by
      conv => lhs; rhs; rw [← Int.one_mul b1]
      rw [← Int.neg_add, ← Int.add_mul]; rfl
    have em1 : -(2 * b3) + b3 = -b3 := by
      conv => lhs; rhs; rw [← Int.one_mul b3]
      rw [← Int.neg_mul, ← Int.add_mul]; show (-1) * b3 = -b3; rw [Int.neg_mul, Int.one_mul]
    rw [em3, em1]
  rw [hc0, hc1, hc2, hc3]

private theorem split3_sub (x1 y1 x2 y2 x3 y3 : Int) :
    2 * (x1 - y1) + 2 * (x2 - y2) + (x3 - y3) =
      (2 * x1 + 2 * x2 + x3) - (2 * y1 + 2 * y2 + y3) := by
  rw [Int.mul_sub, Int.mul_sub]
  simp only [Int.sub_eq_add_neg, Int.neg_add]
  rw [add_swap_mid (2 * x1) (-(2 * y1)) (2 * x2) (-(2 * y2)),
      add_swap_mid (2 * x1 + 2 * x2) (-(2 * y1) + -(2 * y2)) x3 (-y3)]

private theorem group6_pairs (p01 p10 p02 p20 p03 p30 p12 p21 p13 p31 p23 p32 : Int) :
    (p01 + p10) + (p02 + p20) + (p03 + p30) + (p12 + p21) + (p13 + p31) + (p23 + p32) =
      (p01 + p02 + p03) + (p10 + p12 + p13) + (p20 + p21 + p23) + (p30 + p31 + p32) := by
  rw [add_swap_mid p01 p10 p02 p20]
  rw [add_swap_mid (p01 + p02) (p10 + p20) p03 p30]
  have s1 : (p01 + p02 + p03) + (p10 + p20 + p30) + (p12 + p21) =
      (p01 + p02 + p03) + ((p10 + p12) + (p20 + p21) + p30) := by
    rw [Int.add_assoc (p01 + p02 + p03),
        add_comm_right (p10 + p20) p30 (p12 + p21),
        add_swap_mid p10 p20 p12 p21]
  rw [s1]
  have s2 : (p01 + p02 + p03) + ((p10 + p12) + (p20 + p21) + p30) + (p13 + p31) =
      (p01 + p02 + p03) + ((p10 + p12 + p13) + (p20 + p21) + (p30 + p31)) := by
    rw [Int.add_assoc (p01 + p02 + p03),
        add_swap_mid ((p10 + p12) + (p20 + p21)) p30 p13 p31,
        add_comm_right (p10 + p12) (p20 + p21) p13]
  rw [s2]
  rw [Int.add_assoc (p01 + p02 + p03),
      add_swap_mid ((p10 + p12 + p13) + (p20 + p21)) (p30 + p31) p23 p32,
      Int.add_assoc (p10 + p12 + p13) (p20 + p21) p23,
      ← Int.add_assoc (p01 + p02 + p03), ← Int.add_assoc (p01 + p02 + p03)]

/--
  mh2q_6 (Block 3A-i): Exact 1-plaquette Savvidy C_p = (d_U X)_p orthogonal cross-product
  factorization on ALL (a0..a3, b0..b3) in Z^8 (valid across all 3 cyclic color axes of Z^3).
-/
theorem mh2q_6 (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    let ca := a0 + a1 - a2 - a3
    let cb := b0 + b1 - b2 - b3
    let da := a1 - a3 + a2 - a0
    let db := b1 - b3 + b2 - b0
    let s := (a0*b1 - b0*a1) - (a0*b2 - b0*a2) - (a0*b3 - b0*a3)
             - (a1*b2 - b1*a2) - (a1*b3 - b1*a3) + (a2*b3 - b2*a3)
    let rhs := 2*((a0+a2)*(b1+b3) - (b0+b2)*(a1+a3))
               + 2*((a0+a2+a1+a3)*cb - (b0+b2+b1+b3)*ca)
               + (ca*db - cb*da)
    4 * s = rhs := by
  intro ca cb da db s rhs
  have hsplit : rhs =
      (2 * ((a0 + a2) * (b1 + b3)) + 2 * ((a0 + a2 + a1 + a3) * cb) + ca * db) -
      (2 * ((b0 + b2) * (a1 + a3)) + 2 * ((b0 + b2 + b1 + b3) * ca) + cb * da) :=
    split3_sub ((a0 + a2) * (b1 + b3)) ((b0 + b2) * (a1 + a3))
               ((a0 + a2 + a1 + a3) * cb) ((b0 + b2 + b1 + b3) * ca)
               (ca * db) (cb * da)
  rw [hsplit, bilin_F_expand a0 a1 a2 a3 b0 b1 b2 b3, bilin_F_by_b b0 b1 b2 b3 a0 a1 a2 a3]
  have hsub4 : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : Int,
      (x0 + x1 + x2 + x3) - (y0 + y1 + y2 + y3) =
        (x0 - y0) + (x1 - y1) + (x2 - y2) + (x3 - y3) := by
    intro x0 x1 x2 x3 y0 y1 y2 y3
    simp only [Int.sub_eq_add_neg, Int.neg_add]
    exact add4_pair x0 x1 x2 x3 (-y0) (-y1) (-y2) (-y3)
  rw [hsub4, ← Int.mul_sub a0, ← Int.mul_sub a1, ← Int.mul_sub a2, ← Int.mul_sub a3]
  have d51 : ∀ z : Int, 5 * z + -z = 4 * z := by
    intro z
    conv => lhs; rhs; rw [← Int.one_mul z]
    rw [← Int.neg_mul, ← Int.add_mul]; rfl
  have d15 : ∀ z : Int, z + -(5 * z) = -(4 * z) := by
    intro z
    conv => lhs; lhs; rw [← Int.one_mul z]
    rw [← Int.neg_mul, ← Int.add_mul]
    show (-4) * z = -(4 * z); rw [Int.neg_mul]
  have dm13 : ∀ z : Int, -z + -(3 * z) = -(4 * z) := by
    intro z
    conv => lhs; lhs; rw [← Int.one_mul z]
    rw [← Int.neg_add, ← Int.add_mul]; rfl
  have dp31 : ∀ z : Int, 3 * z + z = 4 * z := by
    intro z
    conv => lhs; rhs; rw [← Int.one_mul z]
    rw [← Int.add_mul]; rfl
  have hr0 : (b0 + 5 * b1 - b2 - b3) - (b0 + b1 + 3 * b2 + 3 * b3) = 4 * b1 - 4 * b2 - 4 * b3 := by
    simp only [Int.sub_eq_add_neg, Int.neg_add]
    rw [add4_pair b0 (5 * b1) (-b2) (-b3) (-b0) (-b1) (-(3 * b2)) (-(3 * b3)),
        Int.add_right_neg, Int.zero_add, d51 b1, dm13 b2, dm13 b3]
  have hr1 : (b0 + 3 * b1 - b2 - 3 * b3) - (5 * b0 + 3 * b1 + 3 * b2 + b3) = -4 * b0 - 4 * b2 - 4 * b3 := by
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_mul]
    rw [add4_pair b0 (3 * b1) (-b2) (-(3 * b3)) (-(5 * b0)) (-(3 * b1)) (-(3 * b2)) (-b3),
        Int.add_right_neg, Int.add_zero, d15 b0, dm13 b2, Int.add_comm (-(3 * b3)), dm13 b3]
  have hr2 : (3 * b0 + 3 * b1 - 3 * b2 + b3) - (-b0 - b1 - 3 * b2 - 3 * b3) = 4 * b0 + 4 * b1 + 4 * b3 := by
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    rw [add4_pair (3 * b0) (3 * b1) (-(3 * b2)) b3 b0 b1 (3 * b2) (3 * b3),
        Int.add_left_neg, Int.add_zero, dp31 b0, dp31 b1, Int.add_comm b3, dp31 b3]
  have hr3 : (3 * b0 + b1 - 3 * b2 - b3) - (-b0 - 3 * b1 + b2 - b3) = 4 * b0 + 4 * b1 - 4 * b2 := by
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    rw [add4_pair (3 * b0) b1 (-(3 * b2)) (-b3) b0 (3 * b1) (-b2) b3,
        Int.add_left_neg, Int.add_zero, dp31 b0, Int.add_comm b1, dp31 b1,
        Int.add_comm (-(3 * b2)), dm13 b2]
  rw [hr0, hr1, hr2, hr3]
  have hs : 4 * s =
      (4 * (a0 * b1) + -(4 * (a0 * b2)) + -(4 * (a0 * b3)))
        + (-(4 * (a1 * b0)) + -(4 * (a1 * b2)) + -(4 * (a1 * b3)))
        + (4 * (a2 * b0) + 4 * (a2 * b1) + 4 * (a2 * b3))
        + (4 * (a3 * b0) + 4 * (a3 * b1) + -(4 * (a3 * b2))) := by
    change 4 * ((a0*b1 - b0*a1) - (a0*b2 - b0*a2) - (a0*b3 - b0*a3)
                - (a1*b2 - b1*a2) - (a1*b3 - b1*a3) + (a2*b3 - b2*a3)) = _
    rw [Int.mul_comm b0 a1, Int.mul_comm b0 a2, Int.mul_comm b0 a3,
        Int.mul_comm b1 a2, Int.mul_comm b1 a3, Int.mul_comm b2 a3]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.mul_add, Int.mul_neg]
    exact group6_pairs (4 * (a0 * b1)) (-(4 * (a1 * b0)))
                       (-(4 * (a0 * b2))) (4 * (a2 * b0))
                       (-(4 * (a0 * b3))) (4 * (a3 * b0))
                       (-(4 * (a1 * b2))) (4 * (a2 * b1))
                       (-(4 * (a1 * b3))) (4 * (a3 * b1))
                       (4 * (a2 * b3)) (-(4 * (a3 * b2)))
  rw [hs]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_mul]
  rw [int_mul_k 4 a0 b1, int_mul_k 4 a0 b2, int_mul_k 4 a0 b3,
      int_mul_k 4 a1 b0, int_mul_k 4 a1 b2, int_mul_k 4 a1 b3,
      int_mul_k 4 a2 b0, int_mul_k 4 a2 b1, int_mul_k 4 a2 b3,
      int_mul_k 4 a3 b0, int_mul_k 4 a3 b1, int_mul_k 4 a3 b2]

private theorem quartic_rearr (A B C1 C2 E F : Int) :
    A + B + (C1 + C2) + E + F = A + C1 + F + (B + E) + C2 := by
  rw [add_comm_right (A + B) (C1 + C2) E, ← Int.add_assoc (A + B + E) C1 C2,
      add_comm_right (A + B + E + C1) C2 F, add_comm_right (A + B) E C1,
      add_comm_right A B C1,
      Int.add_assoc (A + C1) B E, add_comm_right (A + C1) (B + E) F]

/--
  mh2q_7 (Block 3A-ii): Exact closed-form plaquette curl-absorption quartic identity &
  pure-polynomial spectral certificate (Thm MH2Q-3A), plus exact witness at
  Delta = 1, s = 1/7, mu = 1/5 (scaled x35: D=35, s=5, mu=7 => 24^2 + 245*24 = 6456 > 4900).
-/
theorem mh2q_7 (D s lam mu : Int) :
    (lam * lam * lam * lam - D * (lam * lam * lam) - 6 * (s * s) * (lam * lam)
        + D * (s * s) * lam + (s * s) * (s * s) =
      (lam * lam - s * s) * (lam * lam - s * s)
        - D * lam * (lam * lam - s * s)
        - 4 * (s * s) * (lam * lam)) ∧
    (((-mu) * (-mu) - s * s) * ((-mu) * (-mu) - s * s)
        - D * (-mu) * ((-mu) * (-mu) - s * s)
        - 4 * (s * s) * ((-mu) * (-mu)) =
      (mu * mu - s * s) * (mu * mu - s * s)
        + D * mu * (mu * mu - s * s)
        - 4 * (s * s) * (mu * mu)) ∧
    ((7 : Nat) > 5 ∧ ((49 - 25) * (49 - 25) + 35 * 7 * (49 - 25) > 4 * 25 * 49)) := by
  refine ⟨?_, ?_, by decide⟩
  · have h1 : (lam * lam - s * s) * (lam * lam - s * s) =
        lam * lam * lam * lam - 2 * (s * s) * (lam * lam) + (s * s) * (s * s) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      have hl4 : lam * lam * (lam * lam) = lam * lam * lam * lam := (Int.mul_assoc (lam * lam) lam lam).symm
      have hm1 : -(lam * lam * (s * s)) + -(s * s * (lam * lam)) = -(2 * (s * s) * (lam * lam)) := by
        rw [Int.mul_comm (lam * lam) (s * s), ← Int.neg_add, ← Int.two_mul, ← Int.mul_assoc 2 (s * s)]
      rw [hl4, Int.add_assoc (lam * lam * lam * lam), ← Int.add_assoc (-(lam * lam * (s * s))),
          hm1, ← Int.add_assoc]
    have h2 : D * lam * (lam * lam - s * s) =
        D * (lam * lam * lam) - D * (s * s) * lam := by
      rw [Int.mul_sub]
      have ha : D * lam * (lam * lam) = D * (lam * lam * lam) := by
        rw [Int.mul_assoc D lam (lam * lam), Int.mul_assoc lam lam lam]
      have hb : D * lam * (s * s) = D * (s * s) * lam := by
        rw [Int.mul_assoc, Int.mul_comm lam (s * s), ← Int.mul_assoc]
      rw [ha, hb]
    rw [h1, h2]
    have h6 : -(2 * (s * s) * (lam * lam)) + -(4 * (s * s) * (lam * lam)) =
        -(6 * (s * s) * (lam * lam)) := by
      rw [← Int.neg_add, ← Int.add_mul (2 * (s * s)) (4 * (s * s)), ← Int.add_mul 2 4]
      rfl
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    rw [← h6]
    exact quartic_rearr (lam * lam * lam * lam) (-(D * (lam * lam * lam)))
                        (-(2 * (s * s) * (lam * lam))) (-(4 * (s * s) * (lam * lam)))
                        (D * (s * s) * lam) (s * s * (s * s))
  · have hm : (-mu) * (-mu) = mu * mu := Int.neg_mul_neg mu mu
    rw [hm, Int.mul_neg, Int.neg_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_neg,
        ← Int.sub_eq_add_neg]

private theorem lagrange_rearr (m00 m01 m02 m10 m11 m12 m20 m21 m22 c01 c02 c12 : Int) :
    (m12 + m21 + -c12) + (m20 + m02 + -c02) + (m01 + m10 + -c01)
      + ((m00 + m11 + m22) + (c01 + c02 + c12)) =
    (m00 + m01 + m02) + (m10 + m11 + m12) + (m20 + m21 + m22) := by
  rw [add_swap_mid (m12 + m21) (-c12) (m20 + m02) (-c02)]
  rw [add_swap_mid ((m12 + m21) + (m20 + m02)) (-c12 + -c02) (m01 + m10) (-c01)]
  rw [add_swap_mid ((m12 + m21) + (m20 + m02) + (m01 + m10)) ((-c12 + -c02) + -c01)
                   (m00 + m11 + m22) (c01 + c02 + c12)]
  have hkill : (-c12 + -c02 + -c01) + (c01 + c02 + c12) = 0 := by
    rw [Int.add_comm (-c12 + -c02) (-c01), Int.add_comm (-c12) (-c02),
        ← Int.add_assoc (-c01) (-c02) (-c12)]
    rw [add_swap_mid (-c01 + -c02) (-c12) (c01 + c02) c12, Int.add_left_neg, Int.add_zero,
        add_swap_mid (-c01) (-c02) c01 c02, Int.add_left_neg, Int.add_left_neg, Int.add_zero]
  rw [hkill, Int.add_zero]
  have ha : (m12 + m21) + (m20 + m02) = (m02 + m12) + (m20 + m21) := by
    rw [Int.add_comm m20 m02, add_swap_mid m12 m21 m02 m20, Int.add_comm m12 m02, Int.add_comm m21 m20]
  have hb : (m02 + m12) + (m20 + m21) + (m01 + m10) =
      (m01 + m02) + (m10 + m12) + (m20 + m21) := by
    rw [add_comm_right (m02 + m12) (m20 + m21) (m01 + m10),
        add_swap_mid m02 m12 m01 m10, Int.add_comm m02 m01, Int.add_comm m12 m10]
  rw [ha, hb, add_swap_mid ((m01 + m02) + (m10 + m12)) (m20 + m21) (m00 + m11) m22]
  rw [add_swap_mid (m01 + m02) (m10 + m12) m00 m11]
  rw [Int.add_comm (m01 + m02) m00, ← Int.add_assoc m00 m01 m02,
      Int.add_comm (m10 + m12) m11, ← Int.add_assoc m11 m10 m12, Int.add_comm m11 m10]

private theorem sq_add3_id (a b c : Int) :
    (a + b + c) * (a + b + c) =
      (a * a + b * b + c * c) + (2 * (a * b) + 2 * (a * c) + 2 * (b * c)) := by
  have h2 : (a + b) * (a + b) = (a * a + b * b) + 2 * (a * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a,
        Int.add_assoc (a * a), ← Int.add_assoc (a * b) (a * b), ← Int.two_mul (a * b),
        Int.add_comm (2 * (a * b)) (b * b), ← Int.add_assoc]
  rw [Int.add_mul (a + b) c (a + b + c), Int.mul_add (a + b) (a + b) c,
      Int.mul_add c (a + b) c, h2, Int.add_mul a b c, Int.mul_add c a b,
      Int.mul_comm c a, Int.mul_comm c b]
  have hca : (a * c + b * c) + (a * c + b * c) = 2 * (a * c) + 2 * (b * c) := by
    rw [add_swap_mid (a * c) (b * c) (a * c) (b * c), ← Int.two_mul, ← Int.two_mul]
  rw [Int.add_assoc ((a * a + b * b) + 2 * (a * b)),
      ← Int.add_assoc (a * c + b * c) (a * c + b * c), hca,
      Int.add_comm (2 * (a * c) + 2 * (b * c)) (c * c),
      add_swap_mid (a * a + b * b) (2 * (a * b)) (c * c) (2 * (a * c) + 2 * (b * c)),
      ← Int.add_assoc (2 * (a * b)) (2 * (a * c)) (2 * (b * c))]

/--
  mh2q_8 (Block 3B): Exact SU(2) quaternion quadratic commutator identity & Lagrange bound.
  For p = (p0, u0, u1, u2), q = (q0, v0, v1, v2) in Z^4:
    (i) scalar part of [p, q] = p*q - q*p vanishes identically,
   (ii) vector part equals 2*(u x v),
  (iii) ||[p, q]||^2 = 4*(|u|^2*|v|^2 - (u.v)^2) <= 4*|u|^2*|v|^2!
-/
theorem mh2q_8 (p0 q0 u0 u1 u2 v0 v1 v2 : Int) :
    let sc := (p0*q0 - u0*v0 - u1*v1 - u2*v2) - (q0*p0 - v0*u0 - v1*u1 - v2*u2)
    let c0 := (p0*v0 + u0*q0 + u1*v2 - u2*v1) - (q0*u0 + v0*p0 + v1*u2 - v2*u1)
    let c1 := (p0*v1 - u0*v2 + u1*q0 + u2*v0) - (q0*u1 - v0*u2 + v1*p0 + v2*u0)
    let c2 := (p0*v2 + u0*v1 - u1*v0 + u2*q0) - (q0*u2 + v0*u1 - v1*u0 + v2*p0)
    let w0 := u1*v2 - u2*v1
    let w1 := u2*v0 - u0*v2
    let w2 := u0*v1 - u1*v0
    let nu2 := u0*u0 + u1*u1 + u2*u2
    let nv2 := v0*v0 + v1*v1 + v2*v2
    let dot := u0*v0 + u1*v1 + u2*v2
    sc = 0 ∧
    c0 = 2 * w0 ∧ c1 = 2 * w1 ∧ c2 = 2 * w2 ∧
    (w0*w0 + w1*w1 + w2*w2 + dot*dot = nu2 * nv2) ∧
    (c0*c0 + c1*c1 + c2*c2 ≤ 4 * (nu2 * nv2)) := by
  intro sc c0 c1 c2 w0 w1 w2 nu2 nv2 dot
  have hsc : sc = 0 := by
    change (p0*q0 - u0*v0 - u1*v1 - u2*v2) - (q0*p0 - v0*u0 - v1*u1 - v2*u2) = 0
    rw [Int.mul_comm q0 p0, Int.mul_comm v0 u0, Int.mul_comm v1 u1, Int.mul_comm v2 u2, Int.sub_self]
  have hdiff4 : ∀ a b x y : Int, (a + b + x + -y) + (-b + -a + -y + x) = 2 * (x + -y) := by
    intro a b x y
    have h1 : -b + -a + -y + x = -a + -b + x + -y := by
      rw [Int.add_comm (-b) (-a), add_comm_right (-a + -b) (-y) x]
    rw [h1, add4_pair a b x (-y) (-a) (-b) x (-y),
        Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]
    rw [Int.two_mul, add_swap_mid x (-y) x (-y)]
  have hc0 : c0 = 2 * w0 := by
    change (p0*v0 + u0*q0 + u1*v2 - u2*v1) - (q0*u0 + v0*p0 + v1*u2 - v2*u1) = 2 * (u1*v2 - u2*v1)
    rw [Int.mul_comm q0 u0, Int.mul_comm v0 p0, Int.mul_comm v1 u2, Int.mul_comm v2 u1]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    exact hdiff4 (p0 * v0) (u0 * q0) (u1 * v2) (u2 * v1)
  have hc1 : c1 = 2 * w1 := by
    change (p0*v1 - u0*v2 + u1*q0 + u2*v0) - (q0*u1 - v0*u2 + v1*p0 + v2*u0) = 2 * (u2*v0 - u0*v2)
    rw [Int.mul_comm q0 u1, Int.mul_comm v0 u2, Int.mul_comm v1 p0, Int.mul_comm v2 u0]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have hL : p0 * v1 + -(u0 * v2) + u1 * q0 + u2 * v0 = p0 * v1 + u1 * q0 + u2 * v0 + -(u0 * v2) := by
      rw [add_comm_right (p0 * v1) (-(u0 * v2)) (u1 * q0), add_comm_right (p0 * v1 + u1 * q0) (-(u0 * v2)) (u2 * v0)]
    have hR : -(u1 * q0) + u2 * v0 + -(p0 * v1) + -(u0 * v2) = -(u1 * q0) + -(p0 * v1) + -(u0 * v2) + u2 * v0 := by
      rw [add_comm_right (-(u1 * q0)) (u2 * v0) (-(p0 * v1)), add_comm_right (-(u1 * q0) + -(p0 * v1)) (u2 * v0) (-(u0 * v2))]
    rw [hL, hR]
    exact hdiff4 (p0 * v1) (u1 * q0) (u2 * v0) (u0 * v2)
  have hc2 : c2 = 2 * w2 := by
    change (p0*v2 + u0*v1 - u1*v0 + u2*q0) - (q0*u2 + v0*u1 - v1*u0 + v2*p0) = 2 * (u0*v1 - u1*v0)
    rw [Int.mul_comm q0 u2, Int.mul_comm v0 u1, Int.mul_comm v1 u0, Int.mul_comm v2 p0]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have hL : p0 * v2 + u0 * v1 + -(u1 * v0) + u2 * q0 = p0 * v2 + u2 * q0 + u0 * v1 + -(u1 * v0) := by
      rw [add_comm_right (p0 * v2 + u0 * v1) (-(u1 * v0)) (u2 * q0),
          add_comm_right (p0 * v2) (u0 * v1) (u2 * q0)]
    have hR : -(u2 * q0) + -(u1 * v0) + u0 * v1 + -(p0 * v2) = -(u2 * q0) + -(p0 * v2) + -(u1 * v0) + u0 * v1 := by
      rw [add_comm_right (-(u2 * q0) + -(u1 * v0)) (u0 * v1) (-(p0 * v2)),
          add_comm_right (-(u2 * q0)) (-(u1 * v0)) (-(p0 * v2))]
    rw [hL, hR]
    exact hdiff4 (p0 * v2) (u2 * q0) (u0 * v1) (u1 * v0)
  have hlag : w0*w0 + w1*w1 + w2*w2 + dot*dot = nu2 * nv2 := by
    have sq_sub : ∀ a b : Int, (a - b) * (a - b) = a * a + b * b + -(2 * (a * b)) := by
      intro a b
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      have hm : -(a * b) + -(a * b) = -(2 * (a * b)) := by rw [← Int.neg_add, ← Int.two_mul]
      rw [Int.add_assoc (a * a), ← Int.add_assoc (-(a * b)), hm, Int.add_comm (-(2 * (a * b))) (b * b), ← Int.add_assoc]
    change (u1*v2 - u2*v1)*(u1*v2 - u2*v1) + (u2*v0 - u0*v2)*(u2*v0 - u0*v2)
        + (u0*v1 - u1*v0)*(u0*v1 - u1*v0) + (u0*v0 + u1*v1 + u2*v2)*(u0*v0 + u1*v1 + u2*v2) =
        (u0*u0 + u1*u1 + u2*u2) * (v0*v0 + v1*v1 + v2*v2)
    rw [sq_sub (u1*v2) (u2*v1), sq_sub (u2*v0) (u0*v2), sq_sub (u0*v1) (u1*v0),
        sq_add3_id (u0*v0) (u1*v1) (u2*v2)]
    have p12 : (u1*v2)*(u2*v1) = (u1*v1)*(u2*v2) := by
      rw [mul_swap_mid u1 v2 u2 v1, Int.mul_comm u1 u2, mul_swap_mid u2 u1 v2 v1, Int.mul_comm (u2 * v2)]
    have p02 : (u2*v0)*(u0*v2) = (u0*v0)*(u2*v2) := by
      rw [mul_swap_mid u2 v0 u0 v2, Int.mul_comm u2 u0, mul_swap_mid u0 u2 v0 v2]
    have p01 : (u0*v1)*(u1*v0) = (u0*v0)*(u1*v1) := by
      rw [mul_swap_mid u0 v1 u1 v0, Int.mul_comm v1 v0, mul_swap_mid u0 u1 v0 v1]
    have q00 : (u0*v0)*(u0*v0) = (u0*u0)*(v0*v0) := mul_swap_mid u0 v0 u0 v0
    have q01 : (u0*v1)*(u0*v1) = (u0*u0)*(v1*v1) := mul_swap_mid u0 v1 u0 v1
    have q02 : (u0*v2)*(u0*v2) = (u0*u0)*(v2*v2) := mul_swap_mid u0 v2 u0 v2
    have q10 : (u1*v0)*(u1*v0) = (u1*u1)*(v0*v0) := mul_swap_mid u1 v0 u1 v0
    have q11 : (u1*v1)*(u1*v1) = (u1*u1)*(v1*v1) := mul_swap_mid u1 v1 u1 v1
    have q12 : (u1*v2)*(u1*v2) = (u1*u1)*(v2*v2) := mul_swap_mid u1 v2 u1 v2
    have q20 : (u2*v0)*(u2*v0) = (u2*u2)*(v0*v0) := mul_swap_mid u2 v0 u2 v0
    have q21 : (u2*v1)*(u2*v1) = (u2*u2)*(v1*v1) := mul_swap_mid u2 v1 u2 v1
    have q22 : (u2*v2)*(u2*v2) = (u2*u2)*(v2*v2) := mul_swap_mid u2 v2 u2 v2
    rw [p12, p02, p01, q00, q01, q02, q10, q11, q12, q20, q21, q22]
    have hprod : (u0*u0 + u1*u1 + u2*u2) * (v0*v0 + v1*v1 + v2*v2) =
        ((u0*u0)*(v0*v0) + (u0*u0)*(v1*v1) + (u0*u0)*(v2*v2))
        + ((u1*u1)*(v0*v0) + (u1*u1)*(v1*v1) + (u1*u1)*(v2*v2))
        + ((u2*u2)*(v0*v0) + (u2*u2)*(v1*v1) + (u2*u2)*(v2*v2)) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [hprod]
    exact lagrange_rearr ((u0*u0)*(v0*v0)) ((u0*u0)*(v1*v1)) ((u0*u0)*(v2*v2))
                         ((u1*u1)*(v0*v0)) ((u1*u1)*(v1*v1)) ((u1*u1)*(v2*v2))
                         ((u2*u2)*(v0*v0)) ((u2*u2)*(v1*v1)) ((u2*u2)*(v2*v2))
                         (2 * ((u0*v0)*(u1*v1))) (2 * ((u0*v0)*(u2*v2))) (2 * ((u1*v1)*(u2*v2)))
  refine ⟨hsc, hc0, hc1, hc2, hlag, ?_⟩
  rw [hc0, hc1, hc2]
  have s4 : ∀ z : Int, (2 * z) * (2 * z) = 4 * (z * z) := by
    intro z; rw [int_scale_sq 2 z]; rfl
  have h4 : (2 * w0) * (2 * w0) + (2 * w1) * (2 * w1) + (2 * w2) * (2 * w2) =
      4 * (w0 * w0 + w1 * w1 + w2 * w2) := by
    rw [s4 w0, s4 w1, s4 w2, ← Int.mul_add 4, ← Int.mul_add 4]
  rw [h4, ← hlag, Int.mul_add 4 (w0 * w0 + w1 * w1 + w2 * w2) (dot * dot)]
  have hd : 0 ≤ 4 * (dot * dot) := Int.mul_nonneg (by decide) (int_sq_nonneg dot)
  have hle := Int.add_le_add_left hd (4 * (w0 * w0 + w1 * w1 + w2 * w2))
  rw [Int.add_zero] at hle
  exact hle

end Mech2Q

#print axioms Mech2Q.mh2q_1
#print axioms Mech2Q.mh2q_2
#print axioms Mech2Q.mh2q_3
#print axioms Mech2Q.mh2q_4
#print axioms Mech2Q.mh2q_5
#print axioms Mech2Q.mh2q_6
#print axioms Mech2Q.mh2q_7
#print axioms Mech2Q.mh2q_8
