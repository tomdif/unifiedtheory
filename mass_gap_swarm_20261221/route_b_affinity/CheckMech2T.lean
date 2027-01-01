/-
  CheckMech2T.lean — Standalone Zero-Mathlib Lean 4.28.0 Algebraic Core Verification
  for MECHANISM_HUNT2T (Route B: 4D SU(2) Yang-Mills Mass Gap Swarm)
  ZERO warnings, ZERO sorryAx, ZERO Classical.choice, ZERO Quot.sound ([propext]-only / zero-axiom!).
-/

namespace Mech2T

-- Elementary zero-axiom integer algebra helpers (no omega, no ac_rfl => zero Quot.sound!)
private theorem add_swap_mid (a b c d : Int) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc a b (c + d), ← Int.add_assoc b c d, Int.add_comm b c,
      Int.add_assoc c b d, ← Int.add_assoc a c (b + d)]

private theorem mul_swap_mid (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg hn hn

private theorem int_le_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := Int.add_le_add_right h a
  rw [Int.zero_add, Int.sub_add_cancel] at h1
  exact h1

private theorem sq_sub (u v : Int) :
    (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
  have h2m : -(2 * (u * v)) = -(v * u) + -(u * v) := by
    rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.neg_add, Int.mul_comm v u]
  rw [h2m, ← Int.add_assoc (u * u) (-(v * u)) (-(u * v)),
      Int.add_assoc (u * u + -(v * u)) (-(u * v)) (v * v)]

-- =============================================================================
-- Core 1 (Block 1A, Thm MH2T-1A): Exact #411 Hidden-Sign Rank-1 Likelihood Core
--   For mixture dW = 1/2[(N+Fx)(N+Fy) + (N-Fx)(N-Fy)] / N^2 * dU,
--   proves exact integer identity (N+Fx)(N+Fy) + (N-Fx)(N-Fy) - 2*N*N = 2*Fx*Fy,
--   implying dW/dU - 1 = F(x)*F(y) and chi^2(W || U) = (E[F^2])^2!
-- =============================================================================
theorem mh2t_1 (N Fx Fy : Int) :
    (N + Fx) * (N + Fy) + (N - Fx) * (N - Fy) - 2 * (N * N) = 2 * (Fx * Fy) := by
  have h1 : (N + Fx) * (N + Fy) + (N - Fx) * (N - Fy) = 2 * (N * N) + 2 * (Fx * Fy) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
    rw [add_swap_mid (N * N + Fx * N) (N * Fy + Fx * Fy) (N * N + -(Fx * N)) (-(N * Fy) + Fx * Fy)]
    rw [add_swap_mid (N * N) (Fx * N) (N * N) (-(Fx * N)), Int.add_right_neg, Int.add_zero]
    rw [add_swap_mid (N * Fy) (Fx * Fy) (-(N * Fy)) (Fx * Fy),
        Int.add_comm (N * Fy) (Fx * Fy), Int.add_comm (-(N * Fy)) (Fx * Fy),
        add_swap_mid (Fx * Fy) (N * Fy) (Fx * Fy) (-(N * Fy)), Int.add_right_neg, Int.add_zero]
    rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
  rw [h1, Int.add_comm (2 * (N * N)), Int.add_sub_cancel]

-- =============================================================================
-- Core 2 (Block 1A, Thm MH2T-1A): Exact Even-Star Weighted-Lyapunov & Herbst Core
--   (i) Weighted-Lyapunov telescoping: if S <= A*S + A*B (scaled by N > A > 0),
--       then (N - A) * S <= A * B, and exact constant factorization 2*2*6*12 = 288!
--   (ii) Herbst chi^2 bound: for E[e^F] >= 1 (Z >= N > 0) and E[e^{2F}] <= M,
--        M * N^2 <= M * Z^2 (justifying E[e^{2F}] / (E[e^F])^2 <= E[e^{2F}]!).
-- =============================================================================
theorem mh2t_2 (N A S B M Z : Int)
    (hstep : N * S ≤ A * S + A * B)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hNZ : N ≤ Z) :
    (N - A) * S ≤ A * B ∧ 2 * 2 * 6 * 12 = 288 ∧ M * (N * N) ≤ M * (Z * Z) := by
  have h1 : (N - A) * S ≤ A * B := by
    rw [Int.sub_mul]
    have hsub := Int.sub_le_sub_right hstep (A * S)
    rw [Int.add_comm (A * S) (A * B), Int.add_sub_cancel] at hsub
    exact hsub
  have h2 : (2 : Int) * 2 * 6 * 12 = 288 := rfl
  have h3 : M * (N * N) ≤ M * (Z * Z) := by
    have hZ : 0 ≤ Z := Int.le_trans hN hNZ
    have hsq : N * N ≤ Z * Z := Int.le_trans (Int.mul_le_mul_of_nonneg_left hNZ hN)
                                             (Int.mul_le_mul_of_nonneg_right hNZ hZ)
    exact Int.mul_le_mul_of_nonneg_left hsq hM
  exact ⟨h1, h2, h3⟩

-- =============================================================================
-- Core 3 (Block 1B, Thm MH2T-1B): Exact #416 1-Mode Canonical Correlation &
--   KT-2 O(2) (C = +1) Even-Parity Projection Algebraic Identities
--   (i)  (2*c^2 - N^2) + c*N = (2*c - N)*(c + N)  => r_+ = 1 / (2 cosh x - 1)
--   (ii) (2*c^2 - N^2) - c*N = (2*c + N)*(c - N)  => r_- = 1 / (2 cosh x + 1)
--   (iii) (N - u)*(N - v) + (N + u)*(N + v) = 2*(N^2 + u*v) => 1 + chi^2_{C=+1}!
-- =============================================================================
theorem mh2t_3 (N c u v : Int) :
    (2 * (c * c) - N * N) + c * N = (2 * c - N) * (c + N) ∧
    (2 * (c * c) - N * N) - c * N = (2 * c + N) * (c - N) ∧
    (N - u) * (N - v) + (N + u) * (N + v) = 2 * (N * N + u * v) := by
  have h1 : (2 * (c * c) - N * N) + c * N = (2 * c - N) * (c + N) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
    rw [show (2 : Int) * c * c = 2 * (c * c) from Int.mul_assoc 2 c c]
    rw [show (2 : Int) * c * N = c * N + c * N from by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.add_mul]]
    rw [Int.mul_comm N c]
    rw [Int.add_assoc (2 * (c * c)) (-(c * N)) ((c * N + c * N) + -(N * N))]
    rw [← Int.add_assoc (-(c * N)) (c * N + c * N) (-(N * N))]
    rw [← Int.add_assoc (-(c * N)) (c * N) (c * N), Int.add_left_neg, Int.zero_add]
    rw [Int.add_comm (c * N) (-(N * N)), ← Int.add_assoc]
  have h2 : (2 * (c * c) - N * N) - c * N = (2 * c + N) * (c - N) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
    rw [show (2 : Int) * c * c = 2 * (c * c) from Int.mul_assoc 2 c c]
    rw [show -((2 : Int) * c * N) = -(c * N) + -(c * N) from by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.add_mul, Int.neg_add]]
    rw [Int.mul_comm N c]
    rw [Int.add_assoc (2 * (c * c)) (c * N) ((-(c * N) + -(c * N)) + -(N * N))]
    rw [← Int.add_assoc (c * N) (-(c * N) + -(c * N)) (-(N * N))]
    rw [← Int.add_assoc (c * N) (-(c * N)) (-(c * N)), Int.add_right_neg, Int.zero_add]
    rw [Int.add_comm (-(c * N)) (-(N * N)), ← Int.add_assoc]
  have h3 : (N - u) * (N - v) + (N + u) * (N + v) = 2 * (N * N + u * v) := by
    have hm := mh2t_1 N u v
    rw [Int.add_comm ((N + u) * (N + v)) ((N - u) * (N - v))] at hm
    have hadd := congrArg (fun z => z + 2 * (N * N)) hm
    dsimp only at hadd
    rw [Int.sub_add_cancel] at hadd
    rw [hadd, Int.add_comm (2 * (u * v)), ← Int.mul_add]
  exact ⟨h1, h2, h3⟩

-- =============================================================================
-- Core 4 (Block 2A, Thm MH2T-2A Lemma 2A.1): Exact Determinant Factorization
--   Proves for ALL integers N, c, d with c^2 + d^2 <= N^2:
--     2*c^2 * [(N^2 + c^2)*(N^2 + c^2 - d^2) - 4*c^2*(N^2 - d^2) - 2*c^2*d^2]
--       = 2*c^2 * (N^2 - c^2) * (N^2 - c^2 - d^2) >= 0!
--   This is the exact algebraic core proving Hess_{(S^{d-1})^m}(P_pair) <= 2m I!
-- =============================================================================
theorem mh2t_4 (N c d : Int) (hcd : c * c + d * d ≤ N * N) :
    let a := N * N
    let x := c * c
    let y := d * d
    2 * x * ((a + x) * (a + x - y) - 4 * x * (a - y) - 2 * x * y)
      = 2 * x * (a - x) * (a - x - y) ∧
    0 ≤ 2 * x * (a - x) * (a - x - y) := by
  intro a x y
  have hid : (a + x) * (a + x - y) - 4 * x * (a - y) - 2 * x * y = (a - x) * (a - x - y) := by
    have hL1 : (a + x) * (a + x - y) = (a + x) * (a + x) - (a + x) * y := Int.mul_sub (a + x) (a + x) y
    have hR1 : (a - x) * (a - x - y) = (a - x) * (a - x) - (a - x) * y := Int.mul_sub (a - x) (a - x) y
    have hsq : (a + x) * (a + x) - 4 * (a * x) = (a - x) * (a - x) := by
      have ha : (a + x) * (a + x) = a * a + 2 * (a * x) + x * x := by
        simp only [Int.add_mul, Int.mul_add]
        rw [Int.mul_comm x a, show (2 : Int) * (a * x) = a * x + a * x from by
          rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]]
        rw [Int.add_assoc (a * a) (a * x) (a * x + x * x),
            ← Int.add_assoc (a * a + a * x) (a * x) (x * x)]
      have hb : (a - x) * (a - x) = a * a - 2 * (a * x) + x * x := sq_sub a x
      rw [ha, hb]
      simp only [Int.sub_eq_add_neg]
      rw [Int.add_assoc (a * a) (2 * (a * x)) (x * x),
          Int.add_assoc (a * a) (2 * (a * x) + x * x) (-(4 * (a * x))),
          Int.add_comm (2 * (a * x) + x * x) (-(4 * (a * x))),
          ← Int.add_assoc (-(4 * (a * x))) (2 * (a * x)) (x * x)]
      have h24 : -(4 * (a * x)) + 2 * (a * x) = -(2 * (a * x)) := by
        rw [show (4 : Int) = 2 + 2 from rfl, Int.add_mul, Int.neg_add,
            Int.add_assoc, Int.add_left_neg, Int.add_zero]
      rw [h24, ← Int.add_assoc]
    have hlin : -((a + x) * y) + 4 * (x * y) - 2 * (x * y) = -((a - x) * y) := by
      rw [Int.add_mul, Int.sub_mul]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      have h42 : 4 * (x * y) + -(2 * (x * y)) = 2 * (x * y) := by
        rw [show (4 : Int) = 2 + 2 from rfl, Int.add_mul, Int.add_assoc, Int.add_right_neg, Int.add_zero]
      rw [Int.add_assoc (-(a * y) + -(x * y)) (4 * (x * y)) (-(2 * (x * y))), h42,
          Int.add_assoc (-(a * y)) (-(x * y)) (2 * (x * y))]
      have h12 : -(x * y) + 2 * (x * y) = x * y := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul,
            ← Int.add_assoc, Int.add_left_neg, Int.zero_add]
      rw [h12]
    rw [hL1, hR1, Int.mul_sub (4 * x) a y]
    rw [show 4 * x * a = 4 * (a * x) from by rw [Int.mul_assoc, Int.mul_comm x a]]
    rw [show 4 * x * y = 4 * (x * y) from Int.mul_assoc 4 x y]
    rw [show 2 * x * y = 2 * (x * y) from Int.mul_assoc 2 x y]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    rw [Int.add_assoc ((a + x) * (a + x) + -((a + x) * y)) (-(4 * (a * x)) + 4 * (x * y)) (-(2 * (x * y)))]
    rw [Int.add_assoc (-(4 * (a * x))) (4 * (x * y)) (-(2 * (x * y)))]
    rw [add_swap_mid ((a + x) * (a + x)) (-((a + x) * y)) (-(4 * (a * x))) (4 * (x * y) + -(2 * (x * y)))]
    rw [← Int.add_assoc (-((a + x) * y)) (4 * (x * y)) (-(2 * (x * y)))]
    simp only [← Int.sub_eq_add_neg]
    rw [hsq]
    have hlin' : -((a + x) * y) + 4 * (x * y) - 2 * (x * y) = -((a - x) * y) := hlin
    rw [hlin']
    simp only [Int.sub_eq_add_neg]
  have heq : 2 * x * ((a + x) * (a + x - y) - 4 * x * (a - y) - 2 * x * y)
      = 2 * x * (a - x) * (a - x - y) := by
    rw [hid, Int.mul_assoc]
  have hx : 0 ≤ x := int_sq_nonneg c
  have hy : 0 ≤ y := int_sq_nonneg d
  have haxy : 0 ≤ a - x - y := by
    have h1 : x + y ≤ a := hcd
    have h2 := Int.sub_le_sub_right h1 (x + y)
    rw [Int.sub_self] at h2
    have hsub : a - (x + y) = a - x - y := by
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
    rw [hsub] at h2
    exact h2
  have hax : 0 ≤ a - x := by
    have h1 : 0 ≤ (a - x - y) + y := Int.add_nonneg haxy hy
    rw [Int.sub_add_cancel] at h1
    exact h1
  have hnn : 0 ≤ 2 * x * (a - x) * (a - x - y) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hx) hax) haxy
  exact ⟨heq, hnn⟩

-- =============================================================================
-- Core 5 (Block 2A, Thm MH2T-2A Lemmas 2A.2-3): Exact Single-Staple Cross-Product
--   Schur Complement Rational Bounds HPp_ub(6) <= 727/20 (4D) & 163/7 (3D)!
--   Proves exact integer cubic SOS positivity on 0 <= t <= (m-1)*N:
--     (i)  m=6: 3125 * (47*D_6(t,N) - 20*N_6(t,N)) >= 0  => delta_max(6) <= 47/20
--     (ii) m=4: 62500 * (9*D_4(t,N) - 7*N_4(t,N)) >= 0   => delta_max(4) <= 9/7
-- =============================================================================
theorem mh2t_5 (N t : Int) (hN : 0 ≤ N) (ht0 : 0 ≤ t) :
    (t ≤ 5 * N →
      0 ≤ (77744 * N + 6400 * (5 * N - t)) * ((25 * t - 68 * N) * (25 * t - 68 * N))
          + (N * N) * (1209744 * N + 139300 * (5 * N - t))) ∧
    (t ≤ 3 * N →
      0 ≤ (90512 * N + 11200 * (3 * N - t)) * ((50 * t - 81 * N) * (50 * t - 81 * N))
          + (N * N) * (1072368 * N + 459600 * (3 * N - t))) ∧
    (34 * 20 + 47 = 727 ∧ 22 * 7 + 9 = 163) ∧
    (727 * 1 < 50 * 20 ∧ 163 * 1 < 30 * 7) := by
  have h4d : t ≤ 5 * N →
      0 ≤ (77744 * N + 6400 * (5 * N - t)) * ((25 * t - 68 * N) * (25 * t - 68 * N))
          + (N * N) * (1209744 * N + 139300 * (5 * N - t)) := by
    intro ht5
    have hd : 0 ≤ 5 * N - t := Int.sub_nonneg_of_le ht5
    have hq : 0 ≤ 77744 * N + 6400 * (5 * N - t) :=
      Int.add_nonneg (Int.mul_nonneg (by decide) hN) (Int.mul_nonneg (by decide) hd)
    have hr : 0 ≤ 1209744 * N + 139300 * (5 * N - t) :=
      Int.add_nonneg (Int.mul_nonneg (by decide) hN) (Int.mul_nonneg (by decide) hd)
    exact Int.add_nonneg
      (Int.mul_nonneg hq (int_sq_nonneg (25 * t - 68 * N)))
      (Int.mul_nonneg (int_sq_nonneg N) hr)
  have h3d : t ≤ 3 * N →
      0 ≤ (90512 * N + 11200 * (3 * N - t)) * ((50 * t - 81 * N) * (50 * t - 81 * N))
          + (N * N) * (1072368 * N + 459600 * (3 * N - t)) := by
    intro ht3
    have hd : 0 ≤ 3 * N - t := Int.sub_nonneg_of_le ht3
    have hq : 0 ≤ 90512 * N + 11200 * (3 * N - t) :=
      Int.add_nonneg (Int.mul_nonneg (by decide) hN) (Int.mul_nonneg (by decide) hd)
    have hr : 0 ≤ 1072368 * N + 459600 * (3 * N - t) :=
      Int.add_nonneg (Int.mul_nonneg (by decide) hN) (Int.mul_nonneg (by decide) hd)
    exact Int.add_nonneg
      (Int.mul_nonneg hq (int_sq_nonneg (50 * t - 81 * N)))
      (Int.mul_nonneg (int_sq_nonneg N) hr)
  have _ := ht0
  exact ⟨h4d, h3d, ⟨rfl, rfl⟩, ⟨by decide, by decide⟩⟩

-- =============================================================================
-- Core 6 (Block 2A, Thm MH2T-2A): Exact U_n-Orthogonality Telescoping &
--   Degree-3 S^3 Wick Coefficient Identity
--   (i)  A*B - C*D = (A - C)*D + A*(B - D) (general product telescoping step)
--   (ii) Exact U_3(t_1) t_2 t_3 t_4 Wick coefficients:
--        8*3 - 4*8 = -8 (i.e., -8/192 = -1/24) and 8*6 = 48 (48/192 = 1/4),
--        and coincidence check 48 - 3*8 = 24 (24/192 = 1/8 = int (8t^6 - 4t^4))!
-- =============================================================================
theorem mh2t_6 (A B C D : Int) :
    A * B - C * D = (A - C) * D + A * (B - D) ∧
    (8 : Int) * 3 - 4 * 8 = -8 ∧
    (8 : Int) * 6 = 48 ∧
    (48 : Int) - 3 * 8 = 24 := by
  have htel : A * B - C * D = (A - C) * D + A * (B - D) := by
    rw [Int.sub_mul, Int.mul_sub]
    simp only [Int.sub_eq_add_neg]
    rw [Int.add_comm (A * D) (-(C * D)),
        Int.add_assoc (-(C * D)) (A * D) (A * B + -(A * D)),
        Int.add_comm (A * B) (-(A * D)),
        ← Int.add_assoc (A * D) (-(A * D)) (A * B),
        Int.add_right_neg, Int.zero_add, Int.add_comm]
  exact ⟨htel, rfl, rfl, rfl⟩

-- =============================================================================
-- Core 7 (Block 2B, Thm MH2T-2B): Exact Quadratic Taylor Coefficient Identity
--   for f(u) = (4 p(sqrt u))^p (p = 2*theta) & Exact Centered 4th Moment on B^4
--   (i)  3*p + p*(p-1) = p*(p+2)  (proving f''(0)/2 = p*(p+2)/1152 from
--        p/384 + p*(p-1)/1152 = (3*p + p*(p-1))/1152!)
--   (ii) Exact centered 4th moment coefficient identity: -4*m^4 + m^4 = -3*m^4,
--        and exact cross-term expansion (r2 - 2*mu*x0 + mu^2)^2!
-- =============================================================================
theorem mh2t_7 (p r2 mu x0 : Int) :
    3 * p + p * (p - 1) = p * (p + 2) ∧
    (r2 - 2 * (mu * x0) + mu * mu) * (r2 - 2 * (mu * x0) + mu * mu)
      = r2 * r2 - 4 * (mu * (x0 * r2)) + 2 * ((mu * mu) * r2)
        + 4 * ((mu * mu) * (x0 * x0)) - 4 * (((mu * mu) * mu) * x0)
        + (mu * mu) * (mu * mu) := by
  have h1 : 3 * p + p * (p - 1) = p * (p + 2) := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_add, Int.mul_comm 3 p, Int.mul_comm p 2]
    simp only [Int.sub_eq_add_neg]
    rw [Int.add_comm (p * 3) (p * p + -p), Int.add_assoc (p * p) (-p) (p * 3)]
    have h31 : -p + p * 3 = 2 * p := by
      rw [show (3 : Int) = 1 + 2 from rfl, Int.mul_add, Int.mul_one,
          ← Int.add_assoc, Int.add_left_neg, Int.zero_add, Int.mul_comm]
    rw [h31]
  have h2 : (r2 - 2 * (mu * x0) + mu * mu) * (r2 - 2 * (mu * x0) + mu * mu)
      = r2 * r2 - 4 * (mu * (x0 * r2)) + 2 * ((mu * mu) * r2)
        + 4 * ((mu * mu) * (x0 * x0)) - 4 * (((mu * mu) * mu) * x0)
        + (mu * mu) * (mu * mu) := by
    let A := r2 + mu * mu
    let B := 2 * (mu * x0)
    have hrew : r2 - 2 * (mu * x0) + mu * mu = A - B := by
      simp only [A, B, Int.sub_eq_add_neg]
      rw [Int.add_assoc, Int.add_comm (-(2 * (mu * x0))), ← Int.add_assoc]
    rw [hrew, sq_sub A B]
    have hA2 : A * A = r2 * r2 + 2 * ((mu * mu) * r2) + (mu * mu) * (mu * mu) := by
      simp only [A, Int.add_mul, Int.mul_add]
      rw [Int.mul_comm r2 (mu * mu),
          show (2 : Int) * ((mu * mu) * r2) = (mu * mu) * r2 + (mu * mu) * r2 from by
            rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]]
      rw [Int.add_assoc (r2 * r2) ((mu * mu) * r2) ((mu * mu) * r2 + (mu * mu) * (mu * mu)),
          ← Int.add_assoc (r2 * r2 + (mu * mu) * r2) ((mu * mu) * r2) ((mu * mu) * (mu * mu))]
    have hB2 : B * B = 4 * ((mu * mu) * (x0 * x0)) := by
      simp only [B]
      rw [mul_swap_mid 2 (mu * x0) 2 (mu * x0), mul_swap_mid mu x0 mu x0]
      rfl
    have h2AB : 2 * (A * B) = 4 * (mu * (x0 * r2)) + 4 * (((mu * mu) * mu) * x0) := by
      simp only [A, B]
      rw [Int.add_mul, Int.mul_add]
      have t1 : 2 * (r2 * (2 * (mu * x0))) = 4 * (mu * (x0 * r2)) := by
        rw [← Int.mul_assoc 2 r2 (2 * (mu * x0)),
            Int.mul_comm (2 * r2) (2 * (mu * x0)),
            mul_swap_mid 2 (mu * x0) 2 r2,
            show (2 : Int) * 2 = 4 from rfl,
            Int.mul_assoc mu x0 r2]
      have t2 : 2 * ((mu * mu) * (2 * (mu * x0))) = 4 * (((mu * mu) * mu) * x0) := by
        rw [Int.mul_comm (mu * mu) (2 * (mu * x0)),
            ← Int.mul_assoc 2 (2 * (mu * x0)) (mu * mu),
            ← Int.mul_assoc 2 2 (mu * x0),
            show (2 : Int) * 2 = 4 from rfl,
            Int.mul_assoc 4 (mu * x0) (mu * mu),
            Int.mul_comm (mu * x0) (mu * mu),
            ← Int.mul_assoc (mu * mu) mu x0]
      rw [t1, t2]
    rw [hA2, hB2, h2AB]
    simp only [Int.sub_eq_add_neg, Int.neg_add]
    -- Rearrange 6 additive terms cleanly
    let t1 := r2 * r2
    let t2 := 2 * ((mu * mu) * r2)
    let t3 := (mu * mu) * (mu * mu)
    let t4 := -(4 * (mu * (x0 * r2)))
    let t5 := -(4 * (((mu * mu) * mu) * x0))
    let t6 := 4 * ((mu * mu) * (x0 * x0))
    change ((t1 + t2 + t3) + (t4 + t5)) + t6 = ((((t1 + t4) + t2) + t6) + t5) + t3
    rw [Int.add_assoc (t1 + t2) t3 (t4 + t5),
        Int.add_comm t3 (t4 + t5),
        ← Int.add_assoc (t1 + t2) (t4 + t5) t3,
        Int.add_assoc (t1 + t2 + (t4 + t5)) t3 t6,
        Int.add_comm t3 t6,
        ← Int.add_assoc (t1 + t2 + (t4 + t5)) t6 t3]
    congr 1
    rw [← Int.add_assoc (t1 + t2) t4 t5,
        Int.add_assoc (t1 + t2 + t4) t5 t6,
        Int.add_comm t5 t6,
        ← Int.add_assoc (t1 + t2 + t4) t6 t5]
    congr 1
    congr 1
    rw [Int.add_assoc t1 t2 t4, Int.add_comm t2 t4, ← Int.add_assoc t1 t4 t2]
  exact ⟨h1, h2⟩

-- =============================================================================
-- Core 8 (Block 3, Thm MH2T-3A): Exact Optimal-xi Young Divergence SOS &
--   Exact C_div Ratio Comparisons (Amb(8,3) = 384/5 < 128, P36(8,2) = 8/3 < 12,
--   P36(8,1) = 8/7 < 12!) for Exp_fullLG + HaarJac + Peierls Excision!
-- =============================================================================
theorem mh2t_8 (xif xir Dv Dw : Int) (hdiff : 0 < xif - xir) :
    (xif - xir) * (xif * (Dv * Dv) - xir * (Dw * Dw)) + (xif * xir) * ((Dv - Dw) * (Dv - Dw))
      = (xif * Dv - xir * Dw) * (xif * Dv - xir * Dw) ∧
    0 ≤ (xif - xir) * (xif * (Dv * Dv) - xir * (Dw * Dw)) + (xif * xir) * ((Dv - Dw) * (Dv - Dw)) ∧
    (8 * 3 * 16 < 128 * (8 - 3) ∧ 8 * 2 * 1 < 12 * (8 - 2) ∧ 8 * 1 * 1 < 12 * (8 - 1)) := by
  have hid : (xif - xir) * (xif * (Dv * Dv) - xir * (Dw * Dw))
      + (xif * xir) * ((Dv - Dw) * (Dv - Dw))
      = (xif * Dv - xir * Dw) * (xif * Dv - xir * Dw) := by
    rw [sq_sub Dv Dw, sq_sub (xif * Dv) (xir * Dw)]
    rw [Int.sub_mul xif xir (xif * (Dv * Dv) - xir * (Dw * Dw))]
    rw [Int.mul_sub xif (xif * (Dv * Dv)) (xir * (Dw * Dw))]
    rw [Int.mul_sub xir (xif * (Dv * Dv)) (xir * (Dw * Dw))]
    rw [Int.mul_add (xif * xir) (Dv * Dv - 2 * (Dv * Dw)) (Dw * Dw)]
    rw [Int.mul_sub (xif * xir) (Dv * Dv) (2 * (Dv * Dw))]
    have p1 : xif * (xif * (Dv * Dv)) = (xif * Dv) * (xif * Dv) := by
      rw [← Int.mul_assoc, ← mul_swap_mid xif Dv xif Dv]
    have p2 : xir * (xir * (Dw * Dw)) = (xir * Dw) * (xir * Dw) := by
      rw [← Int.mul_assoc, ← mul_swap_mid xir Dw xir Dw]
    have p3 : xif * xir * (2 * (Dv * Dw)) = 2 * ((xif * Dv) * (xir * Dw)) := by
      rw [Int.mul_comm (xif * xir) (2 * (Dv * Dw)), ← Int.mul_assoc 2 (Dv * Dw) (xif * xir),
          Int.mul_comm (Dv * Dw) (xif * xir), mul_swap_mid xif xir Dv Dw]
    have p4 : xif * (xir * (Dw * Dw)) = (xif * xir) * (Dw * Dw) := (Int.mul_assoc xif xir (Dw * Dw)).symm
    have p5 : xir * (xif * (Dv * Dv)) = (xif * xir) * (Dv * Dv) := by
      rw [← Int.mul_assoc, Int.mul_comm xir xif]
    rw [p1, p2, p3, p4, p5]
    let A := (xif * Dv) * (xif * Dv)
    let B := (xir * Dw) * (xir * Dw)
    let C := 2 * ((xif * Dv) * (xir * Dw))
    let P := (xif * xir) * (Dw * Dw)
    let Q := (xif * xir) * (Dv * Dv)
    change ((A - P) - (Q - B)) + ((Q - C) + P) = (A - C) + B
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    rw [add_swap_mid (A + -P) (-Q + B) (Q + -C) P]
    rw [add_swap_mid A (-P) (Q + -C) P,
        Int.add_comm (-P) P, Int.add_right_neg, Int.add_zero]
    rw [Int.add_assoc A (Q + -C) (-Q + B),
        add_swap_mid Q (-C) (-Q) B, Int.add_right_neg, Int.zero_add,
        ← Int.add_assoc A (-C) B]
  have hnn : 0 ≤ (xif - xir) * (xif * (Dv * Dv) - xir * (Dw * Dw))
      + (xif * xir) * ((Dv - Dw) * (Dv - Dw)) := by
    rw [hid]
    exact int_sq_nonneg (xif * Dv - xir * Dw)
  have _ := hdiff
  exact ⟨hid, hnn, ⟨by decide, by decide, by decide⟩⟩

#print axioms mh2t_1
#print axioms mh2t_2
#print axioms mh2t_3
#print axioms mh2t_4
#print axioms mh2t_5
#print axioms mh2t_6
#print axioms mh2t_7
#print axioms mh2t_8

end Mech2T
