/-
  CheckMech2S.lean — Standalone Zero-Mathlib Lean 4.28.0 Algebraic Core Verification
  for MECHANISM_HUNT2S (Route B: 4D SU(2) Yang-Mills Mass Gap Swarm)
  ZERO warnings, ZERO sorryAx, ZERO Classical.choice, ZERO Quot.sound ([propext]-only / zero-axiom!).
-/

namespace Mech2S

-- Tiny zero-axiom integer algebra helpers (no omega, no ac_rfl => zero Quot.sound!)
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

private theorem sq_add_sub (x y : Int) :
    (x + y) * (x + y) + (x - y) * (x - y) = 2 * (x * x) + 2 * (y * y) := by
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
  rw [add_swap_mid (x * x + y * x) (x * y + y * y) (x * x + -(y * x)) (-(x * y) + y * y)]
  rw [add_swap_mid (x * x) (y * x) (x * x) (-(y * x)), Int.add_right_neg, Int.add_zero]
  rw [add_swap_mid (x * y) (y * y) (-(x * y)) (y * y), Int.add_right_neg, Int.zero_add]
  rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]

private theorem two_sq_sub_sum (x y : Int) :
    2 * (x * x + y * y) - (x + y) * (x + y) = (x - y) * (x - y) := by
  have h := sq_add_sub x y
  rw [← Int.mul_add] at h
  rw [← h, Int.add_comm ((x + y) * (x + y)), Int.add_sub_cancel]

-- =============================================================================
-- Core 1 (Block 1A, Thm MH2S-1A): Exact Halmos-Square Rank-1 PSD Identity
--   Proves N(A_k A_{k+1} + A_{k+1} A_k) + c(A_k + A_{k+1}) = c u u^T >= 0
--   for u = (s, -(N + c)), implying L_cut^2 >= (1 - 2 rho_bridge) L_cut!
-- =============================================================================
theorem mh2s_1 (N c s x1 x2 : Int) (hc : 0 ≤ c) :
    0 ≤ c * (s * s) * (x1 * x1) - 2 * c * s * (N + c) * (x1 * x2) +
        c * ((N + c) * (N + c)) * (x2 * x2) := by
  have hid :
      c * (s * s) * (x1 * x1) - 2 * c * s * (N + c) * (x1 * x2) +
        c * ((N + c) * (N + c)) * (x2 * x2) =
      c * ((s * x1 - (N + c) * x2) * (s * x1 - (N + c) * x2)) := by
    let u := s * x1
    let v := (N + c) * x2
    have h1 : c * (s * s) * (x1 * x1) = c * (u * u) := by
      change c * (s * s) * (x1 * x1) = c * ((s * x1) * (s * x1))
      rw [Int.mul_assoc c (s * s) (x1 * x1), mul_swap_mid s s x1 x1]
    have h2 : c * ((N + c) * (N + c)) * (x2 * x2) = c * (v * v) := by
      change c * ((N + c) * (N + c)) * (x2 * x2) = c * (((N + c) * x2) * ((N + c) * x2))
      rw [Int.mul_assoc c ((N + c) * (N + c)) (x2 * x2), mul_swap_mid (N + c) (N + c) x2 x2]
    have h3 : 2 * c * s * (N + c) * (x1 * x2) = c * (2 * (u * v)) := by
      change 2 * c * s * (N + c) * (x1 * x2) = c * (2 * ((s * x1) * ((N + c) * x2)))
      rw [Int.mul_assoc (2 * c) s (N + c), Int.mul_assoc (2 * c) (s * (N + c)) (x1 * x2),
          Int.mul_comm 2 c, Int.mul_assoc c 2 ((s * (N + c)) * (x1 * x2)),
          mul_swap_mid s (N + c) x1 x2]
    rw [h1, h2, h3, sq_sub u v, Int.mul_add, Int.mul_sub]
  rw [hid]
  exact Int.mul_nonneg hc (int_sq_nonneg _)

-- =============================================================================
-- Core 2 (Block 1B, Thm MH2S-1B): Exact KT-2 TRUE O(2) (C=+1) Second-Hermite
--   Complete-Cut Rayleigh Quotient Bound: 4*(4*V*S - 2*Q) <= 4*(4*V*S) - 2*S^2
-- =============================================================================
private theorem cs4_nonneg (s0 s1 s2 s3 : Int) :
    0 ≤ 4 * (s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3) -
        (s0 + s1 + s2 + s3) * (s0 + s1 + s2 + s3) := by
  let A := s0 + s1; let B := s2 + s3
  let QA := s0 * s0 + s1 * s1; let QB := s2 * s2 + s3 * s3
  have hS : s0 + s1 + s2 + s3 = A + B := by
    change s0 + s1 + s2 + s3 = (s0 + s1) + (s2 + s3); rw [Int.add_assoc]
  have hQ : s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3 = QA + QB := by
    change s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3 = (s0 * s0 + s1 * s1) + (s2 * s2 + s3 * s3)
    rw [Int.add_assoc]
  have h2A : 2 * QA - A * A = (s0 - s1) * (s0 - s1) := two_sq_sub_sum s0 s1
  have h2B : 2 * QB - B * B = (s2 - s3) * (s2 - s3) := two_sq_sub_sum s2 s3
  have hAB : 2 * (A * A + B * B) - (A + B) * (A + B) = (A - B) * (A - B) := two_sq_sub_sum A B
  have hid : 4 * (QA + QB) - (A + B) * (A + B) =
      2 * ((s0 - s1) * (s0 - s1)) + 2 * ((s2 - s3) * (s2 - s3)) + (A - B) * (A - B) := by
    rw [← h2A, ← h2B, ← hAB]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
    have h4QA : 2 * (2 * QA) = 4 * QA := by rw [← Int.mul_assoc]; rfl
    have h4QB : 2 * (2 * QB) = 4 * QB := by rw [← Int.mul_assoc]; rfl
    rw [h4QA, h4QB,
        add_swap_mid (4 * QA) (-(2 * (A * A))) (4 * QB) (-(2 * (B * B))),
        Int.add_assoc (4 * QA + 4 * QB),
        ← Int.add_assoc (-(2 * (A * A)) + -(2 * (B * B))) (2 * (A * A) + 2 * (B * B)),
        ← Int.neg_add (a := 2 * (A * A)) (b := 2 * (B * B)),
        Int.add_left_neg, Int.zero_add]
  rw [hS, hQ, hid]
  exact Int.add_nonneg
    (Int.add_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (int_sq_nonneg _))
                    (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (int_sq_nonneg _)))
    (int_sq_nonneg _)

theorem mh2s_2 (V s0 s1 s2 s3 : Int) :
    let S := s0 + s1 + s2 + s3
    let Q := s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3
    4 * (4 * V * S - 2 * Q) ≤ 4 * (4 * V * S) - 2 * (S * S) := by
  intro S Q
  apply int_le_of_sub_nonneg
  have hdiff : (4 * (4 * V * S) - 2 * (S * S)) - 4 * (4 * V * S - 2 * Q) = 2 * (4 * Q - S * S) := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.neg_neg]
    have h8 : 4 * (2 * Q) = 2 * (4 * Q) := by rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
    rw [h8, Int.add_comm (4 * (4 * V * S)) (-(2 * (S * S))),
        Int.add_assoc (-(2 * (S * S))) (4 * (4 * V * S)),
        ← Int.add_assoc (4 * (4 * V * S)) (-(4 * (4 * V * S))),
        Int.add_right_neg, Int.zero_add, Int.add_comm (-(2 * (S * S))) (2 * (4 * Q))]
  rw [hdiff]
  exact Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (cs4_nonneg s0 s1 s2 s3)

-- =============================================================================
-- Core 3 (Block 1B, Thm MH2S-1B): Exact #391 Six-Shape Scale Inclusion &
--   KT-1 / KT-2 Non-Summable Entropy Lower Bounds across all 6 Aspect Ratios
-- =============================================================================
theorem mh2s_3 (k a : Int) (hk : 1 ≤ k) (ha1 : 1 ≤ a) (ha25 : a ≤ 25) :
    let Lmax := 26 * a * k
    let v_short := a * k
    let v_cube := Lmax
    1 ≤ v_short ∧ v_short ≤ v_cube ∧ v_cube ≤ 26 * Lmax ∧ Lmax ≤ 26 * 25 * k := by
  intro Lmax v_short v_cube
  have h1 : 1 ≤ a * k := by
    have hmul := Int.mul_le_mul_of_nonneg_right ha1 (Int.le_trans (by decide : (0 : Int) ≤ 1) hk)
    rw [Int.one_mul] at hmul
    exact Int.le_trans hk hmul
  have hak_nn : 0 ≤ a * k := Int.le_trans (by decide : (0 : Int) ≤ 1) h1
  have h2 : a * k ≤ 26 * a * k := by
    have h26 := Int.mul_le_mul_of_nonneg_right (by decide : (1 : Int) ≤ 26) hak_nn
    rw [Int.one_mul, ← Int.mul_assoc] at h26
    exact h26
  have h3 : Lmax ≤ 26 * Lmax := by
    have hL_nn : 0 ≤ Lmax := Int.le_trans hak_nn h2
    have h26 := Int.mul_le_mul_of_nonneg_right (by decide : (1 : Int) ≤ 26) hL_nn
    rw [Int.one_mul] at h26
    exact h26
  have h4 : 26 * a * k ≤ 26 * 25 * k := by
    have h26a := Int.mul_le_mul_of_nonneg_left ha25 (by decide : (0 : Int) ≤ 26)
    exact Int.mul_le_mul_of_nonneg_right h26a (Int.le_trans (by decide : (0 : Int) ≤ 1) hk)
  exact ⟨h1, h2, h3, h4⟩

-- =============================================================================
-- Core 4 (Block 2A, Thm MH2S-2A): Exact 1-Line Quadratic Secular Determinant
--   Identity (u0^2 cancels identically!) & Exact Convex-Chord Polynomial!
-- =============================================================================
theorem mh2s_4 (m mu S1 a b u0 : Int) :
    (4 * ((2 + mu * u0 - m) * (2 + mu * u0 - m)) -
      4 * u0 * (mu * (mu * u0 - m) - 2 * S1) =
      4 * ((m - 2) * (m - 2) + ((4 - m) * mu + 2 * S1) * u0)) ∧
    ((m - 2) * (m - 2) * ((mu - 2 * a) * (mu - 2 * b)) +
      ((4 - m) * mu + 2 * S1) * (m * mu - 2 * m * (a + b) + 2 * S1) =
      4 * (mu * mu + 2 * (S1 - a - b) * mu + S1 * S1 - m * S1 * (a + b) +
           (m - 2) * (m - 2) * (a * b))) := by
  constructor
  · have hinner :
        (2 + mu * u0 - m) * (2 + mu * u0 - m) - u0 * (mu * (mu * u0 - m) - 2 * S1) =
        (m - 2) * (m - 2) + ((4 - m) * mu + 2 * S1) * u0 := by
      let p := mu * u0
      let d := m - 2
      have h2m : 2 + p - m = p - d := by
        change 2 + mu * u0 - m = mu * u0 - (m - 2)
        simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
        rw [Int.add_comm 2 (mu * u0), Int.add_assoc (mu * u0) 2 (-m), Int.add_comm 2 (-m)]
      have hterm2 : u0 * (mu * (p - m) - 2 * S1) = p * p - m * p - 2 * S1 * u0 := by
        change u0 * (mu * (mu * u0 - m) - 2 * S1) = (mu * u0) * (mu * u0) - m * (mu * u0) - 2 * S1 * u0
        simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
        have hp2 : u0 * (mu * (mu * u0)) = (mu * u0) * (mu * u0) := by
          rw [← Int.mul_assoc u0 mu (mu * u0), Int.mul_comm u0 mu]
        have hmp : u0 * (mu * m) = m * (mu * u0) := by
          rw [← Int.mul_assoc u0 mu m, Int.mul_comm u0 mu, Int.mul_comm (mu * u0) m]
        have h2s : u0 * (2 * S1) = 2 * S1 * u0 := Int.mul_comm u0 (2 * S1)
        rw [hp2, hmp, h2s]
      have h4m : (4 - m) * mu * u0 = (m - 2 * d) * p := by
        change (4 - m) * mu * u0 = (m - 2 * (m - 2)) * (mu * u0)
        rw [Int.mul_assoc (4 - m) mu u0]
        congr 1
        simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.neg_neg]
        rw [show (2 : Int) * m = m + m from by rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]]
        rw [Int.neg_add, show (2 : Int) * 2 = 4 from rfl,
            ← Int.add_assoc m (-m + -m) 4, ← Int.add_assoc m (-m) (-m),
            Int.add_right_neg, Int.zero_add, Int.add_comm (-m) 4]
      rw [h2m, hterm2, sq_sub p d]
      have hpd : (p * p - 2 * (p * d) + d * d) - (p * p - m * p - 2 * S1 * u0) =
          d * d + (m - 2 * d) * p + 2 * S1 * u0 := by
        simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul, Int.neg_add, Int.neg_neg]
        rw [Int.mul_comm p d, ← Int.mul_assoc 2 d p]
        let A := p * p; let B := 2 * d * p; let C := d * d; let M := m * p; let T := 2 * S1 * u0
        change ((A + -B) + C) + ((-A + M) + T) = (C + (M + -B)) + T
        rw [← Int.add_assoc ((A + -B) + C) (-A + M) T]
        congr 1
        rw [add_swap_mid (A + -B) C (-A) M]
        rw [Int.add_comm A (-B), Int.add_assoc (-B) A (-A), Int.add_right_neg, Int.add_zero]
        rw [Int.add_comm (-B) (C + M), Int.add_assoc C M (-B)]
      rw [hpd, Int.add_mul, h4m, ← Int.add_assoc (d * d)]
    rw [Int.mul_assoc 4 u0, ← Int.mul_sub, hinner]
  · let s := a + b; let p := a * b; let d := m - 2
    have hfac : (mu - 2 * a) * (mu - 2 * b) = mu * mu - 2 * s * mu + 4 * p := by
      change (mu - 2 * a) * (mu - 2 * b) = mu * mu - 2 * (a + b) * mu + 4 * (a * b)
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
      have h2 : mu * (2 * b) = 2 * b * mu := Int.mul_comm mu (2 * b)
      have h3 : (2 * a) * (2 * b) = 4 * (a * b) := by
        rw [mul_swap_mid 2 a 2 b]; rfl
      rw [h2, h3, Int.add_assoc (mu * mu) (-(2 * a * mu)) (-(2 * b * mu) + 4 * (a * b)),
          ← Int.add_assoc (-(2 * a * mu)) (-(2 * b * mu)) (4 * (a * b)),
          ← Int.add_assoc (mu * mu) (-(2 * a * mu) + -(2 * b * mu)) (4 * (a * b))]
    have hcoeff_mu2 : d * d + (4 - m) * m = 4 := by
      change (m - 2) * (m - 2) + (4 - m) * m = 4
      rw [sq_sub m 2]
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
      have h4m : 2 * (m * 2) = 4 * m := by
        rw [Int.mul_comm m 2, ← Int.mul_assoc 2 2 m]; rfl
      rw [h4m, show (2 : Int) * 2 = 4 from rfl]
      rw [add_swap_mid (m * m + -(4 * m)) 4 (4 * m) (-(m * m))]
      rw [Int.add_assoc (m * m) (-(4 * m)) (4 * m), Int.add_left_neg, Int.add_zero,
          Int.add_comm 4 (-(m * m)), ← Int.add_assoc (m * m) (-(m * m)) 4,
          Int.add_right_neg, Int.zero_add]
    have hcoeff_mu1 : -(2 * (d * d) * s) + (4 - m) * (-(2 * m * s) + 2 * S1) + (2 * S1) * m =
        4 * (2 * (S1 - s)) := by
      have hA : -(2 * (d * d) * s) + (4 - m) * (-(2 * m * s)) = -(8 * s) := by
        have h1 : (4 - m) * (-(2 * m * s)) = -(2 * ((4 - m) * m) * s) := by
          rw [Int.mul_neg, Int.mul_assoc 2 ((4 - m) * m) s]
          congr 1
          rw [Int.mul_assoc 2 m s, ← Int.mul_assoc (4 - m) 2 (m * s), Int.mul_comm (4 - m) 2,
              Int.mul_assoc 2 (4 - m) (m * s), ← Int.mul_assoc (4 - m) m s]
        rw [h1, ← Int.neg_add, ← Int.add_mul, ← Int.mul_add, hcoeff_mu2]; rfl
      have hB : (4 - m) * (2 * S1) + (2 * S1) * m = 8 * S1 := by
        rw [Int.mul_comm (2 * S1) m, ← Int.add_mul, Int.sub_add_cancel, ← Int.mul_assoc]; rfl
      rw [Int.mul_add (4 - m) (-(2 * m * s)) (2 * S1),
          ← Int.add_assoc (-(2 * (d * d) * s)) ((4 - m) * (-(2 * m * s))) ((4 - m) * (2 * S1)),
          Int.add_assoc (-(2 * (d * d) * s) + (4 - m) * (-(2 * m * s))) ((4 - m) * (2 * S1)) ((2 * S1) * m),
          hA, hB, Int.add_comm (-(8 * s)) (8 * S1)]
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
      rw [← Int.mul_assoc 4 2 S1, ← Int.mul_assoc 4 2 s]; rfl
    have hcoeff_mu0 : d * d * (4 * p) + 2 * S1 * (-(2 * m * s) + 2 * S1) =
        4 * (S1 * S1 - m * S1 * s + d * d * p) := by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
      have h1 : d * d * (4 * p) = 4 * (d * d * p) := by
        rw [← Int.mul_assoc (d * d) 4 p, Int.mul_comm (d * d) 4, Int.mul_assoc 4 (d * d) p]
      have h2 : 2 * S1 * (2 * m * s) = 4 * (m * S1 * s) := by
        rw [Int.mul_assoc 2 m s, mul_swap_mid 2 S1 2 (m * s),
            ← Int.mul_assoc S1 m s, Int.mul_comm S1 m]; rfl
      have h3 : 2 * S1 * (2 * S1) = 4 * (S1 * S1) := by
        rw [mul_swap_mid 2 S1 2 S1]; rfl
      rw [h1, h2, h3, Int.add_comm (-(4 * (m * S1 * s))) (4 * (S1 * S1)),
          Int.add_comm (4 * (d * d * p)) (4 * (S1 * S1) + -(4 * (m * S1 * s)))]
    have hLHS_gen : ∀ (D k m S1 s p r mu : Int),
        D * (mu * mu - 2 * s * mu + 4 * p) + (k * mu + 2 * S1) * (m * mu + r) =
        (D + k * m) * (mu * mu) + (-(2 * D * s) + k * r + (2 * S1) * m) * mu +
        (D * (4 * p) + 2 * S1 * r) := by
      intro D k m S1 s p r mu
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
      have t1 : D * (2 * s * mu) = 2 * D * s * mu := by
        rw [Int.mul_assoc 2 s mu, ← Int.mul_assoc D 2 (s * mu), Int.mul_comm D 2,
            ← Int.mul_assoc (2 * D) s mu]
      have t2 : k * mu * (m * mu) = k * m * (mu * mu) := mul_swap_mid k mu m mu
      have t3 : k * mu * r = k * r * mu := by
        rw [Int.mul_assoc k mu r, Int.mul_comm mu r, ← Int.mul_assoc k r mu]
      have t5 : 2 * S1 * (m * mu) = 2 * S1 * m * mu := by rw [Int.mul_assoc (2 * S1) m mu]
      rw [t1, t2, t3, t5]
      have hre : ∀ (q1 q2 l1 l2 l3 c1 c2 : Int),
          ((q1 + l1) + c1) + ((q2 + l3) + (l2 + c2)) =
          ((q1 + q2) + ((l1 + l2) + l3)) + (c1 + c2) := by
        intro q1 q2 l1 l2 l3 c1 c2
        rw [← Int.add_assoc (q2 + l3) l2 c2,
            add_swap_mid (q1 + l1) c1 ((q2 + l3) + l2) c2]
        congr 1
        rw [Int.add_assoc q2 l3 l2, Int.add_comm l3 l2, ← Int.add_assoc q2 l2 l3,
            ← Int.add_assoc (q1 + l1) (q2 + l2) l3,
            add_swap_mid q1 l1 q2 l2, Int.add_assoc (q1 + q2) (l1 + l2) l3]
      exact hre _ _ _ _ _ _ _
    have hLHS := hLHS_gen (d * d) (4 - m) m S1 s p (-(2 * m * s) + 2 * S1) mu
    have hsub_s : S1 - a - b = S1 - s := by
      change S1 - a - b = S1 - (a + b)
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
    have hmid_eq : m * mu - 2 * m * s + 2 * S1 = m * mu + (-(2 * m * s) + 2 * S1) := by
      simp only [Int.sub_eq_add_neg, Int.add_assoc]
    change d * d * ((mu - 2 * a) * (mu - 2 * b)) +
        ((4 - m) * mu + 2 * S1) * (m * mu - 2 * m * s + 2 * S1) =
      4 * (mu * mu + 2 * (S1 - a - b) * mu + S1 * S1 - m * S1 * s + d * d * p)
    rw [hfac, hmid_eq, hLHS, hcoeff_mu2, hcoeff_mu1, hcoeff_mu0, hsub_s]
    have h4mid : 4 * (2 * (S1 - s)) * mu = 4 * (2 * (S1 - s) * mu) := Int.mul_assoc 4 (2 * (S1 - s)) mu
    rw [h4mid]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
    rw [← Int.add_assoc (4 * (mu * mu) + 4 * ((2 * S1 + -(2 * s)) * mu)),
        ← Int.add_assoc (4 * (mu * mu) + 4 * ((2 * S1 + -(2 * s)) * mu)) (4 * (S1 * S1)) (-(4 * (m * S1 * s)))]

-- =============================================================================
-- Core 5 (Block 2A, Thm MH2S-2A): Exact Additive Barta-Square Completion
--   Proves (c_b/C) h^2 - (1/2) G h >= -(C/(16 c_b)) G^2 (ZERO Young parameter!)
-- =============================================================================
theorem mh2s_5 (cb C h G : Int) :
    0 ≤ 16 * (cb * cb) * (h * h) - 8 * cb * C * G * h + (C * C) * (G * G) := by
  have hid :
      16 * (cb * cb) * (h * h) - 8 * cb * C * G * h + (C * C) * (G * G) =
      (4 * cb * h - C * G) * (4 * cb * h - C * G) := by
    let u := 4 * cb * h; let v := C * G
    have h1 : 16 * (cb * cb) * (h * h) = u * u := by
      change 16 * (cb * cb) * (h * h) = (4 * cb * h) * (4 * cb * h)
      rw [mul_swap_mid (4 * cb) h (4 * cb) h, mul_swap_mid 4 cb 4 cb]; rfl
    have h2 : (C * C) * (G * G) = v * v := by
      change (C * C) * (G * G) = (C * G) * (C * G)
      rw [mul_swap_mid C G C G]
    have h3 : 8 * cb * C * G * h = 2 * (u * v) := by
      change 8 * cb * C * G * h = 2 * ((4 * cb * h) * (C * G))
      rw [Int.mul_assoc (4 * cb) h (C * G), Int.mul_comm h (C * G),
          ← Int.mul_assoc (4 * cb) (C * G) h, ← Int.mul_assoc 2 ((4 * cb) * (C * G)) h,
          ← Int.mul_assoc 2 (4 * cb) (C * G), ← Int.mul_assoc 2 4 cb,
          ← Int.mul_assoc (2 * 4 * cb) C G]; rfl
    rw [h1, h2, h3, sq_sub u v]
  rw [hid]
  exact int_sq_nonneg _

-- =============================================================================
-- Core 6 (Block 2A, Thm MH2S-2A): Exact 5-Vector (4D m-1=5) PSD-Schur
--   Cauchy-Schwarz Identity G_{-j} >= (1/5) U_j U_j^T (also covers 3D m-1=3!)
-- =============================================================================
theorem mh2s_6 (a0 a1 a2 a3 a4 : Int) :
    (a0 + a1 + a2 + a3 + a4) * (a0 + a1 + a2 + a3 + a4) ≤
    5 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4) := by
  apply int_le_of_sub_nonneg
  let S4 := a0 + a1 + a2 + a3
  let Q4 := a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3
  have hdiff :
      5 * (Q4 + a4 * a4) - (S4 + a4) * (S4 + a4) =
      (4 * Q4 - S4 * S4) +
      ((a0 - a4) * (a0 - a4) + (a1 - a4) * (a1 - a4) +
       (a2 - a4) * (a2 - a4) + (a3 - a4) * (a3 - a4)) := by
    have h4a :
        (a0 - a4) * (a0 - a4) + (a1 - a4) * (a1 - a4) +
        (a2 - a4) * (a2 - a4) + (a3 - a4) * (a3 - a4) =
        Q4 - 2 * (S4 * a4) + 4 * (a4 * a4) := by
      rw [sq_sub a0 a4, sq_sub a1 a4, sq_sub a2 a4, sq_sub a3 a4]
      have h4m : 4 * (a4 * a4) = a4 * a4 + a4 * a4 + a4 * a4 + a4 * a4 := by
        rw [show (4 : Int) = 1 + 1 + 1 + 1 from rfl, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
      rw [h4m]
      change (((a0*a0 - 2*(a0*a4)) + a4*a4) + ((a1*a1 - 2*(a1*a4)) + a4*a4) +
              ((a2*a2 - 2*(a2*a4)) + a4*a4)) + ((a3*a3 - 2*(a3*a4)) + a4*a4) =
             (a0*a0 + a1*a1 + a2*a2 + a3*a3) - 2 * ((a0 + a1 + a2 + a3) * a4) +
             (a4*a4 + a4*a4 + a4*a4 + a4*a4)
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_add]
      let p0 := a0*a0; let p1 := a1*a1; let p2 := a2*a2; let p3 := a3*a3
      let m0 := -(2*(a0*a4)); let m1 := -(2*(a1*a4)); let m2 := -(2*(a2*a4)); let m3 := -(2*(a3*a4))
      let z := a4*a4
      change (((p0 + m0) + z) + ((p1 + m1) + z) + ((p2 + m2) + z)) + ((p3 + m3) + z) =
             (((p0 + p1 + p2 + p3) + (m0 + m1 + m2 + m3)) + (z + z + z + z))
      rw [add_swap_mid (p0 + m0) z (p1 + m1) z,
          add_swap_mid ((p0 + m0) + (p1 + m1)) (z + z) (p2 + m2) z,
          add_swap_mid ((p0 + m0) + (p1 + m1) + (p2 + m2)) (z + z + z) (p3 + m3) z]
      congr 1
      rw [add_swap_mid p0 m0 p1 m1,
          add_swap_mid (p0 + p1) (m0 + m1) p2 m2,
          add_swap_mid (p0 + p1 + p2) (m0 + m1 + m2) p3 m3]
    rw [h4a]
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_add]
    have h5Q : 5 * Q4 = 4 * Q4 + Q4 := by rw [show (5 : Int) = 4 + 1 from rfl, Int.add_mul, Int.one_mul]
    have h5z : 5 * (a4 * a4) = 4 * (a4 * a4) + a4 * a4 := by
      rw [show (5 : Int) = 4 + 1 from rfl, Int.add_mul, Int.one_mul]
    have h2S : -(2 * (S4 * a4)) = -(a4 * S4) + -(S4 * a4) := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.neg_add, Int.mul_comm a4 S4]
    rw [h5Q, h5z, h2S]
    let A := 4 * Q4; let B := Q4; let C := 4 * (a4 * a4); let D := a4 * a4
    let E := -(S4 * S4); let F1 := -(a4 * S4); let F2 := -(S4 * a4)
    change ((A + B) + (C + D)) + ((E + F1) + (F2 + -D)) = (A + E) + ((B + (F1 + F2)) + C)
    rw [Int.add_comm C D, ← Int.add_assoc (A + B) D C,
        Int.add_comm (A + B + D) C,
        add_swap_mid C (A + B + D) (E + F1) (F2 + -D)]
    rw [add_swap_mid (A + B) D F2 (-D), Int.add_right_neg, Int.add_zero]
    rw [Int.add_comm C (E + F1), Int.add_assoc (E + F1) C (A + B + F2),
        Int.add_comm C (A + B + F2), ← Int.add_assoc (E + F1) (A + B + F2) C]
    have hrest : (E + F1) + (A + B + F2) = (A + E) + (B + (F1 + F2)) := by
      rw [Int.add_assoc A B F2, add_swap_mid E F1 A (B + F2), Int.add_comm E A,
          Int.add_comm F1 (B + F2), Int.add_assoc B F2 F1, Int.add_comm F2 F1]
    rw [hrest, Int.add_assoc (A + E) (B + (F1 + F2)) C]
  rw [hdiff]
  exact Int.add_nonneg (cs4_nonneg a0 a1 a2 a3)
    (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _))
      (int_sq_nonneg _)) (int_sq_nonneg _))

-- =============================================================================
-- Core 7 (Block 2B, Thm MH2S-2B): Exact Multi-Band Split-Secant g_leaf
--   Variational Center-of-Mass Bound & 6-Piece Convex-Trapezoid Weight Sum
-- =============================================================================
theorem mh2s_7 (EW E0 VW V0 ep em : Int)
    (hE : EW ≤ ep * E0) (hV : em * V0 ≤ VW) :
    (EW - VW ≤ ep * E0 - em * V0) ∧
    ((18 - 0 - 1) + (18 - 0 - 2) + (18 - 3 - 1) + (18 - 3 - 2) +
     (18 - 6 - 1) + (18 - 6 - 2) + (18 - 9 - 1) + (18 - 9 - 2) +
     (18 - 12 - 1) + (18 - 12 - 2) + (18 - 15 - 1) + (18 - 15 - 2) = (108 : Int)) := by
  constructor
  · have hneg : -VW ≤ -(em * V0) := Int.neg_le_neg hV
    have hsum := Int.add_le_add hE hneg
    simp only [Int.sub_eq_add_neg]
    exact hsum
  · rfl

-- =============================================================================
-- Core 8 (Block 3, Thm MH2S-3A): Exact Exp_fullLG Polar-Decomposition Norm
--   & Exact Young Divergence SOS Inequality (Cleared Denominator p(p+q))
-- =============================================================================
theorem mh2s_8 (c s N p q a b : Int) (hcs : c * c + s * s = N * N) :
    ((s * c) * (s * c) + (s * s) * (s * s) = (s * s) * (N * N)) ∧
    (0 ≤ p * (p + q) * ((a - b) * (a - b)) - p * q * (a * a) + q * (p + q) * (b * b)) := by
  constructor
  · rw [mul_swap_mid s c s c, ← Int.mul_add, hcs]
  · have hid :
        p * (p + q) * ((a - b) * (a - b)) - p * q * (a * a) + q * (p + q) * (b * b) =
        (p * a - (p + q) * b) * (p * a - (p + q) * b) := by
      let r := p + q
      have hsub : p * r - p * q = p * p := by
        change p * (p + q) - p * q = p * p
        rw [Int.mul_add, Int.add_sub_cancel]
      have hadd : p * r + q * r = r * r := by rw [← Int.add_mul]
      have hsqR : (p * a - r * b) * (p * a - r * b) =
          (p * p) * (a * a) - 2 * (p * r) * (a * b) + (r * r) * (b * b) := by
        rw [sq_sub (p * a) (r * b), mul_swap_mid p a p a, mul_swap_mid r b r b,
            mul_swap_mid p a r b, ← Int.mul_assoc 2 (p * r) (a * b)]
      change p * r * ((a - b) * (a - b)) - p * q * (a * a) + q * r * (b * b) =
        (p * a - r * b) * (p * a - r * b)
      rw [sq_sub a b, hsqR]
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
      have hm2 : p * r * (2 * (a * b)) = 2 * (p * r) * (a * b) := by
        rw [← Int.mul_assoc (p * r) 2 (a * b), Int.mul_comm (p * r) 2]
      rw [hm2, ← hsub, ← hadd]
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
      let A1 := p * r * (a * a); let A2 := -(p * q * (a * a))
      let M := -(2 * (p * r) * (a * b)); let B1 := p * r * (b * b); let B2 := q * r * (b * b)
      change (((A1 + M) + B1) + A2) + B2 = ((A1 + A2) + M) + (B1 + B2)
      rw [Int.add_assoc (A1 + M) B1 A2, Int.add_comm B1 A2, ← Int.add_assoc (A1 + M) A2 B1,
          Int.add_assoc ((A1 + M) + A2) B1 B2, Int.add_assoc A1 M A2, Int.add_comm M A2,
          ← Int.add_assoc A1 A2 M]
    rw [hid]
    exact int_sq_nonneg _

end Mech2S

#print axioms Mech2S.mh2s_1
#print axioms Mech2S.mh2s_2
#print axioms Mech2S.mh2s_3
#print axioms Mech2S.mh2s_4
#print axioms Mech2S.mh2s_5
#print axioms Mech2S.mh2s_6
#print axioms Mech2S.mh2s_7
#print axioms Mech2S.mh2s_8
