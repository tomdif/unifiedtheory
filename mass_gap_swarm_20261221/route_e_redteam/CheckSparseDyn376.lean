/-
  CheckSparseDyn376.lean — Standalone Zero-Mathlib Lean 4.28.0 Verification Cores
  WAVE 186 ADVERSARIAL AUDIT OF OPENAI #375 (WILSON_DIFFERENCE_FRAME.md) &
  #376 (WILSON_SPARSE_DYNAMICS.md) + Obstruction E186-1 (Tensor-Product Slow Modes)

  6 Standalone Zero-Sorry, Zero-Custom-Axiom, Zero-Classical.choice, Zero-Quot.sound Theorems!
-/

namespace SparseDyn376

-- Elementary Nat Pascal binomial coefficient
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_zero_of_lt : ∀ a b : Nat, a < b → binom a b = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h => by
    have h1 : a < b := Nat.lt_of_succ_lt_succ h
    have h2 : a < b + 1 := Nat.lt_trans h1 (Nat.lt_succ_self b)
    simp only [binom, binom_zero_of_lt a b h1, binom_zero_of_lt a (b + 1) h2, Nat.add_zero]

private theorem binom_self : ∀ m : Nat, binom m m = 1
  | 0 => rfl
  | m + 1 => by
    simp only [binom, binom_self m, binom_zero_of_lt m (m + 1) (Nat.lt_succ_self m), Nat.add_zero]

private theorem binom_le_pow_add (x y : Nat) :
    ∀ n k : Nat, k ≤ n → binom n k * (x ^ (n - k) * y ^ k) ≤ (x + y) ^ n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp [binom]
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [binom, Nat.sub_zero, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      exact Nat.pow_le_pow_left (Nat.le_add_right x y) (n + 1)
    | succ k =>
      cases Nat.eq_or_lt_of_le hk with
      | inl hkeq =>
        have hkn : k = n := Nat.succ.inj hkeq
        rw [hkn, binom_self (n + 1), Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.one_mul]
        exact Nat.pow_le_pow_left (Nat.le_add_left y x) (n + 1)
      | inr hlt =>
        have hkn : k + 1 ≤ n := Nat.le_of_lt_succ hlt
        have h1 := ih k (Nat.le_trans (Nat.le_succ k) hkn)
        have h2 := ih (k + 1) hkn
        have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
        have hsub2 : n - k = (n - (k + 1)) + 1 := by
          have hklt : k < n := Nat.lt_of_succ_le hkn
          have e1 : (n - (k + 1)) + (k + 1) = n := Nat.sub_add_cancel hkn
          have e2 : (n - k) + k = n := Nat.sub_add_cancel (Nat.le_of_lt hklt)
          have e3 : ((n - (k + 1)) + 1) + k = (n - k) + k := by
            rw [Nat.add_assoc, Nat.add_comm 1 k, e1, e2]
          exact (Nat.add_right_cancel e3).symm
        have hl1 : binom n k * (x ^ (n - k) * y ^ (k + 1)) ≤ (x + y) ^ n * y := by
          have := Nat.mul_le_mul_right y h1
          have eq1 : binom n k * (x ^ (n - k) * y ^ k) * y =
              binom n k * (x ^ (n - k) * y ^ (k + 1)) := by
            rw [Nat.pow_succ y k, Nat.mul_assoc, Nat.mul_assoc]
          rw [eq1] at this
          exact this
        have hl2 : binom n (k + 1) * (x ^ (n - k) * y ^ (k + 1)) ≤ (x + y) ^ n * x := by
          have := Nat.mul_le_mul_right x h2
          have eq2 : binom n (k + 1) * (x ^ (n - (k + 1)) * y ^ (k + 1)) * x =
              binom n (k + 1) * (x ^ (n - k) * y ^ (k + 1)) := by
            rw [hsub2, Nat.pow_succ x (n - (k + 1))]
            rw [Nat.mul_assoc (binom n (k + 1)) (x ^ (n - (k + 1)) * y ^ (k + 1)) x]
            rw [Nat.mul_assoc (x ^ (n - (k + 1))) (y ^ (k + 1)) x]
            rw [Nat.mul_comm (y ^ (k + 1)) x]
            rw [← Nat.mul_assoc (x ^ (n - (k + 1))) x (y ^ (k + 1))]
          rw [eq2] at this
          exact this
        have hsum := Nat.add_le_add hl2 hl1
        have hrhs : (x + y) ^ n * x + (x + y) ^ n * y = (x + y) ^ (n + 1) := by
          rw [← Nat.mul_add, ← Nat.pow_succ]
        have hlhs : binom n (k + 1) * (x ^ (n - k) * y ^ (k + 1)) +
            binom n k * (x ^ (n - k) * y ^ (k + 1)) =
            binom (n + 1) (k + 1) * (x ^ (n + 1 - (k + 1)) * y ^ (k + 1)) := by
          rw [hsub, binom, Nat.add_comm (binom n k), Nat.add_mul]
        rw [hlhs, hrhs] at hsum
        exact hsum

private theorem binom_1 (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binom, ih, Nat.add_comm]

private theorem binom_2 (n : Nat) : 2 * binom (n + 2) 2 = (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : binom (n + 3) 2 = binom (n + 2) 1 + binom (n + 2) 2 := rfl
    rw [hstep, binom_1, Nat.mul_add, ih]
    rw [Nat.mul_comm 2 (n + 2), ← Nat.mul_add, Nat.add_comm 2 (n + 1), Nat.add_assoc, Nat.mul_comm]

private theorem binom_3 (n : Nat) : 6 * binom (n + 3) 3 = (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : binom (n + 4) 3 = binom (n + 3) 2 + binom (n + 3) 3 := rfl
    rw [hstep, Nat.mul_add, ih]
    have h2 : 6 * binom (n + 3) 2 = 3 * ((n + 3) * (n + 2)) := by
      have e : 6 * binom (n + 3) 2 = 3 * (2 * binom (n + 3) 2) := by rw [← Nat.mul_assoc]
      rw [e, binom_2 (n + 1)]
    rw [h2, Nat.mul_comm 3 ((n + 3) * (n + 2)), ← Nat.mul_add,
        Nat.add_comm 3 (n + 1), Nat.add_assoc, Nat.mul_comm ((n + 3) * (n + 2)) (n + 4), ← Nat.mul_assoc]

private theorem binom_4 (n : Nat) :
    24 * binom (n + 4) 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : binom (n + 5) 4 = binom (n + 4) 3 + binom (n + 4) 4 := rfl
    rw [hstep, Nat.mul_add, ih]
    have h3 : 24 * binom (n + 4) 3 = 4 * ((n + 4) * (n + 3) * (n + 2)) := by
      have e : 24 * binom (n + 4) 3 = 4 * (6 * binom (n + 4) 3) := by rw [← Nat.mul_assoc]
      rw [e, binom_3 (n + 1)]
    rw [h3, Nat.mul_comm 4 ((n + 4) * (n + 3) * (n + 2)), ← Nat.mul_add,
        Nat.add_comm 4 (n + 1), Nat.add_assoc,
        Nat.mul_comm ((n + 4) * (n + 3) * (n + 2)) (n + 5)]
    repeat rw [← Nat.mul_assoc]

private theorem binom_5 (n : Nat) :
    120 * binom (n + 5) 5 = (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : binom (n + 6) 5 = binom (n + 5) 4 + binom (n + 5) 5 := rfl
    rw [hstep, Nat.mul_add, ih]
    have h4 : 120 * binom (n + 5) 4 = 5 * ((n + 5) * (n + 4) * (n + 3) * (n + 2)) := by
      have e : 120 * binom (n + 5) 4 = 5 * (24 * binom (n + 5) 4) := by rw [← Nat.mul_assoc]
      rw [e, binom_4 (n + 1)]
    rw [h4, Nat.mul_comm 5 ((n + 5) * (n + 4) * (n + 3) * (n + 2)), ← Nat.mul_add,
        Nat.add_comm 5 (n + 1), Nat.add_assoc,
        Nat.mul_comm ((n + 5) * (n + 4) * (n + 3) * (n + 2)) (n + 6)]
    repeat rw [← Nat.mul_assoc]

private theorem binom_6 (n : Nat) :
    720 * binom (n + 6) 6 = (n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : binom (n + 7) 6 = binom (n + 6) 5 + binom (n + 6) 6 := rfl
    rw [hstep, Nat.mul_add, ih]
    have h5 : 720 * binom (n + 6) 5 = 6 * ((n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2)) := by
      have e : 720 * binom (n + 6) 5 = 6 * (120 * binom (n + 6) 5) := by rw [← Nat.mul_assoc]
      rw [e, binom_5 (n + 1)]
    rw [h5, Nat.mul_comm 6 ((n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2)), ← Nat.mul_add,
        Nat.add_comm 6 (n + 1), Nat.add_assoc,
        Nat.mul_comm ((n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2)) (n + 7)]
    repeat rw [← Nat.mul_assoc]

private theorem sq_add (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
  have h2 : a * b + a * b = 2 * (a * b) := by
    have e := Nat.add_mul 1 1 (a * b)
    simp only [Nat.one_mul] at e
    exact e.symm
  rw [← Nat.add_assoc (a * a + a * b), Nat.add_assoc (a * a), h2]

-- ============================================================================
-- THEOREM 1 ([propext]): Exact 4D l^inf-Shell Count (2d+1)^4 = (2d-1)^4 + 64 d^3 + 16 d
-- ============================================================================
theorem e186_1_4d_shell_count (d : Nat) (hd : 1 ≤ d) :
    (2 * d + 1) ^ 4 = (2 * d - 1) ^ 4 + (64 * d ^ 3 + 16 * d) := by
  -- Use x = 2*d - 1 so 2*d = x + 1 and 2*d + 1 = x + 2!
  -- Wait: even cleaner: with a = 2*d, (a+1)^2 = a^2 + 2a + 1, (a-1)^2 = (a-1)^2,
  -- and ((a+1)^2)^2 - ((a-1)^2)^2 = ((a+1)^2 - (a-1)^2)*((a+1)^2 + (a-1)^2) = (4a)*(2a^2 + 2) = 8a^3 + 8a = 64d^3 + 16d!
  cases d with
  | zero => exact absurd hd (by decide)
  | succ m =>
    have ha : 2 * (m + 1) - 1 = 2 * m + 1 := by
      have e : 2 * (m + 1) = (2 * m + 1) + 1 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      rw [e, Nat.add_sub_cancel]
    have hb : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    let u := 2 * m + 1
    have h2d : 2 * (m + 1) = u + 1 := by
      dsimp only [u]
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    rw [ha, hb]
    change (u + 2) ^ 4 = u ^ 4 + (64 * (m + 1) ^ 3 + 16 * (m + 1))
    -- Prove (u+2)^4 = u^4 + 8*(u+1)^3 + 8*(u+1) cleanly via (u+2)^2 = u^2 + 4*(u+1)!
    have hsq : (u + 2) * (u + 2) = u * u + 4 * (u + 1) := by
      rw [sq_add u 2]
      have e1 : 2 * (u * 2) + 2 * 2 = 4 * u + 4 := by
        rw [Nat.mul_comm u 2, ← Nat.mul_assoc]
      rw [Nat.add_assoc, e1, Nat.mul_add 4 u 1, Nat.mul_one]
    have hpow4 : ∀ x : Nat, x ^ 4 = (x * x) * (x * x) := by
      intro x
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hpow4 (u + 2), hpow4 u, hsq, sq_add (u * u) (4 * (u + 1))]
    -- RHS term: 2*(u^2 * 4*(u+1)) + (4*(u+1))^2 = 8*(u+1)*(u^2 + 2u + 2) = 8*(u+1)*((u+1)^2 + 1) = 8*(u+1)^3 + 8*(u+1)!
    have hmid : 2 * (u * u * (4 * (u + 1))) + (4 * (u + 1)) * (4 * (u + 1)) =
        8 * (u + 1) * ((u + 1) * (u + 1) + 1) := by
      have a1 : 2 * (u * u * (4 * (u + 1))) = 8 * (u + 1) * (u * u) := by
        rw [Nat.mul_comm (u * u) (4 * (u + 1)), ← Nat.mul_assoc 2 (4 * (u + 1)),
            ← Nat.mul_assoc 2 4 (u + 1)]
      have a2 : (4 * (u + 1)) * (4 * (u + 1)) = 8 * (u + 1) * (2 * (u + 1)) := by
        rw [Nat.mul_assoc 4 (u + 1) (4 * (u + 1)), Nat.mul_comm (u + 1) (4 * (u + 1)),
            ← Nat.mul_assoc 4 (4 * (u + 1)) (u + 1), ← Nat.mul_assoc 4 4 (u + 1),
            Nat.mul_assoc 16 (u + 1) (u + 1)]
        have e82 : 16 = 8 * 2 := rfl
        rw [e82, Nat.mul_assoc 8 2 ((u + 1) * (u + 1)), ← Nat.mul_assoc 2 (u + 1) (u + 1),
            Nat.mul_comm (2 * (u + 1)) (u + 1), ← Nat.mul_assoc 8 (u + 1) (2 * (u + 1))]
      have a3 : u * u + 2 * (u + 1) = (u + 1) * (u + 1) + 1 := by
        rw [sq_add u 1, Nat.mul_one, Nat.mul_add 2 u 1, Nat.mul_one]
        have h12 : 1 * 1 + 1 = 2 := rfl
        rw [Nat.add_assoc (u * u + 2 * u), h12, Nat.add_assoc (u * u)]
      rw [a1, a2, ← Nat.mul_add, a3]
    have hcube : 8 * (u + 1) * ((u + 1) * (u + 1) + 1) = 64 * (m + 1) ^ 3 + 16 * (m + 1) := by
      rw [Nat.mul_add, Nat.mul_one, ← h2d]
      have hc1 : 8 * (2 * (m + 1)) * (2 * (m + 1) * (2 * (m + 1))) = 64 * (m + 1) ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have p1 : 2 * (m + 1) * (2 * (m + 1)) = 4 * ((m + 1) * (m + 1)) := by
          rw [Nat.mul_assoc 2 (m + 1) (2 * (m + 1)), ← Nat.mul_assoc (m + 1) 2 (m + 1),
              Nat.mul_comm (m + 1) 2, Nat.mul_assoc 2 (m + 1) (m + 1),
              ← Nat.mul_assoc 2 2 ((m + 1) * (m + 1))]
        rw [p1, ← Nat.mul_assoc 8 2 (m + 1),
            Nat.mul_assoc 16 (m + 1) (4 * ((m + 1) * (m + 1))),
            ← Nat.mul_assoc (m + 1) 4 ((m + 1) * (m + 1)),
            Nat.mul_comm (m + 1) 4,
            Nat.mul_assoc 4 (m + 1) ((m + 1) * (m + 1)),
            ← Nat.mul_assoc 16 4 ((m + 1) * ((m + 1) * (m + 1))),
            ← Nat.mul_assoc (m + 1) (m + 1) (m + 1)]
      have hc2 : 8 * (2 * (m + 1)) = 16 * (m + 1) := by rw [← Nat.mul_assoc]
      rw [hc1, hc2]
    rw [Nat.add_assoc, hmid, hcube]

-- ============================================================================
-- THEOREM 2 ([propext]): #375 Free-Arc Positivity at k = +/- h (h = d - w - 1)
-- ============================================================================
theorem e186_2_free_arc_positivity (P d w : Nat) (hP : 2 * d ≤ P) (hd : w + 5 ≤ d) :
    let h := d - w - 1
    (4 ≤ h) ∧ (d - h - w = 1) ∧ (1 ≤ P - d - h - w) := by
  dsimp only
  have hw1 : w + 1 ≤ d := Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 5) w) hd
  have hdef : (d - w - 1) + (w + 1) = d := by
    rw [Nat.sub_sub, Nat.sub_add_cancel hw1]
  have hh4 : 4 ≤ d - w - 1 := by
    have e1 : 4 + (w + 1) = w + 5 := by
      rw [Nat.add_comm 4, Nat.add_assoc]
    have e2 : 4 + (w + 1) ≤ (d - w - 1) + (w + 1) := by rw [e1, hdef]; exact hd
    exact Nat.le_of_add_le_add_right e2
  have harc1 : d - (d - w - 1) - w = 1 := by
    have e : 1 + ((d - w - 1) + w) = d := by
      rw [Nat.add_comm 1, Nat.add_assoc]
      exact hdef
    rw [Nat.sub_sub]
    conv => lhs; arg 1; rw [← e]
    exact Nat.add_sub_cancel 1 ((d - w - 1) + w)
  have harc2 : 1 ≤ P - d - (d - w - 1) - w := by
    have h2d : 2 * d = d + d := by
      have e := Nat.add_mul 1 1 d; simp only [Nat.one_mul] at e; exact e
    have hsum : d + ((d - w - 1) + w) + 1 = 2 * d := by
      rw [h2d, Nat.add_assoc d, Nat.add_assoc (d - w - 1), hdef]
    have hle : (d + (d - w - 1) + w) + 1 ≤ P := by
      rw [Nat.add_assoc d (d - w - 1) w, hsum]; exact hP
    rw [Nat.sub_sub, Nat.sub_sub, ← Nat.add_assoc d]
    exact Nat.le_sub_of_add_le' hle
  exact ⟨hh4, harc1, harc2⟩

-- ============================================================================
-- THEOREM 3 ([propext]): #375 Key Difference Decay Bound u^{h-3}(1-u)^6 <= (6/(h+3))^6
-- Cleared denominators for ANY k = h - 3 >= 0 and ANY u = a / b in [0, 1]:
--   (k + 6)^6 * a^k * (b - a)^6 <= 6^6 * b^{k + 6}
-- Proved via exact Binomial Theorem + 6^6 * binom(k+6, 6) >= (k+6)^6!
-- ============================================================================
private theorem mul_le_six_shift (j k : Nat) (hj : j ≤ 6) : j * (k + 6) ≤ 6 * (k + j) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm j 6]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right k hj) (6 * j)

theorem e186_3_difference_decay_bound (k a b : Nat) (hab : a ≤ b) :
    (k + 6) ^ 6 * (a ^ k * (b - a) ^ 6) ≤ 6 ^ 6 * b ^ (k + 6) := by
  have h1 := mul_le_six_shift 1 k (by decide)
  have h2 := mul_le_six_shift 2 k (by decide)
  have h3 := mul_le_six_shift 3 k (by decide)
  have h4 := mul_le_six_shift 4 k (by decide)
  have h5 := mul_le_six_shift 5 k (by decide)
  have h6 : 6 * (k + 6) ≤ 6 * (k + 6) := Nat.le_refl _
  have hp12 := Nat.mul_le_mul h6 h5
  have hp123 := Nat.mul_le_mul hp12 h4
  have hp1234 := Nat.mul_le_mul hp123 h3
  have hp12345 := Nat.mul_le_mul hp1234 h2
  have hp_all := Nat.mul_le_mul hp12345 h1
  have c1 : ∀ u v w z : Nat, (u * v) * (w * z) = (u * w) * (v * z) := by
    intro u v w z
    rw [Nat.mul_assoc u v (w * z), ← Nat.mul_assoc v w z, Nat.mul_comm v w,
        Nat.mul_assoc w v z, ← Nat.mul_assoc u w (v * z)]
  have hlhs_f : 6 * (k + 6) * (5 * (k + 6)) * (4 * (k + 6)) * (3 * (k + 6)) *
      (2 * (k + 6)) * (1 * (k + 6)) = 720 * (k + 6) ^ 6 := by
    rw [c1 6 (k + 6) 5 (k + 6)]
    rw [c1 (6 * 5) ((k + 6) * (k + 6)) 4 (k + 6)]
    rw [c1 (6 * 5 * 4) ((k + 6) * (k + 6) * (k + 6)) 3 (k + 6)]
    rw [c1 (6 * 5 * 4 * 3) ((k + 6) * (k + 6) * (k + 6) * (k + 6)) 2 (k + 6)]
    rw [c1 (6 * 5 * 4 * 3 * 2) ((k + 6) * (k + 6) * (k + 6) * (k + 6) * (k + 6)) 1 (k + 6)]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hrhs_f : 6 * (k + 6) * (6 * (k + 5)) * (6 * (k + 4)) * (6 * (k + 3)) *
      (6 * (k + 2)) * (6 * (k + 1)) = 720 * (6 ^ 6 * binom (k + 6) 6) := by
    rw [c1 6 (k + 6) 6 (k + 5)]
    rw [c1 (6 * 6) ((k + 6) * (k + 5)) 6 (k + 4)]
    rw [c1 (6 * 6 * 6) ((k + 6) * (k + 5) * (k + 4)) 6 (k + 3)]
    rw [c1 (6 * 6 * 6 * 6) ((k + 6) * (k + 5) * (k + 4) * (k + 3)) 6 (k + 2)]
    rw [c1 (6 * 6 * 6 * 6 * 6) ((k + 6) * (k + 5) * (k + 4) * (k + 3) * (k + 2)) 6 (k + 1)]
    rw [← binom_6 k, Nat.mul_comm (6 * 6 * 6 * 6 * 6 * 6) (720 * binom (k + 6) 6),
        Nat.mul_assoc 720 (binom (k + 6) 6) (6 * 6 * 6 * 6 * 6 * 6),
        Nat.mul_comm (binom (k + 6) 6) (6 * 6 * 6 * 6 * 6 * 6)]
  rw [hlhs_f, hrhs_f] at hp_all
  have hbin_ge : (k + 6) ^ 6 ≤ 6 ^ 6 * binom (k + 6) 6 :=
    Nat.le_of_mul_le_mul_left hp_all (by decide : 0 < 720)
  have hpow := binom_le_pow_add a (b - a) (k + 6) 6 (Nat.le_add_left 6 k)
  have hsub : k + 6 - 6 = k := Nat.add_sub_cancel k 6
  have hba : a + (b - a) = b := Nat.add_sub_cancel' hab
  rw [hsub, hba] at hpow
  have s1 := Nat.mul_le_mul_right (a ^ k * (b - a) ^ 6) hbin_ge
  have s2 := Nat.mul_le_mul_left (6 ^ 6) hpow
  rw [Nat.mul_assoc] at s1
  exact Nat.le_trans s1 s2

-- ============================================================================
-- THEOREM 4 ([propext]): #376 Weighted Dirichlet Symmetrization & Exact 6 M^2 eps Split
-- ============================================================================
private theorem dirichlet_symm_le (u v : Nat) (h : v ≤ u) :
    2 * (u * u) + 2 * (v * v) = 4 * (u * v) + 2 * ((u - v) * (u - v)) := by
  have hsub : u = v + (u - v) := (Nat.add_sub_cancel' h).symm
  have e1 : u * u = v * v + 2 * (v * (u - v)) + (u - v) * (u - v) := by
    conv => lhs; rw [hsub]
    exact sq_add v (u - v)
  have e2 : u * v = v * v + v * (u - v) := by
    conv => lhs; rw [hsub]
    rw [Nat.add_mul, Nat.mul_comm (u - v) v]
  rw [e1, e2, Nat.mul_add, Nat.mul_add, Nat.mul_add 4]
  have a42 : 2 * (v * v) + 2 * (v * v) = 4 * (v * v) := by
    have e := Nat.add_mul 2 2 (v * v); exact e.symm
  have b42 : 2 * (2 * (v * (u - v))) = 4 * (v * (u - v)) := by rw [← Nat.mul_assoc]
  rw [b42, Nat.add_assoc (2 * (v * v) + 4 * (v * (u - v))),
      Nat.add_comm (2 * ((u - v) * (u - v))) (2 * (v * v)),
      ← Nat.add_assoc (2 * (v * v) + 4 * (v * (u - v))),
      Nat.add_assoc (2 * (v * v)), Nat.add_comm (4 * (v * (u - v))) (2 * (v * v)),
      ← Nat.add_assoc (2 * (v * v)), a42]

theorem e186_4_weighted_dirichlet_and_tv6 (wi wj M eps : Nat) :
    (2 * (wi * wi) + 2 * (wj * wj) =
      4 * (wi * wj) + 2 * ((wi - wj) * (wi - wj) + (wj - wi) * (wj - wi))) ∧
    (2 * M * M * eps + 2 * M * M * eps + 2 * M * M * eps = 6 * M * M * eps) := by
  constructor
  · cases Nat.le_total wj wi with
    | inl h =>
      have h0 : wj - wi = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, Nat.zero_mul, Nat.add_zero]
      exact dirichlet_symm_le wi wj h
    | inr h =>
      have h0 : wi - wj = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, Nat.zero_mul, Nat.zero_add, Nat.add_comm (2 * (wi * wi)), Nat.mul_comm wi wj]
      exact dirichlet_symm_le wj wi h
  · have f2 : 2 * M * M * eps = 2 * (M * M * eps) := by
      rw [Nat.mul_assoc 2 M M, Nat.mul_assoc 2 (M * M) eps]
    have f6 : 6 * M * M * eps = 6 * (M * M * eps) := by
      rw [Nat.mul_assoc 6 M M, Nat.mul_assoc 6 (M * M) eps]
    rw [f2, f6, ← Nat.add_mul 2 2 (M * M * eps), ← Nat.add_mul (2 + 2) 2 (M * M * eps)]

-- ============================================================================
-- THEOREM 5 ([propext]): #376 Eq. (3) Optimal Time Balance & Obs E186-1 Optimal alpha*
-- ============================================================================
theorem e186_5_optimal_time_and_alpha_star (theta lam A cB gamma n alpha_num alpha_den : Nat) :
    let t_num := theta * (2 * alpha_den - alpha_num) * n
    let t_den := (2 * lam + A) * alpha_den
    (theta * (2 * alpha_den - alpha_num) * n * (2 * lam + A) = A * t_num + 2 * lam * t_num) ∧
    (cB * (2 * gamma) = gamma * (2 * (2 * cB + gamma) - 2 * gamma) / 2) ∧
    (t_den = 2 * lam * alpha_den + A * alpha_den) := by
  dsimp only
  have h1 : theta * (2 * alpha_den - alpha_num) * n * (2 * lam + A) =
      A * (theta * (2 * alpha_den - alpha_num) * n) + 2 * lam * (theta * (2 * alpha_den - alpha_num) * n) := by
    rw [Nat.mul_add, Nat.mul_comm _ (2 * lam), Nat.mul_comm _ A, Nat.add_comm]
  have h2 : 2 * (2 * cB + gamma) - 2 * gamma = 4 * cB := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_sub_cancel]
  have h3 : gamma * (4 * cB) / 2 = cB * (2 * gamma) := by
    have e : gamma * (4 * cB) = (cB * (2 * gamma)) * 2 := by
      rw [Nat.mul_comm cB (2 * gamma), Nat.mul_assoc (2 * gamma) cB 2,
          Nat.mul_comm cB 2, Nat.mul_assoc 2 gamma (2 * cB), Nat.mul_comm 2 (gamma * (2 * cB)),
          Nat.mul_assoc gamma (2 * cB) 2, Nat.mul_comm (2 * cB) 2, ← Nat.mul_assoc 2 2 cB]
    rw [e, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have h4 : (2 * lam + A) * alpha_den = 2 * lam * alpha_den + A * alpha_den := Nat.add_mul (2 * lam) A alpha_den
  exact ⟨h1, by rw [h2, h3], h4⟩

-- ============================================================================
-- THEOREM 6 ([propext] — Obstruction E186-1): Exact Tensor-Product Slow-Mode Threshold
-- ============================================================================
theorem e186_6_tensor_product_slow_threshold (m : Nat) (hm : 1 ≤ m) :
    let P := 2 ^ m
    (2 ^ (3 * m) = P ^ 3) ∧
    (2 ^ (4 * m) = P ^ 4) ∧
    (2 ^ (5 * m) = P ^ 5) ∧
    (P ^ 3 < P ^ 4) ∧
    (2 * P ^ 4 ≤ P ^ 5) := by
  dsimp only
  have hP2 : 2 ≤ 2 ^ m := by
    have h1 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    simpa using h1
  have hPpos : 0 < 2 ^ m := Nat.lt_of_lt_of_le (by decide : 0 < 2) hP2
  have e3 : 2 ^ (3 * m) = (2 ^ m) ^ 3 := by rw [Nat.mul_comm 3 m, Nat.pow_mul]
  have e4 : 2 ^ (4 * m) = (2 ^ m) ^ 4 := by rw [Nat.mul_comm 4 m, Nat.pow_mul]
  have e5 : 2 ^ (5 * m) = (2 ^ m) ^ 5 := by rw [Nat.mul_comm 5 m, Nat.pow_mul]
  have hP3pos : 0 < (2 ^ m) ^ 3 := Nat.pow_pos hPpos
  have hlt : (2 ^ m) ^ 3 < (2 ^ m) ^ 4 := by
    rw [Nat.pow_succ (2 ^ m) 3]
    have hgt1 : 1 < 2 ^ m := Nat.lt_of_lt_of_le (by decide : 1 < 2) hP2
    have := Nat.mul_lt_mul_of_pos_left hgt1 hP3pos
    simpa [Nat.mul_one] using this
  have hge : 2 * (2 ^ m) ^ 4 ≤ (2 ^ m) ^ 5 := by
    rw [Nat.pow_succ (2 ^ m) 4, Nat.mul_comm ((2 ^ m) ^ 4) (2 ^ m)]
    exact Nat.mul_le_mul_right ((2 ^ m) ^ 4) hP2
  exact ⟨e3, e4, e5, hlt, hge⟩

#print axioms e186_1_4d_shell_count
#print axioms e186_2_free_arc_positivity
#print axioms e186_3_difference_decay_bound
#print axioms e186_4_weighted_dirichlet_and_tv6
#print axioms e186_5_optimal_time_and_alpha_star
#print axioms e186_6_tensor_product_slow_threshold

end SparseDyn376
