/-
Scalar deductions for WILSON_STAR_RETURN_GAP.md, WILSON_BLOCK_OBSTRUCTION.md
and the two WILSON_SYM27 notes. The analytic, operator and arithmetic inputs
are separate. No continuum assertion.
-/
import UnifiedTheory.Audit.WilsonMkColumn

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonStarReturns

/-- The two weighted residual estimates for an adjacent pair. -/
theorem weighted_pair {g z a d u v cross : ℝ}
    (hg' : g < 1)
    (h1 : 2 * (1 + g) * z - g * (u + v) ≤ 2 * cross)
    (ha : a ≤ (1 - g ^ 2) * z + g ^ 2 * u)
    (hd : d ≤ (1 - g ^ 2) * z + g ^ 2 * v) :
    (a + d) / (1 - g) - (g + g ^ 2 / (1 - g)) * (u + v) ≤ 2 * cross := by
  have hp : 0 < 1 - g := by linarith
  have H := mul_le_mul_of_nonneg_right h1 hp.le
  field_simp
  linarith only [ha, hd, H]

/-- Cost of the exceptional links after averaging seam choices. -/
theorem seam_absorb {D C p R : ℝ} (hp : C * p < 1)
    (h : D ≤ C * (p * D + R)) : D ≤ C * R / (1 - C * p) := by
  apply (le_div_iff₀ (sub_pos.mpr hp)).2
  linarith

theorem ratio_check :
    (4612 / 10000 : ℝ) ^ 2 * (11698890311 / 10 ^ 10) <
      (999492 / 10 ^ 6) ^ 2 * (2490950985 / 10 ^ 10) := by norm_num

theorem seam_check :
    (9 : ℝ) * (51547401056098 / 10 ^ 10) < 65536 := by norm_num

/-- Eliminate the transverse variance using the integrated divergence. -/
theorem contact_test {b x c q t p l : ℝ}
    (hx : 0 < x) (hx' : x < 2)
    (hq : 1 - c ≤ q) (ht : b * t = 3 * p) (hl : b * l = 4 - x)
    (h : 3 * q - 4 * t + 3 * l * p ≤ 3 * c / (2 * x) + x * (3 * q - 2 * t + 3 * l ^ 2) / 2) :
    ((2 * x - x ^ 2) * (1 - c) - c) * b ^ 2 ≤ x ^ 2 * (4 - x) ^ 2 := by
  have hx0 : 0 ≤ 2 * x - x ^ 2 := by nlinarith
  have he : 3 * l * p = (4 - x) * t := by
    calc
      _ = l * (3 * p) := by ring
      _ = l * (b * t) := by rw [ht]
      _ = (b * l) * t := by ring
      _ = _ := by rw [hl]
  rw [he] at h
  have h' : (2 * x - x ^ 2) * q ≤ c + x ^ 2 * l ^ 2 := by
    field_simp at h
    linarith
  have h'' := mul_le_mul_of_nonneg_left hq hx0
  have h3 : (2 * x - x ^ 2) * (1 - c) - c ≤ x ^ 2 * l ^ 2 := by linarith
  calc
    _ ≤ x ^ 2 * l ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg b)
    _ = x ^ 2 * (b * l) ^ 2 := by ring
    _ = _ := by rw [hl]

theorem full_contact_threshold :
    let x : ℝ := 9 / 20
    x ^ 2 * (4 - x) ^ 2 < ((2 * x - x ^ 2) * (1 - 7 / 24) - 7 / 24) * (3551 / 1000) ^ 2 := by
  norm_num

theorem cut_contact_threshold :
    let x : ℝ := 547 / 1000
    x ^ 2 * (4 - x) ^ 2 < ((2 * x - x ^ 2) * (1 - 1 / 3) - 1 / 3) * (4261 / 1000) ^ 2 := by
  norm_num

/-- Exact affine recurrence of the axis coefficient. -/
theorem axis_coeff (g : ℕ → ℝ) (h0 : g 0 = -1 / 12)
    (h : ∀ n, g (n + 1) = g n / 4 + 1 / 8) (n : ℕ) :
    g n = 1 / 6 - (1 / 4) ^ (n + 1) := by
  induction n with
  | zero => norm_num [h0]
  | succ n ih =>
    rw [h, ih, pow_succ (1 / 4 : ℝ) (n + 1)]
    ring

theorem weighted_tail (a : ℕ → ℝ) (S : ℝ)
    (h : ∀ j, a j - a (j + 1) ≤ (1 / 4) ^ j * S) (j k : ℕ) :
    a j - a (j + k) ≤ (4 / 3) * ((1 / 4) ^ j - (1 / 4) ^ (j + k)) * S := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ (1 / 4 : ℝ) (j + k)]
    linarith [h (j + k)]

theorem absorb_cubic {a b c err slope energy grad small scale : ℝ}
    (hg : 0 ≤ grad)
    (h0 : b + c * grad ≤ a + err)
    (h1 : err ≤ slope * (grad + scale * energy))
    (h2 : slope ≤ c / 2) (h3 : slope * scale * energy ≤ small * a) :
    b + c / 2 * grad ≤ (1 + small) * a := by
  have t := mul_le_mul_of_nonneg_right h2 hg
  linarith only [h0, h1, t, h3]

theorem defect_budget {threshold b A K : ℝ}
    (h : A * K ≤ b * threshold / 4) (m : ℕ) :
    (m : ℝ) * (A * K - b * threshold / 2) ≤ -(m : ℝ) * b * threshold / 4 := by
  have H := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)
  linarith

end UnifiedTheory.Audit.WilsonStarReturns

