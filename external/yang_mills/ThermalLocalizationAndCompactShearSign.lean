import Mathlib

/-! Scalar steps in the Wilson localization and compact shear arguments. -/

namespace WilsonThermalLocalization

open Filter Topology

/-- Iterating over the whole low band preserves the additive shell error. -/
theorem nested_localization_bound (p : ℕ → ℝ) (leak : ℝ) (n : ℕ)
    (h : ∀ j < n, p j ≤ p (j + 1) / 2 + leak) :
    p 0 ≤ (1 / 2 : ℝ) ^ n * (p n - 2 * leak) + 2 * leak := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    have hlast := h n (Nat.lt_succ_self n)
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    have hscale := mul_le_mul_of_nonneg_left hlast hpow
    rw [pow_succ]
    linarith only [hprev, hscale]

/-- The two-component test has a fixed negative Rayleigh bound. -/
theorem opposite_face_test {w v : ℝ} (hw : w ≤ 1 / 12) :
    (w - 1 / 6) * v ^ 2 ≤ -(3 / 37 : ℝ) * (1 + (1 / 6 : ℝ)^2) * v ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hw (sq_nonneg v)
  linarith only [h]

noncomputable def diagonalProfile (mass radiusSq : ℝ) : ℝ :=
  Real.exp (-mass * radiusSq / 2) * (1 - 2 * mass * radiusSq / 3)

/-- A nonpositive observation along a cofinal sequence forces a quantitative edge.
Here the two-point asymptotic is an explicit hypothesis. -/
theorem spin_two_edge_of_signed_sequence {mass radiusSq : ℝ}
    (hr : 0 < radiusSq) (corr : ℕ → ℝ)
    (hlim : Tendsto corr atTop (𝓝 (diagonalProfile mass radiusSq)))
    (hsign : ∃ᶠ n in atTop, corr n ≤ 0) :
    3 / (2 * radiusSq) ≤ mass := by
  by_contra! h
  have hm : mass * (2 * radiusSq) < 3 :=
    (lt_div_iff₀ (by positivity : 0 < 2 * radiusSq)).mp h
  have ht : 0 < diagonalProfile mass radiusSq := by
    unfold diagonalProfile
    exact mul_pos (Real.exp_pos _) (by linarith)
  exact hsign ((hlim.eventually (lt_mem_nhds ht)).mono fun _ hx => not_le.mpr hx)

/-- Any positive edge has a fixed squared displacement per unit time at
which the normalized shear is eventually strictly negative. -/
theorem late_sign_of_positive_edge {mass : ℝ} (hm : 0 < mass) (corr : ℕ → ℝ)
    (hlim : Tendsto corr atTop (𝓝 (diagonalProfile mass (3 / mass)))) :
    ∀ᶠ n in atTop, corr n < 0 := by
  have hneg : diagonalProfile mass (3 / mass) < 0 := by
    unfold diagonalProfile
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    have hx : 2 * mass * (3 / mass) = 6 := by field_simp; ring
    norm_num [hx]
  exact hlim.eventually (gt_mem_nhds hneg)

/-! The repeating parity cell of the fully frustrated Wilson spatial cut. -/

abbrev Cell := Bool × Bool × Bool

def step (p : Cell) (i : Fin 3) : Cell :=
  match i with
  | 0 => (!p.1, p.2.1, p.2.2)
  | 1 => (p.1, !p.2.1, p.2.2)
  | 2 => (p.1, p.2.1, !p.2.2)

def negativeLink (p : Cell) (i : Fin 3) : Bool :=
  match i with
  | 0 => false
  | 1 => p.1
  | 2 => xor p.1 p.2.1

theorem every_spatial_face_is_negative :
    ∀ (p : Cell) (i j : Fin 3), i ≠ j →
      xor (xor (negativeLink p i) (negativeLink (step p i) j))
        (xor (negativeLink (step p j) i) (negativeLink p j)) = true := by
  decide

theorem flipped_edges_per_period_cell :
    (Finset.univ.filter (fun e : Cell × Fin 3 => negativeLink e.1 e.2)).card = 8 := by
  decide

/-- The two pointwise endpoint density ratios forced by the magnetic weight
and the kinetic likelihood bound. Here 't' is the coupling times volume. -/
theorem frustrated_cut_ratios (t kinetic : ℝ) (hk : Real.exp (-2*t) ≤ kinetic) :
    Real.exp t ≤ Real.exp (3*t) * kinetic ∧
    Real.exp (4*t) ≤ Real.exp (3*t) * (Real.exp (3*t) * kinetic) := by
  have hh : Real.exp t ≤ Real.exp (3*t) * kinetic := calc
    Real.exp t = Real.exp (3*t) * Real.exp (-2*t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
  refine ⟨hh, ?_⟩
  calc
    Real.exp (4*t) = Real.exp (3*t) * Real.exp t := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le

end WilsonThermalLocalization
