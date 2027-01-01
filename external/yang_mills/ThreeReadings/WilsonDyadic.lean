import WilsonBoxStep

/-!
A four-cube doubling decomposes into the costs of doubling each
coordinate in turn. One small rectangular cost therefore controls
all larger dyadic cube differences, with the same Row certificate.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox

variable (G : Boxes)

/-- Each new clock becomes the last spatial side for the next doubling. -/
theorem cube_telescope {n : ℕ} (hn : 0 < n) :
    16 * cube G n - cube G (2*n) =
      8 * cost (G.atSide n n n) n +
      4 * cost (G.atSide n n (2*n)) n +
      2 * cost (G.atSide n (2*n) (2*n)) n +
      cost (G.atSide (2*n) (2*n) (2*n)) n := by
  have hp : 0 < 2*n := by omega
  unfold cost cube
  rw [G.turn n n n (2*n) hn hn hn hp,
    G.turn n n (2*n) (2*n) hn hn hp hp,
    G.turn n (2*n) (2*n) (2*n) hn hp hp hp]
  ring

/-- Stop each successive enlargement independently within its allowed interval. -/
theorem one_step_rect (B : Row) {n p q r : ℕ} (hn : 0 < n)
    (lp : 2*n ≤ p) (up : p ≤ 2*(2*n))
    (lq : 2*n ≤ q) (uq : q ≤ 2*(2*n))
    (lr : 2*n ≤ r) (ur : r ≤ 2*(2*n))
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (h : defect G n ≤ B.size*t) :
    cost (G.atSide p q r) (2*n) ≤ B.size*B.q*t^2 ∧
    tail (G.atSide p q r) n ≤ B.q*t := by
  have hu : 0 < 2*n := by omega
  have hp := hu.trans_le lp
  have hq := hu.trans_le lq
  obtain ⟨u,v,w,x,hu',hv,hw,hx,hl⟩ := B.cert
  have h₁ := transfer G hn hu hu lp up hu' ht ht1 h
  have h₂ := transfer G hn hu hp lq uq hv ht ht1 h₁
  have h₃ := transfer G hn hp hq lr ur hw ht ht1 h₂
  rw [cost_eq] at h₃
  obtain ⟨hc,hd⟩ := cap _ hx ht ht1 h₃
  rw [cost_long]
  refine ⟨hc.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg t)), ?_⟩
  have hb := q_pos B
  have hh : x ≤ B.q := by nlinarith only [mul_le_mul_of_nonneg_right B.small hb.le,hl,hb]
  have he : (clocks (G.atSide p q r) n).z - 1 = tail (G.atSide p q r) n := by
    simp only [clocks, z, add_sub_cancel_left]
  rw [he] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right hh ht)

theorem one_step_cube (B : Row) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (h : defect G n ≤ B.size*t) :
    16 * cube G (2*n) - cube G (2*(2*n)) ≤ 15 * B.size * B.q * t^2 := by
  have lo := le_refl (2*n)
  have hi := le_refl (2*(2*n))
  have hm : 2*n ≤ 2*(2*n) := by omega
  have h₀ := (one_step_rect G B hn lo hm lo hm lo hm ht ht1 h).1
  have h₁ := (one_step_rect G B hn lo hm lo hm hm hi ht ht1 h).1
  have h₂ := (one_step_rect G B hn lo hm hm hi hm hi ht ht1 h).1
  have h₃ := (one_step_rect G B hn hm hi hm hi hm hi ht ht1 h).1
  rw [cube_telescope G (show 0 < 2*n by omega)]
  linarith only [h₀,h₁,h₂,h₃]

/-- A single small rectangular cost gives dyadic decay of the complete
four-cube contrast at every subsequent doubling. -/
theorem dyadic_cube (B : Row) {R : ℕ} (hR : 0 < R)
    (h : defect G R ≤ B.size) (j : ℕ) :
    16 * cube G (R*2^(j+1)) - cube G (2*(R*2^(j+1))) ≤
      15 * B.size * B.q ^ (2^(j+1)-1 : ℕ) := by
  have hd := decay G B hR h j
  have hn : 0 < R*2^j := by positivity
  have hs := one_step_cube G B hn (pow_nonneg (q_pos B).le _)
    (pow_le_one₀ (q_pos B).le B.contracts.le) hd
  rw [show R*2^(j+1) = 2*(R*2^j) by ring, show 2^(j+1)-1 = (2^j-1)*2+1 by
      rw [pow_succ]
      have h₀ : 0 < (2:ℕ)^j := by positivity
      omega, pow_succ B.q, pow_mul B.q]
  refine hs.trans_eq ?_
  ring

end UnifiedTheory.Clay.YangMills.WilsonBox
end
