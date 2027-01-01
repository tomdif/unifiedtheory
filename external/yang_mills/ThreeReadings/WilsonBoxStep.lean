import WilsonBoxScale

/-!
A side can stop anywhere between one and two times its old length.
This permits a final box which is not in the dyadic sequence.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

/-- Arguments count blocks of two physical units. The rotations are
needed on positive sizes only. The log partition here is unnormalized. -/
structure Boxes where
  atSide : ℕ → ℕ → ℕ → Cell
  turn : ∀ x y z t, 0 < x → 0 < y → 0 < z → 0 < t →
    value (atSide x y z) t = value (atSide y z t) x
  spin : ∀ x y z t, 0 < x → 0 < y → 0 < z → 0 < t →
    value (atSide x y z) t = value (atSide y z x) t

variable (G : Boxes)

def cube (t : ℕ) := value (G.atSide t t t) t
def defect (n : ℕ) := cost (G.atSide (2*n) (2*n) (2*n)) n

theorem cross {n m y z t : ℕ} (hn : 0 < n) (hy : 0 < y) (hz : 0 < z)
    (ht : 0 < t) (hl : n ≤ m) :
    (n:ℝ) * value (G.atSide m y z) t ≤ (m:ℝ) * value (G.atSide n y z) t := by
  rw [G.turn m y z t (hn.trans_le hl) hy hz ht, G.turn n y z t hn hy hz ht]
  exact pressure _ hl

theorem twice {n y z : ℕ} (hn : 0 < n) (hy : 0 < y) (hz : 0 < z) :
    value (G.atSide y z (2*n)) n ≤ 2 * value (G.atSide n y z) n := by
  rw [← G.spin _ _ _ _ (by omega) hy hz hn]
  have h := cross G hn hy hz hn (show n ≤ 2*n by omega)
  push_cast at h
  exact le_of_mul_le_mul_left (by linarith only [h]) (by positivity : (0:ℝ) < n)

theorem base {n : ℕ} (hn : 0 < n) :
    defect G n ≤ 16 * cube G n - cube G (2*n) := by
  have hp : 0 < 2*n := by omega
  unfold defect cost cube
  linarith only [twice G hn hn hn, twice G hn hn hp, twice G hn hp hp]

/-- Enlarge one side from 2n to p. Rotate the new side to the back.
Log pressure monotonicity is used at n in the forward direction, and
at 2n in the reverse comparison from 4n down to p. -/
theorem handoff {n p y z : ℕ} (hn : 0 < n) (hy : 0 < y) (hz : 0 < z)
    (lo : 2*n ≤ p) (hi : p ≤ 2*(2*n)) :
    cost (G.atSide y z p) n ≤
      2 * cost (G.atSide (2*n) y z) n + cost (G.atSide (2*n) y z) (2*n) := by
  have hu : 0 < 2*n := by omega
  have hp : 0 < p := by omega
  have h₁ := cross G hu hy hz hn lo
  have h₂ := cross G hp hy hz hu hi
  rw [G.turn (2*(2*n)) y z (2*n) (by omega) hy hz hu,
    ← G.spin (2*n) y z (2*(2*n)) hu hy hz (by omega)] at h₂
  push_cast at h₁ h₂
  have h₃ : (p:ℝ) ≤ 2*(2*(n:ℝ)) := by exact_mod_cast hi
  have hb := mul_le_mul_of_nonneg_right h₃ (show
      0 ≤ 2*cost (G.atSide (2*n) y z) n + cost (G.atSide (2*n) y z) (2*n) by
    rw [cost_long, cost_eq]
    exact add_nonneg (mul_nonneg (by norm_num) (short_nonneg _)) (long_nonneg _))
  unfold cost at hb ⊢
  rw [← G.spin p y z n hp hy hz hn, ← G.spin p y z (2*n) hp hy hz hu]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(2*(n:ℝ)) by positivity)
  linarith only [h₁,h₂,hb]

theorem transfer {n p y z : ℕ} (hn : 0 < n) (hy : 0 < y) (hz : 0 < z)
    (lo : 2*n ≤ p) (hi : p ≤ 2*(2*n)) {H U t : ℝ}
    (ok : Safe H U) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (h : cost (G.atSide (2*n) y z) n ≤ H*t) :
    cost (G.atSide y z p) n ≤ advance H U * t := by
  refine (handoff G hn hy hz lo hi).trans ?_
  rw [cost_long, cost_eq]
  rw [cost_eq] at h
  have hc := (cap _ ok ht ht1 h).1
  have hs := mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith) (sq_nonneg U)
  unfold advance
  linarith only [h,hc,hs]


theorem one_step (B : Row) {n p : ℕ} (hn : 0 < n)
    (lo : 2*n ≤ p) (hi : p ≤ 2*(2*n)) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (h : defect G n ≤ B.size*t) :
    cost (G.atSide p p p) (2*n) ≤ B.size*B.q*t^2 ∧
    tail (G.atSide p p p) n ≤ B.q*t := by
  have hu : 0 < 2*n := by omega
  have hp : 0 < p := by omega
  obtain ⟨u,v,w,x,hu',hv,hw,hx,hl⟩ := B.cert
  have h₁ := transfer G hn hu hu lo hi hu' ht ht1 h
  have h₂ := transfer G hn hu hp lo hi hv ht ht1 h₁
  have h₃ := transfer G hn hp hp lo hi hw ht ht1 h₂
  rw [cost_eq] at h₃
  obtain ⟨hc,hd⟩ := cap _ hx ht ht1 h₃
  rw [cost_long]
  refine ⟨hc.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg t)), ?_⟩
  have hq := q_pos B
  have hh : x ≤ B.q := by nlinarith only [mul_le_mul_of_nonneg_right B.small hq.le,hl,hq]
  have he : (clocks (G.atSide p p p) n).z - 1 = tail (G.atSide p p p) n := by
    simp only [clocks, z, add_sub_cancel_left]
  rw [he] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right hh ht)

variable (B : Row) {R : ℕ}

theorem decay (hR : 0 < R) (h : defect G R ≤ B.size) (j : ℕ) :
    defect G (R*2^j) ≤ B.size * B.q ^ (2^j-1 : ℕ) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have hn : 0 < R*2^j := by positivity
    have ht := (one_step G B hn (p := 2*(2*(R*2^j))) (by omega) (le_refl _) (pow_nonneg (q_pos B).le _)
      (pow_le_one₀ (q_pos B).le B.contracts.le) ih).1
    rw [show R*2^(j+1) = 2*(R*2^j) by ring, show 2^(j+1)-1 = (2^j-1)*2+1 by
      rw [pow_succ]
      have h₀ : 0 < (2:ℕ)^j := by positivity
      omega, pow_succ B.q, pow_mul B.q]
    unfold defect
    refine ht.trans_eq ?_
    ring

/-- The last three enlargements end at p exactly. The clock controlling
the excited sum can be a different length from the measurement period. -/
theorem final_tail (hR : 0 < R) (h : 16*cube G R - cube G (2*R) ≤ B.size)
    {j p : ℕ} (lo : 2*(R*2^j) ≤ p) (hi : p ≤ 2*(2*(R*2^j))) :
    tail (G.atSide p p p) (R*2^j) ≤ B.q ^ (2^j : ℕ) := by
  have hd := decay G B hR ((base G hR).trans h) j
  have ht := (one_step G B (by positivity) lo hi (pow_nonneg (q_pos B).le _)
    (pow_le_one₀ (q_pos B).le B.contracts.le) hd).2
  refine ht.trans_eq ?_
  rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^j from Nat.one_le_iff_ne_zero.mpr (by positivity))]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
