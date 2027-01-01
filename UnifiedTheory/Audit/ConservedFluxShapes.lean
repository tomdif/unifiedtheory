/-
Two six-edge circuits based at a common vertex. Each first edge has a
three-edge bypass. Only the two small squares may flip in the limiting
Hamiltonian. The new oscillator contact is a separate hypothesis.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace UnifiedTheory.Audit.ConservedFluxShapes

/-- In order, the shortcut, the three bypass edges and five return edges. -/
structure Arm where
  s : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  i : ℤ
  j : ℤ
  k : ℤ
  l : ℤ
  m : ℤ
deriving DecidableEq

def charge (z : Arm) : ℤ := z.s + z.a

/-- No equation has been imposed at the common vertex. -/
def gauss (z : Arm) : Prop :=
  z.a = z.b ∧ z.b = z.c ∧ z.s + z.c = z.i ∧ z.i = z.j ∧
  z.j = z.k ∧ z.k = z.l ∧ z.l = z.m

def current (w h : ℤ) : Arm := ⟨w - h, h, h, h, w, w, w, w, w⟩

theorem current_gauss (w h : ℤ) :
    gauss (current w h) ∧ charge (current w h) = w := by
  simp [gauss, current, charge]

theorem complete_arm (z : Arm) (hz : gauss z) :
    z = current (charge z) z.a ∧ charge z = z.m := by
  cases z
  simp [gauss, current, charge] at *
  omega

/-- Each arm balances its own current, even at the shared vertex. -/
theorem shared_balance (z t : Arm) (hz : gauss z) (ht : gauss t) :
    charge z + charge t - z.m - t.m = 0 := by
  rw [(complete_arm z hz).2, (complete_arm t ht).2]
  ring

def flip (z : Arm) (n : ℤ) : Arm :=
  {z with s := z.s - n, a := z.a + n, b := z.b + n, c := z.c + n}

theorem flip_current (w h n : ℤ) :
    flip (current w h) n = current w (h + n) := by
  simp [flip, current, sub_add_eq_sub_sub]

theorem flip_gauss (z : Arm) (hz : gauss z) (n : ℤ) : gauss (flip z n) := by
  rw [(complete_arm z hz).1, flip_current]
  exact (current_gauss _ _).1

theorem flip_charge (z : Arm) (n : ℤ) : charge (flip z n) = charge z := by
  simp only [charge, flip]
  ring

theorem one_edge_changes (z : Arm) : (flip z 1).s ≠ z.s := by
  simp [flip]

def winding (z : Arm × Arm) := (charge z.1, charge z.2)

def step (z : Arm × Arm) (n : ℤ × ℤ) := (flip z.1 n.1, flip z.2 n.2)

theorem steps_preserve (ns : List (ℤ × ℤ)) (z : Arm × Arm) :
    winding (ns.foldl step z) = winding z := by
  induction ns generalizing z with
  | nil => rfl
  | cons n ns ih =>
    rw [List.foldl_cons, ih]
    simp [winding, step, flip_charge]

theorem same_sector (z t : Arm) (hz : gauss z) (ht : gauss t) (he : charge z = charge t) :
    flip z (t.a - z.a) = t := by
  have h := congrArg (fun x => flip x (t.a - z.a)) (complete_arm z hz).1
  calc
    _ = flip (current (charge z) z.a) (t.a - z.a) := h
    _ = t := by rw [flip_current, he, add_sub_cancel, ← (complete_arm t ht).1]

/-- Orthogonality of the independent return-link angles is the input to
this multiplication rule. No Gauss equation is required here. -/
def returns (z : Arm × Arm) := (z.1.m, z.2.m)

def filtered (z t : Arm × Arm) (entry : ℝ) : ℝ :=
  if z.1.m = t.1.m then (if z.2.m = t.2.m then entry else 0) else 0

theorem return_selection (z t : Arm × Arm) (entry : ℝ) :
    filtered z t entry ≠ 0 ↔ returns z = returns t ∧ entry ≠ 0 := by
  unfold filtered returns
  by_cases h : z.1.m = t.1.m <;> by_cases j : z.2.m = t.2.m <;>
    simp [h, j]

theorem return_agrees (z : Arm × Arm) (h : gauss z.1) (i : gauss z.2) :
    returns z = winding z := by
  simp [returns, winding, (complete_arm z.1 h).2, (complete_arm z.2 i).2]

theorem squares_unchanged (z : Arm × Arm) (n : ℤ × ℤ) (entry : ℝ) :
    filtered z (step z n) entry = entry := by
  simp [step, filtered, flip]

theorem finite_path {z t r : Arm × Arm} {x y : ℝ}
    (h : filtered z t x ≠ 0) (i : filtered t r y ≠ 0) : returns z = returns r :=
  ((return_selection _ _ _).mp h).1.trans ((return_selection _ _ _).mp i).1

/-- A single angle enforces only the sum of the two currents. -/
theorem shared_angle_failure :
    ∃ z t : Arm × Arm, z.1.m + z.2.m = t.1.m + t.2.m ∧
      returns z ≠ returns t ∧ gauss z.1 ∧ gauss z.2 ∧ gauss t.1 ∧ gauss t.2 := by
  refine ⟨(current 1 0, current 1 0), (current 2 0, current 0 0), ?_⟩
  simp [returns, current, gauss]

/-- A controlled closed six-edge insertion prepares a new winding sector. -/
def loadLoop (z : Arm) (r : ℤ) : Arm :=
  {z with s := z.s + r, i := z.i + r, j := z.j + r, k := z.k + r, l := z.l + r, m := z.m + r}

theorem loop_insertion (w h r : ℤ) :
    loadLoop (current w h) r = current (w + r) h := by
  simp [loadLoop, current]
  ring

theorem load_is_reversible (z : Arm) (r : ℤ) : loadLoop (loadLoop z r) (-r) = z := by
  cases z
  simp [loadLoop]

/-- A changed winding requires all five return edges and at least one
outward edge. The zero-bypass representative attains the lower bound. -/
theorem changed_edges (z t : Arm) (hz : gauss z) (ht : gauss t)
    (h : charge z ≠ charge t) :
    z.i ≠ t.i ∧ z.j ≠ t.j ∧ z.k ≠ t.k ∧ z.l ≠ t.l ∧ z.m ≠ t.m ∧
      (z.s ≠ t.s ∨ z.a ≠ t.a) := by
  unfold gauss at *
  unfold charge at *
  omega

def energy (z : Arm) :=
  z.s ^ 2 + z.a ^ 2 + z.b ^ 2 + z.c ^ 2 + z.i ^ 2 + z.j ^ 2 + z.k ^ 2 + z.l ^ 2 + z.m ^ 2

theorem electric_cost (w h : ℤ) :
    4 * energy (current w h) = 23 * w ^ 2 + (4 * h - w) ^ 2 := by
  simp only [energy, current]
  ring

theorem unit_cost (h : ℤ) : 6 ≤ energy (current 1 h) := by
  have hp : 1 ≤ (4 * h - 1) ^ 2 := by
    by_cases hh : h ≤ 0
    · nlinarith
    · have : 1 ≤ h := by omega
      nlinarith
  linarith [electric_cost 1 h]

noncomputable section

/-- S has rows (a,b) and (b,c), determinant one. This is twice H.
Only the first coordinate of position and its conjugate momentum shift. -/
def twiceH (a b c y z p q : ℝ) :=
  a * y ^ 2 + 2 * b * y * z + c * z ^ 2 + c * p ^ 2 - 2 * b * p * q + a * q ^ 2

theorem displaced_contact (a b c y z p q x k t : ℝ) :
    (1 - t) * twiceH a b c y z p q + t * twiceH a b c (y - x) z (p - k) q =
      twiceH a b c (y - t * x) z (p - t * k) q + t * (1 - t) * (a * x ^ 2 + c * k ^ 2) := by
  unfold twiceH
  ring

def cost (x y u v : ℝ) := (x ^ 2 + y ^ 2 * (u ^ 2 + v ^ 2)) / v

theorem cost_identity (x y u v : ℝ) (hv : 0 < v) :
    v * (cost x y u v - 2 * x * y) = (x - y * v) ^ 2 + (y * u) ^ 2 := by
  unfold cost
  field_simp
  ring

theorem two_charges (x y u v : ℝ) (hx : 0 < x) (hy : 0 < y) (hv : 0 < v) :
    0 < x / y ∧ 2 * x * y ≤ cost x y u v ∧
      (cost x y u v = 2 * x * y ↔ u = 0 ∧ v = x / y) := by
  have h := cost_identity x y u v hv
  refine ⟨div_pos hx hy, ?_, ?_⟩
  · by_contra! he
    have hn := mul_neg_of_pos_of_neg hv (sub_neg.mpr he)
    linarith only [h, hn, sq_nonneg (x - y * v), sq_nonneg (y * u)]
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at h
    have h1 : (x - y * v) ^ 2 = 0 := by linarith [sq_nonneg (x - y * v), sq_nonneg (y * u)]
    have h2 : (y * u) ^ 2 = 0 := by linarith
    have hyu := (mul_eq_zero.mp (sq_eq_zero_iff.mp h2)).resolve_left hy.ne'
    exact ⟨hyu, (eq_div_iff hy.ne').mpr (by linarith [sq_eq_zero_iff.mp h1])⟩
  · rintro ⟨hu,hv'⟩
    have hz : x - y * v = 0 := by linarith [(eq_div_iff hy.ne').mp hv']
    rw [hz, hu] at h
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show v * (cost x y u v - 2 * x * y) = 0 by
      rw [hu]; linarith only [h])).resolve_left hv.ne'

theorem unoccupied (u v : ℝ) : cost 0 0 u v = 0 := by simp [cost]

theorem one_direction (u v x : ℝ) : cost x 0 u v = x ^ 2 / v := by simp [cost]

theorem single_vector_escape (v : ℝ) (hv : 0 < v) :
    ((1 + (-1 : ℝ)) ^ 2 + v ^ 2) / v = v := by
  field_simp
  ring

/-- Ratio of the direct six-link transition to one time step, apart from
the temporal factors. This is not a bound on all finite-step histories. -/
theorem direct_six_rate (g b : ℝ) (hg : 0 < g) (hb : 0 < b) :
    b ^ 6 / (2 * g ^ 2 * b ^ 4) = b ^ 2 / (2 * g ^ 2) := by
  field_simp

theorem mixer_scale {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    0 < t * (1 - t) ∧ t * (1 - t) ≤ 1 / 4 := by
  exact ⟨mul_pos ht (sub_pos.mpr ht'), by nlinarith [sq_nonneg (t - 1 / 2)]⟩

theorem mixer_peak (t : ℝ) : (1:ℝ) / 4 - t * (1 - t) = (t - 1 / 2) ^ 2 := by ring

theorem radial_energy (u v : ℝ) : cost 1 1 u v = (1 + u ^ 2 + v ^ 2) / v := by
  unfold cost
  ring

/-- Log convexity propagates a strict lead over the squared 2/3 envelope.
Index j denotes 2j + 4 hops. The analytic moment bounds are inputs. -/
theorem first_harmonic_lead (P : ℕ → ℝ) (hp : ∀ j, 0 < P j)
    (h0 : 2 / 9 < P 0) (h1 : 4 / 9 * P 0 ≤ P 1)
    (hlog : ∀ j, P (j + 1) ^ 2 ≤ P j * P (j + 2)) (j : ℕ) :
    2 / 9 * (4 / 9) ^ j < P j ∧ 4 / 9 * P j ≤ P (j + 1) := by
  induction j with
  | zero => simpa using And.intro h0 h1
  | succ j ih =>
    constructor
    · rw [pow_succ, ← mul_assoc]
      exact lt_of_lt_of_le
        (mul_lt_mul_of_pos_right ih.1 (by norm_num : (0:ℝ) < 4 / 9))
        (by rw [mul_comm]; exact ih.2)
    · apply le_of_mul_le_mul_left _ (hp j)
      calc
        _ = 4 / 9 * P j * P (j + 1) := by ring
        _ ≤ P (j + 1) * P (j + 1) := mul_le_mul_of_nonneg_right ih.2 (hp _).le
        _ ≤ _ := by simpa [pow_two] using hlog j

/-- Bound used to compare J independent clock angles with one uniform angle. -/
theorem attenuated_entry {a b d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a ≤ d)
    (hb' : b ≤ 1) (hr : 0 ≤ r) (j : ℕ) :
    r * (a * b) ^ j ≤ r * d ^ j := by
  apply mul_le_mul_of_nonneg_left _ hr
  exact pow_le_pow_left₀ (mul_nonneg ha hb) (le_trans (mul_le_of_le_one_right ha hb') hd) j

end
end UnifiedTheory.Audit.ConservedFluxShapes

