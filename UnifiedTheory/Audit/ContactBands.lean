/-
Rational box inequalities for the two families. All endpoints are in
thousandths of one disk radius. No trigonometry or floating point.
-/
import UnifiedTheory.Audit.ForceContact

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.ContactBands
open UnifiedTheory.Audit.ForceContact

def band (x lo hi : ℝ) := lo/1000 ≤ x ∧ x ≤ hi/1000

theorem pair {x y l r u v : ℝ} (hl : 0≤l) (hu : 0≤u)
    (hx : band x l r) (hy : band y u v) :
    l/1000 * (u/1000) ≤ x*y ∧ x*y ≤ r/1000 * (v/1000) := by
  have hy0 : 0 ≤ y := le_trans (by positivity) hy.1
  have hr : 0 ≤ r/1000 := le_trans (le_trans (by positivity) hx.1) hx.2
  exact ⟨mul_le_mul hx.1 hy.1 (by positivity) (le_trans (by positivity) hx.1),
         mul_le_mul hx.2 hy.2 hy0 hr⟩

theorem low_inner {a b : ℝ} (ha : band a 720 723) (hb : band b 725 728) :
    Wins (a*b) 1 := by
  obtain ⟨h,g⟩ := pair (by norm_num) (by norm_num) ha hb
  exact one_turn (by linarith) (by linarith)

theorem low_outer {a t : ℝ} (ha : band a 720 723) (ht : band t 10 100) :
    Wins (a*t) 0 := by
  obtain ⟨h,g⟩ := pair (by norm_num) (by norm_num) ha ht
  exact zero_turn (by linarith) (by linarith)

theorem low_bridge {t : ℝ} (ht : band t 10 100) : Wins (t*t) 0 := by
  obtain ⟨h,g⟩ := pair (by norm_num) (by norm_num) ht ht
  exact zero_turn (by linarith) (by linarith)

theorem high_inner {a b : ℝ} (ha : band a 835 839) (hb : band b 841 845) :
    Wins (a*b) 2 := by
  obtain ⟨h,g⟩ := pair (by norm_num) (by norm_num) ha hb
  exact two_turns (by linarith) (by linarith)

theorem high_outer {a t : ℝ} (ha : band a 835 839) (ht : band t 720 754) :
    Wins (a*t) 1 := by
  obtain ⟨h,g⟩ := pair (by norm_num) (by norm_num) ha ht
  exact one_turn (by linarith) (by linarith)

theorem high_bridge {t : ℝ} (ht : band t 720 754) : Wins (t*t) 1 := by
  obtain ⟨h,g⟩ := pair (by norm_num) (by norm_num) ht ht
  exact one_turn (by linarith) (by linarith)

theorem no_fixed_label {a b : ℝ} (ha : band a 835 839) (hb : band b 841 845)
    (n : ℕ) (h : Wins (a*b) n) : n ≠ 1 := by
  rw [identified h (high_inner ha hb)]
  decide

end UnifiedTheory.Audit.ContactBands
