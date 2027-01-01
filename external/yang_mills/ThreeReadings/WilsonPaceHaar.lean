import WilsonPaceTable
import WilsonRectPressure
import WilsonBoxRescale

/-! One clock works simultaneously for all quadratures. This is why a
strict starting bound on the actual Haar integral can be propagated. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice Filter

theorem pace_join {H I J : ℝ} {j k : ℕ} (h : PacePath j H I) (g : PacePath k I J) :
    PacePath (j+k) H J := by
  intro n hn
  obtain ⟨m,hm,hu,he⟩ := h n hn
  obtain ⟨p,hp,hv,hf⟩ := g m (hn.trans hm)
  refine ⟨p,hm.trans hp,?_,fun X hx => hf X (he X hx)⟩
  rw [pow_add, pow_add]
  calc
    _ = 800^j * (800^k*p) := mul_assoc _ _ _
    _ ≤ 800^j * (889^k*m) := Nat.mul_le_mul_left _ hv
    _ = 889^k * (800^j*m) := by ring
    _ ≤ 889^k * (889^j*n) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

def paceRow := scaled fast 0.00056 (by norm_num) (by norm_num)

theorem pace_rate : paceRow.q = 0.0002184 := by
  change (0.39:ℝ)*0.00056 = 0.0002184
  norm_num

variable (G : YM.Gauge) (β : ℝ) (m : Side)

theorem pace_haar {H J : ℝ} {j R : ℕ} (h : PacePath j H J) (hR : 889^j ≤ 800^j*R)
    (hn : 6400 ≤ m.val) (hh : rectLoss G β 1 m < H) :
    ∃ t : Side, m.val ≤ t.val ∧ t.val ≤ R*m.val ∧ rectLoss G β 1 t ≤ J := by
  obtain ⟨p,hl,hu,he⟩ := pace_finish h hR hn
  let t : Side := ⟨p,by omega⟩
  refine ⟨t,hl,hu,?_⟩
  apply le_of_tendsto (rectLoss_limit G β 1 t)
  filter_upwards [(rectLoss_limit G β 1 m).eventually (gt_mem_nhds hh)] with k hk
  exact he (torusBoxes G k β 1) hk.le

theorem pace_wide (hn : 6400 ≤ m.val) (hh : rectLoss G β 1 m < 0.052) :
    ∃ t : Side, m.val ≤ t.val ∧ t.val ≤ 14*m.val ∧ rectLoss G β 1 t < wide.size := by
  obtain ⟨t,hl,hu,he⟩ := pace_haar G β m (R := 14)
    pace_first (by norm_num) hn hh
  exact ⟨t,hl,hu,he.trans_lt (by change _ < 16/700; norm_num)⟩

theorem pace_fast (hn : 6400 ≤ m.val) (hh : rectLoss G β 1 m < 0.052) :
    ∃ t : Side, m.val ≤ t.val ∧ t.val ≤ 24*m.val ∧ rectLoss G β 1 t < fast.size := by
  obtain ⟨t,hl,hu,he⟩ := pace_haar G β m (R := 24)
    (pace_join pace_first pace_five) (by norm_num) hn hh
  exact ⟨t,hl,hu,he.trans_lt (by change _ < 16/1500; norm_num)⟩

theorem pace_small (hn : 6400 ≤ m.val) (hh : rectLoss G β 1 m < 0.052) :
    ∃ t : Side, m.val ≤ t.val ∧ t.val ≤ 104*m.val ∧ rectLoss G β 1 t < paceRow.size := by
  obtain ⟨t,hl,hu,he⟩ := pace_haar G β m (R := 104)
    (pace_join (pace_join pace_first pace_five) pace_last) (by norm_num) hn hh
  exact ⟨t,hl,hu,he.trans_lt (by change _ < (16/1500)*0.00056; norm_num)⟩


end UnifiedTheory.Clay.YangMills.WilsonBox
end
