import WilsonBoxWindows
import WilsonLocalBump

/-!
A normalized product window for every separated point of every arity.
For large localization indices the product identity holds at every
sample, hence also on all meshes and periods simultaneously.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox

open YM YM.Lattice YM.Extraction Filter
open scoped BigOperators Topology

variable {n : ℕ} {x : Points n}

def productWindow (hx : x ∈ conf n) : Window x where
  inside := hx
  test := productTest x
  normalized := productTest_normalized hx
  localizes := productTest_localizes hx

theorem productWindow_eventually (hx : x ∈ conf n) :
    ∀ᶠ j in atTop, ∀ y : Points n,
      (productWindow hx).test j y = ∏ i, (localBump j (x i) (y i) : ℂ) := by
  filter_upwards [productTest_real hx] with j hj
  intro y
  change productTest x j y = _
  rw [hj, productBump, Complex.ofReal_prod]

theorem productWindow_support (hx : x ∈ conf n) :
    ∀ᶠ j in atTop, ∀ y : Points n,
      (productWindow hx).test j y ≠ 0 ↔ ∀ i, dist (y i) (x i) < localRadius j := by
  filter_upwards [productTest_real hx] with j hj
  intro y
  change productTest x j y ≠ 0 ↔ _
  rw [hj, Complex.ofReal_ne_zero, productBump_ne_zero]

theorem productWindow_empty {z : Points 0} (hz : z ∈ conf 0) (j : ℕ) (y : Points 0) :
    (productWindow hz).test j y = 1 := by
  have h : Metric.closedBall z (productRadius 0 j) ⊆ conf 0 :=
    fun _ _ i => Fin.elim0 i
  change productTest z j y = 1
  unfold productTest
  rw [dif_pos h]
  change (productBump z j y : ℂ) = 1
  simp only [productBump, Fin.prod_univ_zero, Complex.ofReal_one]

theorem productWindow_cells {G : YM.Gauge} (C : Family G) (hx : x ∈ conf n) :
    ∀ᶠ j in atTop, ∀ (N p : ℕ) (r : Fin n → Site (C.side N p)),
      (productWindow hx).test j (Order.cells C N p r) =
        ∏ i, (localBump j (x i) (C.S.place (r i)) : ℂ) := by
  filter_upwards [productWindow_eventually hx] with j hj
  exact fun N p r => hj (Order.cells C N p r)

theorem productWindow_translate (hx : x ∈ conf n) (d : E4) :
    ∀ᶠ j in atTop, ∀ y : Points n,
      (productWindow (Points.across_in d hx)).test j (Points.across d y) =
        (productWindow hx).test j y := by
  filter_upwards [productWindow_eventually (Points.across_in d hx),
    productWindow_eventually hx] with j hj hh
  intro y
  simp only [hj, hh, Points.across_coord, localBump_translate]

theorem productWindow_reflect (hx : x ∈ conf n) (a : Axis) :
    ∀ᶠ j in atTop, ∀ y : Points n,
      (productWindow (Points.move_in (Signed.reflect a) hx)).test j
        (Points.move (Signed.reflect a) y) = (productWindow hx).test j y := by
  filter_upwards [productWindow_eventually (Points.move_in (Signed.reflect a) hx),
    productWindow_eventually hx] with j hj hh
  intro y
  simp only [hj, hh, Points.move_coord, localBump_reflect]

theorem productWindow_rearrange (hx : x ∈ conf n) (σ : Equiv.Perm (Fin n)) :
    ∀ᶠ j in atTop, ∀ y : Points n,
      (productWindow (Points.rearrange_in σ hx)).test j (Points.rearrange σ y) =
        (productWindow hx).test j y := by
  filter_upwards [productWindow_eventually (Points.rearrange_in σ hx),
    productWindow_eventually hx] with j hj hh
  intro y
  rw [hj, hh]
  exact Equiv.prod_comp σ (fun i => (localBump j (x i) (y i) : ℂ))

theorem localBump_coord_lt {j : ℕ} {x y : E4} (h : localBump j x y ≠ 0) (a : Axis) :
    |y a - x a| < localRadius j := by
  rw [← Real.dist_eq]
  exact (PiLp.dist_apply_le y x a).trans_lt ((localBump_ne_zero j x y).mp h)

/-- Uniform coordinate control for the spatial cut and time collars. -/
theorem localBump_coord_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x y : E4, localBump j x y ≠ 0 → ∀ a : Axis, |y a - x a| < ε := by
  filter_upwards [localRadius_limit.eventually (gt_mem_nhds hε)] with j hj
  exact fun _ _ h a => (localBump_coord_lt h a).trans hj

end UnifiedTheory.Clay.YangMills.WilsonBox
end
