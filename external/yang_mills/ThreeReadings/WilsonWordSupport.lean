import WilsonPlant

/-!
Localization in the time direction for the common product smear. Each
nonzero coefficient places its centre inside the slab with a positive
margin. The full stencil fits after refining the mesh. No bound on
the spatial coordinates and no injectivity of the slab are needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox

open YM YM.Lattice Filter WilsonPhaseTransfer
open scoped Topology BigOperators

variable {G : YM.Gauge} (C : Family G)

def wordSlab (N p W : ℕ) : Set (Site (C.side N p)) :=
  {x | ∃ i : ℕ, i < (C.S.denominator N).val * W ∧ x timeAxis = (i : Per (C.side N p))}

theorem wordSlab_shift (N p W : ℕ) (y : Site (C.side N p)) (u : Cover)
    (hh : 0 < C.S.place y timeAxis + C.S.a N * (u timeAxis : ℝ))
    (hw : C.S.place y timeAxis + C.S.a N * (u timeAxis : ℝ) < (W : ℝ)) :
    wrap (C.side N p) u + y ∈ wordSlab C N p W := by
  let z : ℤ := lift y timeAxis + u timeAxis
  have hz : C.S.a N * (z : ℝ) = C.S.place y timeAxis + C.S.a N * (u timeAxis : ℝ) := by
    rw [show (z : ℝ) = ((lift y timeAxis : ℤ) : ℝ) + (u timeAxis : ℝ) from Int.cast_add ..,
      mul_add]
    rfl
  rw [← hz] at hh hw
  have hp : (0 : ℝ) < z := pos_of_mul_pos_right hh (C.S.a_pos N).le
  have hp' : 0 < z := by exact_mod_cast hp
  have hden : (0 : ℝ) < (C.S.denominator N).val := by
    exact_mod_cast (C.S.denominator N).property
  change ((C.S.denominator N).val : ℝ)⁻¹ * (z : ℝ) < W at hw
  have hb : (z : ℝ) < ((C.S.denominator N).val : ℝ) * W := (inv_mul_lt_iff₀ hden).mp hw
  have hn : (z.toNat : ℝ) < ((C.S.denominator N).val : ℝ) * W := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hp'.le]
    exact hb
  refine ⟨z.toNat, by exact_mod_cast hn, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hp'.le]
  change (u timeAxis : Per (C.side N p)) + y timeAxis = (z : Per (C.side N p))
  unfold z
  simp only [Int.cast_add, lift, ZMod.coe_valMinAbs]
  abel

theorem plantObs_local (f : YM.Extraction.Order) (a : C.book.Plant) (W : ℕ)
    (ha : 0 < a.1 timeAxis) (hw : a.1 timeAxis < (W : ℝ)) :
    ∀ᶠ u in orderedTail, LocalOn (wordSlab C (f.mesh u.2.2) (f.per u.2.1) W)
      (plantObs C (f.mesh u.2.2) (f.per u.2.1) u.1 a) := by
  let r := min (a.1 timeAxis) (W - a.1 timeAxis) / 2
  have hr : 0 < r := half_pos (lt_min ha (sub_pos.mpr hw))
  have he1 : r + r ≤ a.1 timeAxis := by unfold r; rw [add_halves]; exact min_le_left _ _
  have he2 : r + r ≤ W - a.1 timeAxis := by unfold r; rw [add_halves]; exact min_le_right _ _
  let S := C.localSection a.2.1
  have hh (u : Cover) : ∀ᶠ j : ℕ in atTop, C.S.a (f.mesh j) * |(u timeAxis : ℝ)| < r := by
    have he : Tendsto (fun j => C.S.a (f.mesh j) * |(u timeAxis : ℝ)|) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_apply] using
        ((C.S.shrinks.comp f.mesh.cofinal).mul_const |(u timeAxis : ℝ)|)
    exact he.eventually (gt_mem_nhds hr)
  apply mem_curry_iff.mpr
  filter_upwards [localRadius_limit.eventually (gt_mem_nhds hr)] with j hj
  apply mem_curry_iff.mpr
  filter_upwards with l
  filter_upwards [(eventually_all_finset S.stencil).mpr (fun u _ => hh u)] with i hi
  let N := f.mesh i
  let p := f.per l
  change LocalOn (wordSlab C N p W) (plantObs C N p j a)
  intro U V h
  unfold plantObs letterSmear
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : localBump j a.1 (C.S.place y) = 0
  · simp only [hy, Complex.ofReal_zero, zero_mul]
  apply congrArg (fun z : ℂ => (localBump j a.1 (C.S.place y) : ℂ) * z)
  apply C.localO N p a.2.1 a.2.2 y U V (agrees_mono h ?_)
  intro q hq
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
  have hu' : C.S.a N * |(u timeAxis : ℝ)| < r := hi u hu
  rw [← abs_of_pos (C.S.a_pos N), ← abs_mul, abs_lt] at hu'
  have hy' : dist (C.S.place y) a.1 < localRadius j := (localBump_ne_zero ..).mp hy
  have hd := (PiLp.dist_apply_le (C.S.place y) a.1 timeAxis).trans_lt (hy'.trans hj)
  rw [Real.dist_eq, abs_lt] at hd
  apply wordSlab_shift C N p W y u <;> linarith

theorem wordObs_local (f : YM.Extraction.Order) (w : YM.OS.Future C.book timeAxis)
    (W : ℕ) (hw : ∀ a ∈ w.val, a.1 timeAxis < (W : ℝ)) :
    ∀ᶠ u in orderedTail,
      LocalOn {x : Site (C.side (f.mesh u.2.2) (f.per u.2.1)) |
        ∃ i : ℕ, i < (C.S.denominator (f.mesh u.2.2)).val * W ∧ x timeAxis = (i : Per _)}
        (wordObs C (f.mesh u.2.2) (f.per u.2.1) u.1 w.val) := by
  classical
  have hf : ∀ᶠ u in orderedTail, ∀ a ∈ w.val,
      LocalOn (wordSlab C (f.mesh u.2.2) (f.per u.2.1) W)
        (plantObs C (f.mesh u.2.2) (f.per u.2.1) u.1 a) := by
    simpa using (eventually_all_finset w.val.toFinset).mpr
      (fun a ha => plantObs_local C f a W (w.property.2 a (List.mem_toFinset.mp ha))
        (hw a (List.mem_toFinset.mp ha)))
  filter_upwards [hf] with u hu
  intro U V h
  unfold wordObs
  congr 1
  exact List.map_congr_left (fun a ha => hu a ha U V h)

end UnifiedTheory.Clay.YangMills.WilsonBox
end
