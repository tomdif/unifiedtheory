import WilsonPlant
import WilsonAtomicGlue

/-!
The marked words transform on the original fields at every sufficiently
late ordered index. The centered torus representative need only agree with
the affine map on the union of the two bump supports.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox

open YM YM.Lattice YM.Extraction Filter WilsonPhaseTransfer
open scoped BigOperators ComplexConjugate

variable {G : YM.Gauge}

theorem wordObs_place_wrap (S : Schedule) (N p : ℕ) (z : Cover)
    (hz : ‖S.gridPoint N z‖ < S.radius p) :
    S.place (wrap (S.side N p) z) = S.gridPoint N z := by
  have h : lift (wrap (S.side N p) z) = z := by
    refine lift_eq_iff.mpr ⟨rfl, fun i => ?_⟩
    have hb := (PiLp.norm_apply_le (S.gridPoint N z) i).trans_lt hz
    rw [Real.norm_eq_abs, abs_lt, Schedule.radius, ← S.span_side N p] at hb
    change -(S.a N * ((S.side N p).val : ℝ) / 2) < S.a N * (z i : ℝ) ∧
      S.a N * (z i : ℝ) < S.a N * ((S.side N p).val : ℝ) / 2 at hb
    have hlo : -((S.side N p).val : ℝ) < 2 * (z i : ℝ) := by
      apply lt_of_mul_lt_mul_left _ (S.a_pos N).le
      linarith only [hb.1]
    have hhi : 2 * (z i : ℝ) ≤ ((S.side N p).val : ℝ) := by
      apply le_of_mul_le_mul_left _ (S.a_pos N)
      linarith only [hb.2]
    exact_mod_cast And.intro hlo hhi
  rw [Schedule.place, h]

theorem wordObs_grid_shift (S : Schedule) (N d : ℕ) (z : Cover) :
    S.gridPoint N (z + ((S.denominator N).val * d) • (step timeAxis : Cover)) =
      S.gridPoint N z + (d : ℝ) • basis timeAxis := by
  apply PiLp.ext
  intro i
  change S.a N * ((z i + ((S.denominator N).val * d) •
      (step timeAxis : Cover) i : ℤ) : ℝ) =
    S.a N * (z i : ℝ) + (d : ℝ) * basis timeAxis i
  rw [basis_eq, step_apply, nsmul_eq_mul]
  have hp : ((S.denominator N).val : ℝ) ≠ 0 := by positivity
  split <;> simp [Schedule.a, mul_add, hp]

theorem wordObs_grid_mirror (S : Schedule) (N : ℕ) (z : Cover) :
    S.gridPoint N ((Signed.mirror timeAxis).act z) =
      Ortho.move (Signed.reflect timeAxis) (S.gridPoint N z) := by
  apply PiLp.ext
  intro i
  rw [Signed.mirrored]
  change S.a N * (((Signed.mirror timeAxis).act z i : ℤ) : ℝ) =
    if i = timeAxis then -(S.a N * (z i : ℝ)) else S.a N * (z i : ℝ)
  by_cases h : i = timeAxis <;> simp [Signed.act, Signed.mirror, h, eq_comm]

theorem wordObs_bump_small {j : ℕ} {x y : E4} {r : ℝ}
    (h : ‖x‖ + 1 < r) (hn : localBump j x y ≠ 0) : ‖y‖ < r := by
  have ha := (localBump_ne_zero j x y).mp hn
  have hb : 1 / ((j : ℝ) + 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    simp
  have hc := dist_triangle y x 0
  rw [dist_zero_right, dist_zero_right] at hc
  linarith only [ha, hb, hc, h]

theorem wordObs_bump_transport (S : Schedule) (N p j : ℕ) (x x' : E4)
    (hx : ‖x‖ + 1 < S.radius p) (hx' : ‖x'‖ + 1 < S.radius p)
    (a : Equiv.Perm Cover) (b : Equiv.Perm (Site (S.side N p)))
    (hw : ∀ z, wrap (S.side N p) (a z) = b (wrap (S.side N p) z))
    (hb : ∀ z, localBump j x' (S.gridPoint N (a z)) =
      localBump j x (S.gridPoint N z)) (y : Site (S.side N p)) :
    localBump j x' (S.place (b y)) = localBump j x (S.place y) := by
  by_cases hy : localBump j x (S.place y) = 0
  · rw [hy]
    by_contra hn
    let z := a.symm (lift (b y))
    have h1 : a z = lift (b y) := a.apply_symm_apply _
    have h2 : wrap (S.side N p) z = y := by
      apply b.injective
      rw [← hw, h1, wrap_lift]
    have h3 := hb z
    rw [h1] at h3
    have h4 : localBump j x (S.gridPoint N z) ≠ 0 := by
      rw [← h3]
      exact hn
    have h5 := wordObs_place_wrap S N p z (wordObs_bump_small hx h4)
    rw [h2] at h5
    exact h4 (h5 ▸ hy)
  · have h1 := hb (lift y)
    have h2 : localBump j x' (S.gridPoint N (a (lift y))) ≠ 0 := by
      rw [h1]
      exact hy
    have h3 := wordObs_place_wrap S N p _ (wordObs_bump_small hx' h2)
    rw [hw, wrap_lift] at h3
    rw [h3]
    exact h1

theorem wordObs_shift_plant (C : Family G) (N p j d : ℕ) (a : C.book.Plant)
    (hx : ‖a.1‖ + 1 < C.S.radius p)
    (hx' : ‖a.1 + (d : ℝ) • basis timeAxis‖ + 1 < C.S.radius p)
    (U : YM.Wilson.Config G (C.side N p)) :
    plantObs C N p j (a.1 + (d : ℝ) • basis timeAxis, a.2) U =
      plantObs C N p j a (Lattice.translate
        (((C.S.denominator N).val * d) • (step timeAxis : Site (C.side N p))) U) := by
  let h := (C.S.denominator N).val * d
  let e := Equiv.addRight (h • (step timeAxis : Site (C.side N p)))
  have hw (z : Cover) :
      wrap (C.side N p) (z + h • (step timeAxis : Cover)) = e (wrap (C.side N p) z) := by
    rw [map_add, map_nsmul, wrap_step]
    rfl
  have hb := wordObs_bump_transport C.S N p j _ _ hx hx'
    (Equiv.addRight (h • (step timeAxis : Cover))) e hw (by
      intro z
      change localBump j _ (C.S.gridPoint N (z + h • (step timeAxis : Cover))) = _
      rw [wordObs_grid_shift, localBump_translate])
  unfold plantObs letterSmear
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [hb]
  exact congrArg (fun z => (localBump j a.1 (C.S.place y) : ℂ) * z)
    (C.translation y (h • (step timeAxis : Site (C.side N p))) a.2.2 U).symm

theorem wordObs_reflect_plant (C : Family G) (N p j : ℕ) (h : C.Makes)
    (a : C.book.Plant) (hv : C.ref a.2.1 ≤ N) (hx : ‖a.1‖ + 1 < C.S.radius p)
    (hx' : ‖Ortho.move (Signed.reflect timeAxis) a.1‖ + 1 < C.S.radius p)
    (U : YM.Wilson.Config G (C.side N p)) :
    plantObs C N p j (Ortho.move (Signed.reflect timeAxis) a.1,
      C.book.reflectedToken timeAxis a.2) U =
      conj (plantObs C N p j a (Lattice.pull (Signed.mirror timeAxis) 0 U)) := by
  let s := Signed.mirror timeAxis
  let e : Equiv.Perm (Site (C.side N p)) := s.actEquiv.toEquiv
  have hb := wordObs_bump_transport C.S N p j _ _ hx hx'
    (s.actEquiv.toEquiv) e (fun z => (wrap_signed (C.side N p) z s).symm) (by
      intro z
      change localBump j _ (C.S.gridPoint N ((Signed.mirror timeAxis).act z)) = _
      rw [wordObs_grid_mirror, localBump_reflect])
  unfold plantObs letterSmear
  rw [map_mul, map_pow, Complex.conj_ofReal, map_sum]
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [hb, map_mul, Complex.conj_ofReal]
  have h1 := C.rotated h hv (star a.2.2) s y 0 U
  rw [affine, add_zero, C.reality h hv] at h1
  exact congrArg (fun z => (localBump j a.1 (C.S.place y) : ℂ) * z) h1

theorem wordObs_room (C : Family G) (f : YM.Extraction.Order) (w : C.book.Word)
    (g : E4 → E4) :
    ∀ᶠ u in orderedTail, ∀ a ∈ w, C.ref a.2.1 ≤ f.mesh u.2.2 ∧
      ‖a.1‖ + 1 < C.S.radius (f.per u.2.1) ∧
      ‖g a.1‖ + 1 < C.S.radius (f.per u.2.1) := by
  apply (eventually_all_finite w.finite_toSet).mpr
  intro a _
  rw [orderedTail, eventually_curry_iff]
  refine Eventually.of_forall fun j => ?_
  rw [eventually_curry_iff]
  have hr := C.S.radius_diverges.comp f.per.cofinal
  filter_upwards [hr.eventually (eventually_gt_atTop (‖a.1‖ + 1)),
    hr.eventually (eventually_gt_atTop (‖g a.1‖ + 1))] with p hp hgp
  filter_upwards [f.mesh.cofinal.eventually (eventually_ge_atTop (C.ref a.2.1))] with N hN
  exact ⟨hN, hp, hgp⟩

theorem wordObs_shift (C : Family G) (f : YM.Extraction.Order) (w : C.book.Word) (d : ℕ) :
    ∀ᶠ u in orderedTail, ∀ U,
      wordObs C (f.mesh u.2.2) (f.per u.2.1) u.1
        (Word.carry w ((d : ℝ) • basis timeAxis)) U =
      wordObs C (f.mesh u.2.2) (f.per u.2.1) u.1 w
        (Lattice.translate (((C.S.denominator (f.mesh u.2.2)).val * d) •
          (step timeAxis : Site (C.side (f.mesh u.2.2) (f.per u.2.1)))) U) := by
  filter_upwards [wordObs_room C f w (fun x => x + (d : ℝ) • basis timeAxis)] with u hu
  intro U
  rw [wordObs, wordObs, Word.carry, List.map_map]
  refine congrArg List.prod (List.map_congr_left ?_)
  intro a ha
  exact wordObs_shift_plant C _ _ _ d a (hu a ha).2.1 (hu a ha).2.2 U

theorem wordObs_reflect (C : Family G) (f : YM.Extraction.Order) (h : C.Makes)
    (w : C.book.Word) :
    ∀ᶠ u in orderedTail, ∀ U,
      wordObs C (f.mesh u.2.2) (f.per u.2.1) u.1 (Word.reflect w timeAxis) U =
      conj (wordObs C (f.mesh u.2.2) (f.per u.2.1) u.1 w
        (Lattice.pull (Signed.mirror timeAxis) 0 U)) := by
  filter_upwards [wordObs_room C f w (Ortho.move (Signed.reflect timeAxis))] with u hu
  intro U
  rw [wordObs, wordObs, Word.reflectedPoint, List.map_map, List.map_reverse,
    List.prod_reverse, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left ?_)
  intro a ha
  exact wordObs_reflect_plant C _ _ _ h a (hu a ha).1 (hu a ha).2.1 (hu a ha).2.2 U

end UnifiedTheory.Clay.YangMills.WilsonBox
end
