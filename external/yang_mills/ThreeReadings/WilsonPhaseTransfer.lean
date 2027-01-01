import CharacterTransfer
import YM.Phase.Mixture

/-!
Transfer a three-reading estimate from a given Yang--Mills chamber to
a character-selected chamber of the same spread. The analytic input
is the unselected regulator inequality. No gap is postulated for the
selected phase and no joint approximation assumption is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
open YM YM.OS YM.Analysis YM.Word Filter
open WilsonThreeReadings CharacterTransfer
open scoped NNReal Topology InnerProductSpace
variable {G : YM.Gauge} {L : YM.Register G} {S S' : YM.Table L}
    {V : Chamber S timeAxis} (P : Spread V)
    (R : P.Resolution) (i : R.X) (Y : Chamber S' timeAxis)

abbrev step (Y : Chamber S' timeAxis) := Y.flow.E (1/2)

theorem step_symm (x y : Y.H) :
    inner ℂ (step Y x) y = inner ℂ x (step Y y) :=
  Y.flow.swing _ x y

theorem step_le (x : Y.H) : ‖step Y x‖ ≤ ‖x‖ :=
  ((step Y).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (Y.flow.shrinks _))

theorem fits (w : Future L timeAxis) : ∃ d, Slab timeAxis d w.val := by
  classical
  have h : ∀ᶠ t : ℝ≥0 in atTop, ∀ p ∈ w.val, p.1 timeAxis < (t : ℝ) := by
    have hx : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    simpa using (eventually_all_finset w.val.toFinset).mpr
      (fun p _ => hx.eventually (eventually_gt_atTop (p.1 timeAxis)))
  obtain ⟨d,hd,hd'⟩ := (h.and (eventually_gt_atTop (0:ℝ≥0))).exists
  exact ⟨d,hd',w.property,hd⟩

/-- Compression of the reflected square. -/
def square (w : Future L timeAxis) {d : ℝ≥0} (h : Slab timeAxis d w.val) : P.algebra :=
  P.slot _ _ (connects (mirrorsSlab h) h)

theorem square_value (hom : S.Homogeneous) (w : Future L timeAxis)
    {d : ℝ≥0} (h : Slab timeAxis d w.val) (x : V.D) :
    (inner ℂ x ((square P w h).val x)).re = ‖P.place d w.val x.val‖^2 := by
  change (inner ℂ x (V.D.orthogonalProjectionOnto
    (P.place (d+d) (linked timeAxis d (opposite timeAxis d w.val) w.val) x.val))).re = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    P.concatenate (mirrorsSlab h) h, ← P.adjoints h hom,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem square_character (hi : R.receives S' i) (w : Future L timeAxis)
    {d : ℝ≥0} (h : Slab timeAxis d w.val) :
    (R.character i (square P w h)).re = ‖Y.GNS.plant w‖^2 := by
  let a := reflect w.val timeAxis ++ w.val
  let t := (d:ℝ) • basis timeAxis
  have he : carry a t = linked timeAxis d (opposite timeAxis d w.val) w.val :=
    distribute _ _ _
  have hh : Slab timeAxis (d+d) (carry a t) := he.symm ▸ connects (mirrorsSlab h) h
  have hz : P.slot _ _ hh = square P w h := by
    apply Subtype.ext
    change P.atom (carry a t) (d+d) = P.atom _ _
    rw [he]
  have hv := hi a (twoSides w.property w.property) t _ hh
  rw [hz] at hv
  rw [← hv, norm_sq_eq_re_inner (𝕜 := ℂ), Y.GNS.measure]
  rfl

theorem later {w : Future L timeAxis} {d : ℝ≥0} (h : Slab timeAxis d w.val) :
    Slab timeAxis (1/2+d) (travel w (1/2)).val :=
  connects (vacuum_width (by norm_num : (0 : ℝ≥0) < 1/2)) h

theorem move_once {w : Future L timeAxis} {d : ℝ≥0} (h : Slab timeAxis d w.val)
    (x : V.H) :
    P.place (1/2+d) (travel w (1/2)).val x = step V (P.place d w.val x) := by
  have hx := P.concatenate (vacuum_width (by norm_num : (0 : ℝ≥0) < 1/2)) h
  rw [P.blank (by norm_num : (0 : ℝ≥0) < 1/2)] at hx
  exact congrArg (fun f : V.H.Op => f x) hx

theorem at_word (hom : S.Homogeneous) (hi : R.receives S' i)
    {q : ℝ} (hs : ∀ y, loss (step V) (step V y) ≤ q * loss (step V) y)
    (w : Future L timeAxis) :
    loss (step Y) (step Y (Y.GNS.plant w)) ≤ q * loss (step Y) (Y.GNS.plant w) := by
  obtain ⟨d,h⟩ := fits w
  have h₁ := later (w := w) h
  have h₂ := later (w := travel w (1/2)) h₁
  letI : CompleteSpace P.algebra := by unfold Spread.algebra; infer_instance
  have he := compressed_step (R.character i) (step V) q hs (fun x => P.place d w.val x.val)
    (square P w h) (square P _ h₁) (square P _ h₂) (square_value P hom w h)
    (by intro x; rw [square_value P hom, move_once P (w := w) h])
    (by intro x; rw [square_value P hom, move_once P (w := travel w (1/2)) h₁,
      move_once P (w := w) h])
  rw [square_character P R i Y hi, square_character P R i Y hi, square_character P R i Y hi,
    Y.atBirth, Y.atBirth, Y.atBirth] at he
  exact he

theorem shift_vector (w : Future L timeAxis) (n : ℕ) :
    ∃ v : Future L timeAxis, (step Y ^ n) (Y.GNS.plant w) = Y.GNS.plant v := by
  induction n with
  | zero => exact ⟨w,by rw [pow_zero, one_apply_eq_self]⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨travel v (1/2),?_⟩
    rw [pow_succ', mul_apply_eq_comp, hv, Y.atBirth]

theorem phase_gap (hom : S.Homogeneous) (hi : R.receives S' i)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hs : ∀ y, loss (step V) (step V y) ≤ q * loss (step V) y) :
    OffFixed (step Y) q := by
  apply offFixed_of_triples (step Y) (step_symm Y) (step_le Y)
    Y.GNS.plant Y.GNS.dense hq hq'
  intro w n
  refine ⟨n,le_rfl,?_⟩
  obtain ⟨v,hv⟩ := shift_vector Y w n
  rw [raw_change, raw_change, pow_succ', mul_apply_eq_comp, hv]
  exact at_word P R i Y hom hi hs v

theorem full_step (x : Y.H) : step Y (step Y x) = Y.flow.E 1 x := by
  have e : (1/2 : ℝ≥0) + 1/2 = 1 := by norm_num
  exact congrArg (fun f : Y.H.Op => f x) ((Y.flow.time (1/2) (1/2)).symm.trans
    (congrArg Y.flow.E e))

theorem fixed_vacuum (hu : Y.UniqueHeat) (x : Y.H) (h : step Y (step Y x) = x) :
    ∃ c : ℂ, x = c • Y.omega := by
  rw [full_step Y] at h
  have he (n : ℕ) : Y.flow.E n x = x := by
    induction n with
    | zero => rw [Nat.cast_zero, Y.flow.eZero]; rfl
    | succ n ih => rw [Nat.cast_succ, Y.flow.time, ContinuousLinearMap.comp_apply, h, ih]
  have ht : Tendsto (fun n : ℕ => Y.flow.E n x) atTop (𝓝 (Y.flow.orth x)) :=
    (Y.flow.emerges x).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have hx : x = Y.flow.orth x :=
    tendsto_nhds_unique (by simpa only [he] using
      (tendsto_const_nhds (x := x) (f := (atTop : Filter ℕ)))) ht
  have hm : x ∈ Y.D := by
    rw [hx]
    exact Submodule.starProjection_apply_mem _ _
  obtain ⟨c,hc⟩ := hu ⟨x,hm⟩
  exact ⟨c,congrArg Subtype.val hc.symm⟩

/-- A condition only on readings in the original chamber. It implies the
heat inequality at time one on each selected chamber with unique vacuum. -/
theorem phase_heat (hom : S.Homogeneous) (hi : R.receives S' i) (hu : Y.UniqueHeat)
    {ι κ : Type*} {l : Filter κ} {C : ι → κ → ℕ → ℝ} (v : ι → V.H)
    (hd : Dense (Submodule.span ℂ (Set.range v) : Set V.H))
    (hc : ∀ a n, Tendsto (fun j => C a j n) l (𝓝 (raw (step V) (v a) n)))
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (ht : RegulatorTest l C q)
    (x : Y.H) (hx : inner ℂ Y.omega x = 0) :
    (inner ℂ x (Y.flow.E 1 x)).re ≤ q * ‖x‖^2 := by
  have hs := loss_step (step V) (step_symm V) (step_le V) v hd hq
    (fun a => late_of_limit (hc a) (ht a))
  have hg := phase_gap P R i Y hom hi hq hq' hs
  rw [← full_step Y]
  exact vacuum_bound (step Y) (step_symm Y) hg Y.omega (fixed_vacuum Y hu) x hx

end UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
end
