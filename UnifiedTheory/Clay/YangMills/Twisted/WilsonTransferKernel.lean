/- Lattice partition functions as kernel traces: the two identities that
`KernelDoubling` left "by hand" (GAP_BAND_STATEMENT.md §15).

**Part 1 (any slab).** `X` is the configuration space of one time slice and `Y`
the space of all variables strictly inside a slab (temporal links, and interior
slices if the slab is several steps thick). For a bounded measurable slab weight
`w x g y` the slab kernel is `K(x,y) = ∫ w x g y dν(g)`.

* `integral_slabKernel_diag`: `∫ K(x, Ωx) dμ(x)` is the integral of `w` over all
  variables of the slab closed up periodically with the twist `Ω` (`periodicZ`).
* `slabKernel_double`: Fubini over time slices. The kernel of two stacked slabs
  is the composition `K ∘ K`; the middle slice becomes an interior variable.
* `slabKernel_symm`, `slabKernel_inv`: symmetry and twist invariance of `K` from
  pointwise identities of the weight and measure-preserving maps of `Y`.
* `slab_sector_double`: `Z_e(4s) ≤ Z_e(2s)²` stated directly for the periodic
  and twisted partition functions, each an explicit integral of a product of
  slab weights over every lattice variable.

**Part 2 (lattice gauge theory).** For any group `G` with a left- and
inversion-invariant probability measure, any finite spatial graph, any bounded
measurable class function `φ` with `φ(h⁻¹) = φ(h)` and any bounded measurable
slice weight `a`, the one-step weight
`a(x) a(y) ∏_e φ(x_e g_{t(e)} y_e⁻¹ g_{s(e)}⁻¹)` satisfies all hypotheses, with
temporal links integrated (no gauge fixing). The twist multiplies each spatial
link by a central involution. `gauge_sector_double` is the resulting inequality.

`wilson_sector_double` specialises the slice weight to a product over spatial
plaquettes and derives its twist invariance from a geometric condition: the
twist has trivial holonomy around every spatial plaquette.

Scope. These are finite-lattice identities and one inequality. Nothing here
bounds a partition function uniformly in volume or coupling, so the estimates
(S) and K-bar and every continuum requirement remain open. The group measure is
an abstract invariant probability measure; SU(2) Haar is not instantiated. -/
import UnifiedTheory.Clay.YangMills.Twisted.KernelDoubling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory

namespace UnifiedTheory.Clay.YangMills.Twisted.WilsonTransferKernel

open UnifiedTheory.Clay.YangMills.Twisted.KernelDoubling

/-! ## Part 1: slabs -/

section Slab

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]

/-- A bounded, jointly measurable slab weight. -/
structure SlabWeight (w : X → Y → X → ℝ) (B : ℝ) : Prop where
  meas : Measurable (fun p : X × Y × X => w p.1 p.2.1 p.2.2)
  bdd : ∀ x g y, |w x g y| ≤ B

theorem SlabWeight.meas3 {w : X → Y → X → ℝ} {B : ℝ} (hw : SlabWeight w B)
    {α : Type*} [MeasurableSpace α] {f : α → X} {g : α → Y} {h : α → X}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun a => w (f a) (g a) (h a)) :=
  hw.meas.comp (hf.prodMk (hg.prodMk hh))

/-- The slab kernel: interior variables integrated out. -/
noncomputable def slabKernel (ν : Measure Y) (w : X → Y → X → ℝ) (x y : X) : ℝ :=
  ∫ g, w x g y ∂ν

/-- Partition function of the slab closed up periodically with the twist `Ω`:
the integral over the boundary slice and all interior variables. -/
noncomputable def periodicZ (μ : Measure X) (ν : Measure Y) (w : X → Y → X → ℝ)
    (Ω : X → X) : ℝ :=
  ∫ p : X × Y, w p.1 p.2 (Ω p.1) ∂(μ.prod ν)

/-- Two stacked slabs; the middle slice joins the interior variables. -/
def double (w : X → Y → X → ℝ) : X → (Y × X × Y) → X → ℝ :=
  fun x q y => w x q.1 q.2.1 * w q.2.1 q.2.2 y

theorem slabKernel_meas {w : X → Y → X → ℝ} {B : ℝ} (hw : SlabWeight w B) :
    Measurable (Function.uncurry (slabKernel ν w)) := by
  have hm : Measurable (fun q : (X × X) × Y => w q.1.1 q.2 q.1.2) :=
    hw.meas3 measurable_fst.fst measurable_snd measurable_fst.snd
  have := (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  exact this

theorem slabKernel_bdd {w : X → Y → X → ℝ} {B : ℝ} (hw : SlabWeight w B) (x y : X) :
    |slabKernel ν w x y| ≤ B :=
  bdd_integral (μ := ν) (fun g => hw.bdd x g y)

/-- Symmetry of the kernel from a measure-preserving map of the interior that
reverses the slab. -/
theorem slabKernel_symm {w : X → Y → X → ℝ} {B : ℝ} (hw : SlabWeight w B)
    {ι : Y → Y} (hι : MeasurePreserving ι ν ν) (hsym : ∀ x g y, w x (ι g) y = w y g x)
    (x y : X) : slabKernel ν w x y = slabKernel ν w y x := by
  unfold slabKernel
  have hm : Measurable (fun g => w y g x) :=
    hw.meas3 measurable_const measurable_id measurable_const
  have h := integral_map (μ := ν) hι.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hι.map_eq] at h
  rw [h]
  congr 1
  ext g
  exact (hsym y g x).symm

/-- Twist invariance of the kernel. -/
theorem slabKernel_inv {w : X → Y → X → ℝ} {B : ℝ} (hw : SlabWeight w B)
    {Ω : X → X} {τ : Y → Y} (hτ : MeasurePreserving τ ν ν)
    (hinv : ∀ x g y, w (Ω x) (τ g) (Ω y) = w x g y) (x y : X) :
    slabKernel ν w (Ω x) (Ω y) = slabKernel ν w x y := by
  unfold slabKernel
  have hm : Measurable (fun g => w (Ω x) g (Ω y)) :=
    hw.meas3 measurable_const measurable_id measurable_const
  have h := integral_map (μ := ν) hτ.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hτ.map_eq] at h
  rw [h]
  congr 1
  ext g
  exact hinv x g y

theorem slabKernel_symKernel {w : X → Y → X → ℝ} {B : ℝ} (hw : SlabWeight w B)
    {ι : Y → Y} (hι : MeasurePreserving ι ν ν) (hsym : ∀ x g y, w x (ι g) y = w y g x) :
    SymKernel (slabKernel ν w) B :=
  ⟨slabKernel_meas hw, slabKernel_bdd hw, slabKernel_symm hw hι hsym⟩

/-- The kernel trace against a twist is the twisted periodic partition function. -/
theorem integral_slabKernel_diag {w : X → Y → X → ℝ} {B : ℝ} (hw : SlabWeight w B)
    {Ω : X → X} (hΩ : Measurable Ω) :
    ∫ x, slabKernel ν w x (Ω x) ∂μ = periodicZ μ ν w Ω := by
  unfold periodicZ
  have hi : Integrable (fun p : X × Y => w p.1 p.2 (Ω p.1)) (μ.prod ν) :=
    integrable_of_bdd (hw.meas3 measurable_fst measurable_snd (hΩ.comp measurable_fst))
      (fun p => hw.bdd _ _ _)
  rw [integral_prod _ hi]
  rfl

theorem abs_mul_le_sq {B a b : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) : |a * b| ≤ |B| * |B| := by
  rw [abs_mul]
  exact mul_le_mul (ha.trans (le_abs_self B)) (hb.trans (le_abs_self B)) (abs_nonneg _)
    (abs_nonneg B)

theorem double_weight {w : X → Y → X → ℝ} {B : ℝ} (hw : SlabWeight w B) :
    SlabWeight (double w) (|B| * |B|) := by
  refine ⟨?_, fun x q y => abs_mul_le_sq (hw.bdd _ _ _) (hw.bdd _ _ _)⟩
  unfold double
  exact (hw.meas3 (by fun_prop) (by fun_prop) (by fun_prop)).mul
    (hw.meas3 (by fun_prop) (by fun_prop) (by fun_prop))

/-- **Fubini over time slices.** The kernel of two stacked slabs is `K ∘ K`. -/
theorem slabKernel_double {w : X → Y → X → ℝ} {B : ℝ} (hw : SlabWeight w B) (x y : X) :
    slabKernel (ν.prod (μ.prod ν)) (double w) x y
      = comp μ (slabKernel ν w) (slabKernel ν w) x y := by
  have hKm : Measurable (fun z => slabKernel ν w z y) :=
    (slabKernel_meas hw).comp (measurable_id.prodMk measurable_const)
  have hΦm : Measurable (fun q : Y × X × Y => w x q.1 q.2.1 * w q.2.1 q.2.2 y) :=
    (hw.meas3 (by fun_prop) (by fun_prop) (by fun_prop)).mul
      (hw.meas3 (by fun_prop) (by fun_prop) (by fun_prop))
  have hΦ : Integrable (fun q : Y × X × Y => w x q.1 q.2.1 * w q.2.1 q.2.2 y)
      (ν.prod (μ.prod ν)) :=
    integrable_of_bdd hΦm (fun q => abs_mul_le_sq (hw.bdd _ _ _) (hw.bdd _ _ _))
  have inner : ∀ g, ∫ r : X × Y, w x g r.1 * w r.1 r.2 y ∂(μ.prod ν)
      = ∫ z, w x g z * slabKernel ν w z y ∂μ := by
    intro g
    have hi : Integrable (fun r : X × Y => w x g r.1 * w r.1 r.2 y) (μ.prod ν) :=
      integrable_of_bdd
        ((hw.meas3 (by fun_prop) (by fun_prop) (by fun_prop)).mul
          (hw.meas3 (by fun_prop) (by fun_prop) (by fun_prop)))
        (fun r => abs_mul_le_sq (hw.bdd _ _ _) (hw.bdd _ _ _))
    rw [integral_prod _ hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact integral_const_mul (w x g z) (fun g' => w z g' y)
  have hswap : Integrable (Function.uncurry fun (g : Y) (z : X) =>
      w x g z * slabKernel ν w z y) (ν.prod μ) :=
    integrable_of_bdd
      ((hw.meas3 measurable_const measurable_fst measurable_snd).mul
        (hKm.comp measurable_snd))
      (fun r => abs_mul_le_sq (hw.bdd _ _ _) (slabKernel_bdd hw _ _))
  have h0 : slabKernel (ν.prod (μ.prod ν)) (double w) x y
      = ∫ q : Y × X × Y, w x q.1 q.2.1 * w q.2.1 q.2.2 y ∂(ν.prod (μ.prod ν)) := rfl
  rw [h0, integral_prod _ hΦ]
  calc ∫ g, ∫ r : X × Y, w x g r.1 * w r.1 r.2 y ∂(μ.prod ν) ∂ν
      = ∫ g, ∫ z, w x g z * slabKernel ν w z y ∂μ ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun g => inner g)
    _ = ∫ z, ∫ g, w x g z * slabKernel ν w z y ∂ν ∂μ := integral_integral_swap hswap
    _ = ∫ z, slabKernel ν w x z * slabKernel ν w z y ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        exact integral_mul_const (slabKernel ν w z y) (fun g => w x g z)
    _ = comp μ (slabKernel ν w) (slabKernel ν w) x y := rfl

/-- Composition preserves twist invariance. -/
theorem comp_inv {F : X → X → ℝ} {B : ℝ} (hF : SymKernel F B) {Ω : X → X}
    (hΩp : MeasurePreserving Ω μ μ) (hinv : ∀ x y, F (Ω x) (Ω y) = F x y) (x y : X) :
    comp μ F F (Ω x) (Ω y) = comp μ F F x y := by
  unfold comp
  have hm : Measurable (fun z => F (Ω x) z * F z (Ω y)) :=
    (hF.meas.of_uncurry_left).mul (hF.meas.of_uncurry_right)
  have h := integral_map (μ := μ) hΩp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hΩp.map_eq] at h
  rw [h]
  congr 1
  ext z
  rw [hinv, hinv]

/-- The sector trace is half the difference of untwisted and twisted traces. -/
theorem tr_minus {H : X → X → ℝ} {C : ℝ} (hH : SymKernel H C) {Ω : X → X}
    (hΩm : Measurable Ω) :
    tr μ (minus H Ω) = (∫ x, H x x ∂μ - ∫ x, H x (Ω x) ∂μ) / 2 := by
  unfold tr minus
  rw [integral_div, integral_sub]
  · exact integrable_of_bdd (hH.meas.comp (measurable_id.prodMk measurable_id))
      (fun x => hH.bdd x x)
  · exact integrable_of_bdd (hH.meas.comp (measurable_id.prodMk hΩm))
      (fun x => hH.bdd _ _)

/-- **Sector doubling for partition functions.** For a slab weight that is
reversal symmetric and twist invariant, the flux-sector partition function of
four stacked slabs is at most the square of that of two stacked slabs. Both
sides are integrals of products of slab weights over all lattice variables. -/
theorem slab_sector_double {w : X → Y → X → ℝ} {B : ℝ} (hw : SlabWeight w B)
    {ι : Y → Y} (hι : MeasurePreserving ι ν ν) (hsym : ∀ x g y, w x (ι g) y = w y g x)
    {Ω : X → X} {τ : Y → Y} (hΩm : Measurable Ω) (hΩp : MeasurePreserving Ω μ μ)
    (hΩ2 : ∀ x, Ω (Ω x) = x) (hτ : MeasurePreserving τ ν ν)
    (hinv : ∀ x g y, w (Ω x) (τ g) (Ω y) = w x g y) :
    (periodicZ μ ((ν.prod (μ.prod ν)).prod (μ.prod (ν.prod (μ.prod ν))))
          (double (double w)) id
        - periodicZ μ ((ν.prod (μ.prod ν)).prod (μ.prod (ν.prod (μ.prod ν))))
          (double (double w)) Ω) / 2
      ≤ ((periodicZ μ (ν.prod (μ.prod ν)) (double w) id
          - periodicZ μ (ν.prod (μ.prod ν)) (double w) Ω) / 2) ^ 2 := by
  have hK : SymKernel (slabKernel ν w) B := slabKernel_symKernel hw hι hsym
  have hKinv : ∀ x y, slabKernel ν w (Ω x) (Ω y) = slabKernel ν w x y :=
    slabKernel_inv hw hτ hinv
  set G := comp μ (slabKernel ν w) (slabKernel ν w) with hGdef
  have hG : SymKernel G (|B| * |B|) := comp_kernel hK
  have hGinv : ∀ x y, G (Ω x) (Ω y) = G x y := comp_inv hK hΩp hKinv
  have hsd := sector_double (μ := μ) hK hΩm hΩp hΩ2 hKinv
  have e1 : comp μ (minus G Ω) (minus G Ω) = minus (comp μ G G) Ω :=
    funext₂ (comp_minus hG hΩm hΩp hΩ2 hGinv)
  rw [← hGdef, e1, tr_minus (comp_kernel hG) hΩm, tr_minus hG hΩm] at hsd
  have hw2 : SlabWeight (double w) (|B| * |B|) := double_weight hw
  have hw4 := double_weight hw2
  have k2 : slabKernel (ν.prod (μ.prod ν)) (double w) = G := funext₂ (slabKernel_double hw)
  have k4 : slabKernel ((ν.prod (μ.prod ν)).prod (μ.prod (ν.prod (μ.prod ν))))
      (double (double w)) = comp μ G G := by
    funext x y
    rw [slabKernel_double hw2, k2]
  have z2 : ∀ Ω' : X → X, Measurable Ω' →
      ∫ x, G x (Ω' x) ∂μ = periodicZ μ (ν.prod (μ.prod ν)) (double w) Ω' := by
    intro Ω' hΩ'
    rw [← k2]
    exact integral_slabKernel_diag hw2 hΩ'
  have z4 : ∀ Ω' : X → X, Measurable Ω' →
      ∫ x, comp μ G G x (Ω' x) ∂μ
        = periodicZ μ ((ν.prod (μ.prod ν)).prod (μ.prod (ν.prod (μ.prod ν))))
            (double (double w)) Ω' := by
    intro Ω' hΩ'
    rw [← k4]
    exact integral_slabKernel_diag hw4 hΩ'
  rw [← z4 id measurable_id, ← z4 Ω hΩm, ← z2 id measurable_id, ← z2 Ω hΩm]
  exact hsd

end Slab

/-! ## Part 2: lattice gauge theory -/

section Gauge

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {V E : Type*} [Fintype V] [Fintype E]

/-- Holonomy of the time-like plaquette over the spatial link `e`, between
slices `x` (earlier) and `y` (later) with temporal links `g`. -/
def timePlaquette (src tgt : E → V) (x : E → G) (g : V → G) (y : E → G) (e : E) : G :=
  x e * g (tgt e) * (y e)⁻¹ * (g (src e))⁻¹

/-- One-step Boltzmann weight: slice weights times all time-like plaquettes. -/
noncomputable def stepWeight (src tgt : E → V) (φ : G → ℝ) (a : (E → G) → ℝ)
    (x : E → G) (g : V → G) (y : E → G) : ℝ :=
  a x * a y * ∏ e, φ (timePlaquette src tgt x g y e)

/-- Multiply each spatial link by a (central) group element. -/
def linkTwist (c : E → G) (x : E → G) : E → G := fun e => c e * x e

theorem timePlaquette_reverse (src tgt : E → V) (x : E → G) (g : V → G) (y : E → G) (e : E) :
    timePlaquette src tgt x (fun v => (g v)⁻¹) y e
      = (g (src e))⁻¹ * (timePlaquette src tgt y g x e)⁻¹ * ((g (src e))⁻¹)⁻¹ := by
  unfold timePlaquette
  group

theorem timePlaquette_twist (src tgt : E → V) (c : E → G) (hc : ∀ e h, c e * h = h * c e)
    (x : E → G) (g : V → G) (y : E → G) (e : E) :
    timePlaquette src tgt (linkTwist c x) g (linkTwist c y) e
      = timePlaquette src tgt x g y e := by
  unfold timePlaquette linkTwist
  have h1 : c e * x e * g (tgt e) * (c e * y e)⁻¹ * (g (src e))⁻¹
      = c e * (x e * g (tgt e) * (y e)⁻¹) * (c e)⁻¹ * (g (src e))⁻¹ := by group
  rw [h1, hc, mul_inv_cancel_right]

theorem stepWeight_reverse (src tgt : E → V) (φ : G → ℝ) (a : (E → G) → ℝ)
    (hφinv : ∀ h, φ h⁻¹ = φ h) (hφconj : ∀ k h, φ (k * h * k⁻¹) = φ h)
    (x : E → G) (g : V → G) (y : E → G) :
    stepWeight src tgt φ a x (fun v => (g v)⁻¹) y = stepWeight src tgt φ a y g x := by
  unfold stepWeight
  rw [mul_comm (a x) (a y)]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [timePlaquette_reverse, hφconj, hφinv]

theorem stepWeight_twist (src tgt : E → V) (φ : G → ℝ) (a : (E → G) → ℝ)
    (c : E → G) (hc : ∀ e h, c e * h = h * c e) (ha : ∀ x, a (linkTwist c x) = a x)
    (x : E → G) (g : V → G) (y : E → G) :
    stepWeight src tgt φ a (linkTwist c x) (id g) (linkTwist c y)
      = stepWeight src tgt φ a x g y := by
  unfold stepWeight
  rw [ha, ha]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [id, timePlaquette_twist src tgt c hc]

theorem stepWeight_slab (src tgt : E → V) (φ : G → ℝ) (a : (E → G) → ℝ)
    (hφm : Measurable φ) {cφ : ℝ} (hφb : ∀ h, |φ h| ≤ cφ)
    (ham : Measurable a) {A : ℝ} (hab : ∀ x, |a x| ≤ A) :
    SlabWeight (stepWeight src tgt φ a) (A * A * cφ ^ Fintype.card E) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hab 1)
  have hcφ : 0 ≤ cφ := (abs_nonneg _).trans (hφb 1)
  refine ⟨?_, fun x g y => ?_⟩
  · unfold stepWeight timePlaquette
    refine ((ham.comp measurable_fst).mul (ham.comp measurable_snd.snd)).mul ?_
    refine Finset.measurable_prod _ fun e _ => hφm.comp ?_
    fun_prop
  · unfold stepWeight
    rw [abs_mul, abs_mul, Finset.abs_prod]
    have hp : ∏ e, |φ (timePlaquette src tgt x g y e)| ≤ cφ ^ Fintype.card E := by
      calc ∏ e, |φ (timePlaquette src tgt x g y e)| ≤ ∏ _e : E, cφ :=
            Finset.prod_le_prod (fun e _ => abs_nonneg _) (fun e _ => hφb _)
        _ = cφ ^ Fintype.card E := by rw [Finset.prod_const, Finset.card_univ]
    exact mul_le_mul (mul_le_mul (hab x) (hab y) (abs_nonneg _) hA) hp
      (Finset.prod_nonneg fun e _ => abs_nonneg _) (mul_nonneg hA hA)

variable (μG : Measure G) [IsProbabilityMeasure μG] [μG.IsMulLeftInvariant] [μG.IsInvInvariant]

theorem measurePreserving_linkTwist (c : E → G) :
    MeasurePreserving (linkTwist c) (Measure.pi fun _ : E => μG) (Measure.pi fun _ : E => μG) :=
  measurePreserving_pi (fun _ : E => μG) (fun _ : E => μG)
    (fun e => measurePreserving_mul_left μG (c e))

theorem measurePreserving_inv_temporal :
    MeasurePreserving (fun (g : V → G) (v : V) => (g v)⁻¹)
      (Measure.pi fun _ : V => μG) (Measure.pi fun _ : V => μG) :=
  measurePreserving_pi (fun _ : V => μG) (fun _ : V => μG)
    (fun _ => Measure.measurePreserving_inv μG)

/-- **Sector doubling for lattice gauge theory.** Arbitrary group with an
invariant probability measure, arbitrary finite spatial graph, temporal links
integrated out. `Z(2)` and `Z(4)` are the partition functions on two and four
time slices; `linkTwist c` is the central twist of the temporal boundary
condition. All hypotheses are pointwise properties of `φ`, `a` and `c`. -/
theorem gauge_sector_double (src tgt : E → V) (φ : G → ℝ) (a : (E → G) → ℝ)
    (hφm : Measurable φ) {cφ : ℝ} (hφb : ∀ h, |φ h| ≤ cφ)
    (hφinv : ∀ h, φ h⁻¹ = φ h) (hφconj : ∀ k h, φ (k * h * k⁻¹) = φ h)
    (ham : Measurable a) {A : ℝ} (hab : ∀ x, |a x| ≤ A)
    (c : E → G) (hc : ∀ e h, c e * h = h * c e) (hc2 : ∀ e, c e * c e = 1)
    (ha : ∀ x, a (linkTwist c x) = a x) :
    let μ := Measure.pi fun _ : E => μG
    let ν := Measure.pi fun _ : V => μG
    let w := stepWeight src tgt φ a
    (periodicZ μ ((ν.prod (μ.prod ν)).prod (μ.prod (ν.prod (μ.prod ν))))
          (double (double w)) id
        - periodicZ μ ((ν.prod (μ.prod ν)).prod (μ.prod (ν.prod (μ.prod ν))))
          (double (double w)) (linkTwist c)) / 2
      ≤ ((periodicZ μ (ν.prod (μ.prod ν)) (double w) id
          - periodicZ μ (ν.prod (μ.prod ν)) (double w) (linkTwist c)) / 2) ^ 2 := by
  intro μ ν w
  have hw := stepWeight_slab src tgt φ a hφm hφb ham hab
  have hΩp : MeasurePreserving (linkTwist c) μ μ := measurePreserving_linkTwist μG c
  have hΩ2 : ∀ x : E → G, linkTwist c (linkTwist c x) = x := by
    intro x
    funext e
    simp only [linkTwist]
    rw [← mul_assoc, hc2, one_mul]
  exact slab_sector_double (μ := μ) (ν := ν) hw (measurePreserving_inv_temporal μG)
    (stepWeight_reverse src tgt φ a hφinv hφconj) hΩp.measurable hΩp hΩ2
    (MeasurePreserving.id ν) (stepWeight_twist src tgt φ a c hc ha)

/-! ### Spatial plaquettes: the slice weight and its twist invariance

A plaquette is a list of oriented links. The slice weight is a product of a
function of the plaquette holonomies. Its twist invariance is now derived:
it holds as soon as the twist has trivial holonomy around every plaquette. -/

/-- An oriented link variable: `x e` forwards, `(x e)⁻¹` backwards. -/
def signedLink (x : E → G) (l : E × Bool) : G := if l.2 then x l.1 else (x l.1)⁻¹

/-- Ordered product of the link variables around an oriented path. -/
def holonomy (x : E → G) (p : List (E × Bool)) : G := (p.map (signedLink x)).prod

/-- Slice weight: product over plaquettes of a function of the holonomy. -/
noncomputable def plaquetteWeight (ψ : G → ℝ) (P : Finset (List (E × Bool)))
    (x : E → G) : ℝ := ∏ p ∈ P, ψ (holonomy x p)

theorem holonomy_cons (x : E → G) (l : E × Bool) (p : List (E × Bool)) :
    holonomy x (l :: p) = signedLink x l * holonomy x p := by
  simp [holonomy]

theorem inv_central {c h : G} (hc : ∀ k, c * k = k * c) : c⁻¹ * h = h * c⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hc, inv_mul_cancel_left]

theorem signedLink_central (c : E → G) (hc : ∀ e h, c e * h = h * c e) (l : E × Bool)
    (h : G) : signedLink c l * h = h * signedLink c l := by
  unfold signedLink
  split_ifs
  · exact hc _ _
  · exact inv_central (hc l.1)

theorem holonomy_central (c : E → G) (hc : ∀ e h, c e * h = h * c e)
    (p : List (E × Bool)) (h : G) : holonomy c p * h = h * holonomy c p := by
  induction p with
  | nil => simp [holonomy]
  | cons l p ih =>
    rw [holonomy_cons, mul_assoc, ih, ← mul_assoc, signedLink_central c hc, mul_assoc]

theorem signedLink_twist (c : E → G) (hc : ∀ e h, c e * h = h * c e) (x : E → G)
    (l : E × Bool) : signedLink (linkTwist c x) l = signedLink c l * signedLink x l := by
  unfold signedLink linkTwist
  split_ifs
  · rfl
  · rw [mul_inv_rev]
    exact (inv_central (hc l.1)).symm

/-- The twist multiplies each holonomy by the twist's own holonomy. -/
theorem holonomy_twist (c : E → G) (hc : ∀ e h, c e * h = h * c e) (x : E → G)
    (p : List (E × Bool)) :
    holonomy (linkTwist c x) p = holonomy c p * holonomy x p := by
  induction p with
  | nil => simp [holonomy]
  | cons l p ih =>
    rw [holonomy_cons, holonomy_cons, holonomy_cons, ih, signedLink_twist c hc,
      mul_assoc (signedLink c l), ← mul_assoc (signedLink x l),
      ← holonomy_central c hc p (signedLink x l)]
    simp only [mul_assoc]

/-- **Twist invariance of the slice weight, derived.** If the twist has trivial
holonomy around every plaquette, the plaquette weight is invariant. -/
theorem plaquetteWeight_twist (ψ : G → ℝ) (P : Finset (List (E × Bool))) (c : E → G)
    (hc : ∀ e h, c e * h = h * c e) (hP : ∀ p ∈ P, holonomy c p = 1) (x : E → G) :
    plaquetteWeight ψ P (linkTwist c x) = plaquetteWeight ψ P x := by
  unfold plaquetteWeight
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [holonomy_twist c hc, hP p hp, one_mul]

theorem measurable_signedLink (l : E × Bool) :
    Measurable (fun x : E → G => signedLink x l) := by
  unfold signedLink
  split_ifs
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply _).inv

theorem measurable_holonomy (p : List (E × Bool)) :
    Measurable (fun x : E → G => holonomy x p) := by
  induction p with
  | nil => simp only [holonomy, List.map_nil, List.prod_nil]; exact measurable_const
  | cons l p ih =>
    simp only [holonomy_cons]
    exact (measurable_signedLink l).mul ih

theorem measurable_plaquetteWeight (ψ : G → ℝ) (hψ : Measurable ψ)
    (P : Finset (List (E × Bool))) : Measurable (plaquetteWeight (E := E) ψ P) := by
  unfold plaquetteWeight
  exact Finset.measurable_prod _ fun p _ => hψ.comp (measurable_holonomy p)

theorem plaquetteWeight_bdd (ψ : G → ℝ) {cψ : ℝ} (hψb : ∀ h, |ψ h| ≤ cψ)
    (P : Finset (List (E × Bool))) (x : E → G) :
    |plaquetteWeight ψ P x| ≤ cψ ^ P.card := by
  unfold plaquetteWeight
  rw [Finset.abs_prod]
  calc ∏ p ∈ P, |ψ (holonomy x p)| ≤ ∏ _p ∈ P, cψ :=
        Finset.prod_le_prod (fun p _ => abs_nonneg _) (fun p _ => hψb _)
    _ = cψ ^ P.card := Finset.prod_const _

/-- **Sector doubling for a Wilson-type lattice gauge theory.** Time-like
plaquettes weighted by `φ`, spatial plaquettes (any finite family of oriented
closed or open paths) weighted by `ψ`, temporal links integrated out. The only
condition on the twist is geometric: it is central, squares to one, and has
trivial holonomy around every spatial plaquette. -/
theorem wilson_sector_double (src tgt : E → V) (φ ψ : G → ℝ)
    (P : Finset (List (E × Bool)))
    (hφm : Measurable φ) {cφ : ℝ} (hφb : ∀ h, |φ h| ≤ cφ)
    (hφinv : ∀ h, φ h⁻¹ = φ h) (hφconj : ∀ k h, φ (k * h * k⁻¹) = φ h)
    (hψm : Measurable ψ) {cψ : ℝ} (hψb : ∀ h, |ψ h| ≤ cψ)
    (c : E → G) (hc : ∀ e h, c e * h = h * c e) (hc2 : ∀ e, c e * c e = 1)
    (hP : ∀ p ∈ P, holonomy c p = 1) :
    let μ := Measure.pi fun _ : E => μG
    let ν := Measure.pi fun _ : V => μG
    let w := stepWeight src tgt φ (plaquetteWeight ψ P)
    (periodicZ μ ((ν.prod (μ.prod ν)).prod (μ.prod (ν.prod (μ.prod ν))))
          (double (double w)) id
        - periodicZ μ ((ν.prod (μ.prod ν)).prod (μ.prod (ν.prod (μ.prod ν))))
          (double (double w)) (linkTwist c)) / 2
      ≤ ((periodicZ μ (ν.prod (μ.prod ν)) (double w) id
          - periodicZ μ (ν.prod (μ.prod ν)) (double w) (linkTwist c)) / 2) ^ 2 :=
  gauge_sector_double μG src tgt φ (plaquetteWeight ψ P) hφm hφb hφinv hφconj
    (measurable_plaquetteWeight ψ hψm P) (plaquetteWeight_bdd ψ hψb P) c hc hc2
    (plaquetteWeight_twist ψ P c hc hP)

end Gauge

end UnifiedTheory.Clay.YangMills.Twisted.WilsonTransferKernel
