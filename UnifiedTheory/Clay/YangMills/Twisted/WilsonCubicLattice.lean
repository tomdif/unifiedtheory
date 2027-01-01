/- The periodic cubic spatial lattice as an instance of
`WilsonTransferKernel.wilson_sector_double`.

Sites are `(ℤ/N)³`, links are (site, direction), and the spatial plaquettes are
the elementary squares in the three coordinate planes. The twist multiplies by
a central element `z` every direction-0 link leaving the plane `x₀ = 0`.
`planeTwist_holonomy` proves that this twist has trivial holonomy around every
elementary square, which is the geometric hypothesis of the general theorem.

Result: `cubic_wilson_sector_double`, the flux-sector doubling inequality for
the Wilson-type lattice gauge theory on `(ℤ/N)³ × {2, 4 time slices}`, for any
gauge group with an invariant probability measure. It is a finite-lattice
inequality and supplies no uniform bound. -/
import UnifiedTheory.Clay.YangMills.Twisted.WilsonTransferKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory

namespace UnifiedTheory.Clay.YangMills.Twisted.WilsonCubicLattice

open UnifiedTheory.Clay.YangMills.Twisted.WilsonTransferKernel

variable (N : ℕ) [NeZero N]

/-- Sites of the periodic cubic lattice. -/
abbrev Site : Type := Fin 3 → ZMod N

/-- Spatial links: a site and a direction. -/
abbrev Link : Type := Site N × Fin 3

/-- The neighbour of `x` in direction `d`. -/
def shift (x : Site N) (d : Fin 3) : Site N := x + Pi.single d 1

def src (e : Link N) : Site N := e.1

def tgt (e : Link N) : Site N := shift N e.1 e.2

/-- The elementary square at `x` in the `(a, b)` plane, as an oriented path. -/
def plaq (x : Site N) (a b : Fin 3) : List (Link N × Bool) :=
  [((x, a), true), ((shift N x a, b), true), ((shift N x b, a), false), ((x, b), false)]

open Classical in
/-- All elementary spatial squares. -/
def plaquettes : Finset (List (Link N × Bool)) :=
  ((Finset.univ : Finset (Site N × Fin 3 × Fin 3)).filter fun q => q.2.1 < q.2.2).image
    fun q => plaq N q.1 q.2.1 q.2.2

variable {G : Type*} [Group G]

open Classical in
/-- Multiply by `z` the direction-0 links that leave the plane `x₀ = 0`. -/
def planeTwist (z : G) (e : Link N) : G := if e.2 = 0 ∧ e.1 0 = 0 then z else 1

theorem planeTwist_central (z : G) (hz : ∀ h, z * h = h * z) (e : Link N) (h : G) :
    planeTwist N z e * h = h * planeTwist N z e := by
  unfold planeTwist
  split_ifs
  · exact hz h
  · simp

theorem planeTwist_sq (z : G) (hz2 : z * z = 1) (e : Link N) :
    planeTwist N z e * planeTwist N z e = 1 := by
  unfold planeTwist
  split_ifs
  · exact hz2
  · simp

theorem shift_zero_coord (x : Site N) (b : Fin 3) (hb : b ≠ 0) : shift N x b 0 = x 0 := by
  unfold shift
  rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hb), add_zero]

/-- **The plane twist has trivial holonomy around every elementary square.** -/
theorem planeTwist_holonomy (z : G) (x : Site N) (a b : Fin 3) (hab : a < b) :
    holonomy (planeTwist N z) (plaq N x a b) = 1 := by
  have hb : b ≠ 0 := by
    rintro rfl
    exact absurd hab (Fin.not_lt_zero a)
  have hs := shift_zero_coord N x b hb
  simp [holonomy, plaq, signedLink, planeTwist, hs, hb]

theorem planeTwist_plaquettes (z : G) :
    ∀ p ∈ plaquettes N, holonomy (planeTwist N z) p = 1 := by
  intro p hp
  unfold plaquettes at hp
  rw [Finset.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact planeTwist_holonomy N z q.1 q.2.1 q.2.2 (Finset.mem_filter.1 hq).2

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (μG : Measure G) [IsProbabilityMeasure μG] [μG.IsMulLeftInvariant] [μG.IsInvInvariant]

/-- **Sector doubling on the periodic cubic lattice with a plane twist.**
`φ` weights time-like plaquettes, `ψ` weights the elementary spatial squares,
`z` is a central involution of the gauge group. -/
theorem cubic_wilson_sector_double (φ ψ : G → ℝ)
    (hφm : Measurable φ) {cφ : ℝ} (hφb : ∀ h, |φ h| ≤ cφ)
    (hφinv : ∀ h, φ h⁻¹ = φ h) (hφconj : ∀ k h, φ (k * h * k⁻¹) = φ h)
    (hψm : Measurable ψ) {cψ : ℝ} (hψb : ∀ h, |ψ h| ≤ cψ)
    (z : G) (hz : ∀ h, z * h = h * z) (hz2 : z * z = 1) :
    let μ := Measure.pi fun _ : Link N => μG
    let ν := Measure.pi fun _ : Site N => μG
    let w := stepWeight (src N) (tgt N) φ (plaquetteWeight ψ (plaquettes N))
    (periodicZ μ ((ν.prod (μ.prod ν)).prod (μ.prod (ν.prod (μ.prod ν))))
          (double (double w)) id
        - periodicZ μ ((ν.prod (μ.prod ν)).prod (μ.prod (ν.prod (μ.prod ν))))
          (double (double w)) (linkTwist (planeTwist N z))) / 2
      ≤ ((periodicZ μ (ν.prod (μ.prod ν)) (double w) id
          - periodicZ μ (ν.prod (μ.prod ν)) (double w) (linkTwist (planeTwist N z))) / 2) ^ 2 :=
  wilson_sector_double μG (src N) (tgt N) φ ψ (plaquettes N) hφm hφb hφinv hφconj hψm hψb
    (planeTwist N z) (planeTwist_central N z hz) (planeTwist_sq N z hz2)
    (planeTwist_plaquettes N z)

end UnifiedTheory.Clay.YangMills.Twisted.WilsonCubicLattice
