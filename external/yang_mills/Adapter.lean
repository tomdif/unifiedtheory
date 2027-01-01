import PublicTheory
import UnifiedTheory.Clay.YangMills.FieldAdjoints

/-! A semantic bridge from the pinned October public Wightman specification.
The Hilbert space, domain, vacuum and fields are retained. Only the spacetime
coordinates change: upstream time is coordinate 3, local time is coordinate 0.
This module assumes a Wightman witness; Constructed.lean supplies it from the
separate upstream construction. No mass-gap assumption or conclusion is added. -/

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Clay.YangMills.ExternalOctober

open LocalFields
open scoped Topology

/-- Swap time coordinates while preserving the Euclidean Schwartz topology. -/
def coordinates : Spacetime ≃L[ℝ] _root_.YangMills.Spacetime :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.swap (0 : Fin 4) 3)).toContinuousLinearEquiv

@[simp] theorem coordinates_apply (x : Spacetime) (i : Fin 4) :
    coordinates x i = x (Equiv.swap (0 : Fin 4) 3 i) := rfl

theorem minkowskiSquare_coordinates (x : Spacetime) :
    _root_.YangMills.minkowskiSquare (coordinates x) = minkowskiSquare x := by
  simp [minkowskiSquare, _root_.YangMills.minkowskiSquare,
    _root_.YangMills.time, _root_.YangMills.timeAxis, _root_.YangMills.spatial,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, coordinates_apply,
    Equiv.swap_apply_def]
  ring

def toSourceTest : TestFunction →L[ℂ] _root_.YangMills.TestFunction :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coordinates.symm

def fromSourceTest : _root_.YangMills.TestFunction →L[ℂ] TestFunction :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coordinates

@[simp] theorem toSourceTest_apply (f : TestFunction) (x : _root_.YangMills.Spacetime) :
    toSourceTest f x = f (coordinates.symm x) := rfl

@[simp] theorem fromSourceTest_apply (f : _root_.YangMills.TestFunction) (x : Spacetime) :
    fromSourceTest f x = f (coordinates x) := rfl

@[simp] theorem from_to_test (f : TestFunction) : fromSourceTest (toSourceTest f) = f := by
  ext x
  simp

@[simp] theorem to_from_test (f : _root_.YangMills.TestFunction) :
    toSourceTest (fromSourceTest f) = f := by
  ext x
  simp

theorem spacelike_toSource (f g : TestFunction) (h : SpacelikeSeparated f g) :
    _root_.YangMills.FieldSystem.SpacelikeSeparated (toSourceTest f) (toSourceTest g) := by
  intro x hx y hy
  have hx' : coordinates.symm x ∈ tsupport f :=
    tsupport_comp_subset_preimage f coordinates.symm.continuous hx
  have hy' : coordinates.symm y ∈ tsupport g :=
    tsupport_comp_subset_preimage g coordinates.symm.continuous hy
  have hs := h (coordinates.symm x) hx' (coordinates.symm y) hy'
  change _root_.YangMills.minkowskiSquare (x - y) < 0
  rw [← minkowskiSquare_coordinates] at hs
  simpa only [map_sub, ContinuousLinearEquiv.apply_symm_apply] using hs

theorem conjugation_toSource (f : TestFunction) :
    toSourceTest (FieldAdjoints.testConjugation f) =
      _root_.YangMills.conjugateTest (toSourceTest f) := by
  ext x
  rfl

variable {H : _root_.YangMills.HilbertSpace} {L : _root_.YangMills.FieldLabels}

/-- One field system on the original Hilbert space and original common domain. -/
def fields (T : _root_.YangMills.WightmanTheory H L) (h : T.Axioms) :
    FieldSystem L.carrier H.carrier where
  domain := T.fields.domain
  domain_dense := h.w1.domain.denseDomain
  vacuum := T.fields.vacuum
  vacuum_norm := h.w1.domain.normalizedVacuum
  field a := (T.fields.field a).comp toSourceTest.toLinearMap

@[simp] theorem fields_vacuum (T : _root_.YangMills.WightmanTheory H L) (h : T.Axioms) :
    ((fields T h).vacuum : H.carrier) = (T.fields.vacuum : H.carrier) := rfl

theorem weak_tempered (T : _root_.YangMills.WightmanTheory H L) (h : T.Axioms) :
    WeakTempered (fields T h) := by
  intro a u v
  exact continuous_const.inner ((h.w1.domain.tempered a v).comp toSourceTest.continuous)

theorem locality (T : _root_.YangMills.WightmanTheory H L) (h : T.Axioms) :
    Locality (fields T h) := by
  intro a b f g hfg u
  exact h.w3.locality a b (toSourceTest f) (toSourceTest g) (spacelike_toSource f g hfg) u

theorem adjoints (T : _root_.YangMills.WightmanTheory H L) (h : T.Axioms) :
    FieldAdjoints.AdjointCompatible (fields T h) T.adjointLabel := by
  intro a f u v
  change inner ℂ (T.fields.field a (toSourceTest f) u : H.carrier) (v : H.carrier) =
    inner ℂ (u : H.carrier)
      (T.fields.field (T.adjointLabel a) (toSourceTest (FieldAdjoints.testConjugation f)) v : H.carrier)
  rw [conjugation_toSource]
  exact h.w1.adjoint a (toSourceTest f) u v

def toSourceWord (w : List (L.carrier × TestFunction)) :
    List (L.carrier × _root_.YangMills.TestFunction) :=
  w.map (fun af => (af.1, toSourceTest af.2))

def fromSourceWord (w : List (L.carrier × _root_.YangMills.TestFunction)) :
    List (L.carrier × TestFunction) :=
  w.map (fun af => (af.1, fromSourceTest af.2))

@[simp] theorem to_from_word (w : List (L.carrier × _root_.YangMills.TestFunction)) :
    toSourceWord (fromSourceWord w) = w := by
  induction w with
  | nil => rfl
  | cons af w ih => simpa [toSourceWord, fromSourceWord] using ih

theorem word_eq (T : _root_.YangMills.WightmanTheory H L) (h : T.Axioms)
    (w : List (L.carrier × TestFunction)) :
    wordState (fields T h) w = T.fields.vector (toSourceWord w) := by
  induction w with
  | nil => rfl
  | cons af w ih =>
    change T.fields.field af.1 (toSourceTest af.2) (wordState (fields T h) w) = _
    rw [ih]
    rfl

theorem word_range (T : _root_.YangMills.WightmanTheory H L) (h : T.Axioms) :
    Set.range (fun w => (wordState (fields T h) w : H.carrier)) =
      Set.range (fun w => (T.fields.vector w : H.carrier)) := by
  ext u
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨toSourceWord w, congrArg Subtype.val (word_eq T h w).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨fromSourceWord w, ?_⟩
    change (wordState (fields T h) (fromSourceWord w) : H.carrier) = (T.fields.vector w : H.carrier)
    rw [word_eq, to_from_word]

theorem cyclicity (T : _root_.YangMills.WightmanTheory H L) (h : T.Axioms) :
    Cyclic (fields T h) := by
  unfold Cyclic
  rw [word_range, ← h.w1.domain.cyclicVacuum]
  exact h.w1.domain.denseDomain

theorem translation_continuous (T : _root_.YangMills.WightmanTheory H L) (u : H.carrier) :
    Continuous (fun x : Spacetime => T.translations.operator (coordinates x) u) :=
  (T.translations.stronglyContinuous u).comp coordinates.continuous

theorem vacuum_fixed (T : _root_.YangMills.WightmanTheory H L) (h : T.Axioms) (x : Spacetime) :
    T.translations.operator (coordinates x) ((fields T h).vacuum : H.carrier) =
      ((fields T h).vacuum : H.carrier) := by
  simpa only [T.translationCompatibility, fields_vacuum] using
    h.w2.vacuumInvariant (T.poincare.pureTranslation (coordinates x))

/-- Uniqueness inside a fixed reconstructed phase; no IR-limit uniqueness. -/
theorem vacuum_unique (T : _root_.YangMills.WightmanTheory H L) (h : T.Axioms)
    (u : H.carrier) (hu : ∀ x : Spacetime, T.translations.operator (coordinates x) u = u) :
    ∃ c : ℂ, c • ((fields T h).vacuum : H.carrier) = u := by
  apply h.w0.uniqueVacuum u
  intro y
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hu (coordinates.symm y)

/-- Nontriviality is transported, not inferred from the Wightman axioms alone. -/
theorem nontrivial_iff (T : _root_.YangMills.WightmanTheory H L) (h : T.Axioms) :
    Nontrivial (fields T h) ↔
      ∃ w, (T.fields.vector w : H.carrier) ∉
        Submodule.span ℂ ({(T.fields.vacuum : H.carrier)} : Set H.carrier) := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨toSourceWord w, by simpa only [word_eq, fields_vacuum] using hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨fromSourceWord w, ?_⟩
    simpa only [word_eq, to_from_word, fields_vacuum] using hw

theorem correlation_eq (T : _root_.YangMills.WightmanTheory H L) (h : T.Axioms)
    (w : List (L.carrier × TestFunction)) :
    vacuumCorrelation (fields T h) w =
      inner ℂ (T.fields.vacuum : H.carrier) (T.fields.vector (toSourceWord w) : H.carrier) := by
  unfold vacuumCorrelation
  rw [word_eq]
  rfl

end UnifiedTheory.Clay.YangMills.ExternalOctober
