import WilsonNativePaths

/-!
Read the links of a slab in its own coordinates. Time is the last axis
in the upstream site, and the first coordinate on the stack. Under
reflection the temporal bond starts one tick earlier and is inverted.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

open YM YM.Lattice
open scoped Fin.NatCast
variable (n : Side)

theorem site_next (i : Fin n.val) (x : TripleSite n n n) :
    nativeTimeSites n (i+1,x) = nativeTimeSites n (i,x) + step timeAxis :=
  rect_time_last n 0 (i,x)

theorem site_shift (i : Fin n.val) (x : TripleSite n n n) (d : ℕ) :
    nativeTimeSites n (i,x) + d • step timeAxis = nativeTimeSites n (i+d,x) := by
  induction d with
  | zero => simp
  | succ d ih => rw [succ_nsmul, ← add_assoc, ih, Nat.cast_succ, ← add_assoc, site_next]

theorem site_prev (i : Fin n.val) (x : TripleSite n n n) :
    nativeTimeSites n (i,x) - step timeAxis = nativeTimeSites n (i-1,x) := by
  rw [sub_eq_iff_eq_add, ← site_next, sub_add_cancel]

theorem site_reflect (i : Fin n.val) (x : TripleSite n n n) :
    affine (Signed.mirror timeAxis) 0 (nativeTimeSites n (i,x)) = nativeTimeSites n (-i,x) := by
  rw [affine, add_zero]
  funext j
  fin_cases j
  · rfl
  · rfl
  · rfl
  · change -(nativeTimeSites n (i,x) timeAxis) = nativeTimeSites n (-i,x) timeAxis
    rw [nativeTimeSites_time, nativeTimeSites_time]
    exact (map_neg (ZMod.finEquiv n.val) i).symm

theorem mirror_step (j : Fin 3) :
    (posDir (turnAxes j.succ)).rotate (Signed.mirror timeAxis) =
      posDir (turnAxes j.succ) := by fin_cases j <;> rfl

variable (G : YM.Gauge) (k : ℕ)

def decodeAt (z : List (NativeStep G k n)) (e : (Fin n.val × TripleSite n n n) × Axis) :
    G.El :=
  match z[e.1.1.val]? with
  | none => 1
  | some b => Fin.cases (fieldValue G k b.2.2 e.1.2)
      (fun j => fieldValue G k b.1 (e.1.2,j)) e.2

def decode (z : List (NativeStep G k n)) : SiteField G n :=
  decodeAt n G k z ∘ (nativeIndex n).symm

theorem decode_edge (z : List (NativeStep G k n)) (t : Fin n.val)
    (x : TripleSite n n n) (j : Axis) :
    decode n G k z (nativeTimeSites n (t,x),turnAxes j) = decodeAt n G k z ((t,x),j) := by
  change decodeAt n G k z ((nativeIndex n).symm (nativeIndex n ((t,x),j))) = _
  rw [Equiv.symm_apply_apply]

theorem config_edge (X : Fin n.val → NativeState G k n) (g : Fin n.val → NativeBond G k n)
    (t : Fin n.val) (x : TripleSite n n n) (j : Axis) :
    nativeConfig G k n X g (nativeTimeSites n (t,x),turnAxes j) =
      sliceField G k X g ((t,x),j) := by
  change sliceField G k X g ((nativeIndex n).symm (nativeIndex n ((t,x),j))) = _
  rw [Equiv.symm_apply_apply]

def intervalSites (w : ℕ) : Set (Site n) :=
  {x | ∃ i : ℕ, i < w ∧ x timeAxis = (i : Per n)}

theorem cast_time (i : ℕ) : ZMod.finEquiv n.val (i : Fin n.val) = (i : Per n) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.cast_succ, map_add, map_one, ih, Nat.cast_succ]

theorem interval_index (w : ℕ) (hw : w ≤ n.val) (t : Fin n.val) (x : TripleSite n n n)
    (h : nativeTimeSites n (t,x) ∈ intervalSites n w) : t.val < w := by
  obtain ⟨i,hi,he⟩ := h
  rw [nativeTimeSites_time, ← cast_time] at he
  have ht : t = (i : Fin n.val) := (ZMod.finEquiv n.val).injective he
  rw [ht, Fin.val_natCast, Nat.mod_eq_of_lt (hi.trans_le hw)]
  exact hi

theorem interval_agrees {U V : SiteField G n} {w : ℕ} (hw : w ≤ n.val)
    (he : ∀ t : Fin n.val, t.val < w → ∀ (x : TripleSite n n n) (j : Axis),
      U (nativeTimeSites n (t,x),turnAxes j) = V (nativeTimeSites n (t,x),turnAxes j)) :
    Agrees (intervalSites n w) U V := by
  intro e ha _
  obtain ⟨⟨⟨t,x⟩,j⟩,rfl⟩ := (nativeIndex n).surjective e
  exact he t (interval_index n w hw t x ha) x j

variable (X : Fin n.val → NativeState G k n) (g : Fin n.val → NativeBond G k n)

theorem read_forward_step (z : List (NativeStep G k n)) (t u : Fin n.val)
    (h : z[t.val]? = some (X u,X (u+1),g u)) (x : TripleSite n n n) (j : Axis) :
    decode n G k z (nativeTimeSites n (t,x),turnAxes j) =
      nativeConfig G k n X g (nativeTimeSites n (u,x),turnAxes j) := by
  rw [decode_edge, config_edge]
  induction j using Fin.cases with
  | zero => simp only [decodeAt, h, Fin.cases_zero, slice_temporal]
  | succ j => simp only [decodeAt, h, Fin.cases_succ, slice_spatial]

theorem read_reflected_step (z : List (NativeStep G k n)) (t : Fin n.val) (d : ℕ)
    (h : z[t.val]? = some (X ((d : Fin n.val)-t), X ((d : Fin n.val)-t-1),
      inverseField G k (g ((d : Fin n.val)-t-1)))) (x : TripleSite n n n) (j : Axis) :
    decode n G k z (nativeTimeSites n (t,x),turnAxes j) =
      pull (Signed.mirror timeAxis) 0 (Lattice.translate (d • step timeAxis)
        (nativeConfig G k n X g)) (nativeTimeSites n (t,x),turnAxes j) := by
  rw [decode_edge, pull]
  dsimp only
  rw [site_reflect]
  induction j using Fin.cases with
  | zero =>
    rw [show (posDir (turnAxes 0)).rotate (Signed.mirror timeAxis) = negDir (turnAxes 0) from rfl,
      Step.neg_read, Lattice.translate]
    dsimp only
    rw [show nativeTimeSites n (-t,x) - step (turnAxes 0) =
        nativeTimeSites n (-t-1,x) from site_prev n (-t) x, site_shift, config_edge]
    simp only [decodeAt, h, Fin.cases_zero, slice_temporal, fieldValue_inverse,
      show -t-1+d = (d:Fin n.val)-t-1 by abel]
  | succ j =>
    rw [mirror_step, Step.pos_read, Lattice.translate]
    dsimp only
    rw [site_shift, config_edge]
    simp only [decodeAt, h, Fin.cases_succ, slice_spatial, show -t+d = (d:Fin n.val)-t by abel]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
