import MaxCappedAlignment

/- A finite-volume Wilson action bound by the sum of squared link chords.
It will be used for explicit sparse witnesses, not as a gauge-invariant
estimate on random fields. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalSparseWilsonEnergy
open YM YM.Lattice YM.Wilson YM.RG
open ExternalFrameAlignment ExternalCoarsePlaquetteGeometry

variable (G : Gauge) (n : Side)

def siteBudget (U : Config G n) (x : Site n) : ℝ := ∑ i : Axis, G.chord (U (x,i))^2

def linkBudget (U : Config G n) : ℝ := ∑ x : Site n, siteBudget G n U x

theorem link_le_siteBudget (U : Config G n) (x : Site n) (i : Axis) :
    G.chord (U (x,i))^2 ≤ siteBudget G n U x :=
  Finset.single_le_sum (f := fun j : Axis => G.chord (U (x,j))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem face_price_le_links (U : Config G n) (p : Face (Per n)) :
    G.price (faceValue U p) ≤ 2*(G.chord (U (p.1,p.2.val.1))^2+
      G.chord (U (p.1+step p.2.val.1,p.2.val.2))^2+
      G.chord (U (p.1+step p.2.val.2,p.2.val.1))^2+
      G.chord (U (p.1,p.2.val.2))^2) := by
  have hh := face_distance_squared G U (fun _ => 1) p
  have hi : faceValue (fun _ : Edge (Site n) => (1 : G.El)) p=1 := by simp [face_product]
  simp only [hi,faceError,distance,inv_one,mul_one] at hh
  rw [G.chord_price] at hh
  linarith

theorem face_price_le_sites (U : Config G n) (p : Face (Per n)) :
    G.price (faceValue U p) ≤ 2*(2*siteBudget G n U p.1+
      siteBudget G n U (p.1+step p.2.val.1)+siteBudget G n U (p.1+step p.2.val.2)) := by
  have h1 := link_le_siteBudget G n U p.1 p.2.val.1
  have h2 := link_le_siteBudget G n U (p.1+step p.2.val.1) p.2.val.2
  have h3 := link_le_siteBudget G n U (p.1+step p.2.val.2) p.2.val.1
  have h4 := link_le_siteBudget G n U p.1 p.2.val.2
  have hh := face_price_le_links G n U p
  linarith

theorem siteBudget_sum_shift (U : Config G n) (y : Site n) :
    (∑ x : Site n, siteBudget G n U (x+y))=linkBudget G n U :=
  Equiv.sum_comp (Equiv.addRight y) (siteBudget G n U)

theorem face_axis_sum_le (U : Config G n) (q : PlaqAxes) :
    (∑ x : Site n, G.price (faceValue U (x,q))) ≤ 8*linkBudget G n U := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun (x : Site n) _ =>
    face_price_le_sites G n U (x,q))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,siteBudget_sum_shift] at hh
  change (∑ x : Site n, G.price (faceValue U (x,q))) ≤
    2*(2*linkBudget G n U+linkBudget G n U+linkBudget G n U) at hh
  linarith

theorem energy_le_linkBudget (U : Config G n) : energy U ≤ 48*linkBudget G n U := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun (q : PlaqAxes) _ => face_axis_sum_le G n U q)
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card PlaqAxes=6 from by decide,nsmul_eq_mul] at hh
  change (∑ p : Face (Per n), G.price (faceValue U p)) ≤ _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  norm_num at hh
  linarith

end UnifiedTheory.Clay.YangMills.ExternalSparseWilsonEnergy
