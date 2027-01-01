import SparseWilsonEnergy

/- Exact transport on a single periodic axis line. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalAxisLineTransport
open YM YM.Lattice YM.Wilson YM.RG
open ExternalSparseWilsonEnergy

section Algebra
variable {R K : Type*} [AddCommGroup R] [One R] [DecidableEq R] [Group K]

abbrev OnAxis (x : Four R) : Prop := x 1=0 ∧ x 2=0 ∧ x 3=0

def axisField (g : K) : Links R K := fun e => if e.2=0 ∧ OnAxis e.1 then g else 1

theorem horizontal_step (g : K) (x : Four R) (b : Bool) :
    axisField g (x+(⟨0,b⟩ : Step).vec,0)=axisField g (x,0) := by
  cases b <;> simp [axisField,OnAxis,Step.vec,Pi.add_apply,step]

theorem read_horizontal (g : K) (x : Four R) (b : Bool) :
    (⟨0,b⟩ : Step).read (axisField g) x=
      if b then (axisField g (x,0))⁻¹ else axisField g (x,0) := by
  cases b <;> simp [Step.read,Step.used,axisField,OnAxis,Pi.sub_apply,step]

theorem read_other (g : K) (x : Four R) (i : Axis) (hi : i ≠ 0) (b : Bool) :
    (⟨i,b⟩ : Step).read (axisField g) x=1 := by
  cases b <;> simp [Step.read,Step.used,axisField,hi]

theorem travel_horizontal_replicate (g : K) (b : Bool) (x : Four R) (m : ℕ) :
    travel (axisField g) x (List.replicate m (⟨0,b⟩ : Step))=
      (if b then (axisField g (x,0))⁻¹ else axisField g (x,0))^m := by
  induction m generalizing x with
  | zero => simp [travel]
  | succ m ih => rw [List.replicate_succ,travel,read_horizontal,ih,horizontal_step,pow_succ']

theorem travel_other_replicate (g : K) (i : Axis) (hi : i ≠ 0) (b : Bool) (x : Four R) (m : ℕ) :
    travel (axisField g) x (List.replicate m (⟨i,b⟩ : Step))=1 := by
  induction m generalizing x with
  | zero => simp [travel]
  | succ m ih => rw [List.replicate_succ,travel,read_other g x i hi b,ih,one_mul]

theorem travel_horizontal_straight (g : K) (x : Four R) (m : ℤ) :
    travel (axisField g) x (straight 0 m)=(axisField g (x,0))^m := by
  unfold straight
  rw [travel_horizontal_replicate]
  by_cases hm : m < 0
  · simp only [hm,decide_true,ite_true]
    have hn : m = -(m.natAbs : ℤ) := by omega
    conv_rhs => rw [hn,zpow_neg,zpow_natCast]
    rw [inv_pow]
  · simp only [hm,decide_false,Bool.false_eq_true,ite_false]
    have hn : m = (m.natAbs : ℤ) := by omega
    conv_rhs => rw [hn,zpow_natCast]

theorem travel_other_straight (g : K) (i : Axis) (hi : i ≠ 0) (x : Four R) (m : ℤ) :
    travel (axisField g) x (straight i m)=1 := by
  unfold straight
  exact travel_other_replicate g i hi _ x _

theorem travel_route (g : K) (x : Four R) (u v : Cover) :
    travel (axisField g) x (route u v 1)=(axisField g (x,0))^(v 0-u 0) := by
  have hl : allAxes (1 : Lattice.Order)=[0,1,2,3] := rfl
  unfold route axisRoute
  rw [hl]
  simp [travel_append,travel_horizontal_straight,travel_other_straight]

end Algebra

variable (G : Gauge) (n : Side)

def lineSite (t : Per n) : Site n := ![t,0,0,0]

def lineEdges : Finset (Edge (Site n)) := Finset.univ.image (fun t : Per n => (lineSite n t,0))

theorem lineEdges_mem (e : Edge (Site n)) : e ∈ lineEdges n ↔ e.2=0 ∧ OnAxis e.1 := by
  constructor
  · intro he
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp he
    simp [lineSite,OnAxis]
  · rintro ⟨h0,h1,h2,h3⟩
    apply Finset.mem_image.mpr
    refine ⟨e.1 0,Finset.mem_univ _,?_⟩
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [lineSite,h1,h2,h3]
    · exact h0.symm

theorem lineEdges_card : (lineEdges n).card=n.val := by
  have hi : Function.Injective (fun t : Per n => (lineSite n t,(0 : Axis))) := by
    intro t s h
    exact congrArg (fun e : Edge (Site n) => e.1 0) h
  rw [lineEdges,Finset.card_image_of_injective _ hi,Finset.card_univ]
  exact ZMod.card n.val

theorem line_linkBudget (g : G.El) : linkBudget G n (axisField g)=(n.val : ℝ)*G.chord g^2 := by
  have hv (e : Edge (Site n)) : G.chord (axisField g e)^2=
      if e ∈ lineEdges n then G.chord g^2 else 0 := by
    simp only [lineEdges_mem]
    unfold axisField
    split_ifs <;> simp
  unfold linkBudget siteBudget
  rw [← Fintype.sum_prod_type (fun e : Edge (Site n) => G.chord (axisField g e)^2)]
  simp_rw [hv]
  simp [lineEdges_card]

theorem line_energy_bound (g : G.El) : energy (axisField g : Config G n) ≤
    48*(n.val : ℝ)*G.chord g^2 := by
  have hh := energy_le_linkBudget G n (axisField g)
  rw [line_linkBudget] at hh
  simpa only [mul_assoc] using hh

end UnifiedTheory.Clay.YangMills.ExternalAxisLineTransport
