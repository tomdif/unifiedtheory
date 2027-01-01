import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! Finite-regulator algebraic and norm estimates for the lower graph of the
two-orbital curvature probe. The operator `B` denotes the whole scaled detector
block. The spectral variational inequality is an explicit hypothesis. -/

set_option autoImplicit false

namespace UnifiedTheory.Audit.LiveVacuumCurvatureGraph

section Algebra

variable {R : Type*} [Ring R]

def graph (C X : R) : R := C * (X - 1)

def graphMap (C B X : R) : R :=
  C * B * C - C * (1 + B) * C * X + C^2 * X^2

theorem lower_block (A C X : R) (hAC : A*C = 1) :
    A * graph C X + 1 = X := by
  simp [graph, ← mul_assoc, hAC]

/-- The upper-right graph residual multiplied on the left by the inverse
of the spatial operator is exactly the fixed-point residual. -/
theorem graph_residual (A C B X : R) (hAC : A*C = 1) (hCA : C*A = 1) :
    C * ((A^2+B) * graph C X + A - graph C X * (A * graph C X + 1))
      = X - graphMap C B X := by
  rw [lower_block A C X hAC]
  calc
    _ = (C*A) * (A * graph C X + 1) + C*B*graph C X - C*graph C X*X := by
      noncomm_ring
    _ = X + C*B*graph C X - C*graph C X*X := by
      rw [hCA, one_mul, lower_block A C X hAC]
    _ = _ := by unfold graphMap graph; noncomm_ring

/-- The two-orbital invariant-graph equation and the nonlinear fixed-point
equation are equivalent, without commutation of the detector and spatial operator. -/
theorem invariant_graph_iff (A C B X : R) (hAC : A*C = 1) (hCA : C*A = 1) :
    ((A^2+B) * graph C X + A = graph C X * (A * graph C X + 1))
      ↔ X = graphMap C B X := by
  have h := graph_residual A C B X hAC hCA
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at h
    exact sub_eq_zero.mp h.symm
  · intro he
    have hz : C * ((A^2+B) * graph C X + A - graph C X * (A * graph C X + 1)) = 0 :=
      h.trans (sub_eq_zero.mpr he)
    have hh := congrArg (fun z : R => A*z) hz
    simpa only [← mul_assoc, hAC, one_mul, mul_zero, sub_eq_zero] using hh

end Algebra

section Norm

variable {R : Type*} [NormedRing R]

/-- The square term is Lipschitz on a ball even in a noncommutative ring. -/
theorem square_difference (X Y : R) (r : ℝ) (hx : ‖X‖ ≤ r) (hy : ‖Y‖ ≤ r) :
    ‖X^2-Y^2‖ ≤ 2*r*‖X-Y‖ := by
  have he : X^2-Y^2 = X*(X-Y)+(X-Y)*Y := by noncomm_ring
  rw [he]
  calc
    _ ≤ ‖X*(X-Y)‖ + ‖(X-Y)*Y‖ := norm_add_le _ _
    _ ≤ ‖X‖*‖X-Y‖ + ‖X-Y‖*‖Y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ r*‖X-Y‖ + ‖X-Y‖*r :=
      add_le_add (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    _ = _ := by ring

/-- Explicit contraction coefficient for the graph iteration. -/
theorem graphMap_lipschitz (C B X Y : R) (r : ℝ) (hx : ‖X‖ ≤ r) (hy : ‖Y‖ ≤ r) :
    ‖graphMap C B X - graphMap C B Y‖ ≤
      (‖C*(1+B)*C‖ + 2*‖C^2‖*r)*‖X-Y‖ := by
  have he : graphMap C B X - graphMap C B Y =
        -(C*(1+B)*C*(X-Y)) + C^2*(X^2-Y^2) := by
    unfold graphMap
    noncomm_ring
  rw [he]
  calc
    _ ≤ ‖-(C*(1+B)*C*(X-Y))‖ + ‖C^2*(X^2-Y^2)‖ := norm_add_le _ _
    _ ≤ ‖C*(1+B)*C‖*‖X-Y‖ + ‖C^2‖*‖X^2-Y^2‖ := by
      rw [norm_neg]
      exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ‖C*(1+B)*C‖*‖X-Y‖ + ‖C^2‖*(2*r*‖X-Y‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (square_difference X Y r hx hy) (norm_nonneg _))
    _ = _ := by ring

theorem small_solution_unique (C B X Y : R) (r : ℝ) (hx : ‖X‖ ≤ r) (hy : ‖Y‖ ≤ r)
    (hX : X = graphMap C B X) (hY : Y = graphMap C B Y)
    (hq : ‖C*(1+B)*C‖ + 2*‖C^2‖*r < 1) : X = Y := by
  have hd := graphMap_lipschitz C B X Y r hx hy
  rw [← hX, ← hY] at hd
  by_contra h
  have hpos : 0 < ‖X-Y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  exact (not_lt_of_ge hd) (by simpa using mul_lt_mul_of_pos_right hq hpos)

/-- Sufficient numerical bounds on a complete normed ring give existence as
well as uniqueness inside the stated ball. No spectral assertion is assumed. -/
theorem existsUnique_small_solution [CompleteSpace R] (C B : R) (r : ℝ) (hr : 0 ≤ r)
    (hq : ‖C*(1+B)*C‖ + 2*‖C^2‖*r < 1)
    (hball : ‖C*B*C‖ + (‖C*(1+B)*C‖ + 2*‖C^2‖*r)*r ≤ r) :
    ∃! X : R, ‖X‖ ≤ r ∧ X = graphMap C B X := by
  let s := Metric.closedBall (0 : R) r
  let k : NNReal := ⟨‖C*(1+B)*C‖ + 2*‖C^2‖*r, by positivity⟩
  have hmem (x : R) : x ∈ s ↔ ‖x‖ ≤ r := by simp [s, Metric.mem_closedBall]
  have hzero : (0 : R) ∈ s := (hmem 0).mpr (by simpa using hr)
  have hk : k < 1 := by exact_mod_cast hq
  have hmap : Set.MapsTo (graphMap C B) s s := by
    intro x hx
    apply (hmem _).mpr
    have h := graphMap_lipschitz C B x 0 r ((hmem x).mp hx) ((hmem _).mp hzero)
    have h0 : graphMap C B 0 = C*B*C := by simp [graphMap]
    rw [h0, sub_zero] at h
    calc
      ‖graphMap C B x‖ ≤ ‖graphMap C B x - C*B*C‖ + ‖C*B*C‖ := norm_le_norm_sub_add _ _
      _ ≤ ↑k*‖x‖ + ‖C*B*C‖ := add_le_add h le_rfl
      _ ≤ ↑k*r + ‖C*B*C‖ := add_le_add (mul_le_mul_of_nonneg_left ((hmem x).mp hx) k.property) le_rfl
      _ = ‖C*B*C‖ + ↑k*r := add_comm _ _
      _ ≤ r := hball
  have hf : ContractingWith k (hmap.restrict (graphMap C B) s s) := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (graphMap C B x.val) (graphMap C B y.val) ≤ ↑k * dist x.val y.val
    simpa only [dist_eq_norm] using graphMap_lipschitz C B x.val y.val r
      ((hmem _).mp x.property) ((hmem _).mp y.property)
  obtain ⟨x, hx, hfx, _⟩ := hf.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hmap hzero (edist_ne_top _ _)
  refine ⟨x, ⟨(hmem x).mp hx, hfx.symm⟩, ?_⟩
  intro y hy
  exact small_solution_unique C B y x r hy.1 ((hmem _).mp hx) hy.2 hfx.symm hq

end Norm

section Gap

/-- Abstract particle-hole angle bound. The positive gap is the gap after
the diagonal part of the detector has been accounted for. -/
theorem angle_bound (g h t : ℝ) (hg : 0 < g) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hvar : g*t-2*h*Real.sqrt t ≤ 0) : t ≤ 4*h^2/g^2 := by
  have hsq := Real.sq_sqrt ht
  have hf : (g*Real.sqrt t-2*h)*Real.sqrt t ≤ 0 := calc
    _ = g*(Real.sqrt t)^2-2*h*Real.sqrt t := by ring
    _ ≤ 0 := by simpa only [hsq] using hvar
  have hs : Real.sqrt t ≤ 2*h/g := by
    apply (le_div_iff₀ hg).2
    by_cases hz : Real.sqrt t = 0
    · rw [hz, zero_mul]
      positivity
    · have hp := lt_of_le_of_ne (Real.sqrt_nonneg t) (Ne.symm hz)
      have hn : g*Real.sqrt t-2*h ≤ 0 := le_of_not_gt (fun h => (not_lt_of_ge hf) (mul_pos h hp))
      linarith
  calc
    t = (Real.sqrt t)^2 := hsq.symm
    _ ≤ (2*h/g)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg t) hs 2
    _ = _ := by ring

/-- Completing the square bounds the signed energy loss. -/
theorem energy_loss (g h t e : ℝ) (hg : 0 < g) (ht : 0 ≤ t)
    (hvar : g*t-2*h*Real.sqrt t ≤ e) : -e ≤ h^2/g := by
  have hs := Real.sq_sqrt ht
  have hi : (g*t-2*h*Real.sqrt t)*g+h^2 = (g*Real.sqrt t-h)^2 := by
    calc
      _ = g^2*t-2*g*h*Real.sqrt t+h^2 := by ring
      _ = g^2*(Real.sqrt t)^2-2*g*h*Real.sqrt t+h^2 := by rw [hs]
      _ = _ := by ring
  have hn := sq_nonneg (g*Real.sqrt t-h)
  rw [← hi] at hn
  apply (le_div_iff₀ hg).2
  linarith [mul_le_mul_of_nonneg_right hvar hg.le]

/-- The product of squared cosines used for a filled Slater overlap loses no
more than the sum of the individual squared sines. -/
theorem slater_product_loss (s : List ℝ) (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) :
    let overlap := (s.map (fun x => 1-x)).prod
    0 ≤ overlap ∧ overlap ≤ 1 ∧ 1-overlap ≤ s.sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have ha := hs a (List.mem_cons_self ..)
    have htail : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1 := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    obtain ⟨hp, hu, hl⟩ := ih htail
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨mul_nonneg (sub_nonneg.mpr ha.2) hp, ?_, ?_⟩
    · calc
        _ ≤ 1 * (s.map (fun x => 1-x)).prod :=
          mul_le_mul_of_nonneg_right (by linarith [ha.1]) hp
        _ ≤ 1 := by simpa only [one_mul] using hu
    · nlinarith only [hl, mul_nonneg ha.1 (sub_nonneg.mpr hu)]

end Gap

end UnifiedTheory.Audit.LiveVacuumCurvatureGraph
