import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import UnifiedTheory.Audit.BoundaryPatchGaugeRecovery

/-!
# Global Discrete `SU(2)` Gauge-Field Reconstruction on an Arbitrary Connected Graph

Extends `BoundaryPatchGaugeRecovery.su2_simultaneous_conjugacy_from_traces` from a single
generating triad of loops to **global, site-by-site `SU(2)` lattice gauge-field recovery**
on an arbitrary graph `(V, E)` purely from boundary-anchored Wilson-loop half-traces:

1. **`vec_eq_of_basis_dots`**: If `(v₁, v₂, v₃)` is a basis of `ℝ³` (`det3 v₁ v₂ v₃ ≠ 0`)
   and `u, u' ∈ ℝ³` have identical inner products against `v₁, v₂, v₃`, then `u = u'`
   (proved directly via the explicit cross-product dual basis `c₁ = v₂ × v₃`, `c₂ = v₃ × v₁`,
   `c₃ = v₁ × v₂` and Cramer's identity `(det3 v₁ v₂ v₃) · w = ∑ (w · vᵢ) cᵢ`!).
2. **`su2_fourth_holonomy_locked_by_basis_traces`**: Once a single unit quaternion `g ∈ SU(2)`
   simultaneously conjugates a non-degenerate triad `(H₁, H₂, H₃) ↦ (H₁', H₂', H₃')`, EVERY
   other holonomy `H` whose 1-loop trace `H.a = H'.a` and 2-loop traces `(H · Hᵢ).a = (H' · Hᵢ').a`
   (`i = 1, 2, 3`) match MUST satisfy `qAd g H = H'`.
3. **`global_graph_su2_gauge_recovery`**: Given ANY graph with vertex type `V`, directed
   edge type `E` (`src, dst : E → V`), two `SU(2)` link connections `U, U' : E → QuatBlock`,
   and spanning-tree transports `P, P' : V → QuatBlock` (`∀ v, normSq = 1`) defining the
   fundamental cycle holonomies `cycleHol U P e = (P (src e)).mul (U e) |>.mul (P (dst e)).conj`:
   If three generating edges `e₁, e₂, e₃ : E` have non-degenerate cycle holonomies with
   matching 1-, 2-, and 3-loop half-traces, and EVERY edge `e : E` has matching 1-loop
   half-trace and 2-loop half-traces against `e₁, e₂, e₃`, then there exists a **global
   site-dependent `SU(2)` gauge transformation `G : V → QuatBlock`** (`∀ v, (G v).normSq = 1`)
   transforming the ENTIRE connection edge-by-edge:
   `∀ e : E, ((G (src e)).mul (U e)).mul (G (dst e)).conj = U' e`!

Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Audit.GlobalGraphGaugeRecovery

noncomputable section

open UnifiedTheory.Audit.BoundaryPatchQuantumGeometry
open UnifiedTheory.Audit.BoundaryPatchGaugeRecovery

/-! ## Part 1: Explicit 3D Cramer Identity & Arbitrary-Holonomy Locking -/

/-- Exact 3D vector Cramer identity:
`(det3 v₁ v₂ v₃) · w = (w · v₁)(v₂ × v₃) + (w · v₂)(v₃ × v₁) + (w · v₃)(v₁ × v₂)`?
Wait — careful with dual-basis identity!
The standard dual basis is `c₁ = v₂ × v₃`, `c₂ = v₃ × v₁`, `c₃ = v₁ × v₂`, which satisfies
`v_i · c_j = δ_{ij} · det3 v₁ v₂ v₃`. Therefore:
`(det3 v₁ v₂ v₃) · w = (w · c₁) v₁ + (w · c₂) v₂ + (w · c₃) v₃` AND ALSO (transposed):
`(det3 v₁ v₂ v₃) · w = (w · v₁) c₁ + (w · v₂) c₂ + (w · v₃) c₃`!
Let's verify both — the transposed identity directly determines `w` from `(w · v₁, w · v₂, w · v₃)`! -/
theorem vec3_cramer_dual_expansion (v₁ v₂ v₃ w : Vec3) :
    Vec3.smul (Vec3.det3 v₁ v₂ v₃) w =
      Vec3.add
        (Vec3.add
          (Vec3.smul (Vec3.dot w v₁) (Vec3.cross v₂ v₃))
          (Vec3.smul (Vec3.dot w v₂) (Vec3.cross v₃ v₁)))
        (Vec3.smul (Vec3.dot w v₃) (Vec3.cross v₁ v₂)) := by
  ext <;> simp only [Vec3.smul, Vec3.add, Vec3.det3, Vec3.dot, Vec3.cross] <;> ring

/-- If `(v₁, v₂, v₃)` is a basis of `ℝ³` (`det3 v₁ v₂ v₃ ≠ 0`) and `u, u' ∈ ℝ³` have
equal dot products against `v₁, v₂, v₃`, then `u = u'`. -/
theorem vec3_eq_of_basis_dots {v₁ v₂ v₃ u u' : Vec3}
    (hdet : Vec3.det3 v₁ v₂ v₃ ≠ 0)
    (h1 : Vec3.dot u v₁ = Vec3.dot u' v₁)
    (h2 : Vec3.dot u v₂ = Vec3.dot u' v₂)
    (h3 : Vec3.dot u v₃ = Vec3.dot u' v₃) :
    u = u' := by
  have heq : Vec3.smul (Vec3.det3 v₁ v₂ v₃) u = Vec3.smul (Vec3.det3 v₁ v₂ v₃) u' := by
    rw [vec3_cramer_dual_expansion v₁ v₂ v₃ u, vec3_cramer_dual_expansion v₁ v₂ v₃ u',
        h1, h2, h3]
  ext
  · exact mul_left_cancel₀ hdet (congrArg Vec3.x heq)
  · exact mul_left_cancel₀ hdet (congrArg Vec3.y heq)
  · exact mul_left_cancel₀ hdet (congrArg Vec3.z heq)

/-- **Arbitrary Fourth-Holonomy Locking Theorem**:
Suppose `g ∈ SU(2)` simultaneously conjugates a non-degenerate generating triad
`(H₁, H₂, H₃) ↦ (H₁', H₂', H₃')`. Then ANY fourth quaternion `H` with matching
1-loop trace `H.a = H'.a` and matching 2-loop traces `(H · Hᵢ).a = (H' · Hᵢ').a`
(`i = 1, 2, 3`) is AUTOMATICALLY conjugated by the SAME `g`: `qAd g H = H'`. -/
theorem su2_fourth_holonomy_locked_by_basis_traces
    {g H₁ H₂ H₃ H₁' H₂' H₃' H H' : QuatBlock}
    (hg : g.normSq = 1)
    (hdet' : Vec3.det3 (qVec H₁') (qVec H₂') (qVec H₃') ≠ 0)
    (hc1 : qAd g H₁ = H₁') (hc2 : qAd g H₂ = H₂') (hc3 : qAd g H₃ = H₃')
    (ha : H.a = H'.a)
    (ht1 : (H.mul H₁).a = (H'.mul H₁').a)
    (ht2 : (H.mul H₂).a = (H'.mul H₂').a)
    (ht3 : (H.mul H₃).a = (H'.mul H₃').a) :
    qAd g H = H' := by
  have h1a : H₁.a = H₁'.a := by
    rw [← hc1]
    exact (QuatBlock.gauge_conjugate_trace g H₁ hg).symm
  have h2a : H₂.a = H₂'.a := by
    rw [← hc2]
    exact (QuatBlock.gauge_conjugate_trace g H₂ hg).symm
  have h3a : H₃.a = H₃'.a := by
    rw [← hc3]
    exact (QuatBlock.gauge_conjugate_trace g H₃ hg).symm
  have hvec_ad : ∀ (Q Q' : QuatBlock), qAd g Q = Q' → qAdVec g (qVec Q) = qVec Q' := by
    intro Q Q' hq
    have hQ : Q = qOfScalarVec Q.a (qVec Q) := by ext <;> rfl
    rw [hQ, qAd_ofScalarVec g hg] at hq
    rw [← hq]
    ext <;> rfl
  have hv1 : qAdVec g (qVec H₁) = qVec H₁' := hvec_ad H₁ H₁' hc1
  have hv2 : qAdVec g (qVec H₂) = qVec H₂' := hvec_ad H₂ H₂' hc2
  have hv3 : qAdVec g (qVec H₃) = qVec H₃' := hvec_ad H₃ H₃' hc3
  have hdot_eq : ∀ (Hi Hi' : QuatBlock),
      Hi.a = Hi'.a → qAdVec g (qVec Hi) = qVec Hi' →
      (H.mul Hi).a = (H'.mul Hi').a →
      Vec3.dot (qAdVec g (qVec H)) (qVec Hi') = Vec3.dot (qVec H') (qVec Hi') := by
    intro Hi Hi' hia hvi hti
    have hsrc : Vec3.dot (qVec H) (qVec Hi) = Vec3.dot (qVec H') (qVec Hi') := by
      have hL := two_loop_trace_dot H Hi
      have hR := two_loop_trace_dot H' Hi'
      rw [ha, hia] at hL
      linarith
    calc
      Vec3.dot (qAdVec g (qVec H)) (qVec Hi')
        = Vec3.dot (qAdVec g (qVec H)) (qAdVec g (qVec Hi)) := by rw [hvi]
      _ = Vec3.dot (qVec H) (qVec Hi) := qAdVec_dot g hg _ _
      _ = Vec3.dot (qVec H') (qVec Hi') := hsrc
  have hd1 := hdot_eq H₁ H₁' h1a hv1 ht1
  have hd2 := hdot_eq H₂ H₂' h2a hv2 ht2
  have hd3 := hdot_eq H₃ H₃' h3a hv3 ht3
  have hv_eq : qAdVec g (qVec H) = qVec H' :=
    vec3_eq_of_basis_dots hdet' hd1 hd2 hd3
  have hH : H = qOfScalarVec H.a (qVec H) := by ext <;> rfl
  have hH' : H' = qOfScalarVec H'.a (qVec H') := by ext <;> rfl
  rw [hH, qAd_ofScalarVec g hg, ha, hv_eq, ← hH']

/-! ## Part 2: Global Site-by-Site `SU(2)` Gauge Recovery on Any Connected Graph -/

/-- Fundamental cycle holonomy of a directed edge `e` (`src e → dst e`) with respect to a
spanning-tree parallel transport `P : V → QuatBlock` from the basepoint `x₀`:
`cycleHol U P e = P(src e) · U(e) · P(dst e)⁻¹`. -/
def cycleHol {V E : Type*} (src dst : E → V) (U : E → QuatBlock) (P : V → QuatBlock) (e : E) :
    QuatBlock :=
  ((P (src e)).mul (U e)).mul (P (dst e)).conj

lemma quat_mul_one (q : QuatBlock) : q.mul ⟨1, 0, 0, 0⟩ = q := by
  ext <;> simp [QuatBlock.mul]

lemma quat_mul_conj_self (g : QuatBlock) (hg : g.normSq = 1) :
    g.mul g.conj = ⟨1, 0, 0, 0⟩ := by
  have h := quat_conj_mul_self g.conj (by rw [QuatBlock.normSq_conj, hg])
  have hc : g.conj.conj = g := by ext <;> simp [QuatBlock.conj]
  rwa [hc] at h

lemma quat_conj_mul (p q : QuatBlock) : (p.mul q).conj = q.conj.mul p.conj := by
  ext <;> simp [QuatBlock.mul, QuatBlock.conj] <;> ring

lemma quat_conj_conj (q : QuatBlock) : q.conj.conj = q := by
  ext <;> simp [QuatBlock.conj]

/-- **Global Graph `SU(2)` Gauge-Field Reconstruction Theorem**:
Let `(V, E, src, dst)` be ANY graph, `U, U' : E → QuatBlock` two `SU(2)` gauge connections,
and `P, P' : V → QuatBlock` spanning-tree transports (`∀ v, (P v).normSq = 1`,
`(P' v).normSq = 1`). Denote the fundamental cycle holonomies by
`H e := cycleHol src dst U P e` and `H' e := cycleHol src dst U' P' e`.

Suppose there exist three generating edges `e₁, e₂, e₃ : E` whose cycle holonomies have
linearly independent imaginary parts (`det3 (qVec (H e₁)) (qVec (H e₂)) (qVec (H e₃)) ≠ 0`),
equal norms on the triad, and matching 1-, 2-, and 3-loop half-traces, AND EVERY edge `e : E`
has matching 1-loop half-trace `(H e).a = (H' e).a` and matching 2-loop half-traces
`((H e).mul (H eᵢ)).a = ((H' e).mul (H' eᵢ)).a` (`i = 1, 2, 3`).

Then there exists a **GLOBAL site-dependent `SU(2)` gauge transformation**
`G : V → QuatBlock` (`∀ v, (G v).normSq = 1`) transforming `U` into `U'` on **EVERY**
directed edge `e : E`:
`((G (src e)).mul (U e)).mul (G (dst e)).conj = U' e`! -/
theorem global_graph_su2_gauge_recovery
    {V E : Type*} (src dst : E → V)
    (U U' : E → QuatBlock) (P P' : V → QuatBlock)
    (hP : ∀ v, (P v).normSq = 1) (hP' : ∀ v, (P' v).normSq = 1)
    (e₁ e₂ e₃ : E)
    (hdet : Vec3.det3 (qVec (cycleHol src dst U P e₁))
                      (qVec (cycleHol src dst U P e₂))
                      (qVec (cycleHol src dst U P e₃)) ≠ 0)
    (hn1 : (cycleHol src dst U P e₁).normSq = (cycleHol src dst U' P' e₁).normSq)
    (hn2 : (cycleHol src dst U P e₂).normSq = (cycleHol src dst U' P' e₂).normSq)
    (hn3 : (cycleHol src dst U P e₃).normSq = (cycleHol src dst U' P' e₃).normSq)
    (h12 : ((cycleHol src dst U P e₁).mul (cycleHol src dst U P e₂)).a =
           ((cycleHol src dst U' P' e₁).mul (cycleHol src dst U' P' e₂)).a)
    (h13 : ((cycleHol src dst U P e₁).mul (cycleHol src dst U P e₃)).a =
           ((cycleHol src dst U' P' e₁).mul (cycleHol src dst U' P' e₃)).a)
    (h23 : ((cycleHol src dst U P e₂).mul (cycleHol src dst U P e₃)).a =
           ((cycleHol src dst U' P' e₂).mul (cycleHol src dst U' P' e₃)).a)
    (h123 : ((cycleHol src dst U P e₁).mul ((cycleHol src dst U P e₂).mul
              (cycleHol src dst U P e₃))).a =
            ((cycleHol src dst U' P' e₁).mul ((cycleHol src dst U' P' e₂).mul
              (cycleHol src dst U' P' e₃))).a)
    (hall1 : ∀ e, (cycleHol src dst U P e).a = (cycleHol src dst U' P' e).a)
    (hall_e1 : ∀ e, ((cycleHol src dst U P e).mul (cycleHol src dst U P e₁)).a =
                    ((cycleHol src dst U' P' e).mul (cycleHol src dst U' P' e₁)).a)
    (hall_e2 : ∀ e, ((cycleHol src dst U P e).mul (cycleHol src dst U P e₂)).a =
                    ((cycleHol src dst U' P' e).mul (cycleHol src dst U' P' e₂)).a)
    (hall_e3 : ∀ e, ((cycleHol src dst U P e).mul (cycleHol src dst U P e₃)).a =
                    ((cycleHol src dst U' P' e).mul (cycleHol src dst U' P' e₃)).a) :
    ∃ G : V → QuatBlock, (∀ v, (G v).normSq = 1) ∧
      ∀ e : E, ((G (src e)).mul (U e)).mul (G (dst e)).conj = U' e := by
  let H := cycleHol src dst U P
  let H' := cycleHol src dst U' P'
  -- Step 1: Extract the basepoint intertwiner g ∈ SU(2) from the generating triad.
  obtain ⟨g, hg, hc1, hc2, hc3⟩ :=
    su2_simultaneous_conjugacy_from_traces (H e₁) (H e₂) (H e₃) (H' e₁) (H' e₂) (H' e₃)
      hdet hn1 hn2 hn3 (hall1 e₁) (hall1 e₂) (hall1 e₃) h12 h13 h23 h123
  -- The target triad is also non-degenerate because 1/2/3-loop traces determine det3.
  have hdet_eq := (gram_and_det_determined_by_traces
    (H e₁) (H e₂) (H e₃) (H' e₁) (H' e₂) (H' e₃)
    (hall1 e₁) (hall1 e₂) (hall1 e₃) h12 h13 h23 h123).2.2.2
  have hdet' : Vec3.det3 (qVec (H' e₁)) (qVec (H' e₂)) (qVec (H' e₃)) ≠ 0 := by
    rwa [← hdet_eq]
  -- Step 2: Lock EVERY fundamental cycle holonomy H e ↦ H' e under the SAME g.
  have hcycle : ∀ e : E, qAd g (H e) = H' e := fun e =>
    su2_fourth_holonomy_locked_by_basis_traces hg hdet' hc1 hc2 hc3
      (hall1 e) (hall_e1 e) (hall_e2 e) (hall_e3 e)
  -- Step 3: Pull back along the spanning-tree transports: G(v) = P'(v)⁻¹ · g · P(v).
  let G : V → QuatBlock := fun v => ((P' v).conj.mul g).mul (P v)
  have hGnorm : ∀ v, (G v).normSq = 1 := fun v => by
    dsimp only [G]
    rw [QuatBlock.normSq_mul, QuatBlock.normSq_mul, QuatBlock.normSq_conj, hP' v, hg, hP v]
    ring
  refine ⟨G, hGnorm, fun e => ?_⟩
  have he := hcycle e
  -- `he : (g · (P(src e) · U(e) · P(dst e)⁻¹)) · g⁻¹ = P'(src e) · U'(e) · P'(dst e)⁻¹`.
  -- Multiply on the left by P'(src e)⁻¹ and on the right by P'(dst e).
  have hleft := congrArg (fun q => ((P' (src e)).conj.mul q).mul (P' (dst e))) he
  dsimp only at hleft
  have hrhs : ((P' (src e)).conj.mul (H' e)).mul (P' (dst e)) = U' e := by
    dsimp only [H', cycleHol]
    rw [← quat_mul_assoc (P' (src e)).conj ((P' (src e)).mul (U' e)) (P' (dst e)).conj,
        ← quat_mul_assoc (P' (src e)).conj (P' (src e)) (U' e),
        quat_conj_mul_self (P' (src e)) (hP' (src e)), quat_one_mul,
        quat_mul_assoc (U' e) (P' (dst e)).conj (P' (dst e)),
        quat_conj_mul_self (P' (dst e)) (hP' (dst e)), quat_mul_one]
  have hlhs : ((P' (src e)).conj.mul (qAd g (H e))).mul (P' (dst e)) =
      ((G (src e)).mul (U e)).mul (G (dst e)).conj := by
    dsimp only [G, qAd, H, cycleHol]
    rw [quat_conj_mul, quat_conj_mul, quat_conj_conj]
    simp only [quat_mul_assoc]
  rw [hlhs, hrhs] at hleft
  exact hleft

end

end UnifiedTheory.Audit.GlobalGraphGaugeRecovery
