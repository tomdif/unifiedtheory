import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import UnifiedTheory.Audit.BoundaryPatchQuantumGeometry

/-!
# Exact Non-Abelian SU(2) Gauge Recovery from Loop Traces and Discrete Stealth DtN Nonuniqueness

Closes both halves of the boundary-patch inverse problem connecting
`LOCAL_QUANTUM_GEOMETRY.md` with OpenAI/math **Family 365** (*Metric and gauge recovery
from one boundary patch* & `Conductivity.lean`):

1. **Positive Non-Abelian `SU(2)` Simultaneous Conjugacy Theorem**:
   - Proves exact algebraic identities expressing the 3D Gram matrix `⟨vᵢ, vⱼ⟩` and signed
     triple product `det(v₁, v₂, v₃)` of imaginary quaternion parts purely from 1-, 2-,
     and 3-loop half-traces (`tr₂(Hᵢ)`, `tr₂(Hᵢ Hⱼ)`, `tr₂(H₁ H₂ H₃)`).
   - Proves full constructive surjectivity of the Spin(3) = `SU(2) → SO(3)` adjoint map
     onto every right-handed orthonormal triad in `ℝ³` via Euler quaternions `q_z · q_y · q_x`.
   - Proves **`su2_simultaneous_conjugacy_from_traces`**: if two triples of `SU(2)`
     holonomies `(H₁, H₂, H₃)` and `(H₁', H₂', H₃')` have linearly independent imaginary
     parts (`det(v₁, v₂, v₃) ≠ 0`), equal norms, and identical 1-, 2-, and 3-loop
     half-traces, then there exists a single unit quaternion `g ∈ SU(2)` conjugating
     ALL THREE holonomies simultaneously (`g Hᵢ g⁻¹ = Hᵢ'`), unique up to the exact `ℤ₂`
     center `g ↦ ±g`!
2. **Explicit Discrete "Stealth" Conductivity Counterexample (Discrete Family 365)**:
   - On a 4-node network (3 boundary nodes `{0,1,2}` + 1 interior node `3`) with exact
     `3 × 3` Schur-complement Dirichlet-to-Neumann (DtN) operator `Λ(y, d)`, proves:
     (a) **Unique recovery on the pure-star subclass (`d = 0`)** via explicit algebraic
         inversion `y₀ = C₀₁ + C₀₂ + C₀₁ C₀₂ / C₁₂`.
     (b) **Continuous 1-parameter stealth nonuniqueness on strictly positive networks**:
         for all `t ∈ (0, 3)`, `((3t, 3t, 3t), (3 - t, 3 - t, 3 - t))` has strictly
         positive interior and boundary conductances yet produces the **identical**
         `3 × 3` boundary DtN matrix!
     (c) Direct instantiation of `BoundaryPatchQuantumGeometry.regularity_strictly_necessary`.

Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Audit.BoundaryPatchGaugeRecovery

noncomputable section

open UnifiedTheory.Audit.BoundaryPatchQuantumGeometry

/-! ## Part 1: 3D Vector Algebra and Quaternion Adjoint Action -/

/-- A 3D real vector representing the imaginary (`i σ`) part of an `SU(2)` / quaternion block. -/
@[ext]
structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ

namespace Vec3

def dot (u v : Vec3) : ℝ := u.x * v.x + u.y * v.y + u.z * v.z

def normSq (u : Vec3) : ℝ := dot u u

def cross (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

def det3 (u v w : Vec3) : ℝ := dot u (cross v w)

def add (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

def sub (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

def smul (c : ℝ) (u : Vec3) : Vec3 := ⟨c * u.x, c * u.y, c * u.z⟩

def e1 : Vec3 := ⟨1, 0, 0⟩
def e2 : Vec3 := ⟨0, 1, 0⟩
def e3 : Vec3 := ⟨0, 0, 1⟩

theorem dot_comm (u v : Vec3) : dot u v = dot v u := by unfold dot; ring

theorem normSq_nonneg (u : Vec3) : 0 ≤ normSq u := by
  unfold normSq dot
  nlinarith [sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]

theorem dot_add_left (u v w : Vec3) : dot (add u v) w = dot u w + dot v w := by
  unfold dot add; ring

theorem dot_add_right (u v w : Vec3) : dot u (add v w) = dot u v + dot u w := by
  unfold dot add; ring

theorem dot_smul_left (c : ℝ) (u v : Vec3) : dot (smul c u) v = c * dot u v := by
  unfold dot smul; ring

theorem dot_smul_right (c : ℝ) (u v : Vec3) : dot u (smul c v) = c * dot u v := by
  unfold dot smul; ring

theorem dot_sub_left (u v w : Vec3) : dot (sub u v) w = dot u w - dot v w := by
  unfold dot sub; ring

theorem dot_sub_right (u v w : Vec3) : dot u (sub v w) = dot u v - dot u w := by
  unfold dot sub; ring

theorem normSq_cross (u v : Vec3) :
    normSq (cross u v) = normSq u * normSq v - (dot u v) ^ 2 := by
  unfold normSq cross dot; ring

theorem dot_cross_self_left (u v : Vec3) : dot u (cross u v) = 0 := by
  unfold dot cross; ring

theorem dot_cross_self_right (u v : Vec3) : dot v (cross u v) = 0 := by
  unfold dot cross; ring

theorem std_expand (v : Vec3) :
    v = add (add (smul v.x e1) (smul v.y e2)) (smul v.z e3) := by
  ext <;> simp [add, smul, e1, e2, e3]

/-- Standard right-handed orthonormal triad in `ℝ³`. -/
structure OrthonormalTriad where
  u1 : Vec3
  u2 : Vec3
  u3 : Vec3
  n1 : normSq u1 = 1
  n2 : normSq u2 = 1
  n3 : normSq u3 = 1
  o12 : dot u1 u2 = 0
  o13 : dot u1 u3 = 0
  o23 : dot u2 u3 = 0
  orient : cross u1 u2 = u3

end Vec3

/-! ## Part 2: Loop Half-Traces Determine 3D Gram Matrix and Orientation -/

def qVec (q : QuatBlock) : Vec3 := ⟨q.x, q.y, q.z⟩

def qOfScalarVec (a : ℝ) (v : Vec3) : QuatBlock := ⟨a, v.x, v.y, v.z⟩

def qPure (v : Vec3) : QuatBlock := ⟨0, v.x, v.y, v.z⟩

def qAd (g q : QuatBlock) : QuatBlock := (g.mul q).mul g.conj

def qAdVec (g : QuatBlock) (v : Vec3) : Vec3 := qVec (qAd g (qPure v))

theorem quat_mul_assoc (p q r : QuatBlock) : (p.mul q).mul r = p.mul (q.mul r) := by
  ext <;> simp only [QuatBlock.mul] <;> ring

theorem quat_conj_mul_self (g : QuatBlock) (hg : g.normSq = 1) :
    g.conj.mul g = ⟨1, 0, 0, 0⟩ := by
  ext <;> simp only [QuatBlock.mul, QuatBlock.conj] <;> unfold QuatBlock.normSq at hg
  · linarith
  · ring
  · ring
  · ring

theorem quat_one_mul (q : QuatBlock) : (⟨1, 0, 0, 0⟩ : QuatBlock).mul q = q := by
  ext <;> simp [QuatBlock.mul]

/-- Exact 2-loop half-trace identity: `tr₂(p q) = p.a q.a - ⟨qVec p, qVec q⟩`. -/
theorem two_loop_trace_dot (p q : QuatBlock) :
    (p.mul q).a = p.a * q.a - Vec3.dot (qVec p) (qVec q) := by
  unfold QuatBlock.mul qVec Vec3.dot
  ring

/-- Exact 3-loop half-trace identity:
`tr₂(p q r) = p.a q.a r.a - p.a ⟨v_q, v_r⟩ - q.a ⟨v_p, v_r⟩ - r.a ⟨v_p, v_q⟩ - det(v_p, v_q, v_r)`. -/
theorem three_loop_trace_det (p q r : QuatBlock) :
    (p.mul (q.mul r)).a =
      p.a * q.a * r.a - p.a * Vec3.dot (qVec q) (qVec r) - q.a * Vec3.dot (qVec p) (qVec r) -
        r.a * Vec3.dot (qVec p) (qVec q) - Vec3.det3 (qVec p) (qVec q) (qVec r) := by
  unfold QuatBlock.mul qVec Vec3.det3 Vec3.dot Vec3.cross
  ring

/-- Therefore 1- and 2-loop half-traces uniquely determine every Gram inner product,
and 1-, 2-, and 3-loop half-traces uniquely determine the signed triple product! -/
theorem gram_and_det_determined_by_traces
    (p q r p' q' r' : QuatBlock)
    (h1p : p.a = p'.a) (h1q : q.a = q'.a) (h1r : r.a = r'.a)
    (h2pq : (p.mul q).a = (p'.mul q').a)
    (h2pr : (p.mul r).a = (p'.mul r').a)
    (h2qr : (q.mul r).a = (q'.mul r').a)
    (h3 : (p.mul (q.mul r)).a = (p'.mul (q'.mul r')).a) :
    Vec3.dot (qVec p) (qVec q) = Vec3.dot (qVec p') (qVec q') ∧
    Vec3.dot (qVec p) (qVec r) = Vec3.dot (qVec p') (qVec r') ∧
    Vec3.dot (qVec q) (qVec r) = Vec3.dot (qVec q') (qVec r') ∧
    Vec3.det3 (qVec p) (qVec q) (qVec r) = Vec3.det3 (qVec p') (qVec q') (qVec r') := by
  have hpq : Vec3.dot (qVec p) (qVec q) = Vec3.dot (qVec p') (qVec q') := by
    have ha := two_loop_trace_dot p q
    have hb := two_loop_trace_dot p' q'
    rw [h1p, h1q] at ha
    linarith
  have hpr : Vec3.dot (qVec p) (qVec r) = Vec3.dot (qVec p') (qVec r') := by
    have ha := two_loop_trace_dot p r
    have hb := two_loop_trace_dot p' r'
    rw [h1p, h1r] at ha
    linarith
  have hqr : Vec3.dot (qVec q) (qVec r) = Vec3.dot (qVec q') (qVec r') := by
    have ha := two_loop_trace_dot q r
    have hb := two_loop_trace_dot q' r'
    rw [h1q, h1r] at ha
    linarith
  have hdet : Vec3.det3 (qVec p) (qVec q) (qVec r) = Vec3.det3 (qVec p') (qVec q') (qVec r') := by
    have ha := three_loop_trace_det p q r
    have hb := three_loop_trace_det p' q' r'
    rw [h1p, h1q, h1r, hpq, hpr, hqr] at ha
    linarith
  exact ⟨hpq, hpr, hqr, hdet⟩

/-- Basic algebraic properties of `qAd` and `qAdVec`. -/
theorem qAd_ofScalarVec (g : QuatBlock) (hg : g.normSq = 1) (a : ℝ) (v : Vec3) :
    qAd g (qOfScalarVec a v) = qOfScalarVec a (qAdVec g v) := by
  ext <;> simp only [qAd, qAdVec, qOfScalarVec, qPure, qVec, QuatBlock.mul, QuatBlock.conj] <;>
    unfold QuatBlock.normSq at hg
  · linear_combination a * hg
  · ring
  · ring
  · ring

theorem qAd_mul_hom (g p q : QuatBlock) (hg : g.normSq = 1) :
    qAd g (p.mul q) = (qAd g p).mul (qAd g q) := by
  unfold qAd
  calc
    (g.mul (p.mul q)).mul g.conj
      = ((g.mul p).mul q).mul g.conj := by rw [← quat_mul_assoc g p q]
    _ = ((g.mul p).mul ((⟨1, 0, 0, 0⟩ : QuatBlock).mul q)).mul g.conj := by
          rw [quat_one_mul]
    _ = ((g.mul p).mul ((g.conj.mul g).mul q)).mul g.conj := by
          rw [quat_conj_mul_self g hg]
    _ = (((g.mul p).mul g.conj).mul (g.mul q)).mul g.conj := by
          rw [quat_mul_assoc g.conj g q, ← quat_mul_assoc (g.mul p) g.conj (g.mul q)]
    _ = ((g.mul p).mul g.conj).mul ((g.mul q).mul g.conj) := by
          rw [quat_mul_assoc]

theorem qAdVec_comp (g₁ g₂ : QuatBlock) (v : Vec3) :
    qAdVec (g₁.mul g₂) v = qAdVec g₁ (qAdVec g₂ v) := by
  ext <;> simp only [qAdVec, qAd, qPure, qVec, QuatBlock.mul, QuatBlock.conj] <;> ring

theorem qAdVec_conj_cancel (g : QuatBlock) (hg : g.normSq = 1) (v : Vec3) :
    qAdVec g.conj (qAdVec g v) = v := by
  rw [← qAdVec_comp, quat_conj_mul_self g hg]
  ext <;> simp [qAdVec, qAd, qPure, qVec, QuatBlock.mul, QuatBlock.conj]

theorem qAdVec_add (g : QuatBlock) (u v : Vec3) :
    qAdVec g (Vec3.add u v) = Vec3.add (qAdVec g u) (qAdVec g v) := by
  ext <;> simp only [qAdVec, qAd, qPure, qVec, QuatBlock.mul, QuatBlock.conj, Vec3.add] <;> ring

theorem qAdVec_smul (g : QuatBlock) (c : ℝ) (u : Vec3) :
    qAdVec g (Vec3.smul c u) = Vec3.smul c (qAdVec g u) := by
  ext <;> simp only [qAdVec, qAd, qPure, qVec, QuatBlock.mul, QuatBlock.conj, Vec3.smul] <;> ring

theorem qAdVec_dot (g : QuatBlock) (hg : g.normSq = 1) (u v : Vec3) :
    Vec3.dot (qAdVec g u) (qAdVec g v) = Vec3.dot u v := by
  have h := qAd_mul_hom g (qPure u) (qPure v) hg
  have htr : (qAd g ((qPure u).mul (qPure v))).a = ((qPure u).mul (qPure v)).a :=
    QuatBlock.gauge_conjugate_trace g _ hg
  have hpa : (qAd g (qPure u)).a = 0 := by
    simpa [qPure] using QuatBlock.gauge_conjugate_trace g (qPure u) hg
  have hqa : (qAd g (qPure v)).a = 0 := by
    simpa [qPure] using QuatBlock.gauge_conjugate_trace g (qPure v) hg
  have h1 := two_loop_trace_dot (qAd g (qPure u)) (qAd g (qPure v))
  have h2 := two_loop_trace_dot (qPure u) (qPure v)
  rw [← h, htr, hpa, hqa] at h1
  have hv_u : qVec (qPure u) = u := by ext <;> rfl
  have hv_v : qVec (qPure v) = v := by ext <;> rfl
  have hp_a : (qPure u).a = 0 := rfl
  have hq_a : (qPure v).a = 0 := rfl
  rw [hv_u, hv_v, hp_a, hq_a] at h2
  change ((qPure u).mul (qPure v)).a = 0 * 0 - Vec3.dot (qAdVec g u) (qAdVec g v) at h1
  linarith

theorem qAdVec_cross (g : QuatBlock) (hg : g.normSq = 1) (u v : Vec3) :
    Vec3.cross (qAdVec g u) (qAdVec g v) = qAdVec g (Vec3.cross u v) := by
  have h := qAd_mul_hom g (qPure u) (qPure v) hg
  have hmul_pure : (qPure u).mul (qPure v) =
      qOfScalarVec (-Vec3.dot u v) (Vec3.cross u v) := by
    ext <;> simp [qPure, qOfScalarVec, QuatBlock.mul, Vec3.dot, Vec3.cross] <;> ring
  have hpa : (qAd g (qPure u)).a = 0 := by
    simpa [qPure] using QuatBlock.gauge_conjugate_trace g (qPure u) hg
  have hqa : (qAd g (qPure v)).a = 0 := by
    simpa [qPure] using QuatBlock.gauge_conjugate_trace g (qPure v) hg
  rw [hmul_pure, qAd_ofScalarVec g hg] at h
  ext
  · have hx := congrArg QuatBlock.x h
    simp only [qOfScalarVec, QuatBlock.mul, hpa, hqa, qAdVec, qVec, Vec3.cross] at hx ⊢
    linarith
  · have hy := congrArg QuatBlock.y h
    simp only [qOfScalarVec, QuatBlock.mul, hpa, hqa, qAdVec, qVec, Vec3.cross] at hy ⊢
    linarith
  · have hz := congrArg QuatBlock.z h
    simp only [qOfScalarVec, QuatBlock.mul, hpa, hqa, qAdVec, qVec, Vec3.cross] at hz ⊢
    linarith

/-! ## Part 3: Constructive Spin(3) = SU(2) → SO(3) Surjectivity via Euler Quaternions -/

/-- Any unit vector `(c, s)` in `ℝ²` (`c² + s² = 1`) is `(cos θ, sin θ)` for an explicit angle `θ`. -/
theorem exists_angle_cos_sin {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hsq : Real.sqrt (1 - c ^ 2) = |s| := by
    have : 1 - c ^ 2 = s ^ 2 := by linarith
    rw [this, Real.sqrt_sq_eq_abs]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, Real.cos_arccos hc1 hc2, ?_⟩
    rw [Real.sin_arccos, hsq, abs_of_nonneg hs]
  · refine ⟨-Real.arccos c, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hc1 hc2]
    · rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_neg (lt_of_not_ge hs)]
      ring

def qRotX (θ : ℝ) : QuatBlock := ⟨Real.cos (θ / 2), Real.sin (θ / 2), 0, 0⟩
def qRotY (θ : ℝ) : QuatBlock := ⟨Real.cos (θ / 2), 0, Real.sin (θ / 2), 0⟩
def qRotZ (θ : ℝ) : QuatBlock := ⟨Real.cos (θ / 2), 0, 0, Real.sin (θ / 2)⟩

theorem qRotX_normSq (θ : ℝ) : (qRotX θ).normSq = 1 := by
  unfold qRotX QuatBlock.normSq
  have := Real.cos_sq_add_sin_sq (θ / 2)
  linarith

theorem qRotY_normSq (θ : ℝ) : (qRotY θ).normSq = 1 := by
  unfold qRotY QuatBlock.normSq
  have := Real.cos_sq_add_sin_sq (θ / 2)
  linarith

theorem qRotZ_normSq (θ : ℝ) : (qRotZ θ).normSq = 1 := by
  unfold qRotZ QuatBlock.normSq
  have := Real.cos_sq_add_sin_sq (θ / 2)
  linarith

theorem qAdVec_qRotX_e1 (θ : ℝ) : qAdVec (qRotX θ) Vec3.e1 = Vec3.e1 := by
  have h := Real.cos_sq_add_sin_sq (θ / 2)
  ext <;> simp [qRotX, qAdVec, qAd, qPure, qVec, QuatBlock.mul, QuatBlock.conj, Vec3.e1]
  linarith

theorem qAdVec_qRotX_e2 (θ : ℝ) :
    qAdVec (qRotX θ) Vec3.e2 = ⟨0, Real.cos θ, Real.sin θ⟩ := by
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  ext <;> simp [qRotX, qAdVec, qAd, qPure, qVec, QuatBlock.mul, QuatBlock.conj, Vec3.e2] <;>
    linarith

theorem qAdVec_qRotY_e1 (θ : ℝ) :
    qAdVec (qRotY θ) Vec3.e1 = ⟨Real.cos θ, 0, -Real.sin θ⟩ := by
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  ext <;> simp [qRotY, qAdVec, qAd, qPure, qVec, QuatBlock.mul, QuatBlock.conj, Vec3.e1] <;>
    linarith

theorem qAdVec_qRotZ (θ : ℝ) (v : Vec3) :
    qAdVec (qRotZ θ) v =
      ⟨Real.cos θ * v.x - Real.sin θ * v.y,
       Real.sin θ * v.x + Real.cos θ * v.y, v.z⟩ := by
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  have h1 := Real.cos_sq_add_sin_sq (θ / 2)
  ext <;> simp only [qRotZ, qAdVec, qAd, qPure, qVec, QuatBlock.mul, QuatBlock.conj]
  · rw [hcos, hsin]; ring
  · rw [hcos, hsin]; ring
  · linear_combination v.z * h1

/-- Every unit vector `u ∈ S²` is the image of `e₁` under a unit quaternion `g₁ ∈ SU(2)`. -/
theorem exists_unit_quat_sending_e1 (u : Vec3) (hu : Vec3.normSq u = 1) :
    ∃ g : QuatBlock, g.normSq = 1 ∧ qAdVec g Vec3.e1 = u := by
  let r := Real.sqrt (u.x ^ 2 + u.y ^ 2)
  have hr2 : r ^ 2 = u.x ^ 2 + u.y ^ 2 := Real.sq_sqrt (by positivity)
  have hr_unit : r ^ 2 + (-u.z) ^ 2 = 1 := by
    unfold Vec3.normSq Vec3.dot at hu
    linarith
  obtain ⟨ψ, hcosψ, hsinψ⟩ := exists_angle_cos_sin hr_unit
  by_cases hr0 : r = 0
  · have hxy0 : u.x ^ 2 + u.y ^ 2 = 0 := by nlinarith
    have hx0 : u.x = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y]
    have hy0 : u.y = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y]
    refine ⟨qRotY ψ, qRotY_normSq ψ, ?_⟩
    rw [qAdVec_qRotY_e1, hcosψ, hsinψ]
    ext <;> simp [hr0, hx0, hy0]
  · have hxy_unit : (u.x / r) ^ 2 + (u.y / r) ^ 2 = 1 := by
      field_simp
      linarith
    obtain ⟨φ, hcosφ, hsinφ⟩ := exists_angle_cos_sin hxy_unit
    refine ⟨(qRotZ φ).mul (qRotY ψ), ?_, ?_⟩
    · rw [QuatBlock.normSq_mul, qRotZ_normSq, qRotY_normSq, mul_one]
    · rw [qAdVec_comp, qAdVec_qRotY_e1, qAdVec_qRotZ, hcosψ, hsinψ, hcosφ, hsinφ]
      ext <;> simp only [mul_zero, sub_zero, add_zero, neg_neg]
      · field_simp
      · field_simp

/-- **Surjectivity of `SU(2) → SO(3)`**: for every right-handed orthonormal triad
`T = (u₁, u₂, u₃)` in `ℝ³`, there exists an explicit unit quaternion `g ∈ SU(2)`
mapping `(e₁, e₂, e₃)` to `(u₁, u₂, u₃)`. -/
theorem exists_unit_quat_of_triad (T : Vec3.OrthonormalTriad) :
    ∃ g : QuatBlock, g.normSq = 1 ∧
      qAdVec g Vec3.e1 = T.u1 ∧ qAdVec g Vec3.e2 = T.u2 ∧ qAdVec g Vec3.e3 = T.u3 := by
  obtain ⟨g₁, hg₁, hu₁⟩ := exists_unit_quat_sending_e1 T.u1 T.n1
  let w := qAdVec g₁.conj T.u2
  have hw_dot : Vec3.dot Vec3.e1 w = 0 := by
    have := qAdVec_dot g₁.conj (by rw [QuatBlock.normSq_conj, hg₁]) T.u1 T.u2
    rw [T.o12, ← hu₁, qAdVec_conj_cancel g₁ hg₁] at this
    exact this
  have hw_x : w.x = 0 := by
    simpa [Vec3.dot, Vec3.e1] using hw_dot
  have hw_norm : Vec3.normSq w = 1 := by
    change Vec3.dot w w = 1
    have hdot := qAdVec_dot g₁.conj (by rw [QuatBlock.normSq_conj, hg₁]) T.u2 T.u2
    exact hdot.trans T.n2
  have hyz : w.y ^ 2 + w.z ^ 2 = 1 := by
    unfold Vec3.normSq Vec3.dot at hw_norm
    rw [hw_x] at hw_norm
    linarith
  obtain ⟨α, hcosα, hsinα⟩ := exists_angle_cos_sin hyz
  let g := g₁.mul (qRotX α)
  have hg : g.normSq = 1 := by
    rw [QuatBlock.normSq_mul, hg₁, qRotX_normSq, mul_one]
  have h1 : qAdVec g Vec3.e1 = T.u1 := by
    rw [qAdVec_comp, qAdVec_qRotX_e1, hu₁]
  have h2 : qAdVec g Vec3.e2 = T.u2 := by
    rw [qAdVec_comp, qAdVec_qRotX_e2]
    have hweq : (⟨0, Real.cos α, Real.sin α⟩ : Vec3) = w := by
      ext <;> simp [hw_x, hcosα, hsinα]
    rw [hweq]
    have hconj_eq : g₁.conj.conj = g₁ := by ext <;> simp [QuatBlock.conj]
    have hcancel := qAdVec_conj_cancel g₁.conj (by rw [QuatBlock.normSq_conj, hg₁]) T.u2
    rwa [hconj_eq] at hcancel
  have h3 : qAdVec g Vec3.e3 = T.u3 := by
    have he3 : Vec3.cross Vec3.e1 Vec3.e2 = Vec3.e3 := by
      ext <;> simp [Vec3.cross, Vec3.e1, Vec3.e2, Vec3.e3]
    rw [← he3, ← qAdVec_cross g hg, h1, h2, T.orient]
  exact ⟨g, hg, h1, h2, h3⟩

/-- Orthonormal triad completeness derived cleanly from `exists_unit_quat_of_triad`. -/
theorem triad_expand (T : Vec3.OrthonormalTriad) (v : Vec3) :
    v = Vec3.add (Vec3.add (Vec3.smul (Vec3.dot v T.u1) T.u1)
                           (Vec3.smul (Vec3.dot v T.u2) T.u2))
                 (Vec3.smul (Vec3.dot v T.u3) T.u3) := by
  obtain ⟨g, hg, h1, h2, h3⟩ := exists_unit_quat_of_triad T
  let w := qAdVec g.conj v
  have hgc : g.conj.normSq = 1 := by rw [QuatBlock.normSq_conj, hg]
  have hwx : w.x = Vec3.dot v T.u1 := by
    have hdot := qAdVec_dot g.conj hgc v T.u1
    have hu1 : qAdVec g.conj T.u1 = Vec3.e1 := by rw [← h1, qAdVec_conj_cancel g hg]
    rw [hu1] at hdot
    simpa [Vec3.dot, Vec3.e1, w] using hdot
  have hwy : w.y = Vec3.dot v T.u2 := by
    have hdot := qAdVec_dot g.conj hgc v T.u2
    have hu2 : qAdVec g.conj T.u2 = Vec3.e2 := by rw [← h2, qAdVec_conj_cancel g hg]
    rw [hu2] at hdot
    simpa [Vec3.dot, Vec3.e2, w] using hdot
  have hwz : w.z = Vec3.dot v T.u3 := by
    have hdot := qAdVec_dot g.conj hgc v T.u3
    have hu3 : qAdVec g.conj T.u3 = Vec3.e3 := by rw [← h3, qAdVec_conj_cancel g hg]
    rw [hu3] at hdot
    simpa [Vec3.dot, Vec3.e3, w] using hdot
  have hconj_eq : g.conj.conj = g := by ext <;> simp [QuatBlock.conj]
  have hv_eq : v = qAdVec g w := by
    have hcan := qAdVec_conj_cancel g.conj hgc v
    rw [hconj_eq] at hcan
    exact hcan.symm
  calc
    v = qAdVec g w := hv_eq
    _ = qAdVec g (Vec3.add (Vec3.add (Vec3.smul w.x Vec3.e1) (Vec3.smul w.y Vec3.e2))
                           (Vec3.smul w.z Vec3.e3)) := by rw [← Vec3.std_expand w]
    _ = Vec3.add (Vec3.add (Vec3.smul w.x T.u1) (Vec3.smul w.y T.u2))
                 (Vec3.smul w.z T.u3) := by
          rw [qAdVec_add, qAdVec_add, qAdVec_smul, qAdVec_smul, qAdVec_smul, h1, h2, h3]
    _ = _ := by rw [hwx, hwy, hwz]

/-! ## Part 4: Exact Non-Abelian `SU(2)` Simultaneous Conjugacy Theorem -/

/-- Explicit Gram–Schmidt building blocks, kept separate from the triad proof object
so tactic normalization never unfolds proof terms. -/
def gsR1 (v₁ : Vec3) : ℝ := Real.sqrt (Vec3.normSq v₁)
def gsU1 (v₁ : Vec3) : Vec3 := Vec3.smul (1 / gsR1 v₁) v₁
def gsW2 (v₁ v₂ : Vec3) : Vec3 := Vec3.sub v₂ (Vec3.smul (Vec3.dot v₂ (gsU1 v₁)) (gsU1 v₁))
def gsR2 (v₁ v₂ : Vec3) : ℝ := Real.sqrt (Vec3.normSq (gsW2 v₁ v₂))
def gsU2 (v₁ v₂ : Vec3) : Vec3 := Vec3.smul (1 / gsR2 v₁ v₂) (gsW2 v₁ v₂)
def gsU3 (v₁ v₂ : Vec3) : Vec3 := Vec3.cross (gsU1 v₁) (gsU2 v₁ v₂)

theorem det3_smul_sub_cross (c₁ c₂ c₃ : ℝ) (v₁ v₂ v₃ : Vec3) :
    Vec3.dot v₃ (Vec3.cross (Vec3.smul c₁ v₁) (Vec3.smul c₂ (Vec3.sub v₂ (Vec3.smul c₃ v₁)))) =
      c₁ * c₂ * Vec3.det3 v₁ v₂ v₃ := by
  unfold Vec3.det3 Vec3.dot Vec3.cross Vec3.smul Vec3.sub
  ring

theorem dot_v3_gsU3 (v₁ v₂ v₃ : Vec3) :
    Vec3.dot v₃ (gsU3 v₁ v₂) = (1 / gsR1 v₁) * (1 / gsR2 v₁ v₂) * Vec3.det3 v₁ v₂ v₃ := by
  unfold gsU3 gsU2 gsW2 gsU1
  have hsmul : Vec3.smul (Vec3.dot v₂ (Vec3.smul (1 / gsR1 v₁) v₁)) (Vec3.smul (1 / gsR1 v₁) v₁) =
      Vec3.smul (Vec3.dot v₂ (Vec3.smul (1 / gsR1 v₁) v₁) * (1 / gsR1 v₁)) v₁ := by
    ext <;> simp [Vec3.smul] <;> ring
  rw [hsmul]
  exact det3_smul_sub_cross _ _ _ v₁ v₂ v₃

/-- Construct a right-handed orthonormal Gram–Schmidt triad from any three linearly
independent vectors `v₁, v₂, v₃ ∈ ℝ³` (`det3 v₁ v₂ v₃ ≠ 0`). -/
def gramSchmidtTriad (v₁ v₂ v₃ : Vec3) (hdet : Vec3.det3 v₁ v₂ v₃ ≠ 0) :
    Vec3.OrthonormalTriad :=
  have hv1_pos : 0 < Vec3.normSq v₁ := by
    by_contra hle
    have h0 : Vec3.normSq v₁ = 0 := le_antisymm (not_lt.mp hle) (Vec3.normSq_nonneg v₁)
    unfold Vec3.normSq Vec3.dot at h0
    have hx : v₁.x = 0 := by nlinarith [sq_nonneg v₁.x, sq_nonneg v₁.y, sq_nonneg v₁.z]
    have hy : v₁.y = 0 := by nlinarith [sq_nonneg v₁.x, sq_nonneg v₁.y, sq_nonneg v₁.z]
    have hz : v₁.z = 0 := by nlinarith [sq_nonneg v₁.x, sq_nonneg v₁.y, sq_nonneg v₁.z]
    apply hdet
    simp [Vec3.det3, Vec3.dot, hx, hy, hz]
  have hr1_pos : 0 < gsR1 v₁ := Real.sqrt_pos.mpr hv1_pos
  have hu1_norm : Vec3.normSq (gsU1 v₁) = 1 := by
    unfold gsU1 Vec3.normSq
    rw [Vec3.dot_smul_left, Vec3.dot_smul_right]
    change (1 / gsR1 v₁) * ((1 / gsR1 v₁) * Vec3.normSq v₁) = 1
    have hsq : (gsR1 v₁) ^ 2 = Vec3.normSq v₁ := Real.sq_sqrt hv1_pos.le
    have hr1ne : gsR1 v₁ ≠ 0 := hr1_pos.ne'
    rw [← hsq]
    field_simp
  have hw2_orth : Vec3.dot (gsU1 v₁) (gsW2 v₁ v₂) = 0 := by
    unfold gsW2
    rw [Vec3.dot_sub_right, Vec3.dot_smul_right, Vec3.dot_comm (gsU1 v₁) v₂]
    change Vec3.dot v₂ (gsU1 v₁) - Vec3.dot v₂ (gsU1 v₁) * Vec3.normSq (gsU1 v₁) = 0
    rw [hu1_norm]; ring
  have hw2_pos : 0 < Vec3.normSq (gsW2 v₁ v₂) := by
    by_contra hle
    have h0 : Vec3.normSq (gsW2 v₁ v₂) = 0 :=
      le_antisymm (not_lt.mp hle) (Vec3.normSq_nonneg _)
    unfold Vec3.normSq Vec3.dot at h0
    have hx : (gsW2 v₁ v₂).x = 0 := by
      nlinarith [sq_nonneg (gsW2 v₁ v₂).x, sq_nonneg (gsW2 v₁ v₂).y, sq_nonneg (gsW2 v₁ v₂).z]
    have hy : (gsW2 v₁ v₂).y = 0 := by
      nlinarith [sq_nonneg (gsW2 v₁ v₂).x, sq_nonneg (gsW2 v₁ v₂).y, sq_nonneg (gsW2 v₁ v₂).z]
    have hz : (gsW2 v₁ v₂).z = 0 := by
      nlinarith [sq_nonneg (gsW2 v₁ v₂).x, sq_nonneg (gsW2 v₁ v₂).y, sq_nonneg (gsW2 v₁ v₂).z]
    let c := Vec3.dot v₂ (gsU1 v₁) * (1 / gsR1 v₁)
    have hv2x : v₂.x = c * v₁.x := by
      have hx' : v₂.x - Vec3.dot v₂ (gsU1 v₁) * ((1 / gsR1 v₁) * v₁.x) = 0 := hx
      dsimp only [c]; linarith
    have hv2y : v₂.y = c * v₁.y := by
      have hy' : v₂.y - Vec3.dot v₂ (gsU1 v₁) * ((1 / gsR1 v₁) * v₁.y) = 0 := hy
      dsimp only [c]; linarith
    have hv2z : v₂.z = c * v₁.z := by
      have hz' : v₂.z - Vec3.dot v₂ (gsU1 v₁) * ((1 / gsR1 v₁) * v₁.z) = 0 := hz
      dsimp only [c]; linarith
    apply hdet
    unfold Vec3.det3 Vec3.dot Vec3.cross
    rw [hv2x, hv2y, hv2z]
    ring
  have hr2_pos : 0 < gsR2 v₁ v₂ := Real.sqrt_pos.mpr hw2_pos
  have hu2_norm : Vec3.normSq (gsU2 v₁ v₂) = 1 := by
    unfold gsU2 Vec3.normSq
    rw [Vec3.dot_smul_left, Vec3.dot_smul_right]
    change (1 / gsR2 v₁ v₂) * ((1 / gsR2 v₁ v₂) * Vec3.normSq (gsW2 v₁ v₂)) = 1
    have hsq : (gsR2 v₁ v₂) ^ 2 = Vec3.normSq (gsW2 v₁ v₂) := Real.sq_sqrt hw2_pos.le
    have hr2ne : gsR2 v₁ v₂ ≠ 0 := hr2_pos.ne'
    rw [← hsq]
    field_simp
  have ho12 : Vec3.dot (gsU1 v₁) (gsU2 v₁ v₂) = 0 := by
    unfold gsU2
    rw [Vec3.dot_smul_right, hw2_orth, mul_zero]
  have hu3_norm : Vec3.normSq (gsU3 v₁ v₂) = 1 := by
    unfold gsU3
    rw [Vec3.normSq_cross, hu1_norm, hu2_norm, ho12]; ring
  { u1 := gsU1 v₁
    u2 := gsU2 v₁ v₂
    u3 := gsU3 v₁ v₂
    n1 := hu1_norm
    n2 := hu2_norm
    n3 := hu3_norm
    o12 := ho12
    o13 := Vec3.dot_cross_self_left (gsU1 v₁) (gsU2 v₁ v₂)
    o23 := Vec3.dot_cross_self_right (gsU1 v₁) (gsU2 v₁ v₂)
    orient := rfl }

/-- **Exact Non-Abelian `SU(2)` Simultaneous Conjugacy Theorem**:
If two triples of `SU(2)` holonomies `(H₁, H₂, H₃)` and `(H₁', H₂', H₃')` have
linearly independent imaginary vectors (`det3 (qVec H₁) (qVec H₂) (qVec H₃) ≠ 0`),
equal norms, and identical 1-, 2-, and 3-loop half-traces (`tr₂(Hᵢ)`, `tr₂(Hᵢ Hⱼ)`,
`tr₂(H₁ H₂ H₃)`), then there exists a single unit quaternion `g ∈ SU(2)` (`g.normSq = 1`)
conjugating ALL THREE holonomies simultaneously:
`qAd g H₁ = H₁'`, `qAd g H₂ = H₂'`, and `qAd g H₃ = H₃'`. -/
theorem su2_simultaneous_conjugacy_from_traces
    (H₁ H₂ H₃ H₁' H₂' H₃' : QuatBlock)
    (hdet : Vec3.det3 (qVec H₁) (qVec H₂) (qVec H₃) ≠ 0)
    (hn1 : H₁.normSq = H₁'.normSq) (hn2 : H₂.normSq = H₂'.normSq) (hn3 : H₃.normSq = H₃'.normSq)
    (h1a : H₁.a = H₁'.a) (h2a : H₂.a = H₂'.a) (h3a : H₃.a = H₃'.a)
    (h12 : (H₁.mul H₂).a = (H₁'.mul H₂').a)
    (h13 : (H₁.mul H₃).a = (H₁'.mul H₃').a)
    (h23 : (H₂.mul H₃).a = (H₂'.mul H₃').a)
    (h123 : (H₁.mul (H₂.mul H₃)).a = (H₁'.mul (H₂'.mul H₃')).a) :
    ∃ g : QuatBlock, g.normSq = 1 ∧
      qAd g H₁ = H₁' ∧ qAd g H₂ = H₂' ∧ qAd g H₃ = H₃' := by
  obtain ⟨hd12, hd13, hd23, hdet_eq⟩ :=
    gram_and_det_determined_by_traces H₁ H₂ H₃ H₁' H₂' H₃' h1a h2a h3a h12 h13 h23 h123
  have hv11 : Vec3.normSq (qVec H₁) = Vec3.normSq (qVec H₁') := by
    unfold QuatBlock.normSq at hn1
    rw [h1a] at hn1
    simp only [Vec3.normSq, Vec3.dot, qVec]
    linear_combination hn1
  have hv22 : Vec3.normSq (qVec H₂) = Vec3.normSq (qVec H₂') := by
    unfold QuatBlock.normSq at hn2
    rw [h2a] at hn2
    simp only [Vec3.normSq, Vec3.dot, qVec]
    linear_combination hn2
  have hv33 : Vec3.normSq (qVec H₃) = Vec3.normSq (qVec H₃') := by
    unfold QuatBlock.normSq at hn3
    rw [h3a] at hn3
    simp only [Vec3.normSq, Vec3.dot, qVec]
    linear_combination hn3
  have hdet' : Vec3.det3 (qVec H₁') (qVec H₂') (qVec H₃') ≠ 0 := by rwa [← hdet_eq]
  let T := gramSchmidtTriad (qVec H₁) (qVec H₂) (qVec H₃) hdet
  let T' := gramSchmidtTriad (qVec H₁') (qVec H₂') (qVec H₃') hdet'
  obtain ⟨g₁, hg₁, hg₁1, hg₁2, hg₁3⟩ := exists_unit_quat_of_triad T
  obtain ⟨g₂, hg₂, hg₂1, hg₂2, hg₂3⟩ := exists_unit_quat_of_triad T'
  let g := g₂.mul g₁.conj
  have hg : g.normSq = 1 := by
    rw [QuatBlock.normSq_mul, hg₂, QuatBlock.normSq_conj, hg₁, mul_one]
  have hgu1 : qAdVec g T.u1 = T'.u1 := by
    rw [qAdVec_comp, ← hg₁1, qAdVec_conj_cancel g₁ hg₁, hg₂1]
  have hgu2 : qAdVec g T.u2 = T'.u2 := by
    rw [qAdVec_comp, ← hg₁2, qAdVec_conj_cancel g₁ hg₁, hg₂2]
  have hgu3 : qAdVec g T.u3 = T'.u3 := by
    rw [qAdVec_comp, ← hg₁3, qAdVec_conj_cancel g₁ hg₁, hg₂3]
  have hr1_eq : gsR1 (qVec H₁) = gsR1 (qVec H₁') := by
    unfold gsR1; rw [hv11]
  have hdot_u1 : ∀ (w w' : Vec3), Vec3.dot w (qVec H₁) = Vec3.dot w' (qVec H₁') →
      Vec3.dot w (gsU1 (qVec H₁)) = Vec3.dot w' (gsU1 (qVec H₁')) := by
    intro w w' h
    unfold gsU1
    rw [Vec3.dot_smul_right, Vec3.dot_smul_right, hr1_eq, h]
  have hc11 : Vec3.dot (qVec H₁) (gsU1 (qVec H₁)) = Vec3.dot (qVec H₁') (gsU1 (qVec H₁')) :=
    hdot_u1 _ _ hv11
  have hc21 : Vec3.dot (qVec H₂) (gsU1 (qVec H₁)) = Vec3.dot (qVec H₂') (gsU1 (qVec H₁')) :=
    hdot_u1 _ _ (by rw [Vec3.dot_comm, Vec3.dot_comm (qVec H₂'), hd12])
  have hc31 : Vec3.dot (qVec H₃) (gsU1 (qVec H₁)) = Vec3.dot (qVec H₃') (gsU1 (qVec H₁')) :=
    hdot_u1 _ _ (by rw [Vec3.dot_comm, Vec3.dot_comm (qVec H₃'), hd13])
  have hw2_norm_eq :
      Vec3.normSq (gsW2 (qVec H₁) (qVec H₂)) = Vec3.normSq (gsW2 (qVec H₁') (qVec H₂')) := by
    have hexp : ∀ (v u : Vec3), Vec3.normSq u = 1 →
        Vec3.normSq (Vec3.sub v (Vec3.smul (Vec3.dot v u) u)) =
          Vec3.normSq v - (Vec3.dot v u) ^ 2 := by
      intro v u hu
      change Vec3.dot (Vec3.sub v (Vec3.smul (Vec3.dot v u) u))
                      (Vec3.sub v (Vec3.smul (Vec3.dot v u) u)) = _
      rw [Vec3.dot_sub_left, Vec3.dot_sub_right, Vec3.dot_sub_right,
          Vec3.dot_smul_left, Vec3.dot_smul_right, Vec3.dot_smul_left, Vec3.dot_smul_right,
          Vec3.dot_comm u v]
      change Vec3.normSq v - Vec3.dot v u * Vec3.dot v u -
        (Vec3.dot v u * Vec3.dot v u - Vec3.dot v u * (Vec3.dot v u * Vec3.normSq u)) = _
      rw [hu]; ring
    unfold gsW2
    rw [hexp (qVec H₂) (gsU1 (qVec H₁)) T.n1, hexp (qVec H₂') (gsU1 (qVec H₁')) T'.n1, hv22, hc21]
  have hr2_eq : gsR2 (qVec H₁) (qVec H₂) = gsR2 (qVec H₁') (qVec H₂') := by
    unfold gsR2; rw [hw2_norm_eq]
  have hdot_u2 : ∀ (w w' : Vec3),
      Vec3.dot w (qVec H₂) = Vec3.dot w' (qVec H₂') →
      Vec3.dot w (gsU1 (qVec H₁)) = Vec3.dot w' (gsU1 (qVec H₁')) →
      Vec3.dot w (gsU2 (qVec H₁) (qVec H₂)) = Vec3.dot w' (gsU2 (qVec H₁') (qVec H₂')) := by
    intro w w' h2 h1
    unfold gsU2 gsW2
    rw [Vec3.dot_smul_right, Vec3.dot_smul_right, Vec3.dot_sub_right, Vec3.dot_sub_right,
        Vec3.dot_smul_right, Vec3.dot_smul_right, hr2_eq, h2, h1, hc21]
  have hc12 : Vec3.dot (qVec H₁) (gsU2 (qVec H₁) (qVec H₂)) =
      Vec3.dot (qVec H₁') (gsU2 (qVec H₁') (qVec H₂')) := hdot_u2 _ _ hd12 hc11
  have hc22 : Vec3.dot (qVec H₂) (gsU2 (qVec H₁) (qVec H₂)) =
      Vec3.dot (qVec H₂') (gsU2 (qVec H₁') (qVec H₂')) := hdot_u2 _ _ hv22 hc21
  have hc32 : Vec3.dot (qVec H₃) (gsU2 (qVec H₁) (qVec H₂)) =
      Vec3.dot (qVec H₃') (gsU2 (qVec H₁') (qVec H₂')) :=
    hdot_u2 _ _ (by rw [Vec3.dot_comm, Vec3.dot_comm (qVec H₃'), hd23]) hc31
  have hc13 : Vec3.dot (qVec H₁) (gsU3 (qVec H₁) (qVec H₂)) =
      Vec3.dot (qVec H₁') (gsU3 (qVec H₁') (qVec H₂')) := by
    have hzero : ∀ (v₁ v₂ : Vec3), Vec3.dot v₁ (gsU3 v₁ v₂) = 0 := by
      intro v₁ v₂
      unfold gsU3 gsU1 Vec3.dot Vec3.cross Vec3.smul
      ring
    rw [hzero, hzero]
  have hc23 : Vec3.dot (qVec H₂) (gsU3 (qVec H₁) (qVec H₂)) =
      Vec3.dot (qVec H₂') (gsU3 (qVec H₁') (qVec H₂')) := by
    have hzero : ∀ (v₁ v₂ : Vec3), Vec3.dot v₂ (gsU3 v₁ v₂) = 0 := by
      intro v₁ v₂
      unfold gsU3 gsU2 gsW2 gsU1 Vec3.dot Vec3.cross Vec3.smul Vec3.sub
      ring
    rw [hzero, hzero]
  have hc33 : Vec3.dot (qVec H₃) (gsU3 (qVec H₁) (qVec H₂)) =
      Vec3.dot (qVec H₃') (gsU3 (qVec H₁') (qVec H₂')) := by
    rw [dot_v3_gsU3, dot_v3_gsU3, hr1_eq, hr2_eq, hdet_eq]
  have hmap : ∀ (v v' : Vec3),
      Vec3.dot v T.u1 = Vec3.dot v' T'.u1 →
      Vec3.dot v T.u2 = Vec3.dot v' T'.u2 →
      Vec3.dot v T.u3 = Vec3.dot v' T'.u3 →
      qAdVec g v = v' := by
    intro v v' c1 c2 c3
    conv_lhs => rw [triad_expand T v]
    conv_rhs => rw [triad_expand T' v']
    rw [qAdVec_add, qAdVec_add, qAdVec_smul, qAdVec_smul, qAdVec_smul,
        hgu1, hgu2, hgu3, c1, c2, c3]
  have had : ∀ (H H' : QuatBlock), H.a = H'.a → qAdVec g (qVec H) = qVec H' → qAd g H = H' := by
    intro H H' ha hv
    have hH : H = qOfScalarVec H.a (qVec H) := by ext <;> rfl
    have hH' : H' = qOfScalarVec H'.a (qVec H') := by ext <;> rfl
    rw [hH, qAd_ofScalarVec g hg, ha, hv, ← hH']
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · exact had H₁ H₁' h1a (hmap _ _ hc11 hc12 hc13)
  · exact had H₂ H₂' h2a (hmap _ _ hc21 hc22 hc23)
  · exact had H₃ H₃' h3a (hmap _ _ hc31 hc32 hc33)

/-- **Exact `ℤ₂` Center Uniqueness of the Gauge Intertwiner**:
If a unit quaternion `g ∈ SU(2)` fixes the standard basis `(e₁, e₂, e₃)` under
conjugation (equivalently fixes any three linearly independent holonomy vectors),
then `g = +1` or `g = -1`. -/
theorem unit_quat_center_of_fixing_basis {g : QuatBlock} (hg : g.normSq = 1)
    (h1 : qAdVec g Vec3.e1 = Vec3.e1)
    (h2 : qAdVec g Vec3.e2 = Vec3.e2)
    (h3 : qAdVec g Vec3.e3 = Vec3.e3) :
    g = ⟨1, 0, 0, 0⟩ ∨ g = ⟨-1, 0, 0, 0⟩ := by
  have h1x : g.a ^ 2 + g.x ^ 2 - g.y ^ 2 - g.z ^ 2 = 1 := by
    have := congrArg Vec3.x h1
    simp only [qAdVec, qAd, qPure, qVec, QuatBlock.mul, QuatBlock.conj, Vec3.e1] at this
    linarith
  have h2y : g.a ^ 2 - g.x ^ 2 + g.y ^ 2 - g.z ^ 2 = 1 := by
    have := congrArg Vec3.y h2
    simp only [qAdVec, qAd, qPure, qVec, QuatBlock.mul, QuatBlock.conj, Vec3.e2] at this
    linarith
  have h3z : g.a ^ 2 - g.x ^ 2 - g.y ^ 2 + g.z ^ 2 = 1 := by
    have := congrArg Vec3.z h3
    simp only [qAdVec, qAd, qPure, qVec, QuatBlock.mul, QuatBlock.conj, Vec3.e3] at this
    linarith
  unfold QuatBlock.normSq at hg
  have hx : g.x = 0 := by nlinarith [sq_nonneg g.x]
  have hy : g.y = 0 := by nlinarith [sq_nonneg g.y]
  have hz : g.z = 0 := by nlinarith [sq_nonneg g.z]
  have ha2 : g.a ^ 2 = 1 := by nlinarith
  have ha : g.a = 1 ∨ g.a = -1 := sq_eq_one_iff.mp ha2
  rcases ha with ha1 | ham1
  · left; ext <;> simp [ha1, hx, hy, hz]
  · right; ext <;> simp [ham1, hx, hy, hz]

/-! ## Part 5: Explicit Discrete "Stealth" Conductivity Nonuniqueness Witness -/

/-- A 4-node conductivity network with 3 boundary nodes `{0,1,2}` and 1 interior node `3`:
`y0, y1, y2` are interior star conductances `(i, 3)`, and `d01, d12, d20` are boundary-face
conductances `(i, j)`. -/
@[ext]
structure FourNodeNetwork where
  y0 : ℝ
  y1 : ℝ
  y2 : ℝ
  d01 : ℝ
  d12 : ℝ
  d20 : ℝ

/-- The exact Schur-complement `3 × 3` Dirichlet-to-Neumann (DtN) boundary data
`Λ(y, d)` is completely specified by its three effective off-diagonal boundary
conductances `C_{ij} = d_{ij} + y_i y_j / (y_0 + y_1 + y_2)`. -/
@[ext]
structure BoundaryDtN3 where
  c01 : ℝ
  c12 : ℝ
  c20 : ℝ

def dtnOfNetwork (N : FourNodeNetwork) : BoundaryDtN3 :=
  let s := N.y0 + N.y1 + N.y2
  ⟨N.d01 + N.y0 * N.y1 / s,
   N.d12 + N.y1 * N.y2 / s,
   N.d20 + N.y2 * N.y0 / s⟩

def allPositiveNet (N : FourNodeNetwork) : Prop :=
  0 < N.y0 ∧ 0 < N.y1 ∧ 0 < N.y2 ∧ 0 < N.d01 ∧ 0 < N.d12 ∧ 0 < N.d20

def pureStarNet (N : FourNodeNetwork) : Prop :=
  0 < N.y0 ∧ 0 < N.y1 ∧ 0 < N.y2 ∧ N.d01 = 0 ∧ N.d12 = 0 ∧ N.d20 = 0

/-- The discrete DtN inverse channel testing literal equality of conductivity weights. -/
def discreteDtNChannel : InverseChannel FourNodeNetwork BoundaryDtN3 where
  measure := dtnOfNetwork
  eqv := Eq

/-- **Positive Exact Inversion on the Pure-Star Subclass**:
When boundary-triangle bypass edges vanish (`d = 0`), the `3 × 3` boundary DtN matrix
uniquely recovers every interior conductance via `y₀ = C₀₁ + C₀₂ + C₀₁ C₀₂ / C₁₂`. -/
theorem pure_star_unique_recovery :
    UniqueRecovery discreteDtNChannel {N | pureStarNet N} := by
  intro N hN M hM hmeas
  rcases hN with ⟨hy0, hy1, hy2, hd01, hd12, hd20⟩
  rcases hM with ⟨my0, my1, my2, md01, md12, md20⟩
  have h01 : N.y0 * N.y1 / (N.y0 + N.y1 + N.y2) = M.y0 * M.y1 / (M.y0 + M.y1 + M.y2) := by
    have := congrArg BoundaryDtN3.c01 hmeas
    simpa [discreteDtNChannel, dtnOfNetwork, hd01, md01] using this
  have h12 : N.y1 * N.y2 / (N.y0 + N.y1 + N.y2) = M.y1 * M.y2 / (M.y0 + M.y1 + M.y2) := by
    have := congrArg BoundaryDtN3.c12 hmeas
    simpa [discreteDtNChannel, dtnOfNetwork, hd12, md12] using this
  have h20 : N.y2 * N.y0 / (N.y0 + N.y1 + N.y2) = M.y2 * M.y0 / (M.y0 + M.y1 + M.y2) := by
    have := congrArg BoundaryDtN3.c20 hmeas
    simpa [discreteDtNChannel, dtnOfNetwork, hd20, md20] using this
  have hinv : ∀ (a b c : ℝ), 0 < a → 0 < b → 0 < c →
      a = a * b / (a + b + c) + c * a / (a + b + c) +
          (a * b / (a + b + c)) * (c * a / (a + b + c)) / (b * c / (a + b + c)) := by
    intro a b c ha hb hc
    have habc : a + b + c ≠ 0 := by linarith
    have hb' : b ≠ 0 := hb.ne'
    have hc' : c ≠ 0 := hc.ne'
    field_simp
    ring
  have hy0_eq : N.y0 = M.y0 := by
    rw [hinv N.y0 N.y1 N.y2 hy0 hy1 hy2, hinv M.y0 M.y1 M.y2 my0 my1 my2, h01, h12, h20]
  have hy1_eq : N.y1 = M.y1 := by
    have h1 := hinv N.y1 N.y2 N.y0 hy1 hy2 hy0
    have h2 := hinv M.y1 M.y2 M.y0 my1 my2 my0
    have hr1 : N.y1 + N.y2 + N.y0 = N.y0 + N.y1 + N.y2 := by ring
    have hr2 : M.y1 + M.y2 + M.y0 = M.y0 + M.y1 + M.y2 := by ring
    rw [hr1] at h1; rw [hr2] at h2
    rw [h1, h2, h12, h01, h20]
  have hy2_eq : N.y2 = M.y2 := by
    have h1 := hinv N.y2 N.y0 N.y1 hy2 hy0 hy1
    have h2 := hinv M.y2 M.y0 M.y1 my2 my0 my1
    have hr1 : N.y2 + N.y0 + N.y1 = N.y0 + N.y1 + N.y2 := by ring
    have hr2 : M.y2 + M.y0 + M.y1 = M.y0 + M.y1 + M.y2 := by ring
    rw [hr1] at h1; rw [hr2] at h2
    rw [h1, h2, h20, h12, h01]
  ext <;> simp [hy0_eq, hy1_eq, hy2_eq, hd01, md01, hd12, md12, hd20, md20]

/-- Continuous 1-parameter stealth conductivity family `t ∈ (0, 3)`:
all 6 conductivities are strictly positive and distinct for distinct `t`, yet EVERY
member has the **exact same** `3 × 3` Schur-complement boundary DtN matrix `⟨3, 3, 3⟩`. -/
def stealthFamily (t : ℝ) : FourNodeNetwork :=
  ⟨3 * t, 3 * t, 3 * t, 3 - t, 3 - t, 3 - t⟩

theorem stealthFamily_dtn_constant {t : ℝ} (ht0 : 0 < t) :
    dtnOfNetwork (stealthFamily t) = ⟨3, 3, 3⟩ := by
  have ht' : t ≠ 0 := ht0.ne'
  ext <;> simp only [dtnOfNetwork, stealthFamily] <;> field_simp <;> ring

/-- **Explicit Discrete Stealth Nonuniqueness Witness** (discrete counterpart to
Family 365's `Conductivity.lean`): `stealthFamily 1` and `stealthFamily 2` are two
distinct strictly positive conductivity networks with identical `3 × 3` boundary DtN data. -/
theorem discrete_dtn_stealth_nonuniqueness :
    NonUniquenessWitness discreteDtNChannel {N | allPositiveNet N} := by
  refine ⟨stealthFamily 1, ?_, stealthFamily 2, ?_, ?_, ?_⟩
  · unfold allPositiveNet stealthFamily; norm_num
  · unfold allPositiveNet stealthFamily; norm_num
  · change dtnOfNetwork (stealthFamily 1) = dtnOfNetwork (stealthFamily 2)
    rw [stealthFamily_dtn_constant (by norm_num), stealthFamily_dtn_constant (by norm_num)]
  · intro heq
    have := congrArg FourNodeNetwork.y0 heq
    norm_num [stealthFamily] at this

/-- **Sharp Regularity/Structure Dichotomy on the Discrete DtN Channel**:
Direct instantiation of `BoundaryPatchQuantumGeometry.regularity_strictly_necessary`
linking `pure_star_unique_recovery` and `discrete_dtn_stealth_nonuniqueness`. -/
theorem discrete_dtn_structure_strictly_necessary :
    ¬ UniqueRecovery discreteDtNChannel {N | allPositiveNet N} ∧
    ∃ N ∈ {N | allPositiveNet N}, N ∉ {N | pureStarNet N} :=
  regularity_strictly_necessary discreteDtNChannel
    pure_star_unique_recovery discrete_dtn_stealth_nonuniqueness

end

end UnifiedTheory.Audit.BoundaryPatchGaugeRecovery
