import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Boundary-patch quantum geometry, two-delay spectral bounds, and semiclassical gravity limits

Formalizes algebraic, spectral, and limiting consequences connecting:
1. Two-delay Euclidean correlation bounds and variational gap extraction
   (`PHYSICS_CORRESPONDENCE.md` §4).
2. Gain- and gauge-invariant normalized `SU(2)` correlation kernels and the
   three-delay curvature/potential error budget (`LOCAL_QUANTUM_GEOMETRY.md` §§1,4),
   paired with the smooth-vs-measurable inverse recovery dichotomy (OpenAI/math Family 365).
3. Non-commuting semiclassical limits and the finite-`ℏ` entanglement-dimension
   regulator bound for six-body gravitational escape (OpenAI/math Family 391 Paper V).

Every theorem is proved unconditionally from standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`. Physical continuum models
and PDE/inverse-problem existence hypotheses are stated explicitly as premises.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Audit.BoundaryPatchQuantumGeometry

noncomputable section

open Filter Real
open scoped Topology

/-! ## Part 1: Two-delay Euclidean correlation bounds and gap inequalities -/

/-- A one-parameter family of nonnegative Euclidean autocorrelation forms
`C t = ‖T_t v‖²` parameterized by time separation `t ≥ 0`. -/
structure DelayProfile where
  C : ℝ → ℝ
  nonneg : ∀ t, 0 ≤ t → 0 ≤ C t
  antitone : ∀ s t, 0 ≤ s → s ≤ t → C t ≤ C s

/-- Difference form `B_a(t) = C(t) - C(t + a)`, which projects out any
time-invariant (zero-energy) component. -/
def diffForm (P : DelayProfile) (a t : ℝ) : ℝ := P.C t - P.C (t + a)

theorem diffForm_nonneg (P : DelayProfile) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    0 ≤ diffForm P a t := by
  unfold diffForm
  have h := P.antitone t (t + a) ht (by linarith)
  linarith

/-- Variational upper bound on a spectral gap from a single probe at two
calibrated delays `0 ≤ s < u`: if the excited form `B` decays at least as fast
as `exp(-g (u - s))` on every excited probe, then any single witness with
`0 < B u ≤ B s` bounds `g` above by `-log(B u / B s) / (u - s)`. -/
theorem gap_upper_of_two_delays {Bs Bu g Δ : ℝ}
    (hΔ : 0 < Δ) (hBu : 0 < Bu) (hBs : 0 < Bs)
    (hbound : Bu ≤ Real.exp (-(g * Δ)) * Bs) :
    g ≤ -Real.log (Bu / Bs) / Δ := by
  have hratio : Bu / Bs ≤ Real.exp (-(g * Δ)) := (div_le_iff₀ hBs).mpr hbound
  have hlog : Real.log (Bu / Bs) ≤ -(g * Δ) := by
    have h1 := Real.log_le_log (div_pos hBu hBs) hratio
    rwa [Real.log_exp] at h1
  rw [le_div_iff₀ hΔ]
  linarith

/-- Conversely, a common contraction ratio `q ∈ (0, 1)` across two delays
`s < u` on every excited state implies a uniform spectral gap lower bound
`g ≥ -log q / (u - s) > 0`. -/
theorem gap_lower_of_common_contraction {q Δ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hΔ : 0 < Δ) :
    0 < -Real.log q / Δ ∧
      ∀ {Bs Bu : ℝ}, 0 ≤ Bs → Bu ≤ q * Bs →
        Bu ≤ Real.exp (-((-Real.log q / Δ) * Δ)) * Bs := by
  have hlog_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  refine ⟨div_pos (neg_pos.mpr hlog_neg) hΔ, fun {Bs Bu} _ hq => ?_⟩
  have hexp : Real.exp (-((-Real.log q / Δ) * Δ)) = q := by
    rw [div_mul_cancel₀ _ hΔ.ne', neg_neg, Real.exp_log hq0]
  rwa [hexp]

/-- Two-sided bracket on the spectral gap from one common contraction `q`
and one witness probe `(Bs, Bu)`: `-log q / Δ ≤ g ≤ -log(Bu/Bs) / Δ`. -/
theorem two_delay_gap_sandwich {Bs Bu q Δ : ℝ}
    (hΔ : 0 < Δ) (hBu : 0 < Bu) (hBs : 0 < Bs)
    (hupper : Bu ≤ q * Bs) :
    -Real.log q / Δ ≤ -Real.log (Bu / Bs) / Δ := by
  have hratio : Bu / Bs ≤ q := (div_le_iff₀ hBs).mpr hupper
  have hlog : Real.log (Bu / Bs) ≤ Real.log q := Real.log_le_log (div_pos hBu hBs) hratio
  exact div_le_div_of_nonneg_right (neg_le_neg hlog) hΔ.le

/-! ## Part 2: Normalized SU(2) correlation invariants and 3-delay error budget -/

/-- A quaternion (or scaled `SU(2)`) kernel block `a I + i (v · σ)`, with
half-trace squared norm `a² + x² + y² + z²`. -/
@[ext]
structure QuatBlock where
  a : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

namespace QuatBlock

def normSq (q : QuatBlock) : ℝ := q.a ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2

def scale (c : ℝ) (q : QuatBlock) : QuatBlock :=
  ⟨c * q.a, c * q.x, c * q.y, c * q.z⟩

def mul (p q : QuatBlock) : QuatBlock :=
  ⟨p.a * q.a - p.x * q.x - p.y * q.y - p.z * q.z,
   p.a * q.x + p.x * q.a + p.y * q.z - p.z * q.y,
   p.a * q.y - p.x * q.z + p.y * q.a + p.z * q.x,
   p.a * q.z + p.x * q.y - p.y * q.x + p.z * q.a⟩

def conj (q : QuatBlock) : QuatBlock := ⟨q.a, -q.x, -q.y, -q.z⟩

theorem normSq_nonneg (q : QuatBlock) : 0 ≤ q.normSq := by
  unfold normSq; positivity

theorem normSq_scale (c : ℝ) (q : QuatBlock) :
    (q.scale c).normSq = c ^ 2 * q.normSq := by
  unfold normSq scale; ring

theorem normSq_mul (p q : QuatBlock) :
    (p.mul q).normSq = p.normSq * q.normSq := by
  unfold normSq mul; ring

theorem normSq_conj (q : QuatBlock) : q.conj.normSq = q.normSq := by
  unfold normSq conj; ring

/-- Half-trace `a` is cyclic under quaternion multiplication: `tr₂(p q) = tr₂(q p)`. -/
theorem trace_mul_comm (p q : QuatBlock) : (p.mul q).a = (q.mul p).a := by
  unfold mul; ring

/-- Conjugating a kernel block by a unit quaternion (`g.normSq = 1`) preserves
both its norm squared and its half-trace (gauge invariance of closed loops). -/
theorem gauge_conjugate_normSq (g q : QuatBlock) (hg : g.normSq = 1) :
    ((g.mul q).mul g.conj).normSq = q.normSq := by
  rw [normSq_mul, normSq_mul, normSq_conj, hg]; ring

theorem gauge_conjugate_trace (g q : QuatBlock) (hg : g.normSq = 1) :
    ((g.mul q).mul g.conj).a = q.a := by
  rw [trace_mul_comm, show g.conj.mul (g.mul q) = (g.conj.mul g).mul q from by
    ext <;> simp [mul] <;> ring]
  have h1 : g.conj.mul g = ⟨g.normSq, 0, 0, 0⟩ := by
    ext <;> simp [mul, conj, normSq] <;> ring
  rw [h1, hg]
  simp [mul]

/-- Normalized correlation magnitude squared `ρ² = ‖W_xy‖² / (a_x a_y)` is
strictly invariant under arbitrary positive endpoint gains `b_x, b_y > 0`
and unit-quaternion `SU(2)` frame changes `G_x, G_y` (`LOCAL_QUANTUM_GEOMETRY.md` §1). -/
theorem normalized_rhoSq_invariant
    (W Gx Gy : QuatBlock) (ax ay bx by_ : ℝ)
    (hax : 0 < ax) (hay : 0 < ay) (hbx : 0 < bx) (hby : 0 < by_)
    (hGx : Gx.normSq = 1) (hGy : Gy.normSq = 1) :
    let W' := ((Gx.mul W).mul Gy.conj).scale (bx * by_)
    let ax' := bx ^ 2 * ax
    let ay' := by_ ^ 2 * ay
    W'.normSq / (ax' * ay') = W.normSq / (ax * ay) := by
  dsimp only
  rw [normSq_scale, normSq_mul, normSq_mul, normSq_conj, hGx, hGy]
  have hax' : ax ≠ 0 := hax.ne'
  have hay' : ay ≠ 0 := hay.ne'
  have hbx' : bx ≠ 0 := hbx.ne'
  have hby' : by_ ≠ 0 := hby.ne'
  field_simp

end QuatBlock

/-- Quantitative noise stability for the three-delay estimator of
`D = V(x) - Scal_g(x)/6` from `LOCAL_QUANTUM_GEOMETRY.md` §4:
if the second difference of measured scaled correlations matches
`-(t² D / 4) * Δ²G` up to absolute error `ε`, and the curvature denominator
satisfies `Δ²G ≥ 1/28`, then the inferred `D̂` differs from `D` by at most
`112 * ε / t²`. Hence `ε = o(t²)` guarantees exact recovery. -/
theorem three_delay_potential_error_bound {D d2R d2G t ε : ℝ}
    (ht : 0 < t) (hG : (1 : ℝ) / 28 ≤ d2G)
    (herr : |d2R - (-(t ^ 2 * D / 4) * d2G)| ≤ ε) :
    |(-4 * d2R) / (t ^ 2 * d2G) - D| ≤ 112 * ε / t ^ 2 := by
  have hGpos : 0 < d2G := by linarith
  have hden : 0 < t ^ 2 * d2G := mul_pos (sq_pos_of_pos ht) hGpos
  have hid : (-4 * d2R) / (t ^ 2 * d2G) - D =
      -4 * (d2R - (-(t ^ 2 * D / 4) * d2G)) / (t ^ 2 * d2G) := by
    field_simp
    ring
  rw [hid, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos hden]
  have hnum : 4 * |d2R - -(t ^ 2 * D / 4) * d2G| ≤ 4 * ε :=
    mul_le_mul_of_nonneg_left herr (by norm_num)
  have h1 : 4 * |d2R - -(t ^ 2 * D / 4) * d2G| / (t ^ 2 * d2G) ≤ 4 * ε / (t ^ 2 * d2G) :=
    div_le_div_of_nonneg_right hnum hden.le
  have hε : 0 ≤ ε := (abs_nonneg _).trans herr
  have h2 : 4 * ε / (t ^ 2 * d2G) ≤ 4 * ε / (t ^ 2 * (1 / 28)) := by
    apply div_le_div_of_nonneg_left (by positivity)
      (mul_pos (sq_pos_of_pos ht) (by norm_num))
      (mul_le_mul_of_nonneg_left hG (sq_nonneg t))
  refine (h1.trans h2).trans_eq ?_
  field_simp
  ring

/-! ## Part 3: Smooth boundary-patch recovery vs. measurable nonuniqueness (Family 365) -/

/-- Abstract inverse-problem channel mapping geometric/gauge structures `X`
(up to equivalence `Eqv`) to boundary or bulk measurement records `Obs`. -/
structure InverseChannel (X Obs : Type*) where
  measure : X → Obs
  eqv : X → X → Prop

/-- A subclass `S ⊆ X` has unique inverse recovery if equal measurements
force equivalence (`LOCAL_QUANTUM_GEOMETRY.md` on smooth compact `(M,g,V,A)`,
or Family 365 on smooth metric + unitary rank-2 connection from one patch). -/
def UniqueRecovery {X Obs : Type*} (ch : InverseChannel X Obs) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ch.measure x = ch.measure y → ch.eqv x y

/-- A counterexample pair `(x, y)` in a broader regularity class `B` witnesses
the sharp failure of uniqueness when regularity is dropped (e.g., Family 365's
bounded measurable scalar conductivities on `B(0,3) ⊂ ℝ³`). -/
def NonUniquenessWitness {X Obs : Type*} (ch : InverseChannel X Obs) (B : Set X) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, ch.measure x = ch.measure y ∧ ¬ ch.eqv x y

/-- If a broad class `B` contains a nonuniqueness witness, then `B` cannot
satisfy unique recovery; any uniqueness theorem on `S ⊆ B` strictly requires
regularity excluding at least one member of every witness pair. -/
theorem regularity_strictly_necessary {X Obs : Type*} (ch : InverseChannel X Obs)
    {S B : Set X} (hU : UniqueRecovery ch S) (hN : NonUniquenessWitness ch B) :
    ¬ UniqueRecovery ch B ∧ ∃ x ∈ B, x ∉ S := by
  obtain ⟨x, hxB, y, hyB, hmeas, hneq⟩ := hN
  refine ⟨fun hUB => hneq (hUB x hxB y hyB hmeas), ?_⟩
  by_contra! hsub
  exact hneq (hU x (hsub x hxB) y (hsub y hyB) hmeas)

/-! ## Part 4: Semiclassical six-body non-commuting limits & entanglement regulator (Family 391) -/

/-- Non-commuting double limits in Family 391 Paper V:
for fixed `ℏ > 0`, unitarity forces `lim_{R→∞} P(ℏ, R) = 1`;
for fixed finite detector radius `R`, the semiclassical limit gives
`lim_{ℏ→0⁺} P(ℏ, R) = p_cl(R)` with `lim_{R→∞} p_cl(R) = p_surv < 1`.
Then the iterated limits differ by the exact classical explosion probability
`1 - p_surv > 0`. -/
theorem semiclassical_limits_fail_to_commute
    (P : ℝ → ℝ → ℝ) (p_cl : ℝ → ℝ) (p_surv : ℝ)
    (hsurv_lt : p_surv < 1)
    (h_unitary : ∀ h > 0, Tendsto (fun R => P h R) atTop (𝓝 1))
    (h_semi : ∀ R, Tendsto (fun h => P h R) (𝓝[>] 0) (𝓝 (p_cl R)))
    (h_cl_surv : Tendsto p_cl atTop (𝓝 p_surv)) :
    ∃ L_quantum L_semi : ℝ,
      Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 L_quantum) ∧
      (∀ h > 0, Tendsto (fun R => P h R) atTop (𝓝 L_quantum)) ∧
      (∀ R, Tendsto (fun h => P h R) (𝓝[>] 0) (𝓝 (p_cl R))) ∧
      Tendsto p_cl atTop (𝓝 L_semi) ∧
      L_quantum - L_semi = 1 - p_surv ∧ 0 < L_quantum - L_semi := by
  refine ⟨1, p_surv, tendsto_const_nhds, h_unitary, h_semi, h_cl_surv, rfl, by linarith⟩

/-- Finite-`ℏ` / finite-dimension regulator theorem:
if a quantum subsystem with effective Hilbert-space dimension `N(h)` obeys
the deterministic bipartite entropy ceiling `S(h) ≤ log (N(h))` (as in
`LayerC/PageCurve.lean`), and the semiclassical entanglement entropy diverges
as `h → 0⁺` (as proved for six-body Newtonian gravity in Family 391 Paper V),
then the effective accessible Hilbert-space dimension `N(h)` must diverge
faster than every finite bound as `h → 0⁺`. -/
theorem diverging_entanglement_forces_diverging_dimension
    (S : ℝ → ℝ) (N : ℝ → ℝ)
    (hN_pos : ∀ h > 0, 0 < N h)
    (h_ceiling : ∀ h > 0, S h ≤ Real.log (N h))
    (h_div : Tendsto S (𝓝[>] 0) atTop) :
    Tendsto N (𝓝[>] 0) atTop := by
  rw [tendsto_atTop] at h_div ⊢
  intro M
  have hlog := h_div (Real.log (max M 1))
  filter_upwards [hlog, self_mem_nhdsWithin] with h hSh hh
  have hh0 : 0 < h := hh
  have h1 : Real.log (max M 1) ≤ Real.log (N h) := hSh.trans (h_ceiling h hh0)
  have hmax_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have h2 : max M 1 ≤ N h := (Real.log_le_log_iff hmax_pos (hN_pos h hh0)).mp h1
  exact (le_max_left M 1).trans h2

/-- Quantitative exponential lower bound on effective dimension from an
entanglement floor `M ≤ S(h)`: `exp M ≤ N(h)`. -/
theorem effective_dimension_exp_lower_bound {S N M : ℝ}
    (hN : 0 < N) (hceil : S ≤ Real.log N) (hfloor : M ≤ S) :
    Real.exp M ≤ N := by
  have h1 : M ≤ Real.log N := hfloor.trans hceil
  calc
    Real.exp M ≤ Real.exp (Real.log N) := Real.exp_le_exp.mpr h1
    _ = N := Real.exp_log hN

end

end UnifiedTheory.Audit.BoundaryPatchQuantumGeometry
