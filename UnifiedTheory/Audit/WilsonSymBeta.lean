/-
Operator Ward cancellation, radial integrals and scale sums for the
sym27 stationary determinant. The gauge choice, inverse bounds, angular
reduction and local classical construction are analytic inputs.
-/
import UnifiedTheory.Audit.WilsonMasked
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSymBeta
open Filter MeasureTheory
open scoped Topology Interval

/-- Q is the gauge-invariant joint form. B denotes the adjoint of the
gauge condition L. One may extend the two spaces to their direct sum.
The two inverses are only used on the indicated sides. -/
theorem ward {R : Type*} [Ring R] [Algebra ℝ R]
    (Q D B L M Z U V : R) (s : ℝ)
    (gauge : Q * D = 0)
    (left : U * (Q + B * L + s • M) = 1)
    (right : (L * D + s • Z) * V = 1) :
    U * B - D * V = s • (U * (B * Z - M * D) * V) := by
  have e : B * (L * D + s • Z) - (Q + B * L + s • M) * D =
      s • (B * Z - M * D) := by
    simp only [mul_add, add_mul, gauge, mul_smul_comm, smul_mul_assoc,
      mul_assoc, smul_sub]
    abel
  calc
    _ = U * (B * (L * D + s • Z) - (Q + B * L + s • M) * D) * V := by
          rw [mul_sub, sub_mul, ← mul_assoc U B, mul_assoc (U * B), right,
            mul_one, ← mul_assoc U _ D, left, one_mul]
    _ = _ := by rw [e, mul_smul_comm, smul_mul_assoc]

/-- The angular average uses two of the four Euclidean coordinates. -/
theorem angular (p μ R : ℝ) (hr : (p + μ) * R = 1) :
    -R ^ 3 + 2 * (p / 2) * R ^ 4 + 4 * R ^ 3 =
      4 * R ^ 3 - μ * R ^ 4 := by
  linear_combination R ^ 3 * hr

/-- The radial bound after the matched gauge cancellation has a
primitive with a uniform upper bound at every cutoff. -/
theorem regulator_integral {m b : ℝ} (hm : 0 < m) (hb : 0 ≤ b) :
    (∫ x in (0 : ℝ)..b, m ^ 2 * x ^ 3 / (x + m) ^ 5) =
       m / 4 * (b / (b + m)) ^ 4 := by
  let F := fun x : ℝ => m / 4 * (x / (x + m)) ^ 4
  let f := fun x : ℝ => m ^ 2 * x ^ 3 / (x + m) ^ 5
  have hxpos : ∀ x ∈ Set.uIcc 0 b, 0 < x + m := by
    intro x hx
    rw [Set.uIcc_of_le hb] at hx
    exact add_pos_of_nonneg_of_pos hx.1 hm
  have hd : ∀ x ∈ Set.uIcc 0 b, HasDerivAt F (f x) x := by
    intro x hx
    have hn := (hxpos x hx).ne'
    have h := hasDerivAt_id' x
    have he := ((((h.div (h.add_const m) hn).pow 4)).const_mul (m / 4))
    unfold F f
    convert he using 1
    norm_num [Pi.div_apply]
    field_simp [hn]
  have hi : ContinuousOn f (Set.uIcc 0 b) := by
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => pow_ne_zero _ (hxpos x hx).ne'
  simpa [F,f] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable

theorem regulator_bound {m b : ℝ} (hm : 0 < m) (hb : 0 ≤ b) :
    (∫ x in (0 : ℝ)..b, m ^ 2 * x ^ 3 / (x + m) ^ 5) ≤ m / 4 := by
  rw [regulator_integral hm hb]
  have h : b / (b + m) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) h)

def radial (μ x : ℝ) : ℝ :=
  x ^ 3 * (4 / (x ^ 2 + μ) ^ 3 - μ / (x ^ 2 + μ) ^ 4)

def cut (μ x : ℝ) : ℝ := x ^ 2 / (x ^ 2 + μ)

/-- The cutoff computation includes both the vector spin and the
scalar orbital term. The sphere measure and color multiplicity are
applied after this integral. -/
theorem radial_integral {μ : ℝ} (hμ : 0 < μ) (b : ℝ) :
    (∫ x in (0 : ℝ)..b, radial μ x) =
       (9 * (cut μ b) ^ 2 + 2 * (cut μ b) ^ 3) / (12 * μ) := by
  let F := fun x => (9 * (cut μ x) ^ 2 + 2 * (cut μ x) ^ 3) / (12 * μ)
  have hd : ∀ x ∈ Set.uIcc 0 b, HasDerivAt F (radial μ x) x := by
    intro x _
    have h := (hasDerivAt_id' x).pow 2
    have hn : x ^ 2 + μ ≠ 0 := by positivity
    have he := h.div (h.add_const μ) hn
    have hf := (((he.pow 2).const_mul 9).add ((he.pow 3).const_mul 2)).div_const (12 * μ)
    unfold F radial cut
    convert hf using 1
    norm_num [Pi.div_apply, Pi.pow_apply]
    field_simp [hn]
    ring
  have hi : Continuous (radial μ) := by
    unfold radial
    fun_prop (disch := intros; positivity)
  simpa [F,cut] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hi.intervalIntegrable 0 b)

theorem radial_limit {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun b => ∫ x in (0 : ℝ)..b, radial μ x) atTop
      (𝓝 (11 / (12 * μ))) := by
  have ht : Tendsto (fun x : ℝ => x ^ 2 + μ) atTop atTop :=
    tendsto_atTop_mono (f := fun x : ℝ => x ^ 2) (fun _ => le_add_of_nonneg_right hμ.le)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hz : Tendsto (fun x : ℝ => μ / (x ^ 2 + μ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hc : Tendsto (cut μ) atTop (𝓝 1) := by
    have hc' : cut μ = fun x : ℝ => 1 - μ / (x ^ 2 + μ) := by
      ext x
      unfold cut
      have : x ^ 2 + μ ≠ 0 := by positivity
      field_simp
      ring
    rw [hc']
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  simp_rw [radial_integral hμ]
  have ht' := (((hc.pow 2).const_mul 9).add ((hc.pow 3).const_mul 2)).div_const (12 * μ)
  norm_num at ht'
  exact ht'

/-- At one loop the incoming quadratic curvature coefficient has
weight one. This is the determinant sum after scale composition. -/
theorem endpoint_sum (b c : ℕ → ℝ) (v : ℝ)
    (step : ∀ j, b j = v + 2 * (c (j+1) - c j)) (j n : ℕ) :
    (∑ i ∈ Finset.range n, b (j+i)) = n * v + 2 * (c (j+n) - c j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, step, Nat.cast_succ, ← Nat.add_assoc]
    ring

theorem bounded_endpoints (b c : ℕ → ℝ) (v C : ℝ)
    (step : ∀ j, b j = v + 2 * (c (j+1) - c j))
    (bound : ∀ j, |c j| ≤ C) (j n : ℕ) :
    |(∑ i ∈ Finset.range n, b (j+i)) - n * v| ≤ 4 * C := by
  rw [endpoint_sum b c v step]
  obtain ⟨hm,hp⟩ := abs_le.mp (bound (j+n))
  obtain ⟨hn,hq⟩ := abs_le.mp (bound j)
  rw [abs_le]
  constructor <;> linarith

end UnifiedTheory.Audit.WilsonSymBeta
