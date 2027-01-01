/-
Selected reductions in WEYL_CLOCK_SADDLE.md.
Geometric inputs, packet reduction, and continuum convergence are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WeylClockSaddle
open Filter Topology

/-- Pauli positive cone in a fixed real basis. -/
def future (v : Fin 4 → ℝ) : Prop :=
  0 ≤ v 0 ∧ (v 1)^2 + (v 2)^2 + (v 3)^2 ≤ (v 0)^2

theorem cone_pointed (v : Fin 4 → ℝ) (hp : future v) (hn : future (-v)) : v = 0 := by
  unfold future at hp hn
  simp only [Pi.neg_apply] at hn
  have hv : v 0 = 0 := by linarith [hp.1,hn.1]
  have hq := hp.2
  rw [hv] at hq
  funext i
  simp only [Pi.zero_apply]
  fin_cases i
  · exact hv
  · change v 1 = 0
    apply sq_eq_zero_iff.mp
    linarith only [hq,sq_nonneg (v 1),sq_nonneg (v 2),sq_nonneg (v 3)]
  · change v 2 = 0
    apply sq_eq_zero_iff.mp
    linarith only [hq,sq_nonneg (v 1),sq_nonneg (v 2),sq_nonneg (v 3)]
  · change v 3 = 0
    apply sq_eq_zero_iff.mp
    linarith only [hq,sq_nonneg (v 1),sq_nonneg (v 2),sq_nonneg (v 3)]

/-- A continuous limiting coefficient vanishes on every covector.
The two cone hypotheses are the opposite-ray limits for the clock Hessian. -/
theorem vanishing_matrix (B H : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hs : Function.Surjective H) (hp : ∀ x, future (B (H x))) : B = 0 := by
  apply LinearMap.ext
  intro w
  obtain ⟨x,rfl⟩ := hs w
  have hn := hp (-x)
  rw [map_neg,map_neg] at hn
  rw [cone_pointed _ (hp x) hn]
  rfl

/-- Kernel direction of a linear first jet, tested with both perturbations. -/
theorem first_jet_kernel (A H : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hi : Function.Injective A) (hj : Function.Injective H) (v : Fin 4 → ℝ)
    (hp : future (A (H v))) (hn : future (-(A (H v)))) : v = 0 := by
  apply hj
  apply hi
  rw [map_zero,map_zero,cone_pointed _ hp hn]

/-- Two noncollinear real vectors cannot span a totally null plane of index one.
This identity controls the three time-space components. -/
theorem null_wedge (t x y z s a b c : ℝ) (hn : x^2+y^2+z^2 = t^2)
    (hm : a^2+b^2+c^2 = s^2) (ho : x*a+y*b+z*c = t*s) :
    (t*a-s*x)^2+(t*b-s*y)^2+(t*c-s*z)^2 = 0 := by
  calc
    _ = t^2*(a^2+b^2+c^2)+s^2*(x^2+y^2+z^2)-2*t*s*(x*a+y*b+z*c) := by ring
    _ = 0 := by rw [hn,hm,ho]; ring

/-- The two scalar primitives in the nonexpanding eigenform argument. -/
theorem two_ends_forbid_drift (k : ℝ) (hf : 0 ≤ k) (hp : k ≤ 0) : k = 0 :=
  le_antisymm hp hf

theorem sign_crossing_impossible (u : ℝ → ℝ) (h0 : u 0 = 0)
    (hp : ∀ x : ℝ, 0 < x → u x ≤ 0) (d : ℝ) (hd : 0 < d)
    (hu : HasDerivAt u d 0) : False := by
  have h := hu.tendsto_slope_zero_right
  have ht := (h.eventually (Ioi_mem_nhds hd)).and
    (self_mem_nhdsWithin : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), x ∈ Set.Ioi 0)
  obtain ⟨x, hx, hx0⟩ := ht.exists
  have hpos : 0 < x := hx0
  change 0 < x⁻¹ • (u (0+x)-u 0) at hx
  simp only [zero_add,h0,sub_zero,smul_eq_mul] at hx
  have hbad := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (hp x hpos)
  linarith

/-- Gram determinant and Rayleigh witnesses for the hidden-collinearity example. -/
theorem column_witness (c s : ℝ) (hu : c^2+s^2 = 1) :
    (1-c)^2+s^2 = 2*(1-c) ∧ (1+c)^2+s^2 = 2*(1+c) ∧
    1-c^2 = s^2 := by
  constructor
  · linarith
  constructor <;> linarith

theorem gram_from_cross (a b c x y z : ℝ) :
    ((a+x)^2+(b+y)^2+(c+z)^2-(a^2+b^2+c^2)-(x^2+y^2+z^2))/2 =
    a*x+b*y+c*z := by ring

/-- A multiplicative error in each column is not amplified by near-collinearity
on a left test vector. a,b,c are the three projected column components. -/
theorem three_projections (a b c s t u d : ℝ)
    (hs : d^2 ≤ s^2 ∧ s^2 ≤ 1) (ht : d^2 ≤ t^2 ∧ t^2 ≤ 1) (hu : d^2 ≤ u^2 ∧ u^2 ≤ 1) :
    d^2*(a^2+b^2+c^2) ≤ (s*a)^2+(t*b)^2+(u*c)^2 ∧
    (s*a)^2+(t*b)^2+(u*c)^2 ≤ a^2+b^2+c^2 := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hs.1 (sq_nonneg a),
      mul_le_mul_of_nonneg_right ht.1 (sq_nonneg b),
      mul_le_mul_of_nonneg_right hu.1 (sq_nonneg c)]
  · linarith only [mul_le_mul_of_nonneg_right hs.2 (sq_nonneg a),
      mul_le_mul_of_nonneg_right ht.2 (sq_nonneg b),
      mul_le_mul_of_nonneg_right hu.2 (sq_nonneg c)]

/-- The signed branch root p = x + u sin p, |u| ≤ 1-δ. -/
theorem branch_root_bound (x u p δ : ℝ) (hd : 0 < δ)
    (hu : |u| ≤ 1-δ) (he : p = x + u * Real.sin p) : |p| ≤ |x|/δ := by
  have h : |u * Real.sin p| ≤ (1-δ) * |p| := by
    rw [abs_mul]
    exact mul_le_mul hu Real.abs_sin_le_abs (abs_nonneg _) ((abs_nonneg u).trans hu)
  have hp := abs_add_le x (u * Real.sin p)
  rw [← he] at hp
  apply (le_div_iff₀ hd).mpr
  linarith

/-- Finite-spacing Jacobians give the axial Pauli coefficient. -/
theorem axial_response (b v cp cm : ℝ) (hb : 0 < b) :
    ((1+b*v*cm)-(1-b*v*cp))/(2*b) = v*((cp+cm)/2) := by
  field_simp
  ring

/-- Inverting 1 minus the measured Jacobian is well conditioned on the chosen branch. -/
theorem inversion_margin (t a δ : ℝ) (hd : 0 < δ) (ha : 0 ≤ a)
    (hc : 1-δ/2 ≤ t) (hv : a ≤ 1-δ) (ht : t ≤ 1) :
    0 < 1-a*t ∧ δ/2 ≤ (t-a)/(1-a*t) := by
  have hp : 0 < 1-a*t := by nlinarith
  refine ⟨hp, (le_div_iff₀ hp).mpr ?_⟩
  have ht' : 0 ≤ t := by linarith
  have := mul_nonneg hd.le (mul_nonneg ha ht')
  linarith

/-- A unit packet on m raw sites cannot carry coherent anticommutator weight > m.
Here the packet inequality itself is a separate input. -/
theorem packet_sites (r L m C eps : ℝ) (hr : 0 < r) (hl : 0 < L)
    (hc : (1-eps)/(L*r) ≤ C) (hm : C ≤ m) :
    1-eps ≤ m*(L*r) := (div_le_iff₀ (by positivity : 0 < L*r)).mp (hc.trans hm)

/-- Algebra of the three-dimensional sampling radius at a linear response zero. -/
theorem packet_radius (r a L m D eps : ℝ) (hr : 0 < r) (ha : 0 < a) (hl : 0 < L)
    (hc : 1-eps ≤ m*(L*r)) (hm : m ≤ D*(r/a)^3) :
    (1-eps)*a^3 ≤ D*L*r^4 := by
  have h := hc.trans (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ L*r))
  field_simp at h
  linarith only [h]

/-- Arithmetic-geometric mean on the three singular values of a sphere map. -/
theorem shell_jacobian (a b c : ℝ) :
    27*(a*b*c)^2 ≤ (a^2+b^2+c^2)^3 := by
  have h : 0 ≤ (a^2-b^2)^2*(a^2+b^2+7*c^2)+(b^2-c^2)^2*(b^2+c^2+7*a^2)
      +(c^2-a^2)^2*(c^2+a^2+7*b^2) := by positivity
  linarith only [h]

theorem index_budget (n₀ n₁ n₂ n₃ n₄ : ℕ)
    (hχ : n₀ + n₂ + n₄ = n₁ + n₃)
    (hin : n₀ + 1 ≤ n₁) (hout : n₄ + 1 ≤ n₃) :
    4 ≤ n₀+n₁+n₂+n₃+n₄ ∧ n₂ ≥ 2 := by omega

/-- The Pauli cone is closed along every converging positive sequence. -/
theorem positive_limit (u : ℕ → Fin 4 → ℝ) (v : Fin 4 → ℝ)
    (ht : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i)))
    (hp : ∀ᶠ n in atTop, future (u n)) : future v := by
  constructor
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds (ht 0) (hp.mono (fun n hn => hn.1))
  · exact le_of_tendsto_of_tendsto
      ((((ht 1).pow 2).add ((ht 2).pow 2)).add ((ht 3).pow 2))
      ((ht 0).pow 2) (hp.mono (fun n hn => hn.2))

theorem vanishing_from_probes (B H : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hs : Function.Surjective H) (u : (Fin 4 → ℝ) → ℕ → Fin 4 → ℝ)
    (ht : ∀ x i, Tendsto (fun n => u x n i) atTop (𝓝 (B (H x) i)))
    (hp : ∀ x, ∀ᶠ n in atTop, future (u x n)) : B = 0 :=
  vanishing_matrix B H hs fun x => positive_limit (u x) _ (ht x) (hp x)

/-- An even leading coefficient sends opposite clock gradients into opposite cones. -/
theorem even_order_kernel (B : (Fin 4 → ℝ) → (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (H : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (he : ∀ x, B (-x) = B x)
    (hp : ∀ x, future (B x (H x))) (x : Fin 4 → ℝ) : B x (H x) = 0 := by
  have hn := hp (-x)
  rw [he,map_neg,map_neg] at hn
  exact cone_pointed _ (hp x) hn

/-- A bounded angular part and unbounded log radii on the positive and
negative sides exclude any logarithmic drift of a time function. -/
theorem log_drift_vanishes (k B : ℝ)
    (hf : ∀ R : ℝ, ∃ r : ℝ, R ≤ r ∧ -B ≤ k*r)
    (hp : ∀ R : ℝ, ∃ r : ℝ, R ≤ r ∧ k*r ≤ B) :
    k = 0 := by
  apply two_ends_forbid_drift
  · by_contra! hk
    obtain ⟨r,hr,hl⟩ := hf ((-B)/k + 1)
    have h := mul_le_mul_of_nonpos_left hr hk.le
    rw [mul_add, mul_div_cancel₀ _ hk.ne] at h
    linarith
  · by_contra! hk
    obtain ⟨r,hr,hl⟩ := hp (B/k + 1)
    have h := mul_le_mul_of_nonneg_left hr hk.le
    rw [mul_add, mul_div_cancel₀ _ hk.ne'] at h
    linarith

/-- In a linearly vanishing symbol with a null direction in the first
coefficient, the condition number has an inverse-radius lower bound. -/
theorem condition_blowup {r lo hi c D : ℝ}
    (hr : 0 < r) (hlo : 0 < lo) (hc : 0 < c) (hd : 0 < D)
    (hmin : lo ≤ D*r^2) (hmax : c*r ≤ hi) :
    c/(D*r) ≤ hi/lo := by
  apply (div_le_div_iff₀ (by positivity : 0 < D*r) hlo).mpr
  linarith only [mul_le_mul_of_nonneg_left hmin hc.le,
    mul_le_mul_of_nonneg_right hmax (show 0 ≤ D*r by positivity)]

/-- The scalar factor of the measured response cancels in its normalized map. -/
theorem normalization_freedom {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (y : ℝ) :
    (t*y)/(t*b) = y/b := by
  field_simp

/-- Two mixed Weyl identities on different axes force equality of two eigenvalues,
even though both radial derivatives are free. -/
theorem force_radial_pair (a c d f : ℝ)
    (h1 : a*c+a*f-c^2-c*d = 0) (h2 : a^2-a*c+a*f-c*d = 0) : a = c := by
  have h : (a-c)^2 = 0 := by linarith only [h1,h2]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

def radF (v : ℝ) := v + 2 + 1/v

theorem radF_floor {v : ℝ} (hv : 0 < v) : 4 ≤ radF v := by
  unfold radF
  field_simp
  linarith only [sq_nonneg (v-1)]

def ratio (a : ℝ → ℝ) (s : ℝ) := radF (a s) / s^2

theorem ratio_deriv {a : ℝ → ℝ} {s d : ℝ} (hs : 0 < s) (hp : 0 < a s)
    (ha : HasDerivAt a d s) (ho : (a s-1)*(s*d) = 2*a s*(a s+1)) :
    HasDerivAt (ratio a) 0 s := by
  have hu := ((ha.add_const 2).add ((hasDerivAt_const s (1:ℝ)).div ha hp.ne'))
  have hv := hu.div ((hasDerivAt_id' s).pow 2) (by simpa using (pow_ne_zero 2 hs.ne'))
  convert hv using 1
  dsimp
  field_simp
  linarith only [congrArg (fun z => (a s+1)*s*z) ho,
    congrArg (fun z => (a s+1)*z) ho]

/-- The remaining spatial factor cannot be positive and satisfy the vanishing
Weyl equation through all the scales of a punctured interval. -/
theorem radial_no_flat {a da : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (pos : ∀ s ∈ Set.Ioc 0 S, 0 < a s)
    (diff : ∀ s ∈ Set.Ioc 0 S, HasDerivAt a (da s) s)
    (ode : ∀ s ∈ Set.Ioc 0 S, (a s-1)*(s*da s) = 2*a s*(a s+1)) : False := by
  let K := radF (a S)
  have hK : 4 ≤ K := radF_floor (pos S ⟨hS,le_rfl⟩)
  have hk : 0 < K+1 := by linarith
  let t := S/(K+1)
  have ht : 0 < t := div_pos hS hk
  have hl : t < S := by
    change S/(K+1) < S
    rw [div_lt_iff₀ hk]
    nlinarith
  have hr (s) (h : s ∈ Set.Icc t S) : HasDerivAt (ratio a) 0 s := by
    have hh : s ∈ Set.Ioc 0 S := ⟨ht.trans_le h.1,h.2⟩
    exact ratio_deriv hh.1 (pos s hh) (diff s hh) (ode s hh)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (ratio a) (fun _ => 0) hl
    (fun x hx => (hr x hx).continuousAt.continuousWithinAt)
    (fun x hx => hr x (Set.Ioo_subset_Icc_self hx))
  have hz := sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr hl).ne')
  change K/S^2 = radF (a t) / (S/(K+1))^2 at hz
  field_simp at hz
  have hm := radF_floor (pos t ⟨ht,hl.le⟩)
  nlinarith only [hz, hK, mul_le_mul_of_nonneg_right hm (sq_nonneg (K+1)),sq_nonneg K]

end UnifiedTheory.Audit.WeylClockSaddle
