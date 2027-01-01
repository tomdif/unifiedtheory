import YM.Euclid.Test
import YM.Space.Orthogonal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Pi

/-!
One radial bump for every insertion, arity and word. A smooth bump of
the squared Euclidean norm is radial by construction. Products are
normalized using the upstream volume on Points, including arity zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open YM MeasureTheory Function Set Filter Metric WithLp
open scoped BigOperators Topology ContDiff

def localRadius (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem localRadius_pos (j : ℕ) : 0 < localRadius j := by
  unfold localRadius
  positivity

theorem localRadius_limit : Tendsto localRadius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def bumpSeed (j : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨localRadius j ^ 2 / 2, localRadius j ^ 2,
    half_pos (sq_pos_of_pos (localRadius_pos _)),
    half_lt_self (sq_pos_of_pos (localRadius_pos _))⟩

def radialBase (j : ℕ) (y : E4) : ℝ := bumpSeed j (‖y‖ ^ 2)

theorem radialBase_smooth (j : ℕ) : ContDiff ℝ ∞ (radialBase j) :=
  (bumpSeed j).contDiff.comp (contDiff_norm_sq ℝ)

theorem radialBase_support (j : ℕ) :
    support (radialBase j) = ball 0 (localRadius j) := by
  ext y
  change ‖y‖ ^ 2 ∈ support (bumpSeed j) ↔ _
  rw [(bumpSeed j).support_eq, mem_ball, mem_ball, dist_zero_right, dist_zero_right,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_lt_sq₀ (norm_nonneg _) (localRadius_pos j).le

theorem radialBase_mass_pos (j : ℕ) : 0 < ∫ y, radialBase j y := by
  have hc : HasCompactSupport (radialBase j) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (localRadius j))
      (by rw [radialBase_support]; exact ball_subset_closedBall)
  have hi : Integrable (radialBase j) :=
    (radialBase_smooth j).continuous.integrable_of_hasCompactSupport hc
  have hp : 0 ≤ radialBase j := fun _ => (bumpSeed j).nonneg
  rw [integral_pos_iff_support_of_nonneg hp hi, radialBase_support]
  exact Metric.measure_ball_pos volume _ (localRadius_pos j)

/-- The arguments are the common localization index, center and sample. -/
def localBump (j : ℕ) (x y : E4) : ℝ := radialBase j (y - x) / ∫ z, radialBase j z

theorem localBump_nonneg (j : ℕ) (x y : E4) : 0 ≤ localBump j x y :=
  div_nonneg (bumpSeed j).nonneg (radialBase_mass_pos j).le

theorem localBump_ne_zero (j : ℕ) (x y : E4) :
    localBump j x y ≠ 0 ↔ dist y x < 1 / ((j : ℝ) + 1) := by
  rw [localBump, div_ne_zero_iff, and_iff_left (radialBase_mass_pos j).ne',
    ← mem_support, radialBase_support, mem_ball, dist_zero_right, dist_eq_norm]
  rfl

theorem localBump_support (j : ℕ) (x : E4) :
    support (localBump j x) = ball x (localRadius j) := by
  ext y
  exact localBump_ne_zero j x y

theorem localBump_tsupport (j : ℕ) (x : E4) :
    tsupport (localBump j x) = closedBall x (localRadius j) := by
  rw [tsupport, localBump_support, closure_ball _ (localRadius_pos j).ne']

theorem localBump_smooth (j : ℕ) (x : E4) : ContDiff ℝ ∞ (localBump j x) :=
  ((radialBase_smooth j).comp (contDiff_id.sub (contDiff_const (c := x)))).div_const _

theorem localBump_integral (j : ℕ) (x : E4) : (∫ y, localBump j x y) = 1 := by
  unfold localBump
  rw [integral_div, integral_sub_right_eq_self, div_self (radialBase_mass_pos j).ne']

theorem localBump_radial (j : ℕ) {x y x' y' : E4} (h : dist y x = dist y' x') :
    localBump j x y = localBump j x' y' := by
  rw [dist_eq_norm, dist_eq_norm] at h
  simp only [localBump, radialBase, h]

theorem localBump_isometry (j : ℕ) (x y : E4) {f : E4 → E4} (hf : Isometry f) :
    localBump j (f x) (f y) = localBump j x y :=
  localBump_radial j (hf.dist_eq _ _)

theorem localBump_translate (j : ℕ) (x y d : E4) :
    localBump j (x + d) (y + d) = localBump j x y :=
  localBump_radial j (dist_add_right _ _ _)

theorem localBump_reflect (j : ℕ) (x y : E4) (a : Axis) :
    localBump j (Ortho.move (Signed.reflect a) x) (Ortho.move (Signed.reflect a) y) =
      localBump j x y :=
  localBump_isometry j x y (Ortho.motion (Signed.reflect a)).isometry

variable {n : ℕ}

def productBump (x : Points n) (j : ℕ) (y : Points n) : ℝ :=
  ∏ i, localBump j (x i) (y i)

theorem productBump_smooth (x : Points n) (j : ℕ) : ContDiff ℝ ∞ (productBump x j) := by
  apply contDiff_prod (f := fun i (y : Points n) => localBump j (x i) (y i))
  exact fun i _ => (localBump_smooth j (x i)).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => E4) i).contDiff

theorem productBump_nonneg (x : Points n) (j : ℕ) (y : Points n) :
    0 ≤ productBump x j y :=
  Finset.prod_nonneg fun i _ => localBump_nonneg j (x i) (y i)

theorem productBump_integral (x : Points n) (j : ℕ) : (∫ y, productBump x j y) = 1 := by
  let H : (Fin n → E4) → ℝ := fun z => ∏ i, localBump j (x i) (z i)
  have hc : Continuous H :=
    continuous_finsetProd _ fun i _ => (localBump_smooth j (x i)).continuous.comp
      (continuous_apply i)
  have hm := integral_map (μ := (volume : Measure (Points n)))
    (Points.volume_product n).measurable.aemeasurable
    hc.aestronglyMeasurable
  rw [(Points.volume_product n).map_eq] at hm
  change (∫ y : Points n, H (ofLp y)) = 1
  rw [← hm]
  exact (integral_fin_nat_prod_volume_eq_prod
    (E := fun _ : Fin n => E4) (fun i => localBump j (x i))).trans
      (by simp only [localBump_integral, Finset.prod_const_one])

theorem productBump_ne_zero (x : Points n) (j : ℕ) (y : Points n) :
    productBump x j y ≠ 0 ↔ ∀ i, dist (y i) (x i) < localRadius j := by
  simp only [productBump, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const,
    localBump_ne_zero, localRadius]

def productRadius (n j : ℕ) : ℝ := Real.sqrt n * localRadius j

theorem productRadius_limit (n : ℕ) : Tendsto (productRadius n) atTop (𝓝 0) := by
  have h := localRadius_limit.const_mul (Real.sqrt n)
  rw [mul_zero] at h
  exact h

theorem productBump_support (x : Points n) (j : ℕ) :
    support (productBump x j) ⊆ closedBall x (productRadius n j) := by
  intro y hy
  have h := (productBump_ne_zero x j y).mp hy
  rw [mem_closedBall, productRadius]
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) (localRadius_pos j).le)).mp
  rw [PiLp.dist_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (Finset.sum_le_sum (s := Finset.univ) (f := fun i => dist (y i) (x i) ^ 2)
    (g := fun _ => localRadius j ^ 2) (fun i _ => pow_le_pow_left₀ dist_nonneg (h i).le 2)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem productBump_tsupport (x : Points n) (j : ℕ) :
    tsupport (Complex.ofRealCLM ∘ productBump x j) ⊆ closedBall x (productRadius n j) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  apply productBump_support x j
  intro h
  exact hy (by simp [h])

/-- The test is zero until the closed support lies in the configuration
domain. The same single-point bump is used in every slot on the tail. -/
def productTest (x : Points n) (j : ℕ) : Test n := by
  classical
  exact if h : closedBall x (productRadius n j) ⊆ conf n then
    ⟨Complex.ofRealCLM ∘ productBump x j,
      Complex.ofRealCLM.contDiff.comp (productBump_smooth x j),
      by
        rw [HasCompactSupport]
        exact (isCompact_closedBall _ _).of_isClosed_subset
          (isClosed_tsupport _) (productBump_tsupport _ _),
      (productBump_tsupport x j).trans h⟩ else 0

theorem productRadius_small (x : Points n) {s : Set (Points n)} (hs : s ∈ 𝓝 x) :
    ∀ᶠ j in atTop, closedBall x (productRadius n j) ⊆ s := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp hs
  filter_upwards [(productRadius_limit n).eventually (gt_mem_nhds hr)] with j hj
  exact (closedBall_subset_closedBall hj.le).trans h

theorem productTest_real {x : Points n} (hx : x ∈ conf n) :
    ∀ᶠ j in atTop, ∀ y, productTest x j y = (productBump x j y : ℂ) := by
  filter_upwards [productRadius_small x ((conf_open n).mem_nhds hx)] with j hj
  intro y
  unfold productTest
  rw [dif_pos hj]
  rfl

theorem productTest_normalized {x : Points n} (hx : x ∈ conf n) :
    ∀ᶠ j in atTop, (∫ y, productTest x j y) = 1 ∧ (∫ y, ‖productTest x j y‖) = 1 := by
  filter_upwards [productTest_real hx] with j hj
  constructor
  · simp only [hj, integral_complex_ofReal, productBump_integral, Complex.ofReal_one]
  · simp only [hj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (productBump_nonneg x j _), productBump_integral]

theorem productTest_localizes {x : Points n} (hx : x ∈ conf n)
    (s : Set (Points n)) (hs : s ∈ 𝓝 x) :
    ∀ᶠ j in atTop, ∀ y, productTest x j y ≠ 0 → y ∈ s := by
  filter_upwards [productTest_real hx, productRadius_small x hs] with j hj h
  intro y hy
  apply h
  apply productBump_support
  exact fun he => hy (by rw [hj, he, Complex.ofReal_zero])

end UnifiedTheory.Clay.YangMills.WilsonBox
end
