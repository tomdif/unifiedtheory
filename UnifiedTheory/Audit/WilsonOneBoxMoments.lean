/-
Moment bounds for `SU(2)` plaquettes, uniform in the volume and in `β ≥ 1`, and a small calculus of
families of observables with uniformly bounded moments.
-/
import UnifiedTheory.Audit.WilsonOneBoxPlaquette
import UnifiedTheory.Audit.WilsonOneBoxWeak
import Mathlib.Analysis.Quaternion

set_option autoImplicit false
set_option linter.style.whitespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open MeasureTheory Filter Topology
open UnifiedTheory.Clay.YangMills
open UnifiedTheory.Clay.YangMills.RegulatedGauge
open UnifiedTheory.Clay.YangMills.SU2QuaternionEquivalence
open UnifiedTheory.Clay.YangMills.SU2QuaternionCoordinates

namespace SU2
local notation "χ" => chi defining
abbrev HH := Quaternion ℝ

/-! ### Quaternion coordinates -/
def qq (A : SU2) : HH := fromMatrix (A : Matrix (Fin 2) (Fin 2) ℂ)
lemma toMatrix_qq (A : SU2) : toMatrix (qq A) = (A : Matrix (Fin 2) (Fin 2) ℂ) := toMatrix_fromMatrix A
lemma qq_mul (A B : SU2) : qq (A * B) = qq A * qq B := by
  have h : toMatrix (qq A * qq B) = ((A * B : SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [toMatrix_mul, toMatrix_qq, toMatrix_qq]; rfl
  unfold qq at *; rw [← h, fromMatrix_toMatrix]
lemma qq_one : qq 1 = 1 := by
  have h : toMatrix (1 : HH) = ((1 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by rw [toMatrix_one]; rfl
  unfold qq; rw [← h, fromMatrix_toMatrix]
lemma qq_normSq (A : SU2) : Quaternion.normSq (qq A) = 1 := fromMatrix_normSq A
lemma qq_norm (A : SU2) : ‖qq A‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (qq A)
  rw [qq_normSq] at h
  nlinarith [norm_nonneg (qq A)]
lemma qq_inv (A : SU2) : qq A⁻¹ = star (qq A) := by
  have h1 : qq A⁻¹ * qq A = 1 := by rw [← qq_mul, inv_mul_cancel, qq_one]
  have h2 : qq A * star (qq A) = 1 := by rw [Quaternion.self_mul_star, qq_normSq]; rfl
  calc qq A⁻¹ = qq A⁻¹ * (qq A * star (qq A)) := by rw [h2, mul_one]
    _ = star (qq A) := by rw [← mul_assoc, h1, one_mul]
lemma qq_continuous : Continuous qq := fromMatrix_continuous.comp continuous_subtype_val
lemma chi_qq (A : SU2) : χ A = 2 * (qq A).re := chi_entry A
lemma qq_sum (A : SU2) : (qq A).re^2 + (qq A).imI^2 + (qq A).imJ^2 + (qq A).imK^2 = 1 := by
  have h := qq_normSq A
  rwa [Quaternion.normSq_def'] at h

/-- Group element with prescribed unit quaternion. -/
def ofq (q : HH) (h : Quaternion.normSq q = 1) : SU2 := unitaryToSpecialUnitary ⟨q, by
  constructor
  · rw [Quaternion.star_mul_self, h]; rfl
  · rw [Quaternion.self_mul_star, h]; rfl⟩
lemma qq_ofq (q : HH) (h) : qq (ofq q h) = q :=
  congrArg Subtype.val (fromSpecialUnitary_left ⟨q, by
    constructor
    · rw [Quaternion.star_mul_self, h]; rfl
    · rw [Quaternion.self_mul_star, h]; rfl⟩)

/-- Imaginary coordinates. -/
def im (a : Fin 3) (q : HH) : ℝ := ![q.imI, q.imJ, q.imK] a
/-- Imaginary units. -/
def eu (a : Fin 3) : HH := ![⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩] a
lemma im_add (a) (p q : HH) : im a (p+q) = im a p + im a q := by fin_cases a <;> simp [im]
lemma im_sub (a) (p q : HH) : im a (p-q) = im a p - im a q := by fin_cases a <;> simp [im]
lemma im_one (a) : im a 1 = 0 := by fin_cases a <;> simp [im]
lemma im_star (a) (q : HH) : im a (star q) = - im a q := by fin_cases a <;> simp [im]
lemma im_real_mul (a) (r : ℝ) (q : HH) : im a ((r:HH) * q) = r * im a q := by
  fin_cases a <;> simp [im]
lemma norm_sq_eq (q : HH) : ‖q‖^2 = q.re^2 + q.imI^2 + q.imJ^2 + q.imK^2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
lemma im_le (a) (q : HH) : |im a q| ≤ ‖q‖ := by
  refine abs_le_of_sq_le_sq (?_) (norm_nonneg _)
  rw [norm_sq_eq]
  fin_cases a <;> simp only [im] <;> simp <;> nlinarith [sq_nonneg q.re, sq_nonneg q.imI,
    sq_nonneg q.imJ, sq_nonneg q.imK]
lemma re_le (q : HH) : |q.re| ≤ ‖q‖ := by
  refine abs_le_of_sq_le_sq (?_) (norm_nonneg _)
  rw [norm_sq_eq]; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
lemma im_continuous (a) : Continuous (im a) := by
  fin_cases a
  · exact Quaternion.continuous_imI
  · exact Quaternion.continuous_imJ
  · exact Quaternion.continuous_imK
lemma re_eu_mul (a) (q : HH) : (eu a * q).re = - im a q := by fin_cases a <;> simp [eu, im]
lemma eu_normSq (a) (c s : ℝ) (h : c^2 + s^2 = 1) :
    Quaternion.normSq ((c:HH) + (s:HH) * eu a) = 1 := by
  rw [Quaternion.normSq_def']
  fin_cases a <;> simp [eu] <;> linarith
/-- `c + s e_a` as a group element. -/
def rot (a : Fin 3) (c s : ℝ) (h : c^2 + s^2 = 1) : SU2 := ofq _ (eu_normSq a c s h)
lemma qq_rot (a c s h) : qq (rot a c s h) = (c:HH) + (s:HH) * eu a := qq_ofq _ _
lemma chi_rot (a c s h) (A : SU2) : χ (rot a c s h * A) = 2 * (c * (qq A).re - s * im a (qq A)) := by
  rw [chi_qq, qq_mul, qq_rot, add_mul, mul_assoc]
  have h1 : ((c:HH) * qq A + (s:HH) * (eu a * qq A)).re = c * (qq A).re + s * (eu a * qq A).re := by
    simp
  rw [h1, re_eu_mul]; ring
lemma dist_one (A : SU2) : ‖qq A - 1‖^2 = 2 - 2 * (qq A).re := by
  rw [norm_sq_eq]; simp; linarith [qq_sum A]

/-! ### Index families -/
/-- Couplings at least one, tori with sides larger than `N`. -/
structure Idx (N : ℕ) where
  β : ℝ
  n : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  hβ : 1 ≤ β
  hn : N ≤ n
  ha : N ≤ a
  hb : N ≤ b
  hc : N ≤ c

variable {N : ℕ}
abbrev Sit (i : Idx N) := Fin (i.n+1) × Sp i.a i.b i.c
abbrev Cfg (i : Idx N) := Sit i × Fin 4 → SU2
abbrev stp (i : Idx N) : Fin 4 → Sit i → Sit i := tstep (boxStep i.a i.b i.c) i.n
def EE (i : Idx N) (F : Cfg i → ℝ) : ℝ := Ex defining i.β (stp i) F
abbrev Fam (N : ℕ) := ∀ i : Idx N, Cfg i → ℝ

section expectation
variable (i : Idx N)
lemma wc {F : Cfg i → ℝ} (hF : Continuous F) :
    Integrable (fun U => F U * Real.exp (i.β * action defining (stp i) U))
      (Measure.pi fun _ => compactHaar SU2) :=
  integrable_of_cont _ (hF.mul (weight_continuous defining chi_defining_continuous i.β (stp i)))
lemma Zpos : 0 < partition defining i.β (stp i) := partition_pos defining chi_defining_continuous _ _
lemma EE_add {F H : Cfg i → ℝ} (hF : Continuous F) (hH : Continuous H) :
    EE i (fun U => F U + H U) = EE i F + EE i H := by
  unfold EE Ex; rw [← add_div, ← integral_add (wc i hF) (wc i hH)]; simp only [add_mul]
lemma EE_mul_left (c : ℝ) (F : Cfg i → ℝ) : EE i (fun U => c * F U) = c * EE i F := by
  unfold EE Ex; rw [mul_div_assoc', ← integral_const_mul]; simp only [mul_assoc]
lemma EE_sub {F H : Cfg i → ℝ} (hF : Continuous F) (hH : Continuous H) :
    EE i (fun U => F U - H U) = EE i F - EE i H := by
  unfold EE Ex; rw [← sub_div, ← integral_sub (wc i hF) (wc i hH)]; simp only [sub_mul]
lemma EE_const (c : ℝ) : EE i (fun _ => c) = c := by
  unfold EE Ex; rw [integral_const_mul]
  exact mul_div_cancel_right₀ _ (Zpos i).ne'
lemma EE_mono {F H : Cfg i → ℝ} (hF : Continuous F) (hH : Continuous H) (h : ∀ U, F U ≤ H U) :
    EE i F ≤ EE i H := by
  unfold EE Ex
  exact div_le_div_of_nonneg_right (integral_mono (wc i hF) (wc i hH) fun U =>
    mul_le_mul_of_nonneg_right (h U) (Real.exp_pos _).le) (Zpos i).le
lemma EE_sum {ι : Type} (s : Finset ι) {F : ι → Cfg i → ℝ} (hF : ∀ j, Continuous (F j)) :
    EE i (fun U => ∑ j ∈ s, F j U) = ∑ j ∈ s, EE i (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [EE_const]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [EE_add i (hF j) (continuous_finset_sum _ fun k _ => hF k), ih]
lemma EE_abs {F : Cfg i → ℝ} (hF : Continuous F) : |EE i F| ≤ EE i (fun U => |F U|) := by
  rw [abs_le]
  constructor
  · have := EE_mono i (F := fun U => -1 * |F U|) (continuous_const.mul hF.abs) hF
      (fun U => by linarith [neg_abs_le (F U)])
    rw [EE_mul_left] at this; linarith
  · exact EE_mono i hF hF.abs fun U => le_abs_self _
/-- Cauchy–Schwarz in the form `2|E FH| ≤ s E F² + E H² / s`. -/
lemma EE_cs {F H : Cfg i → ℝ} (hF : Continuous F) (hH : Continuous H) {s : ℝ} (hs : 0 < s) :
    2 * |EE i (fun U => F U * H U)| ≤ s * EE i (fun U => F U ^ 2) + s⁻¹ * EE i (fun U => H U ^ 2) := by
  have h1 := EE_abs i (F := fun U => F U * H U) (hF.mul hH)
  have h2 := EE_mono i (F := fun U => 2 * |F U * H U|)
    (H := fun U => s * F U ^ 2 + s⁻¹ * H U ^ 2) (continuous_const.mul (hF.mul hH).abs)
    ((continuous_const.mul (hF.pow 2)).add (continuous_const.mul (hH.pow 2))) (fun U => by
      have h3 : 0 ≤ s⁻¹ * (s * |F U| - |H U|)^2 := by positivity
      have h4 : s⁻¹ * (s * |F U| - |H U|)^2
          = s * |F U|^2 + s⁻¹ * |H U|^2 - 2 * (|F U| * |H U|) := by field_simp; ring
      rw [sq_abs, sq_abs] at h4
      beta_reduce; rw [abs_mul]; linarith)
  have h5 := EE_add i (F := fun U => s * F U ^ 2) (H := fun U => s⁻¹ * H U ^ 2)
    (continuous_const.mul (hF.pow 2)) (continuous_const.mul (hH.pow 2))
  rw [EE_mul_left, h5, EE_mul_left, EE_mul_left] at h2
  linarith
end expectation

/-! ### Plaquette moments -/
/-- Uniform constants for plaquette moments. -/
def Cp (k : ℕ) : ℝ := 1 + (12^k * (6 * ((2*k).factorial * Real.exp (1/2))) + 2^k * k.factorial)

lemma three_pow {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (k : ℕ) :
    (x+y+z)^k ≤ 3^k * (x^k+y^k+z^k) := by
  have hm : x + y + z ≤ 3 * max x (max y z) := by
    have h1 := le_max_left x (max y z)
    have h2 := (le_max_left y z).trans (le_max_right x (max y z))
    have h3 := (le_max_right y z).trans (le_max_right x (max y z))
    linarith
  have h4 : (max x (max y z))^k ≤ x^k+y^k+z^k := by
    have a1 : 0 ≤ x^k := pow_nonneg hx k
    have a2 : 0 ≤ y^k := pow_nonneg hy k
    have a3 : 0 ≤ z^k := pow_nonneg hz k
    rcases max_cases x (max y z) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith
    · rcases max_cases y z with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  calc _ ≤ (3 * max x (max y z))^k := pow_le_pow_left₀ (by positivity) hm k
    _ = 3^k * (max x (max y z))^k := mul_pow _ _ _
    _ ≤ _ := by gcongr

lemma plaq_cont {A : Type} (step : Fin 4 → A → A) (x : A) (m k : Fin 4) :
    Continuous fun U : A × Fin 4 → SU2 => plaq step U x m k := by unfold plaq; fun_prop

lemma exists_rot (β : ℝ) (hβ : 1 ≤ β) (a : Fin 3) (σ : ℝ) (hσ : σ^2 = 1) : ∃ h : SU2, ∀ A : SU2,
    Real.exp (-(1/2)) * Real.exp (σ * (√β * im a (qq A))) ≤ Real.exp (β * (χ (h * A) - χ A)) := by
  have hb : 1 ≤ √β := by rw [Real.one_le_sqrt]; exact hβ
  have hbs : √β ^ 2 = β := Real.sq_sqrt (by linarith)
  obtain ⟨b, hbd⟩ : ∃ b, b = √β := ⟨_, rfl⟩
  rw [← hbd] at hb hbs ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = -σ / (2 * b) := ⟨_, rfl⟩
  have hs2 : s^2 = 1 / (4 * β) := by rw [hs, div_pow, neg_sq, hσ, mul_pow, hbs]; norm_num
  have hs1 : s^2 ≤ 1 := by rw [hs2, div_le_one (by positivity)]; linarith
  obtain ⟨c, hc⟩ : ∃ c, c = √(1 - s^2) := ⟨_, rfl⟩
  have hc2 : c^2 = 1 - s^2 := by rw [hc]; exact Real.sq_sqrt (by linarith)
  have hc0 : 0 ≤ c := by rw [hc]; exact Real.sqrt_nonneg _
  have hc1 : c ≤ 1 := by nlinarith
  have hcs : 1 - s^2 ≤ c := by nlinarith
  refine ⟨rot a c s (by linarith), fun A => ?_⟩
  rw [← Real.exp_add, chi_rot, chi_qq]
  refine Real.exp_le_exp.mpr ?_
  have hsum := qq_sum A
  generalize qq A = p at *
  have hp : p.re ≤ 1 := by
    nlinarith [sq_nonneg p.imI, sq_nonneg p.imJ, sq_nonneg p.imK, sq_nonneg (p.re - 1)]
  have hp' : -1 ≤ p.re := by
    nlinarith [sq_nonneg p.imI, sq_nonneg p.imJ, sq_nonneg p.imK, sq_nonneg (p.re + 1)]
  have e1 : β * s = -σ * b / 2 := by rw [hs, ← hbs]; field_simp
  have e2 : β * s^2 = 1/4 := by rw [hs2]; field_simp
  have h4 : -(1/4) ≤ β * (c-1) := by nlinarith
  have h5 : β * (c-1) ≤ 0 := by nlinarith
  have h3 : -(1/2) ≤ 2 * (β * (c-1)) * p.re := by nlinarith
  have e3 : β * (2 * (c * p.re - s * im a p) - 2 * p.re)
      = 2 * (β * (c-1)) * p.re - 2 * (β * s) * im a p := by ring
  rw [e3, e1]; linarith

section moments
variable (hN : 2 ≤ N) (i : Idx N) (x : Sit i) (m k : Fin 4) (hmk : m ≠ k)
include hN hmk

lemma dom_su2 (h : SU2) : EE i (fun U => Real.exp (i.β * (χ (h * plaq (stp i) U x m k)
    - χ (plaq (stp i) U x m k)))) ≤ 1 :=
  domination defining chi_defining_continuous i.β (by linarith [i.hβ]) i.n i.a i.b i.c
    (hN.trans i.hn) (hN.trans i.ha) (hN.trans i.hb) (hN.trans i.hc) x m k hmk h

lemma exp_im (a : Fin 3) (σ : ℝ) (hσ : σ^2 = 1) :
    EE i (fun U => Real.exp (σ * (√i.β * im a (qq (plaq (stp i) U x m k))))) ≤ Real.exp (1/2) := by
  obtain ⟨h, hh⟩ := exists_rot i.β i.hβ a σ hσ
  have hd := dom_su2 hN i x m k hmk h
  have hP := plaq_cont (stp i) x m k
  have hq := (im_continuous a).comp (qq_continuous.comp hP)
  have hχ := chi_defining_continuous
  have c1 : Continuous fun U : Cfg i => Real.exp (-(1/2)) *
      Real.exp (σ * (√i.β * im a (qq (plaq (stp i) U x m k)))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul hq)))
  have c2 : Continuous fun U : Cfg i => Real.exp (i.β * (χ (h * plaq (stp i) U x m k)
      - χ (plaq (stp i) U x m k))) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((hχ.comp (continuous_const.mul hP)).sub (hχ.comp hP)))
  have hle := EE_mono i c1 c2 fun U => hh _
  rw [EE_mul_left] at hle
  have h6 := hle.trans hd
  have h7 : Real.exp (-(1/2)) * Real.exp (1/2) = 1 := by rw [← Real.exp_add]; norm_num
  exact le_of_mul_le_mul_left (h6.trans h7.ge) (Real.exp_pos _)

lemma im_moment (a : Fin 3) (j : ℕ) :
    EE i (fun U => |√i.β * im a (qq (plaq (stp i) U x m k))|^j)
      ≤ 2 * (j.factorial * Real.exp (1/2)) := by
  have hq := (im_continuous a).comp (qq_continuous.comp (plaq_cont (stp i) x m k))
  have h1 := exp_im hN i x m k hmk a 1 (by norm_num)
  have h2 := exp_im hN i x m k hmk a (-1) (by norm_num)
  have c1 : ∀ σ : ℝ, Continuous fun U : Cfg i =>
      Real.exp (σ * (√i.β * im a (qq (plaq (stp i) U x m k)))) := fun σ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul hq))
  have hle := EE_mono i (F := fun U => |√i.β * im a (qq (plaq (stp i) U x m k))|^j)
    (H := fun U => j.factorial * (Real.exp (1 * (√i.β * im a (qq (plaq (stp i) U x m k))))
      + Real.exp (-1 * (√i.β * im a (qq (plaq (stp i) U x m k))))))
    ((continuous_const.mul hq).abs.pow j) (continuous_const.mul ((c1 1).add (c1 (-1)))) (fun U => by
      set y := √i.β * im a (qq (plaq (stp i) U x m k))
      have h3 := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) j
      rw [div_le_iff₀ (by positivity)] at h3
      have h4 : Real.exp |y| ≤ Real.exp (1*y) + Real.exp (-1*y) := by
        rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · rw [one_mul]; linarith [Real.exp_pos (-1*y)]
        · rw [neg_one_mul]; linarith [Real.exp_pos (1*y)]
      have h5 : (0:ℝ) < j.factorial := by positivity
      simp only
      nlinarith)
  have ha := EE_add i (c1 1) (c1 (-1))
  rw [EE_mul_left, ha] at hle
  have h5 : (0:ℝ) < j.factorial := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Uniform plaquette moments.** -/
theorem plaq_moment (j : ℕ) :
    EE i (fun U => (√i.β * ‖qq (plaq (stp i) U x m k) - 1‖)^j) ≤ Cp j := by
  have hβ := i.hβ
  have hbs : √i.β ^ 2 = i.β := Real.sq_sqrt (by linarith)
  have hP := plaq_cont (stp i) x m k
  have hq := qq_continuous.comp hP
  have hz : EE i (fun U => Real.exp (-(4 * i.β * (qq (plaq (stp i) U x m k)).re))) ≤ 1 := by
    have h := dom_su2 hN i x m k hmk (ofq (-1) (by simp))
    refine le_of_eq_of_le ?_ h
    congr 1; funext U
    rw [chi_qq, chi_qq, qq_mul, qq_ofq]
    congr 1; simp; ring
  have cr : Continuous fun U : Cfg i => Real.exp (-(4 * i.β * (qq (plaq (stp i) U x m k)).re)) :=
    Real.continuous_exp.comp (continuous_const.mul (Quaternion.continuous_re.comp hq)).neg
  have ci : ∀ a, Continuous fun U : Cfg i => |√i.β * im a (qq (plaq (stp i) U x m k))|^(2*j) :=
    fun a => (continuous_const.mul ((im_continuous a).comp hq)).abs.pow _
  have hle := EE_mono i (F := fun U => (√i.β * ‖qq (plaq (stp i) U x m k) - 1‖)^j)
    (H := fun U => 1 + (12^j * (|√i.β * im 0 (qq (plaq (stp i) U x m k))|^(2*j)
      + |√i.β * im 1 (qq (plaq (stp i) U x m k))|^(2*j)
      + |√i.β * im 2 (qq (plaq (stp i) U x m k))|^(2*j))
      + (2^j * j.factorial) * Real.exp (-(4 * i.β * (qq (plaq (stp i) U x m k)).re))))
    ((continuous_const.mul (hq.sub continuous_const).norm).pow j)
    (continuous_const.add ((continuous_const.mul (((ci 0).add (ci 1)).add (ci 2))).add
      (continuous_const.mul cr))) (fun U => by
      simp only
      have hsum := qq_sum (plaq (stp i) U x m k)
      have hd := dist_one (plaq (stp i) U x m k)
      set p := qq (plaq (stp i) U x m k)
      set Y := √i.β * ‖p - 1‖ with hY
      have hY0 : 0 ≤ Y := by positivity
      have hY2 : Y^2 = i.β * (2 - 2 * p.re) := by rw [hY, mul_pow, hbs, hd]
      have h1 : Y^j ≤ 1 + (Y^2)^j := by
        rw [← pow_mul, mul_comm 2 j, pow_mul]
        have : 0 ≤ Y^j := by positivity
        nlinarith [sq_nonneg (Y^j - 1)]
      have i0 : im 0 p = p.imI := rfl
      have i1 : im 1 p = p.imJ := rfl
      have i2 : im 2 p = p.imK := rfl
      simp only [pow_mul, sq_abs]
      rw [i0, i1, i2]
      simp only [mul_pow √i.β, hbs]
      have n1 : 0 ≤ i.β * p.imI^2 := by positivity
      have n2 : 0 ≤ i.β * p.imJ^2 := by positivity
      have n3 : 0 ≤ i.β * p.imK^2 := by positivity
      have hex := Real.exp_pos (-(4 * i.β * p.re))
      have hY20 : 0 ≤ Y^2 := sq_nonneg _
      by_cases hc : -(1/2) ≤ p.re
      · have h2 : Y^2 ≤ 4 * (i.β * p.imI^2 + i.β * p.imJ^2 + i.β * p.imK^2) := by
          rw [hY2]
          have : 2 - 2 * p.re ≤ 4 * (p.imI^2 + p.imJ^2 + p.imK^2) := by nlinarith
          nlinarith
        have h3 : (Y^2)^j ≤ 12^j * ((i.β * p.imI^2)^j + (i.β * p.imJ^2)^j + (i.β * p.imK^2)^j) := by
          calc (Y^2)^j ≤ (4 * (i.β * p.imI^2 + i.β * p.imJ^2 + i.β * p.imK^2))^j :=
                pow_le_pow_left₀ hY20 h2 j
            _ = 4^j * (i.β * p.imI^2 + i.β * p.imJ^2 + i.β * p.imK^2)^j := mul_pow _ _ _
            _ ≤ 4^j * (3^j * ((i.β * p.imI^2)^j + (i.β * p.imJ^2)^j + (i.β * p.imK^2)^j)) := by
                gcongr; exact three_pow n1 n2 n3 j
            _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
        have : 0 ≤ (2^j * j.factorial : ℝ) * Real.exp (-(4 * i.β * p.re)) := by positivity
        linarith
      · push_neg at hc
        have h2 : Y^2 ≤ 4 * i.β := by
          rw [hY2]
          have : -1 ≤ p.re := by
            nlinarith [sq_nonneg p.imI, sq_nonneg p.imJ, sq_nonneg p.imK, sq_nonneg (p.re+1)]
          nlinarith
        have h3 : (Y^2)^j ≤ 2^j * j.factorial * Real.exp (-(4 * i.β * p.re)) := by
          have h4 := Real.pow_div_factorial_le_exp (2 * i.β) (by positivity) j
          rw [div_le_iff₀ (by positivity)] at h4
          calc (Y^2)^j ≤ (4 * i.β)^j := pow_le_pow_left₀ hY20 h2 j
            _ = 2^j * (2 * i.β)^j := by rw [← mul_pow]; ring
            _ ≤ 2^j * (Real.exp (2 * i.β) * j.factorial) := by gcongr
            _ ≤ 2^j * (Real.exp (-(4 * i.β * p.re)) * j.factorial) := by
                gcongr; nlinarith
            _ = _ := by ring
        have : 0 ≤ (12:ℝ)^j * ((i.β * p.imI^2)^j + (i.β * p.imJ^2)^j + (i.β * p.imK^2)^j) := by
          positivity
        linarith)
  refine hle.trans ?_
  have ci0 := ci 0
  have ci1 := ci 1
  have ci2 := ci 2
  rw [EE_add i (F := fun _ => 1) (by fun_prop) (by fun_prop), EE_const,
    EE_add i (by fun_prop) (by fun_prop), EE_mul_left, EE_mul_left,
    EE_add i (by fun_prop) (by fun_prop), EE_add i (by fun_prop) (by fun_prop)]
  have m0 := im_moment hN i x m k hmk 0 (2*j)
  have m1 := im_moment hN i x m k hmk 1 (2*j)
  have m2 := im_moment hN i x m k hmk 2 (2*j)
  unfold Cp
  have f1 : (0:ℝ) < 12^j := by positivity
  have f2 : (0:ℝ) < 2^j * j.factorial := by positivity
  have g1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add m0 m1) m2) f1.le
  have g2 := mul_le_mul_of_nonneg_left hz f2.le
  linarith
end moments

/-! ### Families with bounded moments -/
/-- Uniformly bounded moments of all orders. -/
def Bd (Y : Fam N) : Prop :=
  (∀ i, Continuous (Y i)) ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ i, EE i (fun U => |Y i U|^k) ≤ C

lemma Bd.const (c : ℝ) : Bd (N := N) (fun _ _ => c) :=
  ⟨fun _ => continuous_const, fun k => ⟨|c|^k, fun i => (EE_const i _).le⟩⟩
lemma Bd.of_le {Y Z : Fam N} (hZ : Bd Z) (hY : ∀ i, Continuous (Y i))
    (h : ∀ i U, |Y i U| ≤ |Z i U|) : Bd Y := ⟨hY, fun k => by
  obtain ⟨C, hC⟩ := hZ.2 k
  exact ⟨C, fun i => (EE_mono i ((hY i).abs.pow k) ((hZ.1 i).abs.pow k) fun U =>
    pow_le_pow_left₀ (abs_nonneg _) (h i U) k).trans (hC i)⟩⟩
lemma Bd.add {Y Z : Fam N} (hY : Bd Y) (hZ : Bd Z) : Bd (fun i U => Y i U + Z i U) :=
  ⟨fun i => (hY.1 i).add (hZ.1 i), fun k => by
    obtain ⟨C, hC⟩ := hY.2 k
    obtain ⟨D, hD⟩ := hZ.2 k
    refine ⟨3^k * (C + D + 0^k), fun i => ?_⟩
    have c1 := (hY.1 i).abs.pow k
    have c2 := (hZ.1 i).abs.pow k
    refine (EE_mono i (H := fun U => 3^k * (|Y i U|^k + |Z i U|^k + 0^k))
      (((hY.1 i).add (hZ.1 i)).abs.pow k)
      (continuous_const.mul ((c1.add c2).add continuous_const)) fun U => ?_).trans ?_
    · refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (le_of_eq (add_zero _).symm))
        k).trans (three_pow (abs_nonneg _) (abs_nonneg _) le_rfl k)
    · rw [EE_mul_left, EE_add i (by fun_prop) (by fun_prop), EE_add i c1 c2, EE_const]
      have := hC i; have := hD i
      gcongr⟩
lemma Bd.mul {Y Z : Fam N} (hY : Bd Y) (hZ : Bd Z) : Bd (fun i U => Y i U * Z i U) :=
  ⟨fun i => (hY.1 i).mul (hZ.1 i), fun k => by
    obtain ⟨C, hC⟩ := hY.2 (2*k)
    obtain ⟨D, hD⟩ := hZ.2 (2*k)
    refine ⟨C + D, fun i => ?_⟩
    have c1 := (hY.1 i).abs.pow (2*k)
    have c2 := (hZ.1 i).abs.pow (2*k)
    refine (EE_mono i (H := fun U => |Y i U|^(2*k) + |Z i U|^(2*k))
      (((hY.1 i).mul (hZ.1 i)).abs.pow k) (c1.add c2) fun U => ?_).trans ?_
    · change |Y i U * Z i U|^k ≤ |Y i U|^(2*k) + |Z i U|^(2*k)
      rw [abs_mul, mul_pow, mul_comm 2 k, pow_mul, pow_mul]
      nlinarith [sq_nonneg (|Y i U|^k - |Z i U|^k), sq_nonneg (|Y i U|^k + |Z i U|^k)]
    · rw [EE_add i c1 c2]; exact add_le_add (hC i) (hD i)⟩
lemma Bd.cmul {Y : Fam N} (c : ℝ) (hY : Bd Y) : Bd (fun i U => c * Y i U) := (Bd.const c).mul hY
lemma Bd.neg {Y : Fam N} (hY : Bd Y) : Bd (fun i U => - Y i U) :=
  hY.of_le (fun i => (hY.1 i).neg) fun i U => by rw [abs_neg]
lemma Bd.sub {Y Z : Fam N} (hY : Bd Y) (hZ : Bd Z) : Bd (fun i U => Y i U - Z i U) := by
  simpa only [sub_eq_add_neg] using hY.add hZ.neg
lemma Bd.sum {ι : Type} (s : Finset ι) {Y : ι → Fam N} (h : ∀ j ∈ s, Bd (Y j)) :
    Bd (fun i U => ∑ j ∈ s, Y j i U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd.const (N := N) 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))
/-- Smaller families: bounded moments restrict along families bounded pointwise. -/
lemma Bd.abs {Y : Fam N} (hY : Bd Y) : Bd (fun i U => |Y i U|) :=
  hY.of_le (fun i => (hY.1 i).abs) fun i U => by rw [abs_abs]
/-- Families of order `β^{-1/2}`. -/
def Sm (Y : Fam N) : Prop := Bd fun i U => √i.β * Y i U
lemma sb (i : Idx N) : 1 ≤ √i.β := by rw [Real.one_le_sqrt]; exact i.hβ
lemma Sm.bd {Y : Fam N} (h : Sm Y) : Bd Y := by
  refine Bd.of_le h (fun i => ?_) fun i U => ?_
  · have h1 := (h.1 i).const_smul (√i.β)⁻¹
    have : (fun U => (√i.β)⁻¹ • (√i.β * Y i U)) = Y i := by
      funext U; rw [smul_eq_mul, inv_mul_cancel_left₀ (by linarith [sb i])]
    rwa [this] at h1
  · rw [abs_mul, abs_of_pos (by linarith [sb i] : 0 < √i.β)]
    nlinarith [sb i, abs_nonneg (Y i U)]
lemma Sm.add {Y Z : Fam N} (hY : Sm Y) (hZ : Sm Z) : Sm (fun i U => Y i U + Z i U) := by
  have := Bd.add hY hZ; simpa only [Sm, mul_add] using this
lemma Sm.sub {Y Z : Fam N} (hY : Sm Y) (hZ : Sm Z) : Sm (fun i U => Y i U - Z i U) := by
  have := Bd.sub hY hZ; simpa only [Sm, mul_sub] using this
lemma Sm.neg {Y : Fam N} (hY : Sm Y) : Sm (fun i U => - Y i U) := by
  have := Bd.neg hY; simpa only [Sm, mul_neg] using this
lemma Sm.bmul {Y Z : Fam N} (hY : Bd Y) (hZ : Sm Z) : Sm (fun i U => Y i U * Z i U) := by
  have := Bd.mul hY hZ
  unfold Sm; convert this using 3; ring
lemma Sm.mulb {Y Z : Fam N} (hY : Sm Y) (hZ : Bd Z) : Sm (fun i U => Y i U * Z i U) := by
  have := Bd.mul hY hZ
  unfold Sm; convert this using 3; ring
lemma Sm.zero : Sm (N := N) (fun _ _ => 0) := by
  have := Bd.const (N := N) 0; simpa only [Sm, mul_zero] using this
lemma Sm.sum {ι : Type} (s : Finset ι) {Y : ι → Fam N} (h : ∀ j ∈ s, Sm (Y j)) :
    Sm (fun i U => ∑ j ∈ s, Y j i U) := by
  have := Bd.sum s h; simpa only [Sm, Finset.mul_sum] using this
/-- Small families have expectations of order `β^{-1/2}`. -/
lemma Sm.small {Y : Fam N} (h : Sm Y) : ∃ C : ℝ, ∀ i, |EE i (Y i)| ≤ C / √i.β := by
  obtain ⟨C, hC⟩ := h.2 1
  refine ⟨C, fun i => ?_⟩
  have hb := sb i
  have e : |EE i (Y i)| * √i.β = |EE i (fun U => √i.β * Y i U)| := by
    rw [EE_mul_left, abs_mul, abs_of_pos (by linarith : 0 < √i.β), mul_comm]
  rw [le_div_iff₀ (by linarith), e]
  refine (EE_abs i (h.1 i)).trans ?_
  simpa using hC i

end SU2
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.plaq_moment
