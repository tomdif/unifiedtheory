/-
The lattice mass gap of SU(2) Wilson theory tends to zero at weak coupling, uniformly in the volume.

For every `m > 0` there is a coupling beyond which no box, of any size, has transfer-matrix gap `m`.
This concerns the gap in lattice units. It is not a statement about the continuum mass gap.
-/
import UnifiedTheory.Audit.WilsonOneBoxWick
import UnifiedTheory.Audit.WilsonOneBoxSliceGap
import UnifiedTheory.Audit.WilsonOneBoxMass

set_option autoImplicit false
set_option linter.style.whitespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open MeasureTheory Filter Topology
open UnifiedTheory.Clay.YangMills
open UnifiedTheory.Clay.YangMills.RegulatedGauge
open UnifiedTheory.Clay.YangMills.SU2QuaternionEquivalence
open Forms

namespace SU2

/-! ### Polynomials supported in one time slice -/
/-- Support in the time slice `s`. -/
def Flat (s : ℤ) (a : R) : Prop := ∀ z ∈ a.support, z 0 = s
lemma Flat.zero (s) : Flat s 0 := fun z hz => by simp at hz
lemma Flat.neg {s a} (h : Flat s a) : Flat s (-a) := fun z hz => h z (by simpa using hz)
lemma Flat.sub {s a b} (ha : Flat s a) (hb : Flat s b) : Flat s (a - b) := fun z hz => by
  by_contra hne
  have h1 : a z = 0 := by by_contra h; exact hne (ha z (Finsupp.mem_support_iff.mpr h))
  have h2 : b z = 0 := by by_contra h; exact hne (hb z (Finsupp.mem_support_iff.mpr h))
  refine Finsupp.mem_support_iff.mp hz ?_
  change a z - b z = 0
  rw [h1, h2, sub_zero]
lemma t_apply (j : Fin 4) (a : R) (z : Z4) : (t j * a) z = a (z - ee j) := by
  refine lin_ind (p := fun a => (t j * a) z = a (z - ee j)) a (by simp)
    (fun a b ha hb => by
      beta_reduce at *; rw [mul_add]
      change (t j * a) z + (t j * b) z = a _ + b _
      rw [ha, hb]) (fun w c => ?_)
  beta_reduce
  rw [t, mon_mul, mon_apply, mon_apply, one_mul]
  have : ee j + w = z ↔ w = z - ee j := by
    constructor
    · rintro rfl; abel
    · rintro rfl; abel
  simp only [this]
lemma Flat.t {s a} (h : Flat s a) (j : Fin 4) (hj : j ≠ 0) : Flat s (t j * a) := fun z hz => by
  have h1 := Finsupp.mem_support_iff.mp hz
  rw [t_apply] at h1
  have := h _ (Finsupp.mem_support_iff.mpr h1)
  simpa [ee, hj.symm] using this
lemma Flat.cur {s g} (h : Flat s g) (k : Fin 4) : Flat s (cur g k) := by
  have e : ∀ j, (1 - Forms.t j) * g = g - Forms.t j * g := fun j => by ring
  fin_cases k
  · exact Flat.zero s
  · change Flat s ((1 - Forms.t 2) * g); rw [e]; exact h.sub (h.t 2 (by decide))
  · change Flat s (-((1 - Forms.t 1) * g)); rw [e]; exact (h.sub (h.t 1 (by decide))).neg
  · exact Flat.zero s

/-! ### The smeared field as a function of one time slice -/
section slicefun
variable {a b c : ℕ}
/-- Links of a time slice, with trivial temporal links. -/
def Vs (u : Sp a b c × Fin 3 → SU2) : Z4 → Fin 4 → SU2 := fun z j =>
  Fin.cases (motive := fun _ => SU2) 1 (fun e => u ((z 1 • (1 : Fin (a+1)), z 2 • (1 : Fin (b+1)),
    z 3 • (1 : Fin (c+1))), e)) j
lemma Vs_zero (u : Sp a b c × Fin 3 → SU2) (z) : Vs u z 0 = 1 := rfl
lemma Vs_time (u : Sp a b c × Fin 3 → SU2) {z w : Z4} (h : ∀ m ≠ 0, z m = w m) (j) :
    Vs u z j = Vs u w j := by
  unfold Vs; rw [h 1 (by decide), h 2 (by decide), h 3 (by decide)]
lemma Vs_cont (z j) : Continuous fun u : Sp a b c × Fin 3 → SU2 => Vs u z j := by
  refine Fin.cases ?_ (fun e => ?_) j
  · exact continuous_const
  · exact continuous_apply _
lemma hat_time (u : Sp a b c × Fin 3 → SU2) (z : Z4) (k : Fin 4) (hk : k ≠ 0) :
    hat (Vs u) (z + ee 0) k = hat (Vs u) z k := by
  have e : ∀ m : Fin 4, m ≠ 0 → (z + ee 0) m = z m := fun m hm => by simp [ee, hm]
  have hh : ∀ n, hol (fun s : ℕ => Vs u ![(s:ℤ), 0, 0, 0] 0) n = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => unfold hol; rw [ih, Vs_zero, mul_one]
  have hg : ∀ z w : Z4, (∀ m ≠ 0, z m = w m) → ga (Vs u) z = ga (Vs u) w := by
    intro z w h
    unfold ga
    rw [hh, hh, h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    rfl
  unfold hat
  rw [hg _ z e, Vs_time u e, hg (z + ee 0 + ee k) (z + ee k) fun m hm => by
    simp only [Pi.add_apply] at *; rw [show ee 0 m = 0 by simp [ee, hm]]; ring]
lemma hol_cont' {X : Type} [TopologicalSpace X] {f : X → ℕ → SU2} (hf : ∀ s, Continuous fun x => f x s)
    (k : ℕ) : Continuous fun x => hol (f x) k := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => unfold hol; exact ih.mul (hf k)
lemma Vhat_cont (z k) : Continuous fun u : Sp a b c × Fin 3 → SU2 => hat (Vs u) z k := by
  have hg : ∀ z, Continuous fun u : Sp a b c × Fin 3 → SU2 => ga (Vs u) z := fun z => by
    unfold ga
    exact (((hol_cont' (fun s => Vs_cont _ _) _).mul (hol_cont' (fun s => Vs_cont _ _) _)).mul
      (hol_cont' (fun s => Vs_cont _ _) _)).mul (hol_cont' (fun s => Vs_cont _ _) _)
  unfold hat; exact ((hg _).mul (Vs_cont _ _)).mul (hg _).inv

/-- Smeared quaternion of one slice. -/
def AA (β : ℝ) (M : ℤ) (g : R) (u : Sp a b c × Fin 3 → SU2) : HH :=
  ∑ k, ∑ z ∈ (cur g k).support, ((cur g k z * √β : ℝ) : HH) * qq (hat (Vs u) (z + og M) k)
/-- Squared length of its imaginary part. -/
def FF (β : ℝ) (M : ℤ) (g : R) (u : Sp a b c × Fin 3 → SU2) : ℝ := ∑ d, im d (AA β M g u) * im d (AA β M g u)
lemma FF_cont (β M g) : Continuous (FF (a := a) (b := b) (c := c) β M g) := by
  have h : Continuous (AA (a := a) (b := b) (c := c) β M g) := by
    unfold AA
    exact continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun z _ =>
      continuous_const.mul (qq_continuous.comp (Vhat_cont _ _))
  unfold FF
  exact continuous_finset_sum _ fun d _ =>
    ((im_continuous d).comp h).mul ((im_continuous d).comp h)
end slicefun

lemma im_sum {ι : Type} (d : Fin 3) (s : Finset ι) (f : ι → HH) :
    im d (∑ k ∈ s, f k) = ∑ k ∈ s, im d (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => fin_cases d <;> simp [im]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, im_add, ih]
/-- Conjugation preserves the length of the imaginary part. -/
lemma im_conj (c : SU2) (q : HH) : ∑ d, im d (qq c * q * qq c⁻¹) * im d (qq c * q * qq c⁻¹)
    = ∑ d, im d q * im d q := by
  have e : ∀ q : HH, ∑ d, im d q * im d q = ‖q‖^2 - q.re^2 := fun q => by
    rw [norm_sq_eq, Fin.sum_univ_three]; simp only [im, Matrix.cons_val]; ring
  have hn : ‖qq c * q * qq c⁻¹‖ = ‖q‖ := by rw [norm_mul, norm_mul, qq_norm, qq_norm, one_mul, mul_one]
  have hr : (qq c * q * qq c⁻¹).re = q.re := by
    have h1 := qq_sum c
    rw [qq_inv]
    generalize qq c = p at h1 ⊢
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    linear_combination q.re * h1
  rw [e, e, hn, hr]

variable {N : ℕ}
lemma hat_shift {a b c : ℕ} (u : Sp a b c × Fin 3 → SU2) (w : Z4) (k : Fin 4) (hk : k ≠ 0) (s : ℕ) :
    hat (Vs u) (w + (s:ℤ) • ee 0) k = hat (Vs u) w k := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih, show ((s+1 : ℕ) : ℤ) • ee 0 = (s:ℤ) • ee 0 + ee 0 by
      rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul], ← add_assoc, hat_time _ _ _ hk]
/-- Spatial site of a lattice point. -/
def z3 (i : Idx N) (z : Z4) : Sp i.a i.b i.c :=
  (z 1 • (1 : Fin (i.a+1)), z 2 • (1 : Fin (i.b+1)), z 3 • (1 : Fin (i.c+1)))
/-- Slice `s` of a configuration. -/
def slc (i : Idx N) (U : Cfg i) (s : ℕ) : Sp i.a i.b i.c × Fin 3 → SU2 :=
  slices i.n U ((s:ℤ) • (1 : Fin (i.n+1)))
lemma li_slice (M : ℤ) (i : Idx N) (U : Cfg i) (s : ℕ) (w : Z4) (j : Fin 4) (hw : w 0 = M + s)
    (hj : j ≠ 0) : Vs (slc i U s) w j = li M i U w j := by
  obtain ⟨e, rfl⟩ := Fin.exists_succ_eq.mpr hj
  have h : (w 0 - M) = (s:ℤ) := by omega
  have h2 : io M i w = ((s:ℤ) • (1 : Fin (i.n+1)), z3 i w) := by unfold io z3; rw [h]
  unfold li; rw [h2]; rfl
/-- Common rotation of a slice. -/
def rotc (M : ℤ) (i : Idx N) (U : Cfg i) (s : ℕ) : SU2 :=
  hol (fun s => li M i U ![(s:ℤ), 0, 0, 0] 0) (M + s).toNat
lemma hat_li (M : ℤ) (i : Idx N) (U : Cfg i) (s : ℕ) (z : Z4) (h0 : z 0 = 0) (k : Fin 4) (hk : k ≠ 0) :
    hat (li M i U) (z + (s:ℤ) • ee 0 + og M) k
      = rotc M i U s * hat (Vs (slc i U s)) (z + og M) k * (rotc M i U s)⁻¹ := by
  have hz' : (z + (s:ℤ) • ee 0 + og M) 0 = M + s := by simp [ee, og, h0, add_comm]
  have h := hat_slice (li M i U) (Vs (slc i U s)) (M + s) (Vs_zero _)
    (fun w j hw hj => li_slice M i U s w j hw hj) _ hz' k hk
  have e : z + (s:ℤ) • ee 0 + og M = z + og M + (s:ℤ) • ee 0 := add_right_comm _ _ _
  rw [h, e, hat_shift _ _ _ hk]; rfl
lemma conj_real (c : SU2) (x : ℝ) (q : HH) : qq c * ((x : HH) * q) * qq c⁻¹
    = (x : HH) * (qq c * q * qq c⁻¹) := by
  rw [← mul_assoc, ← Quaternion.coe_commutes x (qq c)]; simp only [mul_assoc]
/-- The gauge-fixed links of a slice are those of the slice field, up to one common rotation. -/
lemma Ph_slice (M : ℤ) (g : R) (hg : Flat 0 g) (s : ℕ) (g' : R)
    (hg' : ∀ y k, Lp1 y (cur g' k) = Lp1 (fun z => y (z + (s:ℤ) • ee 0)) (cur g k)) (i : Idx N)
    (U : Cfg i) (d : Fin 3) : Ph M d (cur g') i U
      = im d (qq (rotc M i U s) * AA i.β M g (slc i U s) * qq (rotc M i U s)⁻¹) := by
  have key : ∀ k, ∀ z ∈ (cur g k).support, hat (li M i U) (z + (s:ℤ) • ee 0 + og M) k
      = rotc M i U s * hat (Vs (slc i U s)) (z + og M) k * (rotc M i U s)⁻¹ := fun k z hz =>
    hat_li M i U s z ((hg.cur k) z hz) k (by rintro rfl; simp [cur] at hz)
  generalize rotc M i U s = c at key ⊢
  generalize slc i U s = u at key ⊢
  unfold Ph AA
  rw [Finset.mul_sum, Finset.sum_mul, im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hg', Lp1_eq, Finset.mul_sum, Finset.sum_mul, im_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  unfold fx
  rw [key k z hz, qq_mul, qq_mul, conj_real, im_real_mul]; ring

lemma Sq_zero (M : ℤ) (g : R) (hg : Flat 0 g) (i : Idx N) (U : Cfg i) :
    Sq M g i U = FF i.β M g (slices i.n U 0) := by
  have h : slc i U 0 = slices i.n U 0 := by unfold slc; simp
  rw [← h]; unfold Sq FF
  rw [← im_conj (rotc M i U 0)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Ph_slice M g hg 0 g (fun y k => by simp) i U d]
lemma Sq_one (M : ℤ) (g : R) (hg : Flat 0 g) (i : Idx N) (U : Cfg i) :
    Sq M (t 0 * g) i U = FF i.β M g (slices i.n U 1) := by
  have h : slc i U 1 = slices i.n U 1 := by unfold slc; simp
  rw [← h]; unfold Sq FF
  rw [← im_conj (rotc M i U 1)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Ph_slice M g hg 1 (t 0 * g) (fun y k => by rw [cur_mul, Lp1_t]; simp) i U d]

/-! ### Torus expectations of two-slice functions -/
set_option maxHeartbeats 1000000 in
lemma EE_pair {β : ℝ} (hβ : 1 ≤ β) (n a b c : ℕ) (hn : N ≤ n+2) (ha : N ≤ a) (hb : N ≤ b) (hc : N ≤ c)
    {H : (Sp a b c × Fin 3 → SU2) × (Sp a b c × Fin 3 → SU2) → ℝ} (hH : Continuous H) :
    EE (N := N) ⟨β, n+2, a, b, c, hβ, hn, ha, hb, hc⟩ (fun U => H (slices (n+2) U 0, slices (n+2) U 1))
      = pairI (sliceMeasure (Sp a b c) SU2)
          (kernC defining chi_defining_continuous β (boxStep a b c)) n H
        / pairI (sliceMeasure (Sp a b c) SU2)
          (kernC defining chi_defining_continuous β (boxStep a b c)) n (fun _ => 1) := by
  set ss := boxStep a b c
  set K := kernC defining chi_defining_continuous β ss with hK
  have hβ0 : 0 ≤ β := by linarith
  have hKs : ∀ u v, K (u, v) = K (v, u) := fun u v => by
    refine CompactKernelOperatorPositivity.gram_symm _ (feat defining β ss hβ0) ?_ u v
    exact feat_inner defining chi_defining_continuous β ss hβ0
  have key : ∀ {H : (Sp a b c × Fin 3 → SU2) × (Sp a b c × Fin 3 → SU2) → ℝ}, Continuous H →
      ∫ U, H (slices (n+2) U 0, slices (n+2) U 1) * Real.exp (β * action defining (tstep ss (n+2)) U)
        ∂(Measure.pi fun _ => compactHaar SU2) = pairI (sliceMeasure (Sp a b c) SU2) K n H := by
    intro H hH
    have h1 := sliced defining chi_defining_continuous β ss (n+2) (Φ := fun u => H (u 0, u 1))
      (hH.comp ((continuous_apply 0).prodMk (continuous_apply 1))) (fun _ => id) (fun _ => continuous_id)
    have e1 : ∀ U, H (slices (n+2) U 0, slices (n+2) U 1) *
        Real.exp (β * action defining (tstep ss (n+2)) U)
        = H (slices (n+2) U 0, slices (n+2) U 1) *
          Real.exp (β * ∑ τ, (pot defining ss (slices (n+2) U τ) +
          kin defining (id (slices (n+2) U τ)) (gs ss (temps (n+2) U τ) (slices (n+2) U (τ+1))))) := by
      intro U; rw [action_slices]; rfl
    simp_rw [e1]
    refine h1.trans ?_
    refine Eq.trans ?_ (split_first (μ := sliceMeasure (Sp a b c) SU2) (K := K) hKs n
      ⟨fun p => H p * K p, hH.mul K.continuous⟩)
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [ContinuousMap.coe_mk]
    rw [Fin.prod_univ_succ, ← mul_assoc]
    rfl
  unfold EE Ex
  have h2 : partition defining β (tstep ss (n+2)) = pairI (sliceMeasure (Sp a b c) SU2) K n (fun _ => 1) := by
    rw [← key continuous_const]; unfold partition; simp
  exact congrArg₂ (· / ·) (key hH) h2

/-! ### The contradiction -/
/-- Elementary estimate: nearly equal slice covariances contradict a gap. -/
lemma no_gap_real {A B X Y D XX XY e ε q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hBA : B ≤ A) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (he : 0 ≤ e) (he1 : e ≤ 1)
    (h1 : |X - 3/2*A| ≤ e) (h2 : |Y - 3/2*A| ≤ e) (h3 : |D - 3/2*B| ≤ e)
    (h4 : |XX - 5/2*A*X| ≤ e) (h5 : |XY - (3/2*A*Y + B*D)| ≤ e)
    (h : XY - X^2 ≤ q * (XX - X^2) + ε) : 3/2*B^2 ≤ q*(3/2*A^2) + ε + e*(6*A+3) := by
  rw [abs_le] at h1 h2 h3 h4 h5
  have a1 : 3/2*A*(3/2*A - e) ≤ 3/2*A*Y := mul_le_mul_of_nonneg_left (by linarith [h2.1]) (by linarith)
  have a2 : B*(3/2*B - e) ≤ B*D := mul_le_mul_of_nonneg_left (by linarith [h3.1]) hB
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = X - 3/2*A := ⟨_, rfl⟩
  have hX : X = 3/2*A + δ := by linarith
  have d1 : |δ| ≤ e := by rw [hδ, abs_le]; exact h1
  have d2 : δ^2 ≤ e^2 := by rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg _) d1 2
  have d3 := abs_le.mp d1
  have d4 : A*δ ≤ A*e := mul_le_mul_of_nonneg_left d3.2 hA
  have d5 : A*(-e) ≤ A*δ := mul_le_mul_of_nonneg_left d3.1 hA
  have eX : X^2 = 9/4*A^2 + 3*(A*δ) + δ^2 := by rw [hX]; ring
  have eA : 5/2*A*X = 15/4*A^2 + 5/2*(A*δ) := by rw [hX]; ring
  have x2 : XX - X^2 ≤ 3/2*A^2 + ((A*e)/2 + e) := by linarith [h4.2, sq_nonneg δ]
  have hAe : 0 ≤ A*e := mul_nonneg hA he
  have y1 := mul_le_mul_of_nonneg_left x2 hq0
  have y2 : q*((A*e)/2 + e) ≤ (A*e)/2 + e := mul_le_of_le_one_left (by linarith) hq1
  have y3 : q*(3/2*A^2 + ((A*e)/2 + e)) = q*(3/2*A^2) + q*((A*e)/2 + e) := by ring
  have x4 : B*e ≤ A*e := mul_le_mul_of_nonneg_right hBA he
  have x5 : e^2 ≤ e := by rw [sq]; exact mul_le_of_le_one_left he he1
  have b1 : 3/2*A*(3/2*A - e) = 9/4*A^2 - 3/2*(A*e) := by ring
  have b2 : B*(3/2*B - e) = 3/2*B^2 - B*e := by ring
  have b3 : e*(6*A+3) = 6*(A*e) + 3*e := by ring
  linarith [h5.1]

set_option maxHeartbeats 2000000 in
/-- **For every `m > 0`, large boxes have no gap `m` once `β` is large, uniformly in the box.** -/
theorem large_box_no_gap {m : ℝ} (hm : 0 < m) : ∃ (N : ℕ) (B : ℝ), ∀ β ≥ B, ∀ a b c, N ≤ a → N ≤ b →
    N ≤ c → ¬ HasGap (transfer defining chi_defining_continuous β (boxStep a b c)) m := by
  set q := Real.exp (-m) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by simpa [hq] using hm
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / (1 - q))
  have h1q : 0 < 1 - q := by linarith
  have hK0 : (0:ℝ) < K := lt_trans (by positivity) hK
  have hKq : 1 / (K:ℝ) ≤ (1 - q)/2 := by
    rw [div_le_iff₀ hK0]; rw [div_lt_iff₀ h1q] at hK; nlinarith
  obtain ⟨g, hflat, hwalk, hW, hsrc⟩ := source K (by exact_mod_cast hK0)
  set W := nrm g
  set T := tr (g * Forms.st g) with hT
  -- choose the accuracy
  set δ := 3/4*(1-q)*(K*W)^2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hT0 : 0 ≤ T := by
    obtain ⟨n, hn⟩ := hsrc.exists
    exact (by positivity : (0:ℝ) ≤ K * W).trans (hn.trans (enA_le g n))
  set e := min 1 (δ / (4*(6*T+3))) with he
  have he0 : 0 < e := lt_min one_pos (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e*(6*T+3) ≤ δ/4 := by
    have := min_le_right 1 (δ / (4*(6*T+3)))
    calc e*(6*T+3) ≤ (δ / (4*(6*T+3)))*(6*T+3) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = δ/4 := by field_simp
  -- choose the propagator length
  have hRm : Tendsto (fun n => Rm (n1 (Forms.P^n * g)) (n1 g) (n1 g)) atTop (𝓝 0) := by
    unfold Rm
    simpa using hwalk.mul_const (3 * (n1 g * Cp 2) + 9 * (n1 g * (n1 g * (n1 g * Cp 4))))
  obtain ⟨n, hn1, hn2⟩ := (hsrc.and (hRm.eventually (gt_mem_nhds (half_pos he0)))).exists
  obtain ⟨r, C, hmom⟩ := slice_moments n g
  have hC : Tendsto (fun β : ℝ => C / √β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  obtain ⟨B0, hB0⟩ := eventually_atTop.mp (hC.eventually (gt_mem_nhds (half_pos he0)))
  refine ⟨2*r+2, max 1 B0, fun β hβ a b c ha hb hc hgap => ?_⟩
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hCβ := hB0 β ((le_max_right _ _).trans hβ)
  have hβ0 : 0 ≤ β := by linarith
  have hKs : ∀ u v, kernC defining chi_defining_continuous β (boxStep a b c) (u, v)
      = kernC defining chi_defining_continuous β (boxStep a b c) (v, u) := fun u v => by
    refine CompactKernelOperatorPositivity.gram_symm _ (feat defining β (boxStep a b c) hβ0) ?_ u v
    exact feat_inner defining chi_defining_continuous β (boxStep a b c) hβ0
  have hsym := (transfer_positive defining chi_defining_continuous β (boxStep a b c) hβ0).isSymmetric
  have hf := FF_cont (a := a) (b := b) (c := c) β ((r:ℤ)+1) g
  have hpg := pair_gap (μ := sliceMeasure (Sp a b c) SU2)
    (K := kernC defining chi_defining_continuous β (boxStep a b c)) hKs hsym hm hgap hf
    (ε := δ/4) (by positivity)
  obtain ⟨k, hk1, hk2⟩ := (hpg.and (eventually_ge_atTop (2*r+2))).exists
  let i : Idx (2*r+2) := ⟨β, k+2, a, b, c, hβ1, by omega, ha, hb, hc⟩
  have hflat' : Flat 0 g := hflat
  have z0 : Sq ((r:ℤ)+1) g i = fun U => FF β ((r:ℤ)+1) g (slices (k+2) U 0) :=
    funext fun U => Sq_zero _ g hflat' i U
  have z1 : Sq ((r:ℤ)+1) (t 0 * g) i = fun U => FF β ((r:ℤ)+1) g (slices (k+2) U 1) :=
    funext fun U => Sq_one _ g hflat' i U
  have cf1 : Continuous fun p : (Sp a b c × Fin 3 → SU2) × (Sp a b c × Fin 3 → SU2) =>
      FF β ((r:ℤ)+1) g p.1 := hf.comp continuous_fst
  have cf2 : Continuous fun p : (Sp a b c × Fin 3 → SU2) × (Sp a b c × Fin 3 → SU2) =>
      FF β ((r:ℤ)+1) g p.2 := hf.comp continuous_snd
  have p1 := EE_pair (N := 2*r+2) hβ1 k a b c (by omega) ha hb hc cf1
  have p2 := EE_pair (N := 2*r+2) hβ1 k a b c (by omega) ha hb hc
    (H := fun p => FF β ((r:ℤ)+1) g p.1 * FF β ((r:ℤ)+1) g p.2) (cf1.mul cf2)
  have p3 := EE_pair (N := 2*r+2) hβ1 k a b c (by omega) ha hb hc
    (H := fun p => FF β ((r:ℤ)+1) g p.1 ^ 2) (cf1.pow 2)
  obtain ⟨-, hk1⟩ := hk1
  have q1 := (congrArg (EE i) z0).trans p1
  have z2 : (fun U => Sq ((r:ℤ)+1) g i U * Sq ((r:ℤ)+1) (t 0 * g) i U) = fun U =>
      FF β ((r:ℤ)+1) g (slices (k+2) U 0) * FF β ((r:ℤ)+1) g (slices (k+2) U 1) := by rw [z0, z1]
  have z3 : (fun U => Sq ((r:ℤ)+1) g i U * Sq ((r:ℤ)+1) g i U) = fun U =>
      FF β ((r:ℤ)+1) g (slices (k+2) U 0) ^ 2 := by
    rw [z0]; funext U; exact (sq _).symm
  have q2 := (congrArg (EE i) z2).trans p2
  have q3 := (congrArg (EE i) z3).trans p3
  rw [← q1, ← q2, ← q3] at hk1
  obtain ⟨m1, m2, m3, m4, m5⟩ := hmom i
  have hE : Rm (n1 (Forms.P^n * g)) (n1 g) (n1 g) + C / √i.β ≤ e := by
    have : C / √i.β < e/2 := hCβ
    linarith
  have hA0 : 0 ≤ enA g n := (by positivity : (0:ℝ) ≤ K * W).trans hn1
  have hBge := enB_ge g n
  have hK1 : (1:ℝ) ≤ K := by
    have : 0 < K := by exact_mod_cast hK0
    exact_mod_cast this
  have hWA : W ≤ enA g n := by nlinarith
  have hB0' : 0 ≤ enB g n := by linarith
  have hfin := no_gap_real hA0 hB0' (enB_le g n) hq0.le hq1.le he0.le he1 (m1.trans hE) (m2.trans hE)
    (m3.trans hE) (m4.trans hE) (m5.trans hE) hk1
  have hAT := enA_le g n
  -- the shifted energy is close to the energy
  have hB2 : (1 - 1/(K:ℝ)) * (enA g n)^2 ≤ (enB g n)^2 := by
    have w1 : W ≤ enA g n / K := by rw [le_div_iff₀ hK0]; linarith
    have w2 : (1 - 1/(2*K)) * enA g n ≤ enB g n := by
      have : (1 - 1/(2*(K:ℝ))) * enA g n = enA g n - enA g n / K / 2 := by field_simp
      rw [this]; linarith
    have w3 : 0 ≤ (1 - 1/(2*(K:ℝ))) := by
      have : 1/(2*(K:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have w4 := pow_le_pow_left₀ (mul_nonneg w3 hA0) w2 2
    have w5 : 1 - 1/(K:ℝ) ≤ (1 - 1/(2*(K:ℝ)))^2 := by
      have : (1 - 1/(2*(K:ℝ)))^2 = 1 - 1/K + (1/(2*(K:ℝ)))^2 := by field_simp; ring
      rw [this]; linarith [sq_nonneg (1/(2*(K:ℝ)))]
    calc _ ≤ (1 - 1/(2*(K:ℝ)))^2 * (enA g n)^2 := mul_le_mul_of_nonneg_right w5 (sq_nonneg _)
      _ = ((1 - 1/(2*(K:ℝ))) * enA g n)^2 := by ring
      _ ≤ _ := w4
  have hA2 : (K*W)^2 ≤ (enA g n)^2 := pow_le_pow_left₀ (by positivity) hn1 2
  have f1 : (1 - (1-q)/2) * (enA g n)^2 ≤ (enB g n)^2 :=
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans hB2
  have f2 : e*(6*enA g n+3) ≤ δ/4 :=
    (mul_le_mul_of_nonneg_left (by linarith) he0.le).trans he2
  have f3 : δ ≤ 3/4*(1-q)*(enA g n)^2 := by
    rw [hδ]; exact mul_le_mul_of_nonneg_left hA2 (by positivity)
  nlinarith

/-- **The lattice mass of SU(2) Wilson theory tends to zero at weak coupling, uniformly in the
volume.** For each `m > 0`, all sufficiently large `β` have no box, of any size, with gap `m`. -/
theorem infinite_volume_mass_zero {m : ℝ} (hm : 0 < m) :
    ∃ B : ℝ, ∀ β ≥ B, ∀ L, ¬ HasGap (boxTransfer defining chi_defining_continuous β L) m := by
  obtain ⟨N, B, h⟩ := large_box_no_gap hm
  have h2 : ∀ᶠ β in atTop, ∀ L ∈ Finset.range (N+1),
      ¬ HasGap (boxTransfer defining chi_defining_continuous β L) m :=
    (Finset.eventually_all _).mpr fun L _ => fixed_volume_gap_closes L hm
  obtain ⟨B', hB'⟩ := eventually_atTop.mp h2
  refine ⟨max B B', fun β hβ L => ?_⟩
  by_cases hL : L < N+1
  · exact hB' β ((le_max_right _ _).trans hβ) L (Finset.mem_range.mpr hL)
  · exact h β ((le_max_left _ _).trans hβ) _ _ _ (by omega) (by omega) (by omega)

/-- Along `β_n → ∞`, the gap of any sequence of boxes tends to zero in lattice units. -/
theorem uniform_gap_tendsto_zero {β m : ℕ → ℝ} (hβ : Tendsto β atTop atTop) (hm : ∀ n, 0 ≤ m n)
    (h : ∀ n, ∃ L, HasGap (boxTransfer defining chi_defining_continuous (β n) L) (m n)) :
    Tendsto m atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB⟩ := infinite_volume_mass_zero (half_pos hε)
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (hβ.eventually_ge_atTop B)
  refine ⟨n0, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm n)]
  by_contra hlt
  obtain ⟨L, hL⟩ := h n
  exact hB (β n) (hn0 n hn) L (hL.mono (by linarith))

/-! ### The infinite-volume lattice mass -/
/-- Gaps valid in all large volumes. -/
def Gaps (β : ℝ) : Set ℝ := {m | 0 < m ∧ ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → HasGap (T β L) m}
/-- Infinite-volume mass in lattice units (zero if no gap is uniform in the volume). -/
def latticeMass (β : ℝ) : ℝ := sSup (Gaps β)
lemma latticeMass_nonneg (β : ℝ) : 0 ≤ latticeMass β := Real.sSup_nonneg fun _ h => h.1.le
lemma gaps_le {m : ℝ} (hm : 0 < m) : ∃ B : ℝ, ∀ β ≥ B, ∀ x ∈ Gaps β, x ≤ m := by
  obtain ⟨B, hB⟩ := infinite_volume_mass_zero hm
  refine ⟨B, fun β hβ x hx => ?_⟩
  obtain ⟨_, L₀, h⟩ := hx
  by_contra hlt
  exact hB β hβ L₀ ((h L₀ le_rfl).mono (not_le.mp hlt).le)

/-- **The infinite-volume lattice mass tends to zero as `β → ∞`**, with no hypothesis. -/
theorem latticeMass_tendsto_zero : Tendsto latticeMass atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB⟩ := gaps_le (half_pos hε)
  refine ⟨B, fun β hβ => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (latticeMass_nonneg β)]
  exact (Real.sSup_le (hB β hβ) (half_pos hε).le).trans_lt (half_lt_self hε)

/-- **Unit infinite-volume mass at vanishing spacing.** If some volume-uniform gap exists at
arbitrarily large `β`, take the lattice mass `a_n` as spacing. Then `a_n → 0`, every gap below one
holds in all large volumes, and every gap above one fails in arbitrarily large volumes.
The hypothesis is open; it is the mass gap at finite cutoff. -/
theorem unit_mass_in_infinite_volume (h : ∀ B : ℝ, ∃ b, B ≤ b ∧ Gapped b) :
    ∃ β a : ℕ → ℝ, Tendsto β atTop atTop ∧ Tendsto a atTop (𝓝 0) ∧ (∀ n, 0 < a n) ∧
      (∀ n, ∀ s < 1, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → HasGap (T (β n) L) (s * a n)) ∧
      ∀ n, ∀ s > 1, ∀ L₀ : ℕ, ∃ L, L₀ ≤ L ∧ ¬ HasGap (T (β n) L) (s * a n) := by
  obtain ⟨B, hB⟩ := gaps_le one_pos
  choose b hb hg using h
  have hβ : Tendsto (fun n : ℕ => b (max B n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right B (n:ℝ)).trans (hb _)) tendsto_natCast_atTop_atTop
  have hne : ∀ n : ℕ, (Gaps (b (max B n))).Nonempty := fun n => hg _
  have hbd : ∀ n : ℕ, BddAbove (Gaps (b (max B n))) := fun n =>
    ⟨1, fun x hx => hB _ ((le_max_left _ _).trans (hb _)) x hx⟩
  have hpos : ∀ n : ℕ, 0 < latticeMass (b (max B n)) := fun n => by
    obtain ⟨x, hx⟩ := hne n
    exact hx.1.trans_le (le_csSup (hbd n) hx)
  refine ⟨_, fun n : ℕ => latticeMass (b (max B n)), hβ, latticeMass_tendsto_zero.comp hβ, hpos,
    fun n s hs => ?_, fun n s hs L₀ => ?_⟩
  · obtain ⟨x, ⟨_, L₀, hx⟩, hlt⟩ := exists_lt_of_lt_csSup (hne n)
      (show s * latticeMass (b (max B n)) < sSup (Gaps (b (max B n))) from
        mul_lt_of_lt_one_left (hpos n) hs)
    exact ⟨L₀, fun L hL => (hx L hL).mono hlt.le⟩
  · by_contra hcon
    push_neg at hcon
    have hm : s * latticeMass (b (max B n)) ∈ Gaps (b (max B n)) :=
      ⟨mul_pos (by linarith) (hpos n), L₀, hcon⟩
    exact absurd (le_csSup (hbd n) hm) (not_le.mpr (lt_mul_of_one_lt_left (hpos n) hs))

end SU2
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.latticeMass_tendsto_zero
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.unit_mass_in_infinite_volume
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.infinite_volume_mass_zero
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.uniform_gap_tendsto_zero
