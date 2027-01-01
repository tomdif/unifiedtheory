/-
Weak-coupling two- and four-point functions of a smeared curvature, uniformly in the volume.

The Ward identity is summed against `θ = G_n w`, where `w` is the current of a magnetic source.
The lattice Maxwell operator turns `θ` back into `w` up to the walk remainder `Forms.P^n`, whose
contribution is bounded by its `ℓ¹` norm and uniform plaquette moments.
-/
import UnifiedTheory.Audit.WilsonOneBoxWard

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

/-! ### Pairing polynomials with fields -/
/-- `∑_z a_z y_z`. -/
def Lp1 (y : Z4 → ℝ) (a : R) : ℝ := a.sum fun z c => c * y z
lemma Lp1_eq (y : Z4 → ℝ) (a : R) : Lp1 y a = ∑ z ∈ a.support, a z * y z := rfl
lemma Lp1_add (y) (a b : R) : Lp1 y (a+b) = Lp1 y a + Lp1 y b :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
lemma Lp1_zero (y) : Lp1 y 0 = 0 := Finsupp.sum_zero_index
lemma Lp1_mon (y z c) : Lp1 y (mon z c) = c * y z := Finsupp.sum_single_index (zero_mul _)
/-- `Lp1` as an additive map. -/
def Lh (y : Z4 → ℝ) : R →+ ℝ := ⟨⟨Lp1 y, Lp1_zero y⟩, Lp1_add y⟩
lemma Lh_apply (y a) : Lh y a = Lp1 y a := rfl
lemma Lp1_sub (y) (a b : R) : Lp1 y (a-b) = Lp1 y a - Lp1 y b := map_sub (Lh y) a b
lemma Lp1_neg (y) (a : R) : Lp1 y (-a) = - Lp1 y a := map_neg (Lh y) a
lemma Lp1_sum (y) {ι : Type} (s : Finset ι) (f : ι → R) : Lp1 y (∑ k ∈ s, f k) = ∑ k ∈ s, Lp1 y (f k) :=
  map_sum (Lh y) f s
lemma Lp1_t (y) (j : Fin 4) (a : R) : Lp1 y (t j * a) = Lp1 (fun z => y (z + ee j)) a := by
  refine lin_ind (p := fun a => Lp1 y (t j * a) = Lp1 (fun z => y (z + ee j)) a) a
    (by simp [Lp1_zero]) (fun a b ha hb => by beta_reduce at *; rw [mul_add, Lp1_add, Lp1_add, ha, hb])
    (fun z c => ?_)
  beta_reduce; rw [t, mon_mul, Lp1_mon, Lp1_mon, one_mul, add_comm]
lemma Lp1_ti (y) (j : Fin 4) (a : R) : Lp1 y (ti j * a) = Lp1 (fun z => y (z - ee j)) a := by
  refine lin_ind (p := fun a => Lp1 y (ti j * a) = Lp1 (fun z => y (z - ee j)) a) a
    (by simp [Lp1_zero]) (fun a b ha hb => by beta_reduce at *; rw [mul_add, Lp1_add, Lp1_add, ha, hb])
    (fun z c => ?_)
  beta_reduce; rw [ti, mon_mul, Lp1_mon, Lp1_mon, one_mul, neg_add_eq_sub]
lemma Lp1_fadd (y y' : Z4 → ℝ) (a) : Lp1 (fun z => y z + y' z) a = Lp1 y a + Lp1 y' a := by
  simp only [Lp1_eq, mul_add, Finset.sum_add_distrib]
lemma Lp1_fsub (y y' : Z4 → ℝ) (a) : Lp1 (fun z => y z - y' z) a = Lp1 y a - Lp1 y' a := by
  simp only [Lp1_eq, mul_sub, Finset.sum_sub_distrib]
lemma Lp1_fsum {ι : Type} (s : Finset ι) (y : ι → Z4 → ℝ) (a) :
    Lp1 (fun z => ∑ k ∈ s, y k z) a = ∑ k ∈ s, Lp1 (y k) a := by
  simp only [Lp1_eq, Finset.mul_sum]; exact Finset.sum_comm
lemma Lp1_congr {y y' : Z4 → ℝ} {a : R} (h : ∀ z ∈ a.support, y z = y' z) : Lp1 y a = Lp1 y' a :=
  Finset.sum_congr rfl fun z hz => by beta_reduce; rw [h z hz]

namespace SU2
variable {N : ℕ}

/-- The current of `h` pairs with links as `h` pairs with curvature. -/
lemma cur_pair (x : Fin 4 → Z4 → ℝ) (h : R) : ∑ k, Lp1 (x k) (cur h k) = Lp1 (cl x 1 2) h := by
  rw [Fin.sum_univ_four]
  simp only [cur, Matrix.cons_val, Lp1_zero, Lp1_neg, sub_mul, one_mul, Lp1_sub, Lp1_t]
  unfold cl
  rw [Lp1_fsub, Lp1_fsub, Lp1_fadd]; ring

/-- Summation by parts for the lattice Maxwell operator. -/
lemma maxwell (x : Fin 4 → Z4 → ℝ) (θ : Fin 4 → R) :
    ∑ j, Lp1 (fun z => ∑ k, (cl x j k z + cl x k j (z - ee k))) (θ j)
      = ∑ k, Lp1 (x k) (Lam * θ k - (1 - ti k) * ∑ j, (1 - t j) * θ j) := by
  have key : ∀ j k, Lp1 (fun z => cl x j k z + cl x k j (z - ee k)) (θ j)
      = Lp1 (x j) (lj k * θ j) - Lp1 (x k) ((1 - ti k) * ((1 - t j) * θ j)) := by
    intro j k
    have e1 : lj k * θ j = θ j + θ j - t k * θ j - ti k * θ j := by rw [lj_eq]; ring
    have e2 : (1 - ti k) * ((1 - t j) * θ j) = θ j - t j * θ j - ti k * θ j + ti k * (t j * θ j) := by
      ring
    rw [e1, e2]
    simp only [Lp1_sub, Lp1_add, Lp1_t, Lp1_ti]
    simp only [← Lp1_fadd, ← Lp1_fsub]
    refine Lp1_congr fun z _ => ?_
    unfold cl
    rw [sub_add_cancel, sub_add_eq_add_sub]; ring
  simp_rw [Lp1_fsum, key, Finset.sum_sub_distrib, Lp1_sub, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold Lam; rw [Finset.sum_mul, Lp1_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Lp1_sum]

lemma cur_mul (a g : R) (j : Fin 4) : cur (a * g) j = a * cur g j := by
  fin_cases j <;> simp [cur] <;> ring
lemma maxwell_green (x : Fin 4 → Z4 → ℝ) (g : R) (n : ℕ) :
    ∑ j, Lp1 (fun z => ∑ k, (cl x j k z + cl x k j (z - ee k))) (Gr n * cur g j)
      = ∑ k, Lp1 (x k) (cur g k) - ∑ k, Lp1 (x k) (cur (Forms.P^n * g) k) := by
  rw [maxwell, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : ∑ j, (1 - t j) * (Gr n * cur g j) = 0 := by
    have : ∀ j, (1 - t j) * (Gr n * cur g j) = Gr n * ((1 - t j) * cur g j) := fun j => by ring
    simp_rw [this]; rw [← Finset.mul_sum, cur_div, mul_zero]
  rw [h0, mul_zero, sub_zero, ← Lp1_sub, cur_mul]
  congr 1
  have := Gr_Lam n
  linear_combination (cur g k) * this

/-! ### Smeared fields -/
/-- Shift of the origin into the middle of the box. -/
def og (M : ℤ) : Z4 := fun _ => M
/-- Smeared link field. -/
def Ph (M : ℤ) (a : Fin 3) (v : Fin 4 → R) : Fam N := fun i U =>
  ∑ k, Lp1 (fun z => fx M a k (z + og M) i U) (v k)
/-- Smeared curvature. -/
def Ps (M : ℤ) (a : Fin 3) (h : R) : Fam N := fun i U => Lp1 (fun z => fF M a 1 2 (z + og M) i U) h

/-- Support in the cube of radius `r`. -/
def Rad (r : ℕ) (a : R) : Prop := ∀ z ∈ a.support, ∀ m, |z m| ≤ r
lemma Rad.pos {r : ℕ} {a : R} (h : Rad r a) {M : ℤ} (hM : (r:ℤ) ≤ M) : ∀ z ∈ a.support, ∀ m, 0 ≤ (z + og M) m :=
  fun z hz m => by
    have := abs_le.mp (h z hz m)
    simp only [Pi.add_apply, og]; omega
lemma exists_rad (a : R) : ∃ r : ℕ, Rad r a := by
  refine ⟨a.support.sup fun z => Finset.univ.sup fun m => (z m).natAbs, fun z hz m => ?_⟩
  have h1 : (z m).natAbs ≤ Finset.univ.sup fun m => (z m).natAbs :=
    Finset.le_sup (f := fun m => (z m).natAbs) (Finset.mem_univ m)
  have h2 : (Finset.univ.sup fun m => (z m).natAbs) ≤ a.support.sup fun z =>
      Finset.univ.sup fun m => (z m).natAbs :=
    Finset.le_sup (f := fun z : Z4 => Finset.univ.sup fun m => (z m).natAbs) hz
  have h3 := h1.trans h2
  rw [Int.abs_eq_natAbs]; exact_mod_cast h3
lemma Rad.mono {r s : ℕ} (hrs : r ≤ s) {a : R} (h : Rad r a) : Rad s a := fun z hz m =>
  (h z hz m).trans (by exact_mod_cast hrs)

lemma Ph_cont (M : ℤ) (a v) (i : Idx N) : Continuous (Ph M a v i) := by
  unfold Ph; simp only [Lp1_eq]
  exact continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun z _ =>
    continuous_const.mul (fx_cont M a k _ i)
lemma Ps_cont (M : ℤ) (a h) (i : Idx N) : Continuous (Ps M a h i) := by
  unfold Ps; simp only [Lp1_eq]
  exact continuous_finset_sum _ fun z _ => continuous_const.mul (fF_cont M a 1 2 _ i)
lemma Ph_bd (hN : 2 ≤ N) {r : ℕ} {M : ℤ} (hM : (r:ℤ) ≤ M) (a) {v : Fin 4 → R} (hv : ∀ k, Rad r (v k)) :
    Bd (N := N) (Ph M a v) := by
  unfold Ph; simp only [Lp1_eq]
  exact Bd.sum _ fun k _ => Bd.sum _ fun z hz => (fx_bd hN M a k _ ((hv k).pos hM z hz)).cmul _
lemma Ps_bd (hN : 2 ≤ N) (M : ℤ) (a h) : Bd (N := N) (Ps M a h) := by
  unfold Ps; simp only [Lp1_eq]
  exact Bd.sum _ fun z _ => (fF_bd hN M a (by decide) _).cmul _
/-- Smeared links and smeared curvature agree up to `β^{-1/2}`. -/
lemma Ph_Ps (hN : 2 ≤ N) {r : ℕ} {M : ℤ} (hM : (r:ℤ) ≤ M) (a) {h : R} (hr : Rad r h) :
    Sm (N := N) (fun i U => Ph M a (cur h) i U - Ps M a h i U) := by
  have hs := Sm.sum (N := N) h.support (Y := fun z i U => h z * -(fF M a 1 2 (z + og M) i U
      - cl (fun j z => fx M a j z i U) 1 2 (z + og M))) fun z hz =>
    Sm.bmul (Bd.const _) (curl_sm hN M a 1 2 _ (hr.pos hM z hz)).neg
  have e : (fun (i : Idx N) (U : Cfg i) => Ph M a (cur h) i U - Ps M a h i U)
      = fun i U => ∑ z ∈ h.support, h z * -(fF M a 1 2 (z + og M) i U
      - cl (fun j z => fx M a j z i U) 1 2 (z + og M)) := by
    funext i U
    unfold Ph Ps
    rw [cur_pair (fun k z => fx M a k (z + og M) i U), ← Lp1_fsub, Lp1_eq]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold cl
    beta_reduce
    rw [add_right_comm z (ee 1), add_right_comm z (ee 2)]; ring
  rw [e]; exact hs

/-! ### Asymptotic equality -/
/-- Equal up to `O(β^{-1/2})`, uniformly in the volume. -/
def Ap (f h : Idx N → ℝ) : Prop := ∃ C : ℝ, ∀ i, |f i - h i| ≤ C / √i.β
lemma Ap.refl (f : Idx N → ℝ) : Ap f f := ⟨0, fun i => by simp⟩
lemma Ap.symm {f h : Idx N → ℝ} (a : Ap f h) : Ap h f := by
  obtain ⟨C, hC⟩ := a; exact ⟨C, fun i => by rw [abs_sub_comm]; exact hC i⟩
lemma Ap.trans {f h k : Idx N → ℝ} (a : Ap f h) (b : Ap h k) : Ap f k := by
  obtain ⟨C, hC⟩ := a; obtain ⟨D, hD⟩ := b
  exact ⟨C + D, fun i => by rw [add_div]; exact (abs_sub_le _ (h i) _).trans (add_le_add (hC i) (hD i))⟩
lemma Ap.add {f h f' h' : Idx N → ℝ} (a : Ap f h) (b : Ap f' h') :
    Ap (fun i => f i + f' i) (fun i => h i + h' i) := by
  obtain ⟨C, hC⟩ := a; obtain ⟨D, hD⟩ := b
  exact ⟨C + D, fun i => by
    rw [add_div, add_sub_add_comm]; exact (abs_add_le _ _).trans (add_le_add (hC i) (hD i))⟩
lemma Ap.cmul (c : ℝ) {f h : Idx N → ℝ} (a : Ap f h) : Ap (fun i => c * f i) (fun i => c * h i) := by
  obtain ⟨C, hC⟩ := a
  exact ⟨|c| * C, fun i => by
    rw [← mul_sub, abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hC i) (abs_nonneg _)⟩
lemma Ap.sum {ι : Type} (s : Finset ι) {f h : ι → Idx N → ℝ} (a : ∀ k ∈ s, Ap (f k) (h k)) :
    Ap (fun i => ∑ k ∈ s, f k i) (fun i => ∑ k ∈ s, h k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ap.refl (N := N) (fun _ => 0)
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (a k (by simp)).add (ih fun l hl => a l (by simp [hl]))
/-- Families differing by a small one have asymptotically equal expectations. -/
lemma Ap.of_sm {Y Z : Fam N} (hY : ∀ i, Continuous (Y i)) (hZ : ∀ i, Continuous (Z i))
    (h : Sm (fun i U => Y i U - Z i U)) : Ap (fun i => EE i (Y i)) (fun i => EE i (Z i)) := by
  obtain ⟨C, hC⟩ := h.small
  exact ⟨C, fun i => by rw [← EE_sub i (hY i) (hZ i)]; exact hC i⟩

/-! ### Summed Ward identity -/
/-- Approximate energy pairing of two sources. -/
def Cn (n : ℕ) (g : R) (v : Fin 4 → R) : ℝ := ∑ j, tr (Gr n * (cur g j * Forms.st (v j)))
lemma Cn_eq (n : ℕ) (g : R) (v : Fin 4 → R) :
    Cn n g v = ∑ j, Lp1 (fun z => v j z) (Gr n * cur g j) := by
  unfold Cn; refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, tr_pair]; rfl

lemma adm_of {r : ℕ} {M : ℤ} (hM : (r:ℤ) + 1 ≤ M) (hNM : M + r + 1 ≤ N) (g : R) (n : ℕ)
    (hr : ∀ j, Rad r (Gr n * cur g j)) (j : Fin 4) : ∀ z ∈ (Gr n * cur g j).support,
    Adm N (z + og M) j := by
  intro z hz
  refine ⟨?_, fun m => ?_, fun m => ?_⟩
  · by_contra hj
    have : cur g j = 0 := by revert hj; fin_cases j <;> simp [cur]
    rw [this, mul_zero] at hz; simp at hz
  · have := abs_le.mp (hr j z hz m); simp only [Pi.add_apply, og]; omega
  · have := abs_le.mp (hr j z hz m); simp only [Pi.add_apply, og]; omega

/-- **Schwinger–Dyson equation for a smeared field**, with derivative `v A + v' B`. -/
theorem dyson (hN : 2 ≤ N) {r : ℕ} {M : ℤ} (hM : (r:ℤ) + 1 ≤ M) (hNM : M + r + 1 ≤ N) (g : R) (n : ℕ)
    (hr : ∀ j, Rad r (Gr n * cur g j)) (a : Fin 3) {H : Fam N} (hH : Bd H)
    {K : Fin 4 → Z4 → Fam N} (hKb : ∀ j, ∀ z ∈ (Gr n * cur g j).support, Bd (K j z))
    (hK : ∀ j, ∀ z ∈ (Gr n * cur g j).support, Der M (z + og M) j a H (K j z))
    {A B : Fam N} (hA : Bd A) (hB : Bd B) (v v' : Fin 4 → R)
    (hKs : ∀ j, ∀ z ∈ (Gr n * cur g j).support,
      Sm (fun i U => K j z i U - (v j z * A i U + v' j z * B i U))) :
    Ap (fun i => EE i (fun U => H i U * (2 * Ph M a (cur g) i U)))
      (fun i => EE i (fun U => H i U * (2 * Ph M a (cur (Forms.P^n * g)) i U))
        + (Cn n g v * EE i (A i) + Cn n g v' * EE i (B i))) := by
  set θ : Fin 4 → R := fun j => Gr n * cur g j with hθ
  have adm := adm_of hM hNM g n hr
  -- pointwise identity from summation by parts
  have hpt : ∀ i U, 2 * Ph (N := N) M a (cur g) i U - 2 * Ph M a (cur (Forms.P^n * g)) i U
      = ∑ j, ∑ z ∈ (θ j).support, θ j z * (2 * ∑ k, (cl (fun j z => fx M a j z i U) j k (z + og M)
        + cl (fun j z => fx M a j z i U) k j (z + og M - ee k))) := by
    intro i U
    have h := maxwell_green (fun k z => fx M a k (z + og M) i U) g n
    unfold Ph
    rw [← mul_sub, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Lp1_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e : ∀ k, cl (fun k z => fx M a k (z + og M) i U) j k z
        + cl (fun k z => fx M a k (z + og M) i U) k j (z - ee k)
        = cl (fun j z => fx M a j z i U) j k (z + og M)
        + cl (fun j z => fx M a j z i U) k j (z + og M - ee k) := by
      intro k; unfold cl
      beta_reduce
      have e1 : z - ee k + og M = z + og M - ee k := by abel
      have e2 : z - ee k + ee k + og M = z + og M - ee k + ee k := by abel
      have e3 : z - ee k + ee j + og M = z + og M - ee k + ee j := by abel
      rw [add_right_comm z (ee j), add_right_comm z (ee k), e1, e2, e3]
    simp_rw [e]; ring
  -- replace the Maxwell operator by the exact current
  have hsm : Sm (N := N) (fun i U => H i U * (2 * Ph M a (cur g) i U)
      - (H i U * (2 * Ph M a (cur (Forms.P^n * g)) i U)
        + ∑ j, ∑ z ∈ (θ j).support, θ j z * (H i U * Jc M (z + og M) j a i U))) := by
    have hs := Sm.sum (N := N) Finset.univ (Y := fun j i U => ∑ z ∈ (θ j).support,
      (θ j z * H i U) * -(Jc M (z + og M) j a i U - 2 * ∑ k, (cl (fun j z => fx M a j z i U) j k (z + og M)
        + cl (fun j z => fx M a j z i U) k j (z + og M - ee k)))) fun j _ =>
      Sm.sum _ fun z hz => Sm.bmul (hH.cmul _) (current_sm hN M a (adm j z hz)).neg
    refine (iff_of_eq (congrArg Sm ?_)).mp hs
    funext i U
    have h1 := hpt i U
    have h2 : H i U * (2 * Ph M a (cur g) i U) = H i U * (2 * Ph M a (cur (Forms.P^n * g)) i U)
        + H i U * ∑ j, ∑ z ∈ (θ j).support, θ j z * (2 * ∑ k, (cl (fun j z => fx M a j z i U) j k (z + og M)
        + cl (fun j z => fx M a j z i U) k j (z + og M - ee k))) := by rw [← h1]; ring
    rw [h2, add_sub_add_left_eq_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hHc := hH.1
  have cJ : ∀ j, ∀ z ∈ (θ j).support, ∀ i, Continuous (Jc (N := N) M (z + og M) j a i) := by
    intro j z hz i
    have h1 := (current_sm hN M a (adm j z hz)).bd.1 i
    have h2 : Continuous fun U : Cfg i => 2 * ∑ k, (cl (fun j z => fx M a j z i U) j k (z + og M)
        + cl (fun j z => fx M a j z i U) k j (z + og M - ee k)) := by
      unfold cl
      refine continuous_const.mul (continuous_finset_sum _ fun k _ => ?_)
      exact ((((fx_cont M a _ _ i).add (fx_cont M a _ _ i)).sub (fx_cont M a _ _ i)).sub
        (fx_cont M a _ _ i)).add ((((fx_cont M a _ _ i).add (fx_cont M a _ _ i)).sub
          (fx_cont M a _ _ i)).sub (fx_cont M a _ _ i))
    have := h1.add h2
    simpa only [Pi.add_def, sub_add_cancel] using this
  have cP : ∀ w i, Continuous (Ph (N := N) M a w i) := fun w i => Ph_cont M a w i
  have cS : ∀ i : Idx N, Continuous fun U : Cfg i =>
      ∑ j, ∑ z ∈ (θ j).support, θ j z * (H i U * Jc M (z + og M) j a i U) := fun i =>
    continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun z hz =>
      continuous_const.mul ((hHc i).mul (cJ j z hz i))
  have c1 : ∀ (w) (i : Idx N), Continuous fun U : Cfg i => H i U * (2 * Ph M a w i U) := fun w i =>
    (hHc i).mul (continuous_const.mul (cP w i))
  refine Ap.trans (h := fun i => EE i (fun U => H i U * (2 * Ph M a (cur (Forms.P^n * g)) i U)
        + ∑ j, ∑ z ∈ (θ j).support, θ j z * (H i U * Jc M (z + og M) j a i U)))
    (Ap.of_sm (c1 _) (fun i => (c1 (cur (Forms.P^n * g)) i).add (cS i)) hsm) ?_
  have e1 : ∀ i : Idx N, EE i (fun U => H i U * (2 * Ph M a (cur (Forms.P^n * g)) i U)
        + ∑ j, ∑ z ∈ (θ j).support, θ j z * (H i U * Jc M (z + og M) j a i U))
      = EE i (fun U => H i U * (2 * Ph M a (cur (Forms.P^n * g)) i U))
        + ∑ j, ∑ z ∈ (θ j).support, θ j z * EE i (K j z i) := by
    intro i
    rw [EE_add i (c1 _ i) (cS i)]
    congr 1
    have h1 : ∀ j, Continuous fun U : Cfg i =>
        ∑ z ∈ (θ j).support, θ j z * (H i U * Jc M (z + og M) j a i U) := fun j =>
      continuous_finset_sum _ fun z hz => continuous_const.mul ((hHc i).mul (cJ j z hz i))
    rw [EE_sum i _ h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : EE i (fun U => ∑ z ∈ (θ j).support, θ j z * (H i U * Jc M (z + og M) j a i U))
        = EE i (fun U => ∑ z : (θ j).support, θ j z * (H i U * Jc M (z + og M) j a i U)) := by
      congr 1; funext U; exact (Finset.sum_coe_sort _ fun z => θ j z * (H i U * Jc M (z + og M) j a i U)).symm
    rw [h2, EE_sum i _ (F := fun (z : (θ j).support) U => θ j z * (H i U * Jc M (z + og M) j a i U))
      fun z : (θ j).support => continuous_const.mul ((hHc i).mul (cJ j z z.2 i))]
    refine Eq.trans ?_ (Finset.sum_coe_sort (θ j).support fun z => θ j z * EE i (K j z i))
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [EE_mul_left i (θ j z) (fun U => H i U * Jc M (z + og M) j a i U)]; congr 1
    exact (ward (adm j z z.2) M a hHc (hKb j z z.2).1 (hK j z z.2) i).symm
  rw [funext e1]
  refine (Ap.refl _).add ?_
  have e2 : Ap (N := N) (fun i => ∑ j, ∑ z ∈ (θ j).support, θ j z * EE i (K j z i))
      (fun i => ∑ j, ∑ z ∈ (θ j).support, θ j z * EE i (fun U => v j z * A i U + v' j z * B i U)) :=
    Ap.sum _ fun j _ => Ap.sum _ fun z hz => Ap.cmul _ (Ap.of_sm (hKb j z hz).1
      (fun i => (continuous_const.mul (hA.1 i)).add (continuous_const.mul (hB.1 i))) (hKs j z hz))
  refine e2.trans ?_
  have e3 : (fun i : Idx N => ∑ j, ∑ z ∈ (θ j).support, θ j z * EE i (fun U => v j z * A i U + v' j z * B i U))
      = fun i => Cn n g v * EE i (A i) + Cn n g v' * EE i (B i) := by
    funext i
    have h1 : ∀ j z, EE i (fun U => v j z * A i U + v' j z * B i U)
        = v j z * EE i (A i) + v' j z * EE i (B i) := fun j z => by
      rw [EE_add i (F := fun U => v j z * A i U) (H := fun U => v' j z * B i U)
        (continuous_const.mul (hA.1 i)) (continuous_const.mul (hB.1 i)), EE_mul_left, EE_mul_left]
    simp_rw [h1, Cn_eq, Lp1_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by ring
  rw [e3]; exact Ap.refl _

/-! ### Derivative of a smeared field -/
/-- Derivative of `Ph M b v` at the link `(z + og, j)`. -/
def dPh (M : ℤ) (a b : Fin 3) (v : Fin 4 → R) (j : Fin 4) (z : Z4) : Fam N := fun i U =>
  ∑ k, ∑ w ∈ (v k).support, v k w * dfx M (z + og M) j a b k (w + og M) i U
section deriv
variable {r : ℕ} {M : ℤ} (hM : (r:ℤ) + 1 ≤ M) (hNM : M + r + 1 ≤ N) {v : Fin 4 → R}
  (hv : ∀ k, Rad r (v k)) (a b : Fin 3)
include hM hv

include hNM in
lemma dPh_der {z : Z4} {j : Fin 4} (hz : Adm N (z + og M) j) :
    Der (N := N) M (z + og M) j a (Ph M b v) (dPh M a b v j z) := by
  refine Der.sum (N := N) Finset.univ (H := fun k i U => Lp1 (fun z => fx M b k (z + og M) i U) (v k))
    (K := fun k i U => ∑ w ∈ (v k).support, v k w * dfx M (z + og M) j a b k (w + og M) i U)
    fun k _ => ?_
  refine Der.sum (N := N) (v k).support (H := fun w i U => v k w * fx M b k (w + og M) i U)
    (K := fun w i U => v k w * dfx M (z + og M) j a b k (w + og M) i U) fun w hw => ?_
  have hb : ∀ m, 1 ≤ (w + og M) m ∧ (w + og M) m + 1 ≤ N := fun m => by
    have := abs_le.mp (hv k w hw m); simp only [Pi.add_apply, og]; omega
  refine Der.cmul _ (der_fx hz b k (fun m => ⟨by have := hb m; omega, by have := hb m; omega⟩)
    fun m => ?_)
  have h1 : (w + og M + ee k) m = (w + og M) m + ee k m := rfl
  have h2 : ee k m = 0 ∨ ee k m = 1 := by
    simp only [ee, Pi.single_apply]; split_ifs <;> simp
  have := hb m
  rw [h1]; rcases h2 with h2 | h2 <;> rw [h2] <;> omega

lemma dPh_sm (hN : 2 ≤ N) (j : Fin 4) (z : Z4) : Sm (N := N) (fun i U =>
    dPh M a b v j z i U - (if a = b then v j z else 0)) := by
  have hs := Sm.sum (N := N) Finset.univ (Y := fun k i U => ∑ w ∈ (v k).support,
    v k w * (dfx M (z + og M) j a b k (w + og M) i U -
      (if w + og M = z + og M ∧ k = j then (if a = b then 1 else 0) else 0))) fun k _ =>
    Sm.sum _ fun w hw => Sm.bmul (Bd.const _) (dfx_sm hN b k _ ((hv k).pos (by omega) w hw))
  refine (iff_of_eq (congrArg Sm ?_)).mp hs
  funext i U
  unfold dPh
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · by_cases hz : z ∈ (v j).support
    · rw [Finset.sum_eq_single_of_mem z hz]
      · simp
      · intro w _ hw; simp [hw]
    · have h0 : v j z = 0 := Finsupp.notMem_support_iff.mp hz
      rw [h0]
      refine (Finset.sum_eq_zero fun w hw => ?_).trans (by simp)
      have : w ≠ z := fun h => hz (h ▸ hw)
      simp [this]
  · intro k _ hk; simp [hk]

lemma dPh_cont (j : Fin 4) (z : Z4) (i : Idx N) : Continuous (dPh M a b v j z i) := by
  unfold dPh
  exact continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun w _ =>
    continuous_const.mul (dfx_cont b k _ i)
lemma dPh_bd (hN : 2 ≤ N) (j : Fin 4) (z : Z4) : Bd (N := N) (dPh M a b v j z) := by
  have := (dPh_sm hM hv a b hN j z).bd.add (Bd.const (N := N) (if a = b then v j z else 0))
  simpa only [sub_add_cancel] using this
end deriv

/-! ### Remainder bounds with constants independent of the box -/
section remainder
variable (hN : 2 ≤ N) (M : ℤ) (i : Idx N)
include hN
lemma ps_pull (a : Fin 3) (h : R) {Y : Cfg i → ℝ} (hY : Continuous Y) {c : ℝ}
    (hc : ∀ z, |EE i (fun U => fF M a 1 2 z i U * Y U)| ≤ c) :
    |EE i (fun U => Ps M a h i U * Y U)| ≤ n1 h * c := by
  have e : EE i (fun U => Ps M a h i U * Y U)
      = ∑ z ∈ h.support, h z * EE i (fun U => fF M a 1 2 (z + og M) i U * Y U) := by
    have h1 : (fun U => Ps M a h i U * Y U)
        = fun U => ∑ z ∈ h.support, h z * (fF M a 1 2 (z + og M) i U * Y U) := by
      funext U; unfold Ps; rw [Lp1_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h1, EE_sum i _ (F := fun z U => h z * (fF M a 1 2 (z + og M) i U * Y U))
      fun z => continuous_const.mul ((fF_cont M a 1 2 _ i).mul hY)]
    exact Finset.sum_congr rfl fun z _ => EE_mul_left i _ _
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold n1 Finsupp.sum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _)

lemma ff_pow (a : Fin 3) (z : Z4) (p : ℕ) : EE i (fun U => |fF M a 1 2 z i U| ^ p) ≤ Cp p :=
  (EE_mono i ((fF_cont M a 1 2 z i).abs.pow p) ((pk_cont M z 1 2 i).pow p) fun U =>
    pow_le_pow_left₀ (abs_nonneg _) (fF_le M a 1 2 z i U) p).trans
      (pk_moment hN M z (by decide) p i)

lemma ff_two (a b : Fin 3) (z w : Z4) :
    |EE i (fun U => fF M a 1 2 z i U * fF M b 1 2 w i U)| ≤ Cp 2 := by
  have c1 := fF_cont M a 1 2 z i
  have c2 := fF_cont M b 1 2 w i
  have h := EE_mono i (F := fun U => |fF M a 1 2 z i U * fF M b 1 2 w i U|)
    (H := fun U => (1/2) * (|fF M a 1 2 z i U|^2 + |fF M b 1 2 w i U|^2)) (c1.mul c2).abs
    (continuous_const.mul ((c1.abs.pow 2).add (c2.abs.pow 2))) (fun U => by
      beta_reduce; rw [abs_mul]
      nlinarith [sq_nonneg (|fF M a 1 2 z i U| - |fF M b 1 2 w i U|)])
  rw [EE_mul_left, EE_add i (c1.abs.pow 2) (c2.abs.pow 2)] at h
  have h1 := ff_pow hN M i a z 2
  have h2 := ff_pow hN M i b w 2
  exact (EE_abs i (F := fun U => fF M a 1 2 z i U * fF M b 1 2 w i U) (c1.mul c2)).trans (by linarith)

lemma ff_four (a b : Fin 3) (z w u u' : Z4) : |EE i (fun U => fF M a 1 2 z i U *
    (fF M a 1 2 w i U * (fF M b 1 2 u i U * fF M b 1 2 u' i U)))| ≤ Cp 4 := by
  have c1 := fF_cont M a 1 2 z i
  have c2 := fF_cont M a 1 2 w i
  have c3 := fF_cont M b 1 2 u i
  have c4 := fF_cont M b 1 2 u' i
  have og : Continuous fun U : Cfg i => fF M a 1 2 z i U *
      (fF M a 1 2 w i U * (fF M b 1 2 u i U * fF M b 1 2 u' i U)) := c1.mul (c2.mul (c3.mul c4))
  have h := EE_mono i (F := fun U => |fF M a 1 2 z i U *
      (fF M a 1 2 w i U * (fF M b 1 2 u i U * fF M b 1 2 u' i U))|)
    (H := fun U => (1/4) * ((|fF M a 1 2 z i U|^4 + |fF M a 1 2 w i U|^4)
      + (|fF M b 1 2 u i U|^4 + |fF M b 1 2 u' i U|^4))) og.abs
    (continuous_const.mul (((c1.abs.pow 4).add (c2.abs.pow 4)).add
      ((c3.abs.pow 4).add (c4.abs.pow 4)))) (fun U => by
      beta_reduce; rw [abs_mul, abs_mul, abs_mul]
      generalize |fF M a 1 2 z i U| = p
      generalize |fF M a 1 2 w i U| = q
      generalize |fF M b 1 2 u i U| = r
      generalize |fF M b 1 2 u' i U| = s
      nlinarith [sq_nonneg (p*q - r*s), sq_nonneg (p^2 - q^2), sq_nonneg (r^2 - s^2)])
  have hsp := EE_add i (F := fun U => |fF M a 1 2 z i U|^4 + |fF M a 1 2 w i U|^4)
    (H := fun U => |fF M b 1 2 u i U|^4 + |fF M b 1 2 u' i U|^4)
    ((c1.abs.pow 4).add (c2.abs.pow 4)) ((c3.abs.pow 4).add (c4.abs.pow 4))
  rw [EE_mul_left, hsp,
    EE_add i (c1.abs.pow 4) (c2.abs.pow 4), EE_add i (c3.abs.pow 4) (c4.abs.pow 4)] at h
  have h1 := ff_pow hN M i a z 4
  have h2 := ff_pow hN M i a w 4
  have h3 := ff_pow hN M i b u 4
  have h4 := ff_pow hN M i b u' 4
  exact (EE_abs i og).trans (by linarith)

lemma ps_two (a : Fin 3) (h g : R) :
    |EE i (fun U => Ps M a h i U * Ps M a g i U)| ≤ n1 h * (n1 g * Cp 2) := by
  refine ps_pull hN M i a h (Ps_cont M a g i) fun z => ?_
  have e : (fun U : Cfg i => fF M a 1 2 z i U * Ps M a g i U)
      = fun U => Ps M a g i U * fF M a 1 2 z i U := funext fun U => mul_comm _ _
  rw [e]
  exact ps_pull hN M i a g (fF_cont M a 1 2 z i) fun w => ff_two hN M i a a w z

lemma ps_four (a b : Fin 3) (h g g' : R) :
    |EE i (fun U => Ps M a h i U * (Ps M a g i U * (Ps M b g' i U * Ps M b g' i U)))|
      ≤ n1 h * (n1 g * (n1 g' * (n1 g' * Cp 4))) := by
  have cF := fun a z => fF_cont M a 1 2 z i
  have cP := fun a g => Ps_cont M a g i
  refine ps_pull hN M i a h (Y := fun U => Ps M a g i U * (Ps M b g' i U * Ps M b g' i U))
    ((cP a g).mul ((cP b g').mul (cP b g'))) fun z => ?_
  have e : (fun U : Cfg i => fF M a 1 2 z i U * (Ps M a g i U * (Ps M b g' i U * Ps M b g' i U)))
      = fun U => Ps M a g i U * (fF M a 1 2 z i U * (Ps M b g' i U * Ps M b g' i U)) :=
    funext fun U => by ring
  rw [e]
  refine ps_pull hN M i a g (Y := fun U => fF M a 1 2 z i U * (Ps M b g' i U * Ps M b g' i U))
    ((cF a z).mul ((cP b g').mul (cP b g'))) fun w => ?_
  have e : (fun U : Cfg i => fF M a 1 2 w i U * (fF M a 1 2 z i U * (Ps M b g' i U * Ps M b g' i U)))
      = fun U => Ps M b g' i U * (fF M a 1 2 w i U * (fF M a 1 2 z i U * Ps M b g' i U)) :=
    funext fun U => by ring
  rw [e]
  refine ps_pull hN M i b g' (Y := fun U => fF M a 1 2 w i U * (fF M a 1 2 z i U * Ps M b g' i U))
    ((cF a w).mul ((cF a z).mul (cP b g'))) fun u => ?_
  have e : (fun U : Cfg i => fF M b 1 2 u i U * (fF M a 1 2 w i U * (fF M a 1 2 z i U * Ps M b g' i U)))
      = fun U => Ps M b g' i U * (fF M b 1 2 u i U * (fF M a 1 2 w i U * fF M a 1 2 z i U)) :=
    funext fun U => by ring
  rw [e]
  refine ps_pull hN M i b g' (Y := fun U => fF M b 1 2 u i U * (fF M a 1 2 w i U * fF M a 1 2 z i U))
    ((cF b u).mul ((cF a w).mul (cF a z))) fun u' => ?_
  have e : (fun U : Cfg i => fF M b 1 2 u' i U * (fF M b 1 2 u i U * (fF M a 1 2 w i U * fF M a 1 2 z i U)))
      = fun U => fF M a 1 2 z i U * (fF M a 1 2 w i U * (fF M b 1 2 u i U * fF M b 1 2 u' i U)) :=
    funext fun U => by ring
  rw [e]
  exact ff_four hN M i a b z w u u'
end remainder

end SU2
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.dyson
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.dPh_der
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.dPh_sm
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.ps_four
