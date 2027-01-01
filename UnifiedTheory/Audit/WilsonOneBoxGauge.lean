/-
Tree gauge near the origin of a large torus.

The gauge function `ga` transports to the origin along a tree that contains all links in direction
`3`, and links in the directions `1, 2` only in the plane `z 3 = 0`. In this gauge every link of a
fixed box is within `O(β^{-1/2})` of the identity, with moments bounded uniformly in the volume,
and the plaquette curvature is the lattice curl of the links up to `O(β^{-1/2})` corrections.
-/
import UnifiedTheory.Audit.WilsonOneBoxMoments
import UnifiedTheory.Audit.WilsonOneBoxForms

set_option autoImplicit false
set_option linter.style.whitespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open MeasureTheory Filter Topology
open UnifiedTheory.Clay.YangMills
open UnifiedTheory.Clay.YangMills.RegulatedGauge
open UnifiedTheory.Clay.YangMills.SU2QuaternionEquivalence
open Forms (Z4 ee)

/-! ### Tree gauge in any group -/
section tree
variable {G : Type} [Group G]

/-- Transport to the origin along the tree. -/
def ga (V : Z4 → Fin 4 → G) (z : Z4) : G :=
  hol (fun s => V ![(s:ℤ), 0, 0, 0] 0) (z 0).toNat *
  hol (fun s => V ![z 0, 0, (s:ℤ), 0] 2) (z 2).toNat *
  hol (fun s => V ![z 0, (s:ℤ), z 2, 0] 1) (z 1).toNat *
  hol (fun s => V ![z 0, z 1, z 2, (s:ℤ)] 3) (z 3).toNat

/-- Gauge-fixed links. -/
def hat (V : Z4 → Fin 4 → G) (z : Z4) (j : Fin 4) : G := ga V z * V z j * (ga V (z + ee j))⁻¹
/-- Plaquettes on `ℤ⁴`. -/
def pl (V : Z4 → Fin 4 → G) (z : Z4) (j k : Fin 4) : G :=
  V z j * V (z + ee j) k * (V (z + ee k) j)⁻¹ * (V z k)⁻¹

lemma pl_hat (V : Z4 → Fin 4 → G) (z : Z4) (j k : Fin 4) :
    pl (hat V) z j k = ga V z * pl V z j k * (ga V z)⁻¹ := by
  unfold pl hat
  rw [add_right_comm z (ee k) (ee j)]; group

lemma vec_eta (z : Z4) : ![z 0, z 1, z 2, z 3] = z := by
  funext j; fin_cases j <;> rfl
lemma toNat_succ {k : ℤ} (hk : 0 ≤ k) : (k+1).toNat = k.toNat + 1 := by omega

lemma hat_three (V : Z4 → Fin 4 → G) (z : Z4) (h : 0 ≤ z 3) : hat V z 3 = 1 := by
  have e : ∀ m : Fin 4, m ≠ 3 → (z + ee 3) m = z m := fun m hm => by simp [ee, hm]
  have e3 : (z + ee 3) 3 = z 3 + 1 := by simp [ee]
  unfold hat ga
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e3, toNat_succ h]
  simp only [hol, Int.toNat_of_nonneg h, vec_eta]
  group
lemma hat_one (V : Z4 → Fin 4 → G) (z : Z4) (h : 0 ≤ z 1) (h3 : z 3 = 0) : hat V z 1 = 1 := by
  have e : ∀ m : Fin 4, m ≠ 1 → (z + ee 1) m = z m := fun m hm => by simp [ee, hm]
  have e3 : (z + ee 1) 1 = z 1 + 1 := by simp [ee]
  have ev : ![z 0, z 1, z 2, 0] = z := by rw [← h3]; exact vec_eta z
  unfold hat ga
  rw [e 0 (by decide), e 3 (by decide), e 2 (by decide), e3, toNat_succ h, h3]
  simp only [hol, Int.toNat_of_nonneg h, ev, Int.toNat_zero]
  group
lemma hat_two (V : Z4 → Fin 4 → G) (z : Z4) (h : 0 ≤ z 2) (h1 : z 1 = 0) (h3 : z 3 = 0) :
    hat V z 2 = 1 := by
  have e : ∀ m : Fin 4, m ≠ 2 → (z + ee 2) m = z m := fun m hm => by simp [ee, hm]
  have e3 : (z + ee 2) 2 = z 2 + 1 := by simp [ee]
  have ev : ![z 0, 0, z 2, 0] = z := by
    have := vec_eta z; rwa [h1, h3] at this
  unfold hat ga
  rw [e 0 (by decide), e 3 (by decide), e 1 (by decide), e3, toNat_succ h, h3, h1]
  simp only [hol, Int.toNat_of_nonneg h, ev, Int.toNat_zero]
  group
lemma hat_zero (V : Z4 → Fin 4 → G) (z : Z4) (h : 0 ≤ z 0) (h1 : z 1 = 0) (h2 : z 2 = 0)
    (h3 : z 3 = 0) : hat V z 0 = 1 := by
  have e : ∀ m : Fin 4, m ≠ 0 → (z + ee 0) m = z m := fun m hm => by simp [ee, hm]
  have e3 : (z + ee 0) 0 = z 0 + 1 := by simp [ee]
  have ev : ![z 0, 0, 0, 0] = z := by
    have := vec_eta z; rwa [h1, h2, h3] at this
  unfold hat ga
  rw [e 2 (by decide), e 3 (by decide), e 1 (by decide), e3, toNat_succ h, h3, h1, h2]
  simp only [hol, Int.toNat_of_nonneg h, ev, Int.toNat_zero]
  group

/-- A temporal frame factors out of every time slice. -/
lemma hol_congr {f f' : ℕ → G} (k : ℕ) (h : ∀ s < k, f s = f' s) : hol f k = hol f' k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [hol]; rw [ih fun s hs => h s (by omega), h k (by omega)]
lemma ga_slice (V V' : Z4 → Fin 4 → G) (p : ℤ) (h0 : ∀ z, V' z 0 = 1)
    (h : ∀ z j, z 0 = p → j ≠ 0 → V' z j = V z j) (z : Z4) (hz : z 0 = p) :
    ga V z = hol (fun s => V ![(s:ℤ), 0, 0, 0] 0) p.toNat * ga V' z := by
  have e0 : ∀ k, hol (fun s : ℕ => V' ![(s:ℤ), 0, 0, 0] 0) k = 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => unfold hol; rw [ih, h0, mul_one]
  unfold ga
  rw [e0, one_mul, hz]
  have a2 : ∀ s : ℕ, V' ![p, 0, (s:ℤ), 0] 2 = V ![p, 0, (s:ℤ), 0] 2 := fun s => h _ _ rfl (by decide)
  have a1 : ∀ s : ℕ, V' ![p, (s:ℤ), z 2, 0] 1 = V ![p, (s:ℤ), z 2, 0] 1 :=
    fun s => h _ _ rfl (by decide)
  have a3 : ∀ s : ℕ, V' ![p, z 1, z 2, (s:ℤ)] 3 = V ![p, z 1, z 2, (s:ℤ)] 3 :=
    fun s => h _ _ rfl (by decide)
  simp_rw [a1, a2, a3]
  simp only [mul_assoc]
lemma hat_slice (V V' : Z4 → Fin 4 → G) (p : ℤ) (h0 : ∀ z, V' z 0 = 1)
    (h : ∀ z j, z 0 = p → j ≠ 0 → V' z j = V z j) (z : Z4) (hz : z 0 = p) (j : Fin 4) (hj : j ≠ 0) :
    hat V z j = hol (fun s => V ![(s:ℤ), 0, 0, 0] 0) p.toNat * hat V' z j *
      (hol (fun s => V ![(s:ℤ), 0, 0, 0] 0) p.toNat)⁻¹ := by
  unfold hat
  rw [ga_slice V V' p h0 h z hz, ga_slice V V' p h0 h (z + ee j) (by simp [ee, hz, hj.symm]),
    h z j hz hj]
  group
end tree

namespace SU2
variable {N : ℕ}

/-! ### Embedding of `ℤ⁴` in the torus -/
/-- Periodic embedding, with time origin moved by `M`. -/
def io (M : ℤ) (i : Idx N) (z : Z4) : Sit i :=
  ((z 0 - M) • (1 : Fin (i.n+1)), z 1 • (1 : Fin (i.a+1)), z 2 • (1 : Fin (i.b+1)),
    z 3 • (1 : Fin (i.c+1)))
lemma io_step (M : ℤ) (i : Idx N) (z : Z4) (j : Fin 4) : stp i j (io M i z) = io M i (z + ee j) := by
  have s1 : ∀ (n : ℕ) (k : ℤ), (k + 1) • (1 : Fin (n+1)) = k • (1 : Fin (n+1)) + 1 := fun n k => by
    rw [add_zsmul, one_zsmul]
  fin_cases j
  · simp [io, tstep, ee, ← s1, sub_add_eq_add_sub]
  · simp [io, tstep, boxStep, ee, ← s1, Fin.cases, Fin.induction, Fin.induction.go]
  · simp [io, tstep, boxStep, ee, ← s1, Fin.cases, Fin.induction, Fin.induction.go]
  · simp [io, tstep, boxStep, ee, ← s1, Fin.cases, Fin.induction, Fin.induction.go]

lemma zsmul_inj (n : ℕ) {k l : ℤ} (h : k • (1 : Fin (n+1)) = l • (1 : Fin (n+1)))
    (h1 : |k - l| ≤ n) : k = l := by
  have h2 : (k - l) • (1 : Fin (n+1)) = 0 := by rw [sub_zsmul, h, add_neg_cancel]
  have h3 : ((n+1 : ℕ) : ℤ) ∣ k - l := by
    have h4 : ((k - l : ℤ) : ZMod (n+1)) = 0 := by
      rw [← zsmul_one]; exact h2
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h4
  have h5 : k - l = 0 := Int.eq_zero_of_abs_lt_dvd h3 (by push_cast; omega)
  omega

/-- The box on which the embedding is injective. -/
def Box (N : ℕ) : Set Z4 := {z | ∀ m, 0 ≤ z m ∧ z m ≤ N}
lemma io_inj (M : ℤ) (i : Idx N) {z w : Z4} (hz : z ∈ Box N) (hw : w ∈ Box N)
    (h : io M i z = io M i w) : z = w := by
  have hb : ∀ m, |z m - w m| ≤ N := fun m => by
    rw [abs_le]; have := hz m; have := hw m; constructor <;> omega
  simp only [io, Prod.mk.injEq] at h
  have e0 := zsmul_inj i.n h.1 (by
    have h1 := hb 0
    have h2 : ((N:ℕ):ℤ) ≤ i.n := by exact_mod_cast i.hn
    have : z 0 - M - (w 0 - M) = z 0 - w 0 := by ring
    rw [this]; omega)
  have e1 := zsmul_inj i.a h.2.1 ((hb 1).trans (by exact_mod_cast i.ha))
  have e2 := zsmul_inj i.b h.2.2.1 ((hb 2).trans (by exact_mod_cast i.hb))
  have e3 := zsmul_inj i.c h.2.2.2 ((hb 3).trans (by exact_mod_cast i.hc))
  funext m; fin_cases m
  · change z 0 = w 0; omega
  · exact e1
  · exact e2
  · exact e3

/-- Pull a torus configuration back to `ℤ⁴`. -/
def li (M : ℤ) (i : Idx N) (U : Cfg i) : Z4 → Fin 4 → SU2 := fun z j => U (io M i z, j)
lemma pl_li (M : ℤ) (i : Idx N) (U : Cfg i) (z : Z4) (j k : Fin 4) :
    pl (li M i U) z j k = plaq (stp i) U (io M i z) j k := by
  unfold pl li plaq; rw [io_step, io_step]

lemma li_cont (M : ℤ) (i : Idx N) (z : Z4) (j : Fin 4) : Continuous fun U : Cfg i => li M i U z j := by
  unfold li; fun_prop
lemma ga_cont (M : ℤ) (i : Idx N) (z : Z4) : Continuous fun U : Cfg i => ga (li M i U) z := by
  unfold ga
  exact (((hol_continuous _ (fun s => li_cont M i _ _) _).mul
    (hol_continuous _ (fun s => li_cont M i _ _) _)).mul
    (hol_continuous _ (fun s => li_cont M i _ _) _)).mul
    (hol_continuous _ (fun s => li_cont M i _ _) _)
lemma hat_cont (M : ℤ) (i : Idx N) (z : Z4) (j : Fin 4) :
    Continuous fun U : Cfg i => hat (li M i U) z j :=
  ((ga_cont M i z).mul (li_cont M i z j)).mul (ga_cont M i (z + ee j)).inv

/-! ### Distance to the identity -/
def dd (A : SU2) : ℝ := ‖qq A - 1‖
lemma dd_nonneg (A : SU2) : 0 ≤ dd A := norm_nonneg _
lemma dd_one : dd 1 = 0 := by unfold dd; rw [qq_one, sub_self, norm_zero]
lemma dd_conj (g A : SU2) : dd (g * A * g⁻¹) = dd A := by
  unfold dd
  have h : qq (g * A * g⁻¹) - 1 = qq g * (qq A - 1) * qq g⁻¹ := by
    have h1 : qq g * qq g⁻¹ = 1 := by rw [← qq_mul, mul_inv_cancel, qq_one]
    rw [qq_mul, qq_mul, mul_sub, sub_mul, mul_one, h1]
  rw [h, norm_mul, norm_mul, qq_norm, qq_norm, one_mul, mul_one]
lemma dd_inv (A : SU2) : dd A⁻¹ = dd A := by
  unfold dd
  have : qq A⁻¹ - 1 = star (qq A - 1) := by rw [qq_inv, star_sub, star_one]
  rw [this, norm_star]
lemma dd_mul (A B : SU2) : dd (A * B) ≤ dd A + dd B := by
  unfold dd
  have h : qq (A * B) - 1 = (qq A - 1) * qq B + (qq B - 1) := by rw [qq_mul]; noncomm_ring
  rw [h]; refine (norm_add_le _ _).trans ?_
  rw [norm_mul, qq_norm, mul_one]
lemma dd_continuous : Continuous dd := (qq_continuous.sub continuous_const).norm

/-- Scaled distance of a gauge-fixed link. -/
def lk (M : ℤ) (z : Z4) (j : Fin 4) : Fam N := fun i U => √i.β * dd (hat (li M i U) z j)
/-- Scaled distance of a plaquette. -/
def pk (M : ℤ) (z : Z4) (j k : Fin 4) : Fam N := fun i U => √i.β * dd (pl (hat (li M i U)) z j k)
lemma pk_eq (M : ℤ) (z : Z4) (j k : Fin 4) (i : Idx N) (U : Cfg i) :
    pk M z j k i U = √i.β * ‖qq (plaq (stp i) U (io M i z) j k) - 1‖ := by
  unfold pk; rw [pl_hat, dd_conj, pl_li]; rfl
lemma pk_nonneg (M : ℤ) (z j k) (i : Idx N) (U) : 0 ≤ pk M z j k i U :=
  mul_nonneg (Real.sqrt_nonneg _) (dd_nonneg _)
lemma lk_nonneg (M : ℤ) (z j) (i : Idx N) (U) : 0 ≤ lk M z j i U :=
  mul_nonneg (Real.sqrt_nonneg _) (dd_nonneg _)
lemma lk_cont (M : ℤ) (z j) (i : Idx N) : Continuous (lk M z j i) :=
  continuous_const.mul (dd_continuous.comp (hat_cont M i z j))
lemma pk_cont (M : ℤ) (z j k) (i : Idx N) : Continuous (pk M z j k i) := by
  have : pk M z j k i = fun U => √i.β * ‖qq (plaq (stp i) U (io M i z) j k) - 1‖ :=
    funext fun U => pk_eq M z j k i U
  rw [this]
  exact continuous_const.mul ((qq_continuous.comp (plaq_cont _ _ _ _)).sub continuous_const).norm

/-- Plaquette moments, with constants that do not depend on the location or on `N`. -/
lemma pk_moment (hN : 2 ≤ N) (M : ℤ) (z : Z4) {j k : Fin 4} (hjk : j ≠ k) (p : ℕ) (i : Idx N) :
    EE i (fun U => pk M z j k i U ^ p) ≤ Cp p := by
  simp_rw [pk_eq]; exact plaq_moment hN i _ j k hjk p
lemma pk_bd (hN : 2 ≤ N) (M : ℤ) (z : Z4) {j k : Fin 4} (hjk : j ≠ k) : Bd (N := N) (pk M z j k) :=
  ⟨pk_cont M z j k, fun p => ⟨Cp p, fun i => by
    simp_rw [abs_of_nonneg (pk_nonneg M z j k i _)]; exact pk_moment hN M z hjk p i⟩⟩

/-- Moving a link across a plaquette whose two sides are gauge-fixed. -/
lemma lk_step (hN : 2 ≤ N) (M : ℤ) (z : Z4) {j k : Fin 4} (hjk : j ≠ k)
    (h1 : ∀ i : Idx N, ∀ U, hat (li M i U) z k = 1)
    (h2 : ∀ i : Idx N, ∀ U, hat (li M i U) (z + ee j) k = 1)
    (h : Bd (N := N) (lk M z j)) : Bd (N := N) (lk M (z + ee k) j) := by
  refine (h.add (pk_bd hN M z hjk)).of_le (lk_cont M _ j) fun i U => ?_
  rw [abs_of_nonneg (lk_nonneg _ _ _ _ _), abs_of_nonneg
    (add_nonneg (lk_nonneg _ _ _ _ _) (pk_nonneg _ _ _ _ _ _))]
  unfold lk pk
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have e : hat (li M i U) (z + ee k) j = (pl (hat (li M i U)) z j k)⁻¹ * hat (li M i U) z j := by
    unfold pl; rw [h1, h2]; group
  rw [e]
  refine (dd_mul _ _).trans ?_
  rw [dd_inv, add_comm]

lemma tree_bd (M : ℤ) (z : Z4) (j : Fin 4) (h : ∀ i : Idx N, ∀ U, hat (li M i U) z j = 1) :
    Bd (N := N) (lk M z j) := by
  have : lk (N := N) M z j = fun _ _ => 0 := by
    funext i U; unfold lk; rw [h, dd_one, mul_zero]
  rw [this]; exact Bd.const 0

/-- Induction along one lattice direction. -/
lemma climb {Q : Z4 → Prop} (k : Fin 4) (z : Z4) (hz : 0 ≤ z k)
    (h0 : Q (Function.update z k 0))
    (hs : ∀ s : ℤ, 0 ≤ s → Q (Function.update z k s) → Q (Function.update z k s + ee k)) : Q z := by
  have key : ∀ s : ℤ, 0 ≤ s → Q (Function.update z k s) := by
    intro s hs0
    induction s, hs0 using Int.le_induction with
    | base => exact h0
    | succ s hs0 ih =>
      have := hs s hs0 ih
      convert this using 1
      funext m
      by_cases hm : m = k
      · subst hm; simp [ee]
      · simp [ee, hm]
  have := key (z k) hz
  rwa [Function.update_eq_self] at this

/-- **All gauge-fixed links near the origin have bounded scaled moments.** -/
theorem lk_bd (hN : 2 ≤ N) (M : ℤ) (z : Z4) (hz : ∀ m, 0 ≤ z m) (j : Fin 4) :
    Bd (N := N) (lk M z j) := by
  -- direction 0 on the axis plane
  have h0a : ∀ z : Z4, (∀ m, 0 ≤ z m) → z 1 = 0 → z 3 = 0 → Bd (N := N) (lk M z 0) := by
    intro z hz h1 h3
    refine climb (Q := fun z => Bd (N := N) (lk M z 0)) 2 z (hz 2) ?_ fun s hs ih => ?_
    · exact tree_bd M _ 0 fun i U => hat_zero _ _ (by simp [hz 0]) (by simp [h1]) (by simp)
        (by simp [h3])
    · refine lk_step hN M _ (by decide) (fun i U => ?_) (fun i U => ?_) ih
      · exact hat_two _ _ (by simp [hs]) (by simp [h1]) (by simp [h3])
      · exact hat_two _ _ (by simp [hs, ee]) (by simp [h1, ee]) (by simp [h3, ee])
  -- directions 0 and 2 on the floor
  have h02 : ∀ j : Fin 4, (j = 0 ∨ j = 2) → ∀ z : Z4, (∀ m, 0 ≤ z m) → z 3 = 0 →
      Bd (N := N) (lk M z j) := by
    intro j hj z hz h3
    refine climb (Q := fun z => Bd (N := N) (lk M z j)) 1 z (hz 1) ?_ fun s hs ih => ?_
    · have hz' : ∀ m, 0 ≤ (Function.update z 1 0) m := fun m => by
        by_cases hm : m = 1
        · subst hm; simp
        · simp [hm, hz m]
      rcases hj with rfl | rfl
      · exact h0a _ hz' (by simp) (by simp [h3])
      · exact tree_bd M _ 2 fun i U => hat_two _ _ (hz' 2) (by simp) (by simp [h3])
    · refine lk_step hN M _ (by rcases hj with rfl | rfl <;> decide) (fun i U => ?_)
        (fun i U => ?_) ih
      · exact hat_one _ _ (by simp [hs]) (by simp [h3])
      · rcases hj with rfl | rfl
        · exact hat_one _ _ (by simp [hs, ee]) (by simp [h3, ee])
        · exact hat_one _ _ (by simp [hs, ee]) (by simp [h3, ee])
  by_cases hj3 : j = 3
  · subst hj3; exact tree_bd M _ 3 fun i U => hat_three _ _ (hz 3)
  refine climb (Q := fun z => Bd (N := N) (lk M z j)) 3 z (hz 3) ?_ fun s hs ih => ?_
  · have hz' : ∀ m, 0 ≤ (Function.update z 3 0) m := fun m => by
      by_cases hm : m = 3
      · subst hm; simp
      · simp [hm, hz m]
    by_cases hj1 : j = 1
    · subst hj1; exact tree_bd M _ 1 fun i U => hat_one _ _ (hz' 1) (by simp)
    · refine h02 j ?_ _ hz' (by simp)
      revert hj1 hj3; fin_cases j <;> decide
  · refine lk_step hN M _ hj3 (fun i U => ?_) (fun i U => ?_) ih
    · exact hat_three _ _ (by simp [hs])
    · exact hat_three _ _ (by
        have : (3 : Fin 4) ≠ j := fun h => hj3 h.symm
        simp [hs, ee, this])

/-! ### Fields -/
/-- Scaled colour components of gauge-fixed links. -/
def fx (M : ℤ) (a : Fin 3) (j : Fin 4) (z : Z4) : Fam N := fun i U =>
  √i.β * im a (qq (hat (li M i U) z j))
/-- Scaled colour components of gauge-fixed plaquettes. -/
def fF (M : ℤ) (a : Fin 3) (j k : Fin 4) (z : Z4) : Fam N := fun i U =>
  √i.β * im a (qq (pl (hat (li M i U)) z j k))
/-- Lattice curl. -/
def cl (x : Fin 4 → Z4 → ℝ) (j k : Fin 4) (z : Z4) : ℝ :=
  x j z + x k (z + ee j) - x j (z + ee k) - x k z

lemma im_dd (a : Fin 3) (A : SU2) : |im a (qq A)| ≤ dd A := by
  have : im a (qq A) = im a (qq A - 1) := by rw [im_sub, im_one, sub_zero]
  rw [this]; exact im_le a _
lemma hq_cont (M : ℤ) (i : Idx N) (z j) : Continuous fun U : Cfg i => qq (hat (li M i U) z j) :=
  qq_continuous.comp (hat_cont M i z j)
lemma pl_hat_cont (M : ℤ) (i : Idx N) (z j k) : Continuous fun U : Cfg i => pl (hat (li M i U)) z j k := by
  unfold pl
  exact (((hat_cont M i _ _).mul (hat_cont M i _ _)).mul (hat_cont M i _ _).inv).mul
    (hat_cont M i _ _).inv
lemma fx_cont (M : ℤ) (a j z) (i : Idx N) : Continuous (fx M a j z i) :=
  continuous_const.mul ((im_continuous a).comp (hq_cont M i z j))
lemma fF_cont (M : ℤ) (a j k z) (i : Idx N) : Continuous (fF M a j k z i) :=
  continuous_const.mul ((im_continuous a).comp (qq_continuous.comp (pl_hat_cont M i z j k)))
lemma fx_bd (hN : 2 ≤ N) (M : ℤ) (a j) (z : Z4) (hz : ∀ m, 0 ≤ z m) : Bd (N := N) (fx M a j z) :=
  (lk_bd hN M z hz j).of_le (fx_cont M a j z) fun i U => by
    rw [abs_of_nonneg (lk_nonneg _ _ _ _ _)]
    unfold fx lk; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (im_dd a _) (Real.sqrt_nonneg _)
lemma fF_le (M : ℤ) (a j k z) (i : Idx N) (U) : |fF M a j k z i U| ≤ pk M z j k i U := by
  unfold fF pk; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (im_dd a _) (Real.sqrt_nonneg _)
lemma fF_bd (hN : 2 ≤ N) (M : ℤ) (a) {j k} (hjk : j ≠ k) (z : Z4) : Bd (N := N) (fF M a j k z) :=
  (pk_bd hN M z hjk).of_le (fF_cont M a j k z) fun i U => by
    rw [abs_of_nonneg (pk_nonneg _ _ _ _ _ _)]; exact fF_le M a j k z i U

/-- Second-order estimate for a product of four group elements. -/
lemma four_prod (a : Fin 3) (A B C D : SU2) :
    |im a (qq (A * B * C⁻¹ * D⁻¹)) - (im a (qq A) + im a (qq B) - im a (qq C) - im a (qq D))|
      ≤ (dd A + dd B) * (dd C + dd D) + dd A * dd B + dd C * dd D := by
  have e : qq (A * B * C⁻¹ * D⁻¹) = 1 + (qq A - 1) + (qq B - 1) + (qq C⁻¹ - 1) + (qq D⁻¹ - 1)
      + ((qq (A*B) - 1) * (qq (C⁻¹*D⁻¹) - 1) + (qq A - 1) * (qq B - 1)
        + (qq C⁻¹ - 1) * (qq D⁻¹ - 1)) := by
    have : A * B * C⁻¹ * D⁻¹ = (A * B) * (C⁻¹ * D⁻¹) := by group
    rw [this, qq_mul (A*B), qq_mul A, qq_mul C⁻¹]; noncomm_ring
  have h : im a (qq (A * B * C⁻¹ * D⁻¹)) - (im a (qq A) + im a (qq B) - im a (qq C) - im a (qq D))
      = im a ((qq (A*B) - 1) * (qq (C⁻¹*D⁻¹) - 1) + (qq A - 1) * (qq B - 1)
        + (qq C⁻¹ - 1) * (qq D⁻¹ - 1)) := by
    rw [e]
    generalize (qq (A*B) - 1) * (qq (C⁻¹*D⁻¹) - 1) + (qq A - 1) * (qq B - 1)
        + (qq C⁻¹ - 1) * (qq D⁻¹ - 1) = R
    simp only [im_add, im_sub, im_one, qq_inv, im_star]; ring
  rw [h]
  refine (im_le a _).trans ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ ?_)) ?_))
  · rw [norm_mul]
    exact mul_le_mul (dd_mul A B) ((dd_mul C⁻¹ D⁻¹).trans (by rw [dd_inv, dd_inv]))
      (norm_nonneg _) (add_nonneg (dd_nonneg _) (dd_nonneg _))
  · rw [norm_mul]; rfl
  · rw [norm_mul, ← dd_inv C, ← dd_inv D]; rfl

/-- **Curvature is the curl of the links up to `β^{-1/2}`.** -/
theorem curl_sm (hN : 2 ≤ N) (M : ℤ) (a j k) (z : Z4) (hz : ∀ m, 0 ≤ z m) :
    Sm (N := N) (fun i U => fF M a j k z i U - cl (fun j z => fx M a j z i U) j k z) := by
  have hz' : ∀ l m, 0 ≤ (z + ee l) m := fun l m => by
    have := hz m
    simp only [Pi.add_apply, ee, Pi.single_apply]; split_ifs <;> omega
  have b1 := lk_bd (N := N) hN M z hz j
  have b2 := lk_bd (N := N) hN M (z + ee j) (hz' j) k
  have b3 := lk_bd (N := N) hN M (z + ee k) (hz' k) j
  have b4 := lk_bd (N := N) hN M z hz k
  have hB := (((b1.add b2).mul (b3.add b4)).add (b1.mul b2)).add (b3.mul b4)
  refine hB.of_le (fun i => ?_) fun i U => ?_
  · unfold cl
    exact continuous_const.mul ((fF_cont M a j k z i).sub
      ((((fx_cont M a j z i).add (fx_cont M a k _ i)).sub (fx_cont M a j _ i)).sub
        (fx_cont M a k z i)))
  · have h := four_prod a (hat (li M i U) z j) (hat (li M i U) (z + ee j) k)
      (hat (li M i U) (z + ee k) j) (hat (li M i U) z k)
    refine le_trans ?_ (le_abs_self _)
    have hs : √i.β * √i.β = i.β := Real.mul_self_sqrt (by linarith [i.hβ])
    have e : √i.β * (fF M a j k z i U - cl (fun j z => fx M a j z i U) j k z)
        = i.β * (im a (qq (hat (li M i U) z j * hat (li M i U) (z + ee j) k *
          (hat (li M i U) (z + ee k) j)⁻¹ * (hat (li M i U) z k)⁻¹)) -
          (im a (qq (hat (li M i U) z j)) + im a (qq (hat (li M i U) (z + ee j) k))
            - im a (qq (hat (li M i U) (z + ee k) j)) - im a (qq (hat (li M i U) z k)))) := by
      refine Eq.trans ?_ (congrArg (· * _) hs)
      unfold fF fx cl pl; ring
    rw [e, abs_mul, abs_of_nonneg (by linarith [i.hβ])]
    refine (mul_le_mul_of_nonneg_left h (by linarith [i.hβ])).trans (le_of_eq ?_)
    refine (congrArg (· * _) hs).symm.trans ?_
    unfold lk; ring

end SU2
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.lk_bd
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.curl_sm
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.io_inj
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.hat_slice
