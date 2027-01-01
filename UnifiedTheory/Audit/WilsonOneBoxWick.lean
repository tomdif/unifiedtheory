/-
Two- and four-point functions of the smeared field for a source and its shift by one time step.
-/
import UnifiedTheory.Audit.WilsonOneBoxMaxwell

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
variable {N : ℕ}

/-- Squared length of the smeared field. -/
def Sq (M : ℤ) (g : R) : Fam N := fun i U => ∑ b, Ph M b (cur g) i U * Ph M b (cur g) i U
/-- Inner product of two smeared fields. -/
def Dt (M : ℤ) (g h : R) : Fam N := fun i U => ∑ b, Ph M b (cur g) i U * Ph M b (cur h) i U

/-- All polynomials built from `g` that enter the Ward identity fit in the cube of radius `r`. -/
structure Fits (r n : ℕ) (g : R) : Prop where
  s : Rad r g
  c : ∀ j, Rad r (cur g j)
  θ : ∀ j, Rad r (Gr n * cur g j)
  p : Rad r (Forms.P^n * g)
  q : ∀ j, Rad r (cur (Forms.P^n * g) j)
lemma exists_fits (n : ℕ) (g : R) : ∃ r, ∀ s ≥ r, Fits s n g := by
  obtain ⟨r1, h1⟩ := exists_rad g
  choose r2 h2 using fun j => exists_rad (cur g j)
  choose r3 h3 using fun j => exists_rad (Gr n * cur g j)
  obtain ⟨r4, h4⟩ := exists_rad (Forms.P^n * g)
  choose r5 h5 using fun j => exists_rad (cur (Forms.P^n * g) j)
  refine ⟨r1 + Finset.univ.sup r2 + Finset.univ.sup r3 + r4 + Finset.univ.sup r5, fun s hs => ?_⟩
  have l2 : ∀ j, r2 j ≤ Finset.univ.sup r2 := fun j => Finset.le_sup (Finset.mem_univ j)
  have l3 : ∀ j, r3 j ≤ Finset.univ.sup r3 := fun j => Finset.le_sup (Finset.mem_univ j)
  have l5 : ∀ j, r5 j ≤ Finset.univ.sup r5 := fun j => Finset.le_sup (Finset.mem_univ j)
  exact ⟨h1.mono (by omega), fun j => (h2 j).mono (by have := l2 j; omega),
    fun j => (h3 j).mono (by have := l3 j; omega), h4.mono (by omega),
    fun j => (h5 j).mono (by have := l5 j; omega)⟩

/-- Remainder constant. -/
def Rm (x y z : ℝ) : ℝ := x * (3 * (z * Cp 2) + 9 * (y * (z * (z * Cp 4))))

lemma Cp_nonneg (k : ℕ) : 0 ≤ Cp k := by unfold Cp; positivity

section wick
variable {r n : ℕ} {M : ℤ} (hN : 2 ≤ N) (hM : (r:ℤ) + 1 ≤ M) (hNM : M + r + 1 ≤ N) {g h : R}
  (hg : Fits r n g) (hh : Fits r n h)
include hN hM hNM hg hh

lemma bdP (a : Fin 3) {v : Fin 4 → R} (hv : ∀ j, Rad r (v j)) : Bd (N := N) (Ph M a v) :=
  Ph_bd hN (by omega) a hv
lemma bdSq : Bd (N := N) (Sq M h) :=
  Bd.sum _ fun b _ => (bdP hN hM hNM hg hh b hh.c).mul (bdP hN hM hNM hg hh b hh.c)
lemma smP (a : Fin 3) {u : R} (hu : Rad r u) :
    Sm (N := N) (fun i U => Ph M a (cur u) i U - Ps M a u i U) := Ph_Ps hN (by omega) a hu

lemma two_comp (a : Fin 3) :
    Ap (N := N) (fun i => 2 * EE i (fun U => Ph M a (cur g) i U * Ph M a (cur h) i U))
      (fun i => 2 * EE i (fun U => Ps M a (Forms.P^n * g) i U * Ps M a h i U) + Cn n g (cur h)) := by
  have hv' : ∀ j, Rad r (cur h j) := hh.c
  have one := Bd.const (N := N) 1
  have H := bdP hN hM hNM hg hh a hh.c
  have adm := adm_of hM hNM g n hg.θ
  have hd := dyson hN hM hNM g n hg.θ a H (K := fun j z => dPh M a a (cur h) j z)
    (fun j z _ => dPh_bd hM hh.c a a hN j z)
    (fun j z hz => dPh_der hM hNM hh.c a a (adm j z hz)) one one (cur h) (fun _ => 0)
    (fun j z _ => by
      have := dPh_sm hM hh.c a a hN j z
      simpa using this)
  have e0 : Cn n g (fun _ => 0) = 0 := by unfold Cn; simp
  have e1 : (fun i : Idx N => 2 * EE i (fun U => Ph M a (cur g) i U * Ph M a (cur h) i U))
      = fun i => EE i (fun U => Ph M a (cur h) i U * (2 * Ph M a (cur g) i U)) := by
    funext i; rw [← EE_mul_left]; congr 1; funext U; ring
  rw [e1]
  refine hd.trans ?_
  have hc := fun v i => Ph_cont (N := N) M a v i
  have hp := fun v i => Ps_cont (N := N) M a v i
  have sm : Sm (N := N) (fun i U => Ph M a (cur h) i U * (2 * Ph M a (cur (Forms.P^n * g)) i U)
      - 2 * (Ps M a (Forms.P^n * g) i U * Ps M a h i U)) := by
    have s1 := (smP hN hM hNM hg hh a hh.s).mulb ((bdP hN hM hNM hg hh a hg.q).cmul 2)
    have s2 := ((smP hN hM hNM hg hh a hg.p)).mulb ((Ps_bd (N := N) hN M a h).cmul 2)
    have := s1.add s2
    refine (iff_of_eq (congrArg Sm ?_)).mp this
    funext i U; ring
  have a1 := Ap.of_sm (N := N) (fun i => (hc (cur h) i).mul (continuous_const.mul (hc _ i)))
    (fun i => continuous_const.mul ((hp (Forms.P^n * g) i).mul (hp h i))) sm
  have a2 := a1.add (Ap.refl (N := N) fun _ => Cn n g (cur h))
  refine Ap.trans ?_ (Ap.trans a2 ?_)
  · have : (fun i : Idx N => EE i (fun U => Ph M a (cur h) i U * (2 * Ph M a (cur (Forms.P^n * g)) i U))
        + (Cn n g (cur h) * EE i (fun _ => 1) + Cn n g (fun _ => 0) * EE i (fun _ => 1)))
        = fun i => EE i (fun U => Ph M a (cur h) i U * (2 * Ph M a (cur (Forms.P^n * g)) i U))
        + Cn n g (cur h) := by funext i; rw [EE_const, e0]; ring
    rw [this]; exact Ap.refl _
  · have : (fun i : Idx N => 2 * EE i (fun U => Ps M a (Forms.P^n * g) i U * Ps M a h i U)
        + Cn n g (cur h)) = fun i => EE i (fun U => 2 * (Ps M a (Forms.P^n * g) i U * Ps M a h i U))
        + Cn n g (cur h) := by funext i; rw [EE_mul_left]
    rw [this]; exact Ap.refl _

lemma four_comp (a : Fin 3) :
    Ap (N := N) (fun i => 2 * EE i (fun U => Ph M a (cur g) i U * Ph M a (cur g) i U * Sq M h i U))
      (fun i => 2 * ∑ b, EE i (fun U => Ps M a (Forms.P^n * g) i U * (Ps M a g i U *
          (Ps M b h i U * Ps M b h i U)))
        + (Cn n g (cur g) * EE i (Sq M h i) + 2 * Cn n g (cur h)
          * EE i (fun U => Ph M a (cur g) i U * Ph M a (cur h) i U))) := by
  have bg := fun a => bdP hN hM hNM hg hh a hg.c
  have bh := fun a => bdP hN hM hNM hg hh a hh.c
  have bq := bdP hN hM hNM hg hh a hg.q
  have bS := bdSq hN hM hNM hg hh
  have adm := adm_of hM hNM g n hg.θ
  have dg := fun b j z => dPh_bd (N := N) hM hg.c a b hN j z
  have dh := fun b j z => dPh_bd (N := N) hM hh.c a b hN j z
  have hd := dyson hN hM hNM g n hg.θ a (H := fun i U => Ph M a (cur g) i U * Sq M h i U)
    ((bg a).mul bS)
    (K := fun j z i U => dPh M a a (cur g) j z i U * Sq M h i U + Ph M a (cur g) i U *
      ∑ b, (dPh M a b (cur h) j z i U * Ph M b (cur h) i U + Ph M b (cur h) i U * dPh M a b (cur h) j z i U))
    (fun j z _ => ((dg a j z).mul bS).add ((bg a).mul (Bd.sum _ fun b _ =>
      ((dh b j z).mul (bh b)).add ((bh b).mul (dh b j z)))))
    (fun j z hz => Der.mul (adm j z hz) (dPh_der hM hNM hg.c a a (adm j z hz))
      (Der.sum _ fun b _ => Der.mul (adm j z hz) (dPh_der hM hNM hh.c a b (adm j z hz))
        (dPh_der hM hNM hh.c a b (adm j z hz))))
    bS (B := fun i U => 2 * (Ph M a (cur g) i U * Ph M a (cur h) i U)) (((bg a).mul (bh a)).cmul 2)
    (cur g) (cur h) (fun j z _ => by
      have s1 := (dPh_sm (N := N) hM hg.c a a hN j z).mulb bS
      have s2 := Sm.bmul (bg a) (Sm.sum (N := N) Finset.univ (Y := fun b i U =>
        2 * (Ph M b (cur h) i U * (dPh M a b (cur h) j z i U - (if a = b then cur h j z else 0))))
        fun b _ => Sm.bmul (Bd.const 2) (Sm.bmul (bh b) (dPh_sm (N := N) hM hh.c a b hN j z)))
      refine (iff_of_eq (congrArg Sm ?_)).mp (s1.add s2)
      funext i U
      have e : ∑ b, 2 * (Ph M b (cur h) i U * (dPh M a b (cur h) j z i U - (if a = b then cur h j z else 0)))
          = ∑ b, (dPh M a b (cur h) j z i U * Ph M b (cur h) i U
            + Ph M b (cur h) i U * dPh M a b (cur h) j z i U) - 2 * (Ph M a (cur h) i U * cur h j z) := by
        have e2 : 2 * (Ph M a (cur h) i U * cur h j z)
            = ∑ b, 2 * (Ph M b (cur h) i U * (if a = b then cur h j z else 0)) := by simp
        rw [e2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [e, if_pos rfl]; ring)
  have e1 : (fun i : Idx N => 2 * EE i (fun U => Ph M a (cur g) i U * Ph M a (cur g) i U * Sq M h i U))
      = fun i => EE i (fun U => Ph M a (cur g) i U * Sq M h i U * (2 * Ph M a (cur g) i U)) := by
    funext i; rw [← EE_mul_left]; congr 1; funext U; ring
  rw [e1]
  refine hd.trans ?_
  have hc := fun a v i => Ph_cont (N := N) M a v i
  have hp := fun a v i => Ps_cont (N := N) M a v i
  have hq := Ps_bd (N := N) hN M
  have sm : Sm (N := N) (fun i U => Ph M a (cur g) i U * Sq M h i U * (2 * Ph M a (cur (Forms.P^n * g)) i U)
      - ∑ b, 2 * (Ps M a (Forms.P^n * g) i U * (Ps M a g i U * (Ps M b h i U * Ps M b h i U)))) := by
    have s1 := (smP hN hM hNM hg hh a hg.p).mulb (((bg a).mul bS).cmul 2)
    have s2 := (smP hN hM hNM hg hh a hg.s).mulb (((hq a (Forms.P^n * g)).mul bS).cmul 2)
    have s3 := Sm.sum (N := N) Finset.univ (Y := fun b i U =>
      (Ph M b (cur h) i U - Ps M b h i U) * ((Ph M b (cur h) i U + Ps M b h i U) *
        (2 * (Ps M a (Forms.P^n * g) i U * Ps M a g i U)))) fun b _ =>
      (smP hN hM hNM hg hh b hh.s).mulb (((bh b).add (hq b h)).mul
        (((hq a (Forms.P^n * g)).mul (hq a g)).cmul 2))
    refine (iff_of_eq (congrArg Sm ?_)).mp ((s1.add s2).add s3)
    funext i U
    have e : ∑ b, (Ph M b (cur h) i U - Ps M b h i U) * ((Ph M b (cur h) i U + Ps M b h i U) *
        (2 * (Ps M a (Forms.P^n * g) i U * Ps M a g i U)))
        = 2 * (Ps M a (Forms.P^n * g) i U * Ps M a g i U) * Sq M h i U
          - ∑ b, 2 * (Ps M a (Forms.P^n * g) i U * (Ps M a g i U * (Ps M b h i U * Ps M b h i U))) := by
      unfold Sq; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e]; ring
  have cS : ∀ i, Continuous (Sq (N := N) M h i) := bS.1
  have cT : ∀ (i : Idx N) b, Continuous fun U : Cfg i =>
      2 * (Ps M a (Forms.P^n * g) i U * (Ps M a g i U * (Ps M b h i U * Ps M b h i U))) := fun i b =>
    continuous_const.mul ((hp a _ i).mul ((hp a g i).mul ((hp b h i).mul (hp b h i))))
  have a1 := Ap.of_sm (N := N) (fun i => ((hc a (cur g) i).mul (cS i)).mul (continuous_const.mul (hc a _ i)))
    (fun i => continuous_finset_sum _ fun b _ => cT i b) sm
  have a2 := a1.add (Ap.refl (N := N) fun i => Cn n g (cur g) * EE i (Sq M h i) + Cn n g (cur h)
    * EE i (fun U => 2 * (Ph M a (cur g) i U * Ph M a (cur h) i U)))
  refine Ap.trans a2 ?_
  have : (fun i : Idx N => EE i (fun U => ∑ b, 2 * (Ps M a (Forms.P^n * g) i U * (Ps M a g i U *
        (Ps M b h i U * Ps M b h i U)))) + (Cn n g (cur g) * EE i (Sq M h i) + Cn n g (cur h)
        * EE i (fun U => 2 * (Ph M a (cur g) i U * Ph M a (cur h) i U))))
      = fun i => 2 * ∑ b, EE i (fun U => Ps M a (Forms.P^n * g) i U * (Ps M a g i U *
          (Ps M b h i U * Ps M b h i U)))
        + (Cn n g (cur g) * EE i (Sq M h i) + 2 * Cn n g (cur h)
          * EE i (fun U => Ph M a (cur g) i U * Ph M a (cur h) i U)) := by
    funext i
    rw [EE_sum i _ (cT i), Finset.mul_sum, EE_mul_left]
    simp_rw [EE_mul_left]; ring
  rw [this]; exact Ap.refl _

/-- **Two-point function.** -/
theorem two_point : ∃ C : ℝ, ∀ i : Idx N, |EE i (Dt M g h i) - 3/2 * Cn n g (cur h)|
    ≤ Rm (n1 (Forms.P^n * g)) (n1 g) (n1 h) + C / √i.β := by
  have hs := Ap.sum (N := N) Finset.univ fun a (_ : a ∈ Finset.univ) => two_comp hN hM hNM hg hh a
  obtain ⟨C, hC⟩ := hs
  refine ⟨C/2, fun i => ?_⟩
  have h1 := hC i
  beta_reduce at h1
  have e1 : ∑ a, 2 * EE i (fun U => Ph M a (cur g) i U * Ph M a (cur h) i U) = 2 * EE i (Dt M g h i) := by
    rw [← Finset.mul_sum]; congr 1
    exact (EE_sum i _ fun b => (Ph_cont M b _ i).mul (Ph_cont M b _ i)).symm
  have e2 : |∑ a, EE i (fun U => Ps M a (Forms.P^n * g) i U * Ps M a h i U)|
      ≤ 3 * (n1 (Forms.P^n * g) * (n1 h * Cp 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ =>
      ps_two hN M i a _ _).trans (le_of_eq ?_))
    simp
  rw [e1, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h1
  have e3 : 0 ≤ n1 (Forms.P^n * g) * (9 * (n1 g * (n1 h * (n1 h * Cp 4)))) := by
    have := n1_nonneg (Forms.P^n * g); have := n1_nonneg g; have := n1_nonneg h
    have := Cp_nonneg 4; positivity
  have e4 : C / 2 / √i.β = C / √i.β / 2 := by ring
  rw [e4]; unfold Rm
  rw [abs_le] at h1 e2 ⊢
  constructor <;> linarith [h1.1, h1.2, e2.1, e2.2]

/-- **Four-point function.** -/
theorem four_point : ∃ C : ℝ, ∀ i : Idx N, |EE i (fun U => Sq M g i U * Sq M h i U)
      - (3/2 * Cn n g (cur g) * EE i (Sq M h i) + Cn n g (cur h) * EE i (Dt M g h i))|
    ≤ Rm (n1 (Forms.P^n * g)) (n1 g) (n1 h) + C / √i.β := by
  have hs := Ap.sum (N := N) Finset.univ fun a (_ : a ∈ Finset.univ) => four_comp hN hM hNM hg hh a
  obtain ⟨C, hC⟩ := hs
  refine ⟨C/2, fun i => ?_⟩
  have h1 := hC i
  beta_reduce at h1
  have cS : Continuous (Sq M h i) := (bdSq hN hM hNM hg hh).1 i
  have e1 : ∑ a, 2 * EE i (fun U => Ph M a (cur g) i U * Ph M a (cur g) i U * Sq M h i U)
      = 2 * EE i (fun U => Sq M g i U * Sq M h i U) := by
    rw [← Finset.mul_sum]; congr 1
    refine (EE_sum i _ fun b => ((Ph_cont M b _ i).mul (Ph_cont M b _ i)).mul cS).symm.trans ?_
    congr 1; funext U; exact (Finset.sum_mul _ _ _).symm
  have e5 : ∑ a, EE i (fun U => Ph M a (cur g) i U * Ph M a (cur h) i U) = EE i (Dt M g h i) :=
    (EE_sum i _ fun b => (Ph_cont M b _ i).mul (Ph_cont M b _ i)).symm
  have e2 : |∑ a, ∑ b, EE i (fun U => Ps M a (Forms.P^n * g) i U * (Ps M a g i U *
          (Ps M b h i U * Ps M b h i U)))|
      ≤ 9 * (n1 (Forms.P^n * g) * (n1 g * (n1 h * (n1 h * Cp 4)))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ =>
        ps_four hN M i a b _ _ _)).trans (le_of_eq ?_))
    simp; ring
  rw [e1] at h1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  rw [e5] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h1
  have e3 : 0 ≤ n1 (Forms.P^n * g) * (3 * (n1 h * Cp 2)) := by
    have := n1_nonneg (Forms.P^n * g); have := n1_nonneg h
    have := Cp_nonneg 2; positivity
  have e4 : C / 2 / √i.β = C / √i.β / 2 := by ring
  rw [e4]; unfold Rm
  rw [abs_le] at h1 e2 ⊢
  constructor <;> linarith [h1.1, h1.2, e2.1, e2.2]
end wick

/-! ### A source and its time shift -/
lemma Cn_self (n : ℕ) (g : R) : Cn n g (cur g) = enA g n := rfl
lemma Cn_shift (n : ℕ) (g : R) : Cn n g (cur (t 0 * g)) = enB g n := by
  unfold Cn enB; simp_rw [cur_mul]
lemma Cn_shift_self (n : ℕ) (g : R) : Cn n (t 0 * g) (cur (t 0 * g)) = enA g n := by
  unfold Cn enA; simp_rw [cur_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul Forms.st, st_t]; congr 1
  linear_combination (Gr n * cur g j * Forms.st (cur g j)) * t_ti 0
lemma n1_t0 (a : R) : n1 (t 0 * a) ≤ n1 a := by
  refine (n1_mul _ _).trans ?_
  rw [show n1 (t 0) = 1 by simp [t, n1_mon], one_mul]
lemma enB_le (g : R) (n : ℕ) : enB g n ≤ enA g n := by
  unfold enB enA
  refine Finset.sum_le_sum fun j _ => ?_
  set w := cur g j
  have h1 := Gr_pos n ((1 - t 0) * w)
  have h2 : Gr n * (((1 - t 0) * w) * Forms.st ((1 - t 0) * w)) = Gr n * (w * Forms.st w)
      - Gr n * (w * Forms.st (t 0 * w)) - Gr n * ((t 0 * w) * Forms.st w) + Gr n * (w * Forms.st w) := by
    rw [map_mul Forms.st, map_mul Forms.st, map_sub, map_one, st_t]
    linear_combination Gr n * w * Forms.st w * t_ti 0
  rw [h2, map_add, map_sub, map_sub, Gr_symm n (t 0 * w) w] at h1
  linarith

/-- **Moments of the squared smeared field in two consecutive time slices.** -/
theorem slice_moments (n : ℕ) (g : R) : ∃ (r : ℕ) (C : ℝ), ∀ i : Idx (2*r+2),
    let e := Rm (n1 (Forms.P^n * g)) (n1 g) (n1 g) + C / √i.β
    let M : ℤ := r + 1
    |EE i (Sq M g i) - 3/2 * enA g n| ≤ e ∧ |EE i (Sq M (t 0 * g) i) - 3/2 * enA g n| ≤ e ∧
    |EE i (Dt M g (t 0 * g) i) - 3/2 * enB g n| ≤ e ∧
    |EE i (fun U => Sq M g i U * Sq M g i U) - 5/2 * enA g n * EE i (Sq M g i)| ≤ e ∧
    |EE i (fun U => Sq M g i U * Sq M (t 0 * g) i U)
      - (3/2 * enA g n * EE i (Sq M (t 0 * g) i) + enB g n * EE i (Dt M g (t 0 * g) i))| ≤ e := by
  obtain ⟨r1, h1⟩ := exists_fits n g
  obtain ⟨r2, h2⟩ := exists_fits n (t 0 * g)
  set r := r1 + r2
  have hg := h1 r (by omega)
  have hh := h2 r (by omega)
  have hN : 2 ≤ 2*r+2 := by omega
  have hM : (r:ℤ) + 1 ≤ (r:ℤ) + 1 := le_rfl
  have hNM : (r:ℤ) + 1 + r + 1 ≤ ((2*r+2 : ℕ) : ℤ) := by push_cast; omega
  obtain ⟨C1, c1⟩ := two_point hN hM hNM hg hg
  obtain ⟨C2, c2⟩ := two_point hN hM hNM hh hh
  obtain ⟨C3, c3⟩ := two_point hN hM hNM hg hh
  obtain ⟨C4, c4⟩ := four_point hN hM hNM hg hg
  obtain ⟨C5, c5⟩ := four_point hN hM hNM hg hh
  refine ⟨r, |C1| + |C2| + |C3| + |C4| + |C5|, fun i => ?_⟩
  have hb : 0 < √i.β := by linarith [sb i]
  have hC : ∀ D, D ≤ |C1| + |C2| + |C3| + |C4| + |C5| →
      D / √i.β ≤ (|C1| + |C2| + |C3| + |C4| + |C5|) / √i.β := fun D hD =>
    div_le_div_of_nonneg_right hD hb.le
  have a1 := abs_nonneg C1; have a2 := abs_nonneg C2; have a3 := abs_nonneg C3
  have a4 := abs_nonneg C4; have a5 := abs_nonneg C5
  have b1 := le_abs_self C1; have b2 := le_abs_self C2; have b3 := le_abs_self C3
  have b4 := le_abs_self C4; have b5 := le_abs_self C5
  have q0 := n1_nonneg (Forms.P^n * g); have q1 := n1_nonneg g
  have mono : ∀ x y z, x ≤ n1 (Forms.P^n * g) → 0 ≤ x → y ≤ n1 g → 0 ≤ y → z ≤ n1 g → 0 ≤ z →
      Rm x y z ≤ Rm (n1 (Forms.P^n * g)) (n1 g) (n1 g) := by
    intro x y z hx x0 hy y0 hz z0
    have p2 := Cp_nonneg 2; have p4 := Cp_nonneg 4
    unfold Rm; gcongr <;> positivity
  have q2 := n1_nonneg (t 0 * g); have q3 := n1_nonneg (Forms.P^n * (t 0 * g))
  have q4 := n1_t0 g
  have q5 : n1 (Forms.P^n * (t 0 * g)) ≤ n1 (Forms.P^n * g) := by
    have : Forms.P^n * (t 0 * g) = t 0 * (Forms.P^n * g) := by ring
    rw [this]; exact n1_t0 _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := c1 i; rw [Cn_self] at this
    exact this.trans (add_le_add le_rfl (hC _ (by linarith)))
  · have := c2 i; rw [Cn_shift_self] at this
    exact this.trans (add_le_add (mono _ _ _ q5 q3 q4 q2 q4 q2) (hC _ (by linarith)))
  · have := c3 i; rw [Cn_shift] at this
    exact this.trans (add_le_add (mono _ _ _ le_rfl q0 le_rfl q1 q4 q2) (hC _ (by linarith)))
  · have := c4 i; rw [Cn_self] at this
    have e : 3/2 * enA g n * EE i (Sq (r+1) g i) + enA g n * EE i (Dt (r+1) g g i)
        = 5/2 * enA g n * EE i (Sq (r+1) g i) := by
      have : EE i (Dt (r+1) g g i) = EE i (Sq (r+1) g i) := rfl
      rw [this]; ring
    rw [e] at this
    exact this.trans (add_le_add le_rfl (hC _ (by linarith)))
  · have := c5 i; rw [Cn_self, Cn_shift] at this
    exact this.trans (add_le_add (mono _ _ _ le_rfl q0 le_rfl q1 q4 q2) (hC _ (by linarith)))

end SU2
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.slice_moments
