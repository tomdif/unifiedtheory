/-
Every fixed box fails the one-box test at weak coupling, for `SU(2)`.

At `β → ∞` slices concentrate on flat connections, whose holonomies commute. Two commuting
elements `P, Q` of `SU(2)` cannot have `tr P = tr Q = tr PQ = 0`, so one of two center flips
moves a flat slice by a fixed amount, while each time step can only move these traces a little.
-/
import UnifiedTheory.Audit.WilsonOneBoxKernel
import UnifiedTheory.Audit.WilsonOneBoxMassGap
import UnifiedTheory.Clay.YangMills.GibbsFullSupport
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option linter.style.whitespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open MeasureTheory Filter Topology
open UnifiedTheory.Clay.YangMills
open UnifiedTheory.Clay.YangMills.RegulatedGauge
open scoped ENNReal InnerProductSpace

/-! ### Line holonomies in a group -/
section hol
variable {G : Type} [Group G]

/-- Ordered product `f 0 * f 1 * ⋯ * f (k-1)`. -/
def hol (f : ℕ → G) : ℕ → G
  | 0 => 1
  | k + 1 => hol f k * f k

lemma hol_gauge (f h : ℕ → G) (k : ℕ) :
    hol (fun x => h x * f x * (h (x+1))⁻¹) k = h 0 * hol f k * (h k)⁻¹ := by
  induction k with
  | zero => simp [hol]
  | succ k ih => simp only [hol, ih]; group

lemma hol_central (f c : ℕ → G) (hc : ∀ x g, c x * g = g * c x) (k : ℕ) :
    hol (fun x => c x * f x) k = hol c k * hol f k := by
  induction k with
  | zero => simp [hol]
  | succ k ih =>
    simp only [hol, ih]
    rw [mul_assoc, ← mul_assoc (hol f k), ← hc k (hol f k)]
    simp only [mul_assoc]

/-- On a flat grid the horizontal holonomy is carried along the vertical direction. -/
lemma hol_ladder (r c : ℕ → ℕ → G) (hflat : ∀ x y, r x y * c (x+1) y = c x y * r x (y+1))
    (k y : ℕ) : hol (fun x => r x y) k * c k y = c 0 y * hol (fun x => r x (y+1)) k := by
  induction k with
  | zero => simp [hol]
  | succ k ih =>
    simp only [hol]
    rw [mul_assoc, hflat, ← mul_assoc, ih, mul_assoc]

lemma hol_commute (r c : ℕ → ℕ → G) (hflat : ∀ x y, r x y * c (x+1) y = c x y * r x (y+1))
    (N : ℕ) (hc : ∀ y, c N y = c 0 y) (m : ℕ) :
    hol (fun x => r x 0) N * hol (c 0) m = hol (c 0) m * hol (fun x => r x m) N := by
  induction m with
  | zero => simp [hol]
  | succ m ih =>
    have := hol_ladder r c hflat N m
    rw [hc] at this
    simp only [hol]
    rw [← mul_assoc, ih, mul_assoc, this, mul_assoc]

end hol

namespace SU2
open SU2QuaternionEquivalence

local notation "χ" => chi defining

lemma chi_entry (A : SU2) : χ A = 2 * ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re := by
  rw [chi_defining, Matrix.trace_fin_two, entry11 A]
  simp; ring

lemma row_norm (A : SU2) : ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re ^ 2
    + ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im ^ 2 + ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re ^ 2
    + ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im ^ 2 = 1 := by
  have hd : Matrix.det (A : Matrix (Fin 2) (Fin 2) ℂ) = 1 := A.property.2
  rw [Matrix.det_fin_two, entry11 A, entry10 A] at hd
  have := congrArg Complex.re hd
  simp at this
  nlinarith

lemma chi_le (A : SU2) : χ A ≤ 2 := by
  rw [chi_entry]; nlinarith [row_norm A, sq_nonneg (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im),
    sq_nonneg (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re),
    sq_nonneg (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im)]

lemma chi_one : χ 1 = 2 := by rw [chi_entry]; simp

lemma ext_row {A B : SU2} (h0 : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (B : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    (h1 : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (B : Matrix (Fin 2) (Fin 2) ℂ) 0 1) : A = B := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact h1
  · change (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    rw [entry10, entry10, h1]
  · change (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (B : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    rw [entry11, entry11, h0]

lemma eq_one_of_chi {A : SU2} (h : χ A = 2) : A = 1 := by
  rw [chi_entry] at h
  have hr : ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re = 1 := by linarith
  have hn := row_norm A
  rw [hr] at hn
  have a1 : ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im = 0 := by nlinarith [sq_nonneg (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im), sq_nonneg (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re), sq_nonneg (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im)]
  have a2 : ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re = 0 := by nlinarith [sq_nonneg (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im), sq_nonneg (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re), sq_nonneg (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im)]
  have a3 : ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im = 0 := by nlinarith [sq_nonneg (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im), sq_nonneg (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re), sq_nonneg (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im)]
  refine ext_row ?_ ?_
  · exact Complex.ext (by simpa using hr) (by simpa using a1)
  · exact Complex.ext (by simpa using a2) (by simpa using a3)

/-- The nontrivial center element. -/
def z : SU2 := ⟨-1, by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, by simp [Matrix.det_fin_two]⟩
  rw [Matrix.mem_unitaryGroup_iff]; simp⟩

lemma z_coe : (z : Matrix (Fin 2) (Fin 2) ℂ) = -1 := rfl

lemma z_comm (A : SU2) : z * A = A * z := by
  apply Subtype.ext
  change (z : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ)
    = (A : Matrix (Fin 2) (Fin 2) ℂ) * (z : Matrix (Fin 2) (Fin 2) ℂ)
  rw [z_coe]; simp

lemma z_mul_z : z * z = 1 := by
  apply Subtype.ext
  change (z : Matrix (Fin 2) (Fin 2) ℂ) * (z : Matrix (Fin 2) (Fin 2) ℂ) = 1
  rw [z_coe]; simp

lemma chi_z_mul (A : SU2) : χ (z * A) = - χ A := by
  rw [chi_defining, chi_defining]
  change (Matrix.trace ((z : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ))).re = _
  rw [z_coe]; simp

lemma z_ne_one : z ≠ 1 := fun h => by
  have h1 := chi_z_mul 1
  rw [h, mul_one, chi_one] at h1
  norm_num at h1

lemma sq_of_chi_zero {A : SU2} (h : χ A = 0) : A * A = z := by
  rw [chi_entry] at h
  have hr : ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re = 0 := by linarith
  have hn := row_norm A
  rw [hr] at hn
  refine ext_row ?_ ?_
  · change ((A : Matrix (Fin 2) (Fin 2) ℂ) * A) 0 0 = (z : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, entry10 A, z_coe]
    apply Complex.ext
    · simp [hr]; nlinarith
    · simp [hr]; ring
  · change ((A : Matrix (Fin 2) (Fin 2) ℂ) * A) 0 1 = (z : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, entry11 A, z_coe]
    apply Complex.ext
    · simp [hr]; ring
    · simp [hr]; ring

/-- Commuting elements cannot have all three traces zero. -/
lemma commuting_traces {P Q : SU2} (h : P * Q = Q * P) (h1 : χ P = 0) (h2 : χ Q = 0)
    (h3 : χ (P * Q) = 0) : False := by
  have a := sq_of_chi_zero h3
  have b : (P * Q) * (P * Q) = (P * P) * (Q * Q) := by
    calc _ = P * (Q * P) * Q := by simp only [mul_assoc]
      _ = P * (P * Q) * Q := by rw [h]
      _ = _ := by simp only [mul_assoc]
  rw [b, sq_of_chi_zero h1, sq_of_chi_zero h2, z_mul_z] at a
  exact z_ne_one a.symm

/-! ### Deficits -/
section slice
variable (a : ℕ)

/-- Links of a cubic slice of side `a+1`. -/
abbrev Slice := Sp a a a × Fin 3 → SU2
abbrev st : Fin 3 → Sp a a a → Sp a a a := boxStep a a a

/-- Number of links. -/
def nl : ℝ := (Fintype.card (Sp a a a) : ℝ)

/-- Spatial plaquette. -/
def sp (u : Slice a) (s : Sp a a a) (e f : Fin 3) : SU2 :=
  u (s, e) * u (st a e s, f) * (u (st a f s, e))⁻¹ * (u (s, f))⁻¹

def dpot (u : Slice a) : ℝ := ∑ s, ∑ e : Fin 3, ∑ f : Fin 3, if e < f then 2 - χ (sp a u s e f) else 0
def dkin (u v : Slice a) : ℝ := ∑ e, (2 - χ ((u e)⁻¹ * v e))

lemma dpot_eq (u : Slice a) : dpot a u = 6 * nl a - pot defining (st a) u := by
  have h : ∀ s : Sp a a a, (∑ e : Fin 3, ∑ f : Fin 3, if e < f then 2 - χ (sp a u s e f) else 0)
      = 6 - ∑ e : Fin 3, ∑ f : Fin 3, if e < f then χ (sp a u s e f) else 0 := by
    intro s
    simp only [Fin.sum_univ_three]
    norm_num [Fin.lt_def]
    ring
  unfold dpot pot nl
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp [sp]; ring

lemma dkin_eq (u v : Slice a) : dkin a u v = 6 * nl a - kin defining u v := by
  unfold dkin kin nl
  rw [Finset.sum_sub_distrib]
  simp; ring

lemma dpot_nonneg (u : Slice a) : 0 ≤ dpot a u :=
  Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ => by
    split_ifs
    · linarith [chi_le (sp a u s e f)]
    · exact le_refl _

lemma dkin_nonneg (u v : Slice a) : 0 ≤ dkin a u v :=
  Finset.sum_nonneg fun e _ => by linarith [chi_le ((u e)⁻¹ * v e)]

lemma flat_of_dpot {u : Slice a} (h : dpot a u = 0) (s : Sp a a a) {e f : Fin 3} (hef : e < f) :
    sp a u s e f = 1 := by
  have h3 : ∀ s e f, 0 ≤ (if e < f then 2 - χ (sp a u s e f) else 0) := fun s e f => by
    split_ifs
    · linarith [chi_le (sp a u s e f)]
    · exact le_refl _
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => Finset.sum_nonneg fun e _ =>
    Finset.sum_nonneg fun f _ => h3 s e f).mp h s (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ =>
    Finset.sum_nonneg fun f _ => h3 s e f).mp h1 e (Finset.mem_univ _)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => h3 s e f).mp h2 f (Finset.mem_univ _)
  rw [if_pos hef] at h4
  exact eq_one_of_chi (by linarith)

lemma eq_of_dkin {u v : Slice a} (h : dkin a u v = 0) : u = v := by
  funext e
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => by
    linarith [chi_le ((u e)⁻¹ * v e)]).mp h e (Finset.mem_univ _)
  exact inv_mul_eq_one.mp (eq_one_of_chi (by linarith))

/-! ### Holonomies of the slice -/

/-- Natural numbers as periodic coordinates. -/
def cc (x : ℕ) : Fin (a+1) := Fin.ofNat (a+1) x

lemma cc_succ (x : ℕ) : cc a (x+1) = cc a x + 1 := by
  apply Fin.ext
  simp [cc, Fin.ofNat, Fin.val_add]

lemma cc_top : cc a (a+1) = cc a 0 := by apply Fin.ext; simp [cc, Fin.ofNat]
lemma cc_zero : cc a 0 = 0 := by apply Fin.ext; simp [cc, Fin.ofNat]

def lr (u : Slice a) (x y : ℕ) : SU2 := u ((cc a x, cc a y, 0), 0)
def lc (u : Slice a) (x y : ℕ) : SU2 := u ((cc a x, cc a y, 0), 1)

/-- Holonomies along the first two axes through the origin. -/
def P (u : Slice a) : SU2 := hol (fun x => lr a u x 0) (a+1)
def Q (u : Slice a) : SU2 := hol (fun y => lc a u 0 y) (a+1)

/-- The three gauge-invariant readings. -/
def F (i : Fin 3) (u : Slice a) : ℝ := ![χ (P a u), χ (Q a u), χ (P a u * Q a u)] i

lemma hol_continuous {Y : Type} [TopologicalSpace Y] (f : ℕ → Y → SU2) (hf : ∀ x, Continuous (f x))
    (k : ℕ) : Continuous fun y => hol (fun x => f x y) k := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact ih.mul (hf k)

lemma P_continuous : Continuous (P a) :=
  hol_continuous (fun x (u : Slice a) => lr a u x 0) (fun _ => continuous_apply _) _
lemma Q_continuous : Continuous (Q a) :=
  hol_continuous (fun y (u : Slice a) => lc a u 0 y) (fun _ => continuous_apply _) _

lemma F_continuous (i : Fin 3) : Continuous (F a i) := by
  fin_cases i
  · exact chi_defining_continuous.comp (P_continuous a)
  · exact chi_defining_continuous.comp (Q_continuous a)
  · exact chi_defining_continuous.comp ((P_continuous a).mul (Q_continuous a))

lemma flat_commute {u : Slice a} (h : dpot a u = 0) : P a u * Q a u = Q a u * P a u := by
  have hfl : ∀ x y, lr a u x y * lc a u (x+1) y = lc a u x y * lr a u x (y+1) := by
    intro x y
    have h1 := flat_of_dpot a h (cc a x, cc a y, 0) (e := 0) (f := 1) (by decide)
    have h2 : lr a u x y * lc a u (x+1) y * (lr a u x (y+1))⁻¹ * (lc a u x y)⁻¹ = 1 := by
      unfold lr lc
      rw [cc_succ, cc_succ]
      exact h1
    calc _ = (lr a u x y * lc a u (x+1) y * (lr a u x (y+1))⁻¹ * (lc a u x y)⁻¹)
          * (lc a u x y * lr a u x (y+1)) := by group
      _ = _ := by rw [h2, one_mul]
  have h3 := hol_commute (lr a u) (lc a u) hfl (a+1) (fun y => by unfold lc; rw [cc_top]) (a+1)
  have h4 : hol (fun x => lr a u x (a+1)) (a+1) = P a u := by
    unfold P lr; rw [cc_top]
  rw [h4] at h3
  exact h3

lemma F_flat {u : Slice a} (h : dpot a u = 0) : ∃ i, F a i u ≠ 0 := by
  by_contra hh
  push_neg at hh
  exact commuting_traces (flat_commute a h) (hh 0) (hh 1) (hh 2)

lemma P_gauge (h : Sp a a a → SU2) (u : Slice a) :
    P a (gs (st a) h u) = h (cc a 0, cc a 0, 0) * P a u * (h (cc a 0, cc a 0, 0))⁻¹ := by
  have := hol_gauge (fun x => lr a u x 0) (fun x => h (cc a x, cc a 0, 0)) (a+1)
  rw [cc_top] at this
  refine Eq.trans ?_ this
  unfold P lr
  congr 1
  funext x
  rw [cc_succ]; rfl

lemma Q_gauge (h : Sp a a a → SU2) (u : Slice a) :
    Q a (gs (st a) h u) = h (cc a 0, cc a 0, 0) * Q a u * (h (cc a 0, cc a 0, 0))⁻¹ := by
  have := hol_gauge (fun y => lc a u 0 y) (fun y => h (cc a 0, cc a y, 0)) (a+1)
  rw [cc_top] at this
  refine Eq.trans ?_ this
  unfold Q lc
  congr 1
  funext x
  rw [cc_succ]; rfl

lemma F_gauge (i : Fin 3) (h : Sp a a a → SU2) (u : Slice a) :
    F a i (gs (st a) h u) = F a i u := by
  fin_cases i
  · change χ (P a (gs (st a) h u)) = χ (P a u)
    rw [P_gauge, chi_conj]
  · change χ (Q a (gs (st a) h u)) = χ (Q a u)
    rw [Q_gauge, chi_conj]
  · change χ (P a (gs (st a) h u) * Q a (gs (st a) h u)) = χ (P a u * Q a u)
    rw [P_gauge, Q_gauge, ← chi_conj defining (h (cc a 0, cc a 0, 0)) (P a u * Q a u)]
    congr 1; group

/-! ### Center flips -/

/-- Multiply links by central signs. -/
def flip (c : Sp a a a × Fin 3 → SU2) (u : Slice a) : Slice a := fun p => c p * u p

def c1 : Sp a a a × Fin 3 → SU2 := fun p => if p.2 = 0 ∧ p.1.1 = 0 then z else 1
def c2 : Sp a a a × Fin 3 → SU2 := fun p => if p.2 = 1 ∧ p.1.2.1 = 0 then z else 1

lemma central_ite (p : Prop) [Decidable p] (g : SU2) :
    (if p then z else 1) * g = g * (if p then z else 1) := by
  split_ifs
  · exact z_comm g
  · simp

lemma c1_central (p) (g : SU2) : c1 a p * g = g * c1 a p := central_ite _ g
lemma c2_central (p) (g : SU2) : c2 a p * g = g * c2 a p := central_ite _ g

lemma c1_flat (s : Sp a a a) (e f : Fin 3) :
    c1 a (s, e) * c1 a (st a e s, f) = c1 a (s, f) * c1 a (st a f s, e) := by
  fin_cases e <;> fin_cases f <;> simp [c1, boxStep]

lemma c2_flat (s : Sp a a a) (e f : Fin 3) :
    c2 a (s, e) * c2 a (st a e s, f) = c2 a (s, f) * c2 a (st a f s, e) := by
  fin_cases e <;> fin_cases f <;> simp [c2, boxStep]

variable {a} in
lemma pot_flip {c : Sp a a a × Fin 3 → SU2} (hc : ∀ p g, c p * g = g * c p)
    (hf : ∀ s e f, c (s, e) * c (st a e s, f) = c (s, f) * c (st a f s, e)) (u : Slice a) :
    pot defining (st a) (flip a c u) = pot defining (st a) u := by
  unfold pot
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun f _ => ?_
  congr 2
  have key : ∀ (p q r t A B C D : SU2), (∀ g, p * g = g * p) → (∀ g, q * g = g * q) →
      (∀ g, r * g = g * r) → (∀ g, t * g = g * t) → p * q = t * r →
      (p * A) * (q * B) * (r * C)⁻¹ * (t * D)⁻¹ = A * B * C⁻¹ * D⁻¹ := by
    intro p q r t A B C D hp hq hr ht h
    have e1 : (p * A) * (q * B) = (p * q) * (A * B) := by
      calc _ = p * (A * q) * B := by simp only [mul_assoc]
        _ = p * (q * A) * B := by rw [hq A]
        _ = _ := by simp only [mul_assoc]
    have e2 : (r * C)⁻¹ * (t * D)⁻¹ = (C⁻¹ * D⁻¹) * (t * r)⁻¹ := by
      rw [← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev]
      congr 1
      calc _ = t * (D * r) * C := by simp only [mul_assoc]
        _ = t * (r * D) * C := by rw [hr D]
        _ = _ := by simp only [mul_assoc]
    have ec : ∀ g, (t * r) * g = g * (t * r) := fun g => by
      rw [mul_assoc, hr, ← mul_assoc, ht, mul_assoc]
    rw [mul_assoc, e2, e1, h, ec, mul_assoc (A * B), ← mul_assoc (t * r), ec (C⁻¹ * D⁻¹)]
    group
  exact key _ _ _ _ _ _ _ _ (hc _) (hc _) (hc _) (hc _) (hf s e f)

variable {a} in
lemma kin_flip {c : Sp a a a × Fin 3 → SU2} (hc : ∀ p g, c p * g = g * c p)
    (h : Sp a a a → SU2) (u v : Slice a) :
    kin defining (flip a c u) (gs (st a) h (flip a c v)) = kin defining u (gs (st a) h v) := by
  unfold kin
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [flip, gs]
  have : h p.1 * (c p * v p) = c p * (h p.1 * v p) := by
    rw [← mul_assoc, ← hc p (h p.1), mul_assoc]
  rw [this]; group

variable {a} in
lemma kern_flip {c : Sp a a a × Fin 3 → SU2} (hc : ∀ p g, c p * g = g * c p)
    (hf : ∀ s e f, c (s, e) * c (st a e s, f) = c (s, f) * c (st a f s, e)) (β : ℝ)
    (u v : Slice a) :
    kern defining β (st a) (flip a c u) (flip a c v) = kern defining β (st a) u v := by
  unfold kern
  simp only [pot_flip hc hf, kin_flip hc]

lemma flip_preserving (c : Sp a a a × Fin 3 → SU2) :
    MeasurePreserving (flip a c) (sliceMeasure (Sp a a a) SU2) (sliceMeasure (Sp a a a) SU2) :=
  measurePreserving_pi _ _ fun p => measurePreserving_mul_left (compactHaar SU2) (c p)

lemma hol_one (k : ℕ) : hol (fun _ => (1 : SU2)) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [hol, ih]

lemma hol_first (k : ℕ) (hk : k ≤ a) :
    hol (fun x => if cc a x = 0 then z else (1 : SU2)) (k+1) = z := by
  induction k with
  | zero => simp [hol, cc_zero]
  | succ k ih =>
    have : cc a (k+1) ≠ 0 := fun h => by
      have := congrArg Fin.val h
      simp [cc, Fin.ofNat, Nat.mod_eq_of_lt (show k+1 < a+1 by omega)] at this
    rw [hol, ih (by omega), if_neg this, mul_one]

lemma P_c1 (u : Slice a) : P a (flip a (c1 a) u) = z * P a u := by
  have h := hol_central (fun x => lr a u x 0) (fun x => if cc a x = 0 then z else (1 : SU2))
    (fun x g => central_ite _ g) (a+1)
  rw [hol_first a a le_rfl] at h
  unfold P; rw [← h]
  congr 1; funext x
  simp [lr, flip, c1]

lemma Q_c1 (u : Slice a) : Q a (flip a (c1 a) u) = Q a u := by
  unfold Q; congr 1; funext x; simp [lc, flip, c1]

lemma Q_c2 (u : Slice a) : Q a (flip a (c2 a) u) = z * Q a u := by
  have h := hol_central (fun x => lc a u 0 x) (fun x => if cc a x = 0 then z else (1 : SU2))
    (fun x g => central_ite _ g) (a+1)
  rw [hol_first a a le_rfl] at h
  unfold Q; rw [← h]
  congr 1; funext x
  simp [lc, flip, c2]

/-! ### Compactness -/

/-- Total deficit of one time step. -/
def step1 (p : (Slice a × Slice a) × (Sp a a a → SU2)) : ℝ :=
  dpot a p.1.1 / 2 + dpot a p.1.2 / 2 + dkin a p.1.1 (gs (st a) p.2 p.1.2)

lemma step1_continuous : Continuous (step1 a) := by
  have h1 : Continuous (dpot a) := by
    have : dpot a = fun u => 6 * nl a - pot defining (st a) u := funext (dpot_eq a)
    rw [this]
    exact continuous_const.sub (pot_continuous defining chi_defining_continuous _)
  have h2 : Continuous fun p : (Slice a × Slice a) × (Sp a a a → SU2) =>
      dkin a p.1.1 (gs (st a) p.2 p.1.2) := by
    unfold dkin gs
    exact continuous_finset_sum _ fun e _ =>
      continuous_const.sub (chi_defining_continuous.comp (by fun_prop))
  unfold step1
  exact (((h1.comp (continuous_fst.comp continuous_fst)).div_const 2).add
    ((h1.comp (continuous_snd.comp continuous_fst)).div_const 2)).add h2

lemma step1_zero {p : (Slice a × Slice a) × (Sp a a a → SU2)} (h : step1 a p ≤ 0) :
    dpot a p.1.1 = 0 ∧ ∀ i, F a i p.1.1 = F a i p.1.2 := by
  unfold step1 at h
  have a1 := dpot_nonneg a p.1.1
  have a2 := dpot_nonneg a p.1.2
  have a3 := dkin_nonneg a p.1.1 (gs (st a) p.2 p.1.2)
  refine ⟨by linarith, fun i => ?_⟩
  have := eq_of_dkin a (show dkin a p.1.1 (gs (st a) p.2 p.1.2) = 0 by linarith)
  rw [this, F_gauge]

lemma compact_floor {C : Set ((Slice a × Slice a) × (Sp a a a → SU2))} (hC : IsClosed C)
    (h : ∀ p ∈ C, 0 < step1 a p) : ∃ η > 0, ∀ p ∈ C, η ≤ step1 a p := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun p hp => absurd hp (Set.notMem_empty p)⟩
  · obtain ⟨p, hp, hmin⟩ := hC.isCompact.exists_isMinOn hne (step1_continuous a).continuousOn
    exact ⟨step1 a p, h p hp, fun q hq => hmin hq⟩

lemma far_floor {δ : ℝ} (hδ : 0 < δ) : ∃ η > 0, ∀ i u v h,
    δ ≤ |F a i u - F a i v| → η ≤ step1 a ((u, v), h) := by
  obtain ⟨η, hη, H⟩ := compact_floor a (C := ⋃ i, {p | δ ≤ |F a i p.1.1 - F a i p.1.2|})
    (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const
      (((F_continuous a i).comp (continuous_fst.comp continuous_fst)).sub
        ((F_continuous a i).comp (continuous_snd.comp continuous_fst))).abs)
    (fun p hp => by
      by_contra hh
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      have h1 := (step1_zero a (not_lt.mp hh)).2 i
      have h2 : δ ≤ |F a i p.1.1 - F a i p.1.2| := hi
      rw [h1, sub_self, abs_zero] at h2
      linarith)
  exact ⟨η, hη, fun i u v h hh => H _ (Set.mem_iUnion.mpr ⟨i, hh⟩)⟩

lemma near_floor : ∃ δ > 0, ∃ η > 0, ∀ u v h,
    (∀ i, |F a i u| < δ) → η ≤ step1 a ((u, v), h) := by
  have hs : Continuous fun p : (Slice a × Slice a) × (Sp a a a → SU2) => ∑ i, |F a i p.1.1| :=
    continuous_finset_sum _ fun i _ =>
      ((F_continuous a i).comp (continuous_fst.comp continuous_fst)).abs
  -- readings are bounded below where the deficit vanishes
  obtain ⟨m, hm, Hm⟩ : ∃ m > 0, ∀ p, step1 a p ≤ 0 → m ≤ ∑ i, |F a i p.1.1| := by
    have hcl : IsClosed {p | step1 a p ≤ 0} := isClosed_le (step1_continuous a) continuous_const
    rcases Set.eq_empty_or_nonempty {p | step1 a p ≤ 0} with he | hne
    · exact ⟨1, one_pos, fun p hp => absurd (show p ∈ {p | step1 a p ≤ 0} from hp)
        (by rw [he]; exact Set.notMem_empty p)⟩
    · obtain ⟨p, hp, hmin⟩ := hcl.isCompact.exists_isMinOn hne hs.continuousOn
      refine ⟨_, ?_, fun q hq => hmin hq⟩
      obtain ⟨i, hi⟩ := F_flat a (step1_zero a hp).1
      exact lt_of_lt_of_le (abs_pos.mpr hi)
        (Finset.single_le_sum (f := fun i => |F a i p.1.1|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i))
  obtain ⟨η, hη, H⟩ := compact_floor a (C := {p | ∑ i, |F a i p.1.1| ≤ m / 2})
    (isClosed_le hs continuous_const) (fun p hp => by
      by_contra hh
      have h1 := Hm p (not_lt.mp hh)
      have h2 : ∑ i, |F a i p.1.1| ≤ m / 2 := hp
      linarith)
  refine ⟨m / 6, by positivity, η, hη, fun u v h hh => H _ ?_⟩
  change ∑ i, |F a i u| ≤ m / 2
  rw [Fin.sum_univ_three]
  linarith [hh 0, hh 1, hh 2]

/-! ### The normalized kernel -/

/-- Wilson transfer kernel divided by its largest conceivable value. -/
def nK (β : ℝ) : C(Slice a × Slice a, ℝ) :=
  ⟨fun p => Real.exp (-(12 * β * nl a)) * kern defining β (st a) p.1 p.2,
    continuous_const.mul (kern_continuous defining chi_defining_continuous β (st a))⟩

lemma nK_eq (β : ℝ) (u v : Slice a) : nK a β (u, v) =
    ∫ h : Sp a a a → SU2, Real.exp (-(β * step1 a ((u, v), h)))
      ∂(Measure.pi fun _ => compactHaar SU2) := by
  change Real.exp (-(12 * β * nl a)) * kern defining β (st a) u v = _
  unfold kern
  rw [← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  simp only [step1, dpot_eq, dkin_eq]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma nK_le {β η : ℝ} (hβ : 0 ≤ β) {u v : Slice a} (h : ∀ h, η ≤ step1 a ((u, v), h)) :
    nK a β (u, v) ≤ Real.exp (-(β * η)) := by
  rw [nK_eq]
  have hc : Continuous fun h : Sp a a a → SU2 => Real.exp (-(β * step1 a ((u, v), h))) :=
    Real.continuous_exp.comp (continuous_const.mul ((step1_continuous a).comp
      (continuous_const.prodMk continuous_id))).neg
  have := integral_mono (μ := Measure.pi fun _ : Sp a a a => compactHaar SU2)
    (integrable_of_cont _ hc) (integrable_const (Real.exp (-(β * η))))
    (fun x => Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (h x) hβ)))
  simpa using this

lemma nK_nonneg (β : ℝ) (p) : 0 ≤ nK a β p := by
  obtain ⟨u, v⟩ := p
  rw [nK_eq]; exact integral_nonneg fun _ => (Real.exp_pos _).le

lemma nK_le_one {β : ℝ} (hβ : 0 ≤ β) (p) : nK a β p ≤ 1 := by
  obtain ⟨u, v⟩ := p
  have := nK_le a hβ (η := 0) (u := u) (v := v) fun h => by
    unfold step1
    have a1 := dpot_nonneg a u
    have a2 := dpot_nonneg a v
    have a3 := dkin_nonneg a u (gs (st a) h v)
    simp only; linarith
  simpa using this

variable {a} in
lemma nK_flip {c : Sp a a a × Fin 3 → SU2} (hc : ∀ p g, c p * g = g * c p)
    (hf : ∀ s e f, c (s, e) * c (st a e s, f) = c (s, f) * c (st a f s, e)) (β : ℝ)
    (u v : Slice a) : nK a β (flip a c u, flip a c v) = nK a β (u, v) :=
  congrArg (Real.exp (-(12 * β * nl a)) * ·) (kern_flip hc hf β u v)

/-- Feature of the normalized kernel. -/
def nfeat (β : ℝ) (hβ : 0 ≤ β) (u : Slice a) :=
  ((Real.exp (-(6 * β * nl a)) : ℝ) : ℂ) • feat defining β (st a) hβ u

lemma nfeat_inner (β : ℝ) (hβ : 0 ≤ β) (u v : Slice a) :
    inner ℂ (nfeat a β hβ u) (nfeat a β hβ v) = (nK a β (u, v) : ℂ) := by
  unfold nfeat
  rw [inner_smul_left (𝕜 := ℂ) (feat defining β (st a) hβ u)
    (((Real.exp (-(6 * β * nl a)) : ℝ) : ℂ) • feat defining β (st a) hβ v)
    ((Real.exp (-(6 * β * nl a)) : ℝ) : ℂ),
    inner_smul_right (𝕜 := ℂ) (feat defining β (st a) hβ u) (feat defining β (st a) hβ v)
    ((Real.exp (-(6 * β * nl a)) : ℝ) : ℂ),
    feat_inner defining chi_defining_continuous β (st a) hβ, Complex.conj_ofReal]
  change _ = ((Real.exp (-(12 * β * nl a)) * kern defining β (st a) u v : ℝ) : ℂ)
  rw [show -(12 * β * nl a) = -(6 * β * nl a) + -(6 * β * nl a) by ring, Real.exp_add]
  push_cast; ring

lemma nfeat_continuous (β : ℝ) (hβ : 0 ≤ β) : Continuous (nfeat a β hβ) :=
  (feat_continuous defining chi_defining_continuous β (st a) hβ).const_smul _

lemma nK_symm {β : ℝ} (hβ : 0 ≤ β) (u v : Slice a) : nK a β (u, v) = nK a β (v, u) :=
  CompactKernelOperatorPositivity.gram_symm _ (nfeat a β hβ) (nfeat_inner a β hβ) u v

lemma nK_positive {β : ℝ} (hβ : 0 ≤ β) :
    (CompactKernelOperator.operator (sliceMeasure (Sp a a a) SU2) (nK a β)).IsPositive :=
  CompactKernelOperatorPositivity.operator_positive _ _ (nfeat a β hβ)
    (nfeat_continuous a β hβ) (nfeat_inner a β hβ)

/-- The torus integral in terms of the normalized kernel. -/
lemma torusZ_cyc (β : ℝ) (n : ℕ) : torusZ defining β (n+2) (a+1) (a+1) (a+1) =
    Real.exp (12 * β * nl a * (n+2)) * cyc (sliceMeasure (Sp a a a) SU2) (nK a β) n := by
  have h := partition_slices defining chi_defining_continuous β (st a) (n+1)
  change partition defining β (tstep (st a) (n+1)) = _
  rw [h]
  unfold cyc
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  have e : ∀ τ : Fin (n+2), nK a β (u τ, u (τ+1))
      = Real.exp (-(12 * β * nl a)) * kern defining β (st a) (u τ) (u (τ+1)) := fun _ => rfl
  simp_rw [e]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
  have : 12 * β * nl a * (n+2) + ((n+2 : ℕ):ℝ) * -(12 * β * nl a) = 0 := by push_cast; ring
  rw [this, Real.exp_zero, one_mul]

/-- The maximal action. -/
lemma action_one (n : ℕ) : action defining (tstep (st a) (n+1))
    (1 : (Fin (n+2) × Sp a a a) × Fin 4 → SU2) = 12 * nl a * (n+2) := by
  unfold action plaq
  simp only [Pi.one_apply, mul_one, inv_one, chi_one]
  have : ∀ _x : Fin (n+2) × Sp a a a,
      (∑ m : Fin 4, ∑ k : Fin 4, if m < k then (2:ℝ) else 0) = 12 := fun _ => by
    simp only [Fin.sum_univ_four]; norm_num [Fin.lt_def]
  rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  unfold nl; push_cast; ring

/-- No exponential loss: the normalized partition function decays slower than any `e^{-βη}`. -/
lemma cyc_lower (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ c > 0, ∀ β, 0 ≤ β →
    c * Real.exp (-(β * η)) ≤ cyc (sliceMeasure (Sp a a a) SU2) (nK a β) n := by
  set M := 12 * nl a * ((n:ℝ)+2) with hM
  set act := action defining (tstep (st a) (n+1)) with hact
  have hc : Continuous act := action_continuous defining chi_defining_continuous _
  set O : Set ((Fin (n+2) × Sp a a a) × Fin 4 → SU2) := {U | M - η < act U} with hO
  have hOo : IsOpen O := isOpen_lt continuous_const hc
  have hO1 : (1 : (Fin (n+2) × Sp a a a) × Fin 4 → SU2) ∈ O := by
    change M - η < act 1
    rw [hact, action_one]; linarith
  set ν : Measure ((Fin (n+2) × Sp a a a) × Fin 4 → SU2) :=
    Measure.pi fun _ => compactHaar SU2 with hν
  have hpos : 0 < ν.real O :=
    ENNReal.toReal_pos (hOo.measure_pos ν ⟨1, hO1⟩).ne' (measure_ne_top _ _)
  refine ⟨ν.real O, hpos, fun β hβ => ?_⟩
  have h1 := torusZ_cyc a β n
  have h2 : ν.real O * Real.exp (β * (M - η)) ≤ torusZ defining β (n+2) (a+1) (a+1) (a+1) := by
    change _ ≤ ∫ U, Real.exp (β * act U) ∂ν
    have hi : Integrable (fun U => Real.exp (β * act U)) ν :=
      integrable_of_cont _ (Real.continuous_exp.comp (continuous_const.mul hc))
    have h3 := integral_mono
      ((integrable_const (μ := ν) (Real.exp (β * (M - η)))).indicator hOo.measurableSet) hi
      (fun U => by
        by_cases hU : U ∈ O
        · rw [Set.indicator_of_mem hU]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hU) hβ)
        · rw [Set.indicator_of_notMem hU]; exact (Real.exp_pos _).le)
    rwa [integral_indicator_const _ hOo.measurableSet, smul_eq_mul] at h3
  rw [h1] at h2
  have e1 : Real.exp (β * (M - η)) = Real.exp (12 * β * nl a * (n+2)) * Real.exp (-(β * η)) := by
    rw [← Real.exp_add]; congr 1; rw [hM]; ring
  rw [e1] at h2
  have hE := Real.exp_pos (12 * β * nl a * (n+2))
  refine le_of_mul_le_mul_left ?_ hE
  linarith

/-- **Purity stays bounded away from one at weak coupling**, for each fixed box. -/
theorem purity_weak (n : ℕ) : ∀ᶠ β in atTop,
    cyc (sliceMeasure (Sp a a a) SU2) (nK a β) (2*n+2)
      ≤ 3/4 * cyc (sliceMeasure (Sp a a a) SU2) (nK a β) n ^ 2 := by
  obtain ⟨δ, hδ, η₁, hη₁, near⟩ := near_floor a
  obtain ⟨η₂, hη₂, far⟩ := far_floor a (δ := δ / (n+2)) (by positivity)
  set η := min η₁ η₂ with hη
  have hη0 : 0 < η := lt_min hη₁ hη₂
  obtain ⟨c, hc, low⟩ := cyc_lower a n (half_pos hη0)
  have hlim : Tendsto (fun β : ℝ => Real.exp (-(β * (η/2)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (half_pos hη0))
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0:ℝ) < c / 10 by positivity)),
    eventually_ge_atTop (0:ℝ)] with β hβ1 hβ
  set Z := cyc (sliceMeasure (Sp a a a) SU2) (nK a β) n with hZ
  set ε := Real.exp (-(β * η)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hεZ : ε ≤ Z / 10 := by
    have h1 := low β hβ
    have h2 : ε = Real.exp (-(β * (η/2))) * Real.exp (-(β * (η/2))) := by
      rw [hε, ← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_right hβ1.le (Real.exp_pos (-(β * (η/2)))).le
    rw [← h2] at h3
    linarith
  have hb := purity_bound (μ := sliceMeasure (Sp a a a) SU2) (K := nK a β) (nK_nonneg a β)
    (nK_le_one a hβ) (nK_symm a hβ) (nK_positive a hβ) n (F := F a) (F_continuous a) hε0.le
    (δ := δ)
    (fun i u v h => nK_le a hβ fun k => (min_le_right _ _).trans (far i u v k h))
    (fun u h v => nK_le a hβ fun k => (min_le_left _ _).trans (near u v k h))
    (flip_preserving a (c1 a)) (flip_preserving a (c2 a))
    (nK_flip (c1_central a) (c1_flat a) β) (nK_flip (c2_central a) (c2_flat a) β)
    (fun u => by change χ (P a _) = - χ (P a u); rw [P_c1, chi_z_mul])
    (fun u => by change χ (Q a _) = - χ (Q a u); rw [Q_c2, chi_z_mul])
    (fun u => by
      change χ (P a _ * Q a _) = - χ (P a u * Q a u)
      rw [P_c1, Q_c1, mul_assoc, chi_z_mul])
  nlinarith [mul_le_mul hεZ hεZ hε0.le (by linarith : 0 ≤ Z / 10)]

end slice

lemma g_eleven : 3/4 < g 11 := by
  unfold g
  have h1 := Real.exp_pos (-11)
  have h2 : Real.exp (-11) ≤ 1/12 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (11:ℝ)])
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- **Every fixed box fails the test at weak enough coupling.** -/
theorem onebox_fails_weak (t : ℕ) (ht : 1000 ≤ t) :
    ∀ᶠ β in atTop, ¬ OneBox defining β t 11 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
  filter_upwards [purity_weak (2*n+3) n] with β hβ h
  unfold OneBox at h
  rw [show 2 * (n+2) = (2*n+3) + 1 by ring] at h
  have e1 := torusZ_cyc (2*n+3) β n
  have e2 := torusZ_cyc (2*n+3) β (2*n+2)
  have e3 : torusZ defining β (2*n+3+1) (2*n+3+1) (2*n+3+1) (2*n+3+1)
      = torusZ defining β ((2*n+2)+2) (2*n+3+1) (2*n+3+1) (2*n+3+1) := rfl
  rw [e3, e1, e2] at h
  set Z := cyc (sliceMeasure (Sp (2*n+3) (2*n+3) (2*n+3)) SU2) (nK (2*n+3) β) n with hZ
  set E := Real.exp (12 * β * nl (2*n+3) * (n+2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have e4 : Real.exp (12 * β * nl (2*n+3) * (((2*n+2 : ℕ):ℝ)+2)) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e4] at h
  have hZ0 : 0 < E * Z := by
    rw [← e1]; exact partition_pos defining chi_defining_continuous β _
  have hZp : 0 < Z := (mul_pos_iff_of_pos_left hE0).mp hZ0
  have h5 : g 11 * Z ^ 2 ≤ cyc (sliceMeasure (Sp (2*n+3) (2*n+3) (2*n+3)) SU2)
      (nK (2*n+3) β) (2*n+2) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hE0 2)
    calc _ = g 11 * (E * Z) ^ 2 := by ring
      _ ≤ _ := h
  have h6 := mul_lt_mul_of_pos_right g_eleven (pow_pos hZp 2)
  linarith

end SU2
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.onebox_fails_weak
