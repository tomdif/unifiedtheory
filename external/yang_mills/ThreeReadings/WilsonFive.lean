import WilsonFourth
import WilsonPartitions
import WilsonFinalCore

/-!
A sufficient five-partition test on finite positive spectra approximating
the actual ordered readings. An insertion matrix, one repeated pattern,
and a common normalization are required on each witness. No asymptotic
estimate on Wilson configurations is assumed by the finite inequalities.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonClock
open WilsonThreeReadings WilsonPhaseTransfer
open YM YM.OS Filter

variable {I : Type*} [Fintype I]

def padding (x : I → ℝ) (P W : ℕ) (j : I) := thermal x P j / x j^(2*W)

def measured (x : I → ℝ) (F : Matrix I I ℂ) (P W n : ℕ) :=
  ∑ a : I × I, (thermal x P a.2 * mark F (padding x P W) a.1 a.2) *
    (x a.1 / x a.2)^n

/-- A simultaneous finite witness. Here t = 2k. The five clocks are
2k, 2k+1, 2k+2, P and 2(P-k). The same positive spectrum is used. -/
structure Five (c : ℕ → ℝ) (q δ : ℝ) (n : ℕ) where
  N : ℕ
  x : Fin (N+1) → ℝ
  hx : ∀ j, 0 < x j
  F : Matrix (Fin (N+1)) (Fin (N+1)) ℂ
  P : ℕ
  W : ℕ
  k : ℕ
  hk : k ≤ P
  u : ℝ
  hu : 0 < u
  price : (1+(q^k)⁻¹)*Real.sqrt (2*(1-affinity x k)) ≤ u^2*overlap x P k
  repeated : u * Real.sqrt (fourth F (padding x P W)) ≤ δ
  reads : ∀ j, n ≤ j → j ≤ n+2 → |c j - measured x F P W j| ≤ δ

def Five.witness {q δ : ℝ} {n : ℕ} {c : ℕ → ℝ} (A : Five c q δ n)
    (hq : 0 < q) : Witness c q δ n := by
  let d := padding A.x A.P A.W
  have hd (j) : 0 ≤ d j :=
    div_nonneg (Real.sqrt_nonneg _) (pow_pos (A.hx j) _).le
  have hK (i j) : 0 ≤ mark A.F d i j := mul_nonneg (hd j) (sq_nonneg _)
  let T := partitionClock A.x A.hx A.P A.k A.hk hq _ hK (Real.sqrt (fourth A.F d))
    (Real.sqrt_le_sqrt (row_fourth A.F d)) (Real.sqrt_le_sqrt (col_fourth A.F d))
  exact ⟨A.N+1,T,A.u,A.hu,A.price,A.repeated,A.reads⟩

theorem finite_comparison {q δ : ℝ} {n : ℕ} {c : ℕ → ℝ}
    (hq : 0 < q) (hu : q < 1) (A : Five c q δ n) :
    changeAt c (n+1) ≤ q * changeAt c n + 5*δ :=
  fixed_three (A.witness hq) hq hu

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order)

def FiveTest (a : ℝ) :=
  ∀ (w : Future C.book timeAxis) (N : ℕ), ∃ n ≥ N, ∀ δ : ℝ, 0 < δ →
    ∃ᶠ j in orderedTail, Nonempty (Five (reading C f w j) (Real.exp (-a)) δ n)

theorem comparison_of_five {a : ℝ} (ha : 0 < a) (ht : FiveTest C f a) :
    Compare C f a := by
  apply regulator (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  intro w N
  obtain ⟨n,hn,h⟩ := ht w N
  refine ⟨n,hn,fun δ hδ => (h δ hδ).mono ?_⟩
  rintro j ⟨A⟩
  exact ⟨A.witness (Real.exp_pos _)⟩

theorem chamber_of_five {S : YM.Table C.book} (F : Spec.Final C f S)
    {a : ℝ} (ha : 0 < a) (ht : FiveTest C f a) :
    F.α.leaps.flow.ℚmeasure.region {p : E4 | 0 < p timeAxis ∧ p timeAxis < a} = 0 :=
  final_chamber F ha (comparison_of_five C f ha ht)

end UnifiedTheory.Clay.YangMills.WilsonClock
end
