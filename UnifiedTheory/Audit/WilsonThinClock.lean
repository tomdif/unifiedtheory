/-
Spectral packing and an integer pressure iteration for WILSON_THIN_CLOCK.md.
The Wilson transfer expansion, axis symmetry, pressure monotonicity and
the field implication are analytic inputs outside this file.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonThinClock

/-- A simultaneous pair of linear upper bounds, with the number of
entries rounded to one as a common integer witness. -/
theorem rounding {ι : Type*} (u : ι → ℝ) (s : Finset ι)
    (hu : ∀ i, 0 ≤ u i) (hb : ∀ i, u i ≤ 1) :
    ∃ k : ℕ, 2 * (∑ i ∈ s, u i ^ 2) ≤ (∑ i ∈ s, u i) + k ∧
      2 * (∑ i ∈ s, u i ^ 2) ≤ 3 * (∑ i ∈ s, u i) - k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨k, hk, hk'⟩ := ih
    rw [sum_insert hi, sum_insert hi]
    by_cases h : u i ≤ 1 / 2
    · have h₂ : 2 * u i ^ 2 ≤ u i := by
        nlinarith [mul_le_mul_of_nonneg_right h (hu i)]
      exact ⟨k, by linarith only [hk, h₂], by linarith only [hk', h₂, hu i]⟩
    · have h₂ : 2 * u i ^ 2 ≤ 3 * u i - 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr (hb i))]
      refine ⟨k + 1, ?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_one]
        linarith only [hk, h₂, hb i]
      · rw [Nat.cast_add, Nat.cast_one]
        linarith only [hk', h₂]

/-- At a half-integer trace cap the exact loss under squaring is 1/4. -/
theorem finite_packing {ι : Type*} (u : ι → ℝ) (s : Finset ι) {K : ℕ}
    (hu : ∀ i, 0 ≤ u i) (hb : ∀ i, u i ≤ 1)
    (hs : (∑ i ∈ s, u i) ≤ (K : ℝ) + 1 / 2) :
    (∑ i ∈ s, u i ^ 2) ≤ (K : ℝ) + 1 / 4 := by
  obtain ⟨k, h₁, h₂⟩ := rounding u s hu hb
  rcases le_or_gt k K with hk | hk
  · have h : (k : ℝ) ≤ K := Nat.cast_le.mpr hk
    linarith only [hs, h, h₁]
  · have h : ((K + 1 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr (Nat.add_one_le_iff.mpr hk)
    rw [Nat.cast_add, Nat.cast_one] at h
    linarith only [hs, h, h₂]

/-- Arbitrary summable spectral lists, including infinite ones. -/
theorem trace_packing {ι : Type*} (u : ι → ℝ) {K : ℕ}
    (hu : ∀ i, 0 ≤ u i) (hb : ∀ i, u i ≤ 1)
    (hsum : Summable u) (hs : (∑' i, u i) ≤ (K : ℝ) + 1 / 2) :
    (∑' i, u i ^ 2) ≤ (K : ℝ) + 1 / 4 := by
  apply Real.tsum_le_of_sum_le (fun i => sq_nonneg (u i))
  intro s
  exact finite_packing u s hu hb ((hsum.sum_le_tsum s (fun i _ => hu i)).trans hs)

def logCap (K : ℕ) : ℝ := Real.log ((K : ℝ) + 1 / 2)
def logPacked (K : ℕ) : ℝ := Real.log ((K : ℝ) + 1 / 4)
def growth (K : ℕ) : ℝ := logCap K / logPacked K

theorem packed_pos {K : ℕ} (hK : 1 ≤ K) : 0 < logPacked K := by
  have h : ((1 : ℕ) : ℝ) ≤ K := Nat.cast_le.mpr hK
  rw [Nat.cast_one] at h
  exact Real.log_pos (by linarith)

theorem growth_gt_one {K : ℕ} (hK : 1 ≤ K) : 1 < growth K := by
  apply (one_lt_div (packed_pos hK)).mpr
  exact Real.log_lt_log (by positivity) (by linarith)

/-- F t x represents the residual log partition at (t,x,n,n).
The trace factors can be indexed independently on every spatial box. -/
structure Transfer (F : ℕ → ℕ → ℝ) (n : ℕ) : Prop where
  spectrum : ∀ x : ℕ, n ≤ x →
    ∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ 1) ∧ (x = n → a 0 = 1) ∧
      ∀ t : ℕ, 0 < t → Summable (fun i => a i ^ t) ∧
        (∑' i, a i ^ t) = Real.exp (F t x)
  spatial : ∀ t x y : ℕ, 0 < t → n ≤ x → x ≤ y →
    F t y ≤ ((y : ℝ) / x) * F t x
  exchange : ∀ x : ℕ, n ≤ x → F n x = F x n

variable {F : ℕ → ℕ → ℝ} {n K t x y : ℕ}

/-- The common subtraction places each eigenvalue in the unit interval. -/
theorem clock_decrease (T : Transfer F n) (hx : n ≤ x)
    {u : ℕ} (ht : 0 < t) (hu : t ≤ u) : F u x ≤ F t x := by
  obtain ⟨a, ha, hb, _, hsum⟩ := T.spectrum x hx
  obtain ⟨hs, he⟩ := hsum t ht
  obtain ⟨hs', he'⟩ := hsum u (ht.trans_le hu)
  apply Real.exp_le_exp.mp
  rw [← he', ← he]
  exact hs'.tsum_le_tsum (fun i => pow_le_pow_of_le_one (ha i) (hb i) hu) hs

/-- Axis exchange gives a nonnegative full-clock log from the unit
Perron term on the original cube. -/
theorem full_sign (T : Transfer F n) (hn : 0 < n) (hx : n ≤ x) :
    0 ≤ F n x := by
  obtain ⟨a, ha, _, htop, hsum⟩ := T.spectrum n le_rfl
  obtain ⟨hs, he⟩ := hsum x (hn.trans_le hx)
  have h := hs.le_tsum 0 (fun i _ => pow_nonneg (ha i) x)
  rw [htop rfl, one_pow, he] at h
  rw [T.exchange x hx]
  exact Real.exp_le_exp.mp (by rw [Real.exp_zero]; exact h)

theorem clock_step (T : Transfer F n) (ht : 0 < t) (hx : n ≤ x)
    (h : F t x ≤ logCap K) : F (2 * t) x ≤ logPacked K := by
  obtain ⟨a, ha, hb, _, hall⟩ := T.spectrum x hx
  obtain ⟨hsum, he⟩ := hall t ht
  have hs : (∑' i, a i ^ t) ≤ (K : ℝ) + 1 / 2 := by
    rw [he]
    apply (Real.exp_le_exp.mpr h).trans
    rw [logCap, Real.exp_log (by positivity)]
  have h₂ := trace_packing (fun i => a i ^ t) (fun i => pow_nonneg (ha i) t)
    (fun i => pow_le_one₀ (ha i) (hb i)) hsum hs
  apply Real.exp_le_exp.mp
  rw [← (hall (2 * t) (by positivity)).2, logPacked, Real.exp_log (by positivity),
    Nat.mul_comm 2 t]
  simpa only [pow_mul] using h₂

/-- Spatial pressure monotonicity pays for an increase of the spectator
by the factor log(K+1/2) / log(K+1/4) after doubling the clock. -/
theorem pressure_step (T : Transfer F n) (hn : 0 < n) (hK : 1 ≤ K)
    (ht : 0 < t) (hx : n ≤ x) (hxy : x ≤ y)
    (hy : (y : ℝ) ≤ growth K * x) (h : F t x ≤ logCap K) :
    F (2 * t) y ≤ logCap K := by
  have hxp : (0 : ℝ) < x := Nat.cast_pos.mpr (hn.trans_le hx)
  have hratio := (div_le_iff₀ hxp).mpr hy
  have he := (le_div_iff₀ (packed_pos hK)).mp hratio
  exact (T.spatial (2 * t) x y (by positivity) hx hxy).trans
    ((mul_le_mul_of_nonneg_left (clock_step T ht hx h) (by positivity)).trans he)

/-- Rounding the real upper endpoint down loses at most one tick.
Any smaller factor r with (growth-r)n at least one survives. -/
theorem floor_growth {r : ℝ} (hr : 1 ≤ r) (hx : n ≤ x)
    (hmargin : 1 ≤ (growth K - r) * n) :
    x ≤ ⌊growth K * x⌋₊ ∧
    r * x ≤ (⌊growth K * x⌋₊ : ℝ) ∧
    (⌊growth K * x⌋₊ : ℝ) ≤ growth K * x := by
  have hnn : (0 : ℝ) ≤ n := by positivity
  have hgr : 0 ≤ growth K - r := by
    by_contra! bad
    linarith only [hmargin, mul_nonpos_of_nonpos_of_nonneg bad.le hnn]
  have hgap : 1 ≤ (growth K - r) * x :=
    hmargin.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) hgr)
  have h₁ : (x : ℝ) ≤ r * x := le_mul_of_one_le_left (by positivity) hr
  have h₂ : r * x ≤ (⌊growth K * x⌋₊ : ℝ) := by
    linarith only [hgap, Nat.lt_floor_add_one (growth K * x)]
  have h₃ : 0 ≤ growth K * x := by
    linarith only [hgap, h₁, Nat.cast_nonneg (α := ℝ) x]
  exact ⟨Nat.cast_le.mp (h₁.trans h₂), h₂, Nat.floor_le h₃⟩

/-- Reach every integer length in an interval growing at least as r^j.
No interpolation of the lattice transfer at noninteger lengths is used. -/
theorem pressure_iteration (T : Transfer F n) (hn : 0 < n) (hK : 1 ≤ K)
    (ht : 0 < t) (h : F t n ≤ logCap K)
    {r : ℝ} (hr : 1 ≤ r) (hmargin : 1 ≤ (growth K - r) * n) (j : ℕ) :
    ∃ L : ℕ, n ≤ L ∧ r ^ j * n ≤ (L : ℝ) ∧
      ∀ x : ℕ, n ≤ x → x ≤ L → F (2 ^ j * t) x ≤ logCap K := by
  induction j with
  | zero =>
    refine ⟨n, le_rfl, by simp, fun x hx hx' => ?_⟩
    simpa [le_antisymm hx' hx] using h
  | succ j ih =>
    obtain ⟨L, hL, hpow, hbound⟩ := ih
    obtain ⟨hg, hg', hg''⟩ := floor_growth hr hL hmargin
    refine ⟨⌊growth K * L⌋₊, hL.trans hg, ?_, ?_⟩
    · rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hpow (by linarith)).trans hg'
    · intro x hx hx'
      rw [pow_succ', mul_assoc]
      rcases le_total x L with hxl | hlx
      · exact pressure_step T hn hK (by positivity) hx le_rfl
          (le_mul_of_one_le_left (by positivity) (growth_gt_one hK).le)
          (hbound x hx hxl)
      · exact pressure_step T hn hK (by positivity) hL hlx
          ((Nat.cast_le.mpr hx').trans hg'') (hbound L hL le_rfl)

/-- At an integer aspect m, a later half clock can only decrease the
residual, while the full clock has nonnegative residual by axis exchange. -/
theorem cut_bound (T : Transfer F n) (hn : 0 < n) (hK : 1 ≤ K)
    (ht : 0 < t) (h : F t n ≤ logCap K)
    {r : ℝ} (hr : 1 ≤ r) (hmargin : 1 ≤ (growth K - r) * n)
    {m j : ℕ} (hm : 1 ≤ m) (hm' : (m : ℝ) ≤ r ^ j)
    (htime : 2 ^ j * t ≤ n / 2) :
    F (n / 2) (m * n) - F n (m * n) / 2 ≤ logCap K := by
  obtain ⟨L, _, hpow, hbound⟩ := pressure_iteration T hn hK ht h hr hmargin j
  have ha : n ≤ m * n := le_mul_of_one_le_left (by positivity) hm
  have hb : m * n ≤ L := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hm' (by positivity)).trans hpow
  have hhalf := clock_decrease T ha (by positivity) htime
  linarith only [hbound (m * n) ha hb, hhalf, full_sign T hn ha]

/-- The concrete growth factor 1+d/2 with d = growth K - 1 in (7). -/
theorem thin_clock (T : Transfer F n) (hn : 0 < n) (hK : 1 ≤ K)
    (ht : 0 < t) (h : Real.exp (F t n) ≤ (K : ℝ) + 1 / 2)
    (hsize : 2 / (growth K - 1) ≤ (n : ℝ))
    {m j : ℕ} (hm : 1 ≤ m)
    (hm' : (m : ℝ) ≤ (1 + (growth K - 1) / 2) ^ j)
    (htime : 2 ^ j * t ≤ n / 2) :
    F (n / 2) (m * n) - F n (m * n) / 2 ≤ logCap K := by
  have hg := growth_gt_one hK
  have hgap := (div_le_iff₀ (sub_pos.mpr hg)).mp hsize
  have hcap : F t n ≤ logCap K := by
    apply Real.exp_le_exp.mp
    rw [logCap, Real.exp_log (by positivity)]
    exact h
  exact cut_bound T hn hK ht hcap (by linarith) (by linarith only [hgap]) hm hm' htime

end UnifiedTheory.Audit.WilsonThinClock
