import WilsonPartitions
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Pressure in blocks of two physical time units. Each transverse geometry
may have a different finite symmetric transfer. Only the square of its
spectrum is used for pressure. The marked calculation retains the signs.

The scalar Triple, two_clocks, rational cap and Row arguments are adapted
from WilsonThermalCubeGap and WilsonImprovedCube in the 4.28 project.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

structure Cell where
  N : ℕ
  x : Fin (N+1) → ℝ
  top : x 0 = 1
  bound : ∀ i, |x i| ≤ 1
  slope : ℝ

variable (A : Cell)

def tail (n : ℕ) := ∑ i ∈ Finset.univ.erase (0 : Fin (A.N+1)), (A.x i ^ 2)^n
def z (n : ℕ) := 1 + tail A n
def value (n : ℕ) := (n:ℝ) * A.slope + Real.log (z A n)

theorem z_sum (n : ℕ) : z A n = WilsonClock.Z A.x (2*n) := by
  unfold z tail WilsonClock.Z
  simp_rw [pow_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (A.N+1)))]
  simp [A.top]

theorem tail_pos (n : ℕ) : 0 ≤ tail A n :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem z_ge (n : ℕ) : 1 ≤ z A n := le_add_of_nonneg_right (tail_pos A n)

theorem term {i : Fin (A.N+1)} (hi : i ≠ 0) (n : ℕ) :
    (A.x i ^ 2)^n ≤ tail A n :=
  Finset.single_le_sum (f := fun j => (A.x j ^ 2)^n) (fun j _ => by positivity)
    (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)

theorem z_mono {n m : ℕ} (h : n ≤ m) : z A m ≤ z A n := by
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  apply pow_le_pow_of_le_one (sq_nonneg _) _ h
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (A.bound i) 2

theorem pressure {n m : ℕ} (h : n ≤ m) :
    (n : ℝ) * value A m ≤ (m : ℝ) * value A n := by
  have hl := Real.log_le_log (zero_lt_one.trans_le (z_ge A m)) (z_mono A h)
  have hb := mul_le_mul (Nat.cast_le.mpr h : (n:ℝ) ≤ (m:ℝ)) hl
    (Real.log_nonneg (z_ge A m)) (by positivity)
  unfold value
  linarith only [hb]

theorem double_tail (n : ℕ) : tail A (2*n) ≤ tail A n ^ 2 := by
  unfold tail
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Nat.mul_comm 2 n, pow_mul, sq]
  exact mul_le_mul_of_nonneg_left (term A (Finset.mem_erase.mp hi).1 n) (by positivity)

/-- A short trace, its square-clock trace and its fourth-clock trace.
These may be infinite sums. All are in the same Perron units. -/
structure Triple where
  z : ℝ
  y : ℝ
  x : ℝ
  hz : 1 ≤ z
  hy : 1 ≤ y
  hx : 1 ≤ x
  hzy : y ≤ z
  hyx : x ≤ y
  binary : y ≤ 1 + (z-1)^2

def shortLoss (b : Triple) : ℝ := Real.log (b.z ^ 2 / b.y)
def longLoss (b : Triple) : ℝ := Real.log (b.y ^ 2 / b.x)

theorem short_nonneg (b : Triple) : 0 ≤ shortLoss b := by
  apply Real.log_nonneg
  rw [one_le_div (zero_lt_one.trans_le b.hy)]
  exact b.hzy.trans (by nlinarith [b.hz])

theorem long_nonneg (b : Triple) : 0 ≤ longLoss b := by
  apply Real.log_nonneg
  rw [one_le_div (zero_lt_one.trans_le b.hx)]
  exact b.hyx.trans (by nlinarith [b.hy])

/-- All hypotheses about the ground probability in the cube recursion follow
from three positive power sums, including summable spectra. -/
theorem two_clocks (a : Triple) :
    let p := (a.z)⁻¹
    1 - shortLoss a ≤ p ∧ p ≤ 1 ∧ 2*p*(1-p) ≤ shortLoss a ∧
      longLoss a ≤ 2 * Real.log (1 + ((1-p)/p)^2) := by
  have h := zero_lt_one.trans_le a.hz
  have h' := zero_lt_one.trans_le a.hy
  have hh : 1 - a.y / a.z ^ 2 ≤ shortLoss a := by
    simpa only [shortLoss, inv_div] using
      Real.one_sub_inv_le_log_of_pos (div_pos (pow_pos h 2) h')
  refine ⟨?_, inv_le_one_of_one_le₀ a.hz, ?_, ?_⟩
  · have he : a.y / a.z ^ 2 ≤ (a.z)⁻¹ := by
      rw [div_le_iff₀ (by positivity), sq, ← mul_assoc, inv_mul_cancel₀ h.ne', one_mul]
      exact a.hzy
    linarith
  · refine le_trans ?_ hh
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    refine a.binary.trans_eq ?_
    field_simp
    ring
  · have he : (1 - (a.z)⁻¹) / (a.z)⁻¹ = a.z - 1 := by
      field_simp
    rw [he, longLoss, Real.log_div (by positivity) (zero_lt_one.trans_le a.hx).ne', Real.log_pow,
      Nat.cast_ofNat]
    exact (sub_le_self _ (Real.log_nonneg a.hx)).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log h' (a.binary)) (by norm_num))


def clocks (n : ℕ) : Triple where
  z := z A n
  y := z A (2*n)
  x := z A (2*(2*n))
  hz := z_ge A _
  hy := z_ge A _
  hx := z_ge A _
  hzy := z_mono A (by omega)
  hyx := z_mono A (by omega)
  binary := by simpa only [z, add_sub_cancel_left] using add_le_add (le_refl (1:ℝ)) (double_tail A n)

def cost (n : ℕ) := 2 * value A n - value A (2*n)

theorem cost_eq (n : ℕ) : cost A n = shortLoss (clocks A n) := by
  have h := zero_lt_one.trans_le (z_ge A n)
  have k := zero_lt_one.trans_le (z_ge A (2*n))
  simp only [cost, shortLoss, clocks, value, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_div (pow_pos h 2).ne' k.ne', Real.log_pow]
  ring

theorem cost_long (n : ℕ) : cost A (2*n) = longLoss (clocks A n) :=
  cost_eq A (2*n)

/-- A short inverse-purity loss h bounds the excited trace u by a rational
inequality that is close to equality for small positive u. -/
theorem short_rational (a : Triple) :
    2 * (a.z-1) ≤ shortLoss a * (1 + (a.z-1) + (a.z-1)^2) := by
  let u := a.z - 1
  have hu : 0 ≤ u := sub_nonneg.mpr a.hz
  have hy := zero_lt_one.trans_le a.hy
  have h : 1 + 2*u/(1+u^2) ≤ a.z^2/a.y := by
    rw [le_div_iff₀ hy]
    have hb : a.y ≤ 1+u^2 := a.binary
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 + 2*u/(1+u^2))).trans ?_
    rw [add_mul, div_mul_cancel₀ _ (by positivity : (1+u^2) ≠ 0)]
    dsimp [u]
    exact le_of_eq (by ring)
  have hl := (Real.le_log_one_add_of_nonneg
    (show 0 ≤ 2*u/(1+u^2) by positivity)).trans (Real.log_le_log (by positivity) h)
  have he : 2*(2*u/(1+u^2))/(2*u/(1+u^2)+2) = 2*u/(1+u+u^2) := by
    field_simp
    ring
  rw [he] at hl
  exact (div_le_iff₀ (by positivity : 0 < 1+u+u^2)).mp hl

/-- A rational certificate for a cap U when the short loss is at most H. -/
def Safe (H U : ℝ) : Prop :=
  0 ≤ U ∧ U < 1 ∧ H ≤ 1/2 ∧ H * (1+U+U^2) ≤ 2*U

theorem cap (a : Triple) {H U t : ℝ} (ok : Safe H U)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hh : shortLoss a ≤ H*t) :
    longLoss a ≤ 2 * U^2 * t^2 ∧ a.z - 1 ≤ U*t := by
  obtain ⟨hU,hU',hH,hc⟩ := ok
  let u := a.z-1
  have hu : 0 ≤ u := sub_nonneg.mpr a.hz
  have hu' : u ≤ 1 := by
    have hsh : shortLoss a ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right hH ht]
    have h : 1/2 ≤ (a.z)⁻¹ := by linarith [(two_clocks a).1]
    rw [← one_div a.z, le_div_iff₀ (zero_lt_one.trans_le a.hz)] at h
    dsimp [u]
    linarith
  have h1 : 2*u ≤ H*t*(1+u+u^2) :=
    (short_rational a).trans (mul_le_mul_of_nonneg_right hh (by positivity))
  have hcap : u ≤ U := by
    by_contra! h
    have h2 : H*t*(1+U+U^2) ≤ 2*U := by
      have h' := mul_le_mul_of_nonneg_right hc ht
      nlinarith only [h', mul_le_mul_of_nonneg_left ht1 hU]
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1+U+U^2)
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1+u+u^2)
    have h5 : 0 < (u-U)*(1-u*U) := by
      apply mul_pos (sub_pos.mpr h)
      nlinarith [mul_le_mul_of_nonneg_right hu' hU]
    linarith only [h3,h4,h5]
  have htt := (short_nonneg a).trans hh
  have h5 := mul_le_mul_of_nonneg_left
    (show 1+u+u^2 ≤ 1+U+U^2 by gcongr) htt
  have h6 := mul_le_mul_of_nonneg_right hc ht
  have hc' : u ≤ U*t := by linarith only [h1,h5,h6]
  refine ⟨?_,hc'⟩
  have hrat : (1-(a.z)⁻¹)/(a.z)⁻¹ = u := by
    have hp := zero_lt_one.trans_le a.hz
    dsimp [u]
    field_simp
  have hl := (two_clocks a).2.2.2
  rw [hrat] at hl
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+u^2 by positivity)
  nlinarith only [hl, hlog, pow_le_pow_left₀ hu hc' 2]


def advance (H U : ℝ) := 2*H + 2*U^2

/-- Four scalar caps and an end-to-start ratio q. -/
structure Row where
  size : ℝ
  q : ℝ
  pos : 0 < size
  small : 2 * size ≤ q
  contracts : q < 1
  cert : ∃ u v w x,
    Safe size u ∧ Safe (advance size u) v ∧ Safe (advance (advance size u) v) w ∧
    Safe (advance (advance (advance size u) v) w) x ∧ 2*x^2 ≤ size*q

/-- This row permits a normalized cube pressure drop of 1/700. -/
def wide : Row where
  size := 16/700
  q := 0.997
  pos := by norm_num
  small := by norm_num
  contracts := by norm_num
  cert := by
    refine ⟨0.0115623, 0.0235449, 0.0489242, 0.1067438, ?_⟩
    norm_num [Safe, advance]

/-- This row relaxes the cube pressure bound and improves the rate together. -/
def middle : Row where
  size := 16/800
  q := 0.835
  pos := by norm_num
  small := by norm_num
  contracts := by norm_num
  cert := by
    refine ⟨0.0101021, 0.0205231, 0.0424219, 0.0913278, ?_⟩
    norm_num [Safe, advance]

/-- This row retains the original pressure threshold. -/
def fast : Row where
  size := 16/1500
  q := 0.39
  pos := by norm_num
  small := by norm_num
  contracts := by norm_num
  cert := by
    refine ⟨0.0053621, 0.0108124, 0.0219912, 0.0455718, ?_⟩
    norm_num [Safe, advance]

theorem q_pos (A : Row) : 0 < A.q := by linarith [A.small,A.pos]



end UnifiedTheory.Clay.YangMills.WilsonBox
end
