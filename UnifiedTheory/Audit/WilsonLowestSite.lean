/-
Finite and scalar steps of WILSON_LOWEST_SITE.md. The lifted surfaces,
the integer search totals and the lower bound on cubes are inputs.
-/
import UnifiedTheory.Audit.WilsonFrontier

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonLowestSite
open Real

def moment (q : ℝ) (n : ℕ) := (n : ℝ) * q^n

theorem step {q : ℝ} (n : ℕ) :
    moment q (n+1) - moment q n = (q - (n:ℝ)*(1-q)) * q^n := by
  unfold moment
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem rising {q : ℝ} (hq : 0 ≤ q) (n : ℕ) (h : (n:ℝ)*(1-q) ≤ q) :
    moment q n ≤ moment q (n+1) := by
  rw [← sub_nonneg, step]
  exact mul_nonneg (sub_nonneg.mpr h) (pow_nonneg hq n)

theorem falling {q : ℝ} (hq : 0 ≤ q) (n : ℕ) (h : q ≤ (n:ℝ)*(1-q)) :
    moment q (n+1) ≤ moment q n := by
  rw [← sub_nonpos, step]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (pow_nonneg hq n)

theorem peak {q : ℝ} {k : ℕ} (hq : 0 ≤ q) (hl : q ≤ 1)
    (left : ((k-1:ℕ):ℝ)*(1-q) ≤ q) (right : q ≤ (k:ℝ)*(1-q)) (n : ℕ) :
    moment q n ≤ moment q k := by
  have h : 0 ≤ 1-q := sub_nonneg.mpr hl
  rcases le_total n k with hn|hn
  · have up : ∀ j : ℕ, n ≤ j → j ≤ k → moment q n ≤ moment q j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hj ih =>
        intro hu
        have hh : (j:ℝ) ≤ ((k-1 : ℕ):ℝ) := Nat.cast_le.mpr (by omega)
        exact (ih (by omega)).trans (rising hq j ((mul_le_mul_of_nonneg_right hh h).trans left))
    exact up k hn le_rfl
  · induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hh : (k:ℝ) ≤ (j:ℝ) := Nat.cast_le.mpr hj
      exact (falling hq j (right.trans (mul_le_mul_of_nonneg_right hh h))).trans ih

/-- Sum of four equal directional counts. -/
theorem average {a b c d w : ℝ} (hab : a = b) (hac : a = c)
    (had : a = d) (h : a+b+c+d=w) : a = w/4 := by linarith

/-- Every anchored shape occurs at least three times among the four searches. -/
theorem root_charge {q w p : ℝ} (n m : ℕ) (hw : 0 ≤ w)
    (hp : 0 ≤ p) (hm : 3 ≤ m) (h : moment q n ≤ p) :
    moment q n * w / 4 ≤ p/12*((m:ℝ)*w) := by
  have hv : (3:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith only [mul_le_mul_of_nonneg_right h hw,
    mul_le_mul_of_nonneg_right hv (mul_nonneg hp hw)]

theorem sum_charge {ι : Type*} (s : Finset ι) (n m : ι → ℕ) (w : ι → ℝ)
    {p q : ℝ} (hp : 0 ≤ p) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : ∀ i ∈ s, 3 ≤ m i) (h : ∀ i ∈ s, moment q (n i) ≤ p) :
    ∑ i ∈ s, moment q (n i) * w i / 4 ≤ p/12 * ∑ i ∈ s, (m i : ℝ)*w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    root_charge _ _ (hw i hi) hp (hm i hi) (h i hi)

theorem separate_cubes {A a C c p q : ℝ} (hp : 0 ≤ p) (ha : A ≤ a)
    (hc : c ≤ C) (h : moment q 12 ≤ p) :
    p/12*(A-C) + q^12*C ≤ p/12*(a-c) + q^12*c := by
  have h1 := mul_le_mul_of_nonneg_left ha hp
  have h2 := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hc)
  unfold moment at h2
  norm_num at h2
  nlinarith only [h1,h2]

theorem large_support {q w : ℝ} {m n : ℕ} (hq : 0 ≤ q) (hu : q ≤ 1)
    (hw : 0 ≤ w) (h : 8*m ≤ n) : q^n*w ≤ q^(8*m)*w :=
  mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hu h) hw

theorem log_bound {x y : ℝ} (hy : 0 < y) (h : y < x) :
    16*(x-y)/(x+y) ≤ 8 * log (x/y) := by
  have hx := hy.trans h
  have hp : 0 < x+y := by linarith
  let z := (x-y)/(x+y)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr h.le) hp.le
  have hu : z < 1 := (div_lt_one hp).mpr (by linarith)
  have hc : (1+z)/(1-z) = x/y := by
    have hv : 0 < 1-z := by linarith
    rw [div_eq_div_iff hv.ne' hy.ne']
    unfold z
    field_simp
    ring
  have hlog := WilsonFrontier.log_floor hz hu
  rw [hc] at hlog
  rw [mul_div_assoc]
  change 16*z ≤ _
  linarith only [hlog, pow_nonneg hz 3, pow_nonneg hz 5]

theorem rounded_bends :
    2 * (1003062783760421:ℕ)^6 < (2^50)^6 ∧
    (2^50)^6 ≤ 2 * (1003062783760422:ℕ)^6 ∧
    2 * (1062708000719464:ℕ)^12 < (2^50)^12 ∧
    (2^50)^12 ≤ 2 * (1062708000719465:ℕ)^12 := by decide

theorem heat_search :
    (17982576883138+16658620065089+15916346093061+15497296518269:ℕ)*10^6 ≤ 1834*2^55 ∧
    (28902791164014056:ℕ)*10^6 ≤ 803000*2^55 ∧
    (1070:ℕ)*10^6 ≤ 1070025743 := by decide

theorem wilson_search :
    (11607318858646+10773155333936+10299335237710+10028883665240:ℕ)*10^6 ≤ 1186*2^55 ∧
    (24076410705221516:ℕ)*10^6 ≤ 669000*2^55 ∧
    (690:ℕ)*10^6 ≤ 690501931 := by decide

theorem local_rows :
    (997961117024:ℕ) < 10^12 ∧ (998741356813:ℕ) < 10^12 ∧
    (1122544596646653:ℕ) < 2^50 ∧ (1117076573325382:ℕ) < 2^50 ∧
    (969769858745:ℕ) < 10^12 ∧ (985206092243:ℕ) < 10^12 ∧
    (907461545678:ℕ) < 10^12 := by decide

/-- A, C, U are in millionths. L, l are in units of 10^-4.
The common denominator is 12 * 10^6 * L^(8*m). -/
abbrev verified (L A C U m l k mu rate : ℕ) : Prop :=
  10000 < l ∧ l < L ∧ C < A ∧ 12 ≤ k ∧ k ≤ 8*m ∧
  (k-1)*(L-l) < l ∧ l ≤ k*(L-l) ∧
  10^12*(k*l^k*L^(8*m-k)*(A-C) + 12*l^12*L^(8*m-12)*C + 12*l^(8*m)*U)
    ≤ mu*(12*10^6*L^(8*m)) ∧
  10^12+mu < l*10^8 ∧ 0 < rate ∧
  rate*(l*10^8+10^12+mu) ≤ 16*(l*10^8-(10^12+mu))*10^12

set_option exponentiation.threshold 5000
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

theorem heat_52 : verified 10200 1834 1070 803000 52 10056 70 4716915343 7028421441 := by decide
theorem heat_64 : verified 10200 1834 1070 803000 64 10077 82 4466319855 25713024718 := by decide
theorem heat_96 : verified 10200 1834 1070 803000 96 10110 113 4493296965 51653482905 := by decide
theorem heat_128 : verified 10200 1834 1070 803000 128 10127 139 4755963502 63002408115 := by decide
theorem heat_256 : verified 10200 1834 1070 803000 256 10149 199 5708082867 72785353763 := by decide
theorem heat_512 : verified 10200 1834 1070 803000 512 10150 203 5775013175 73041178873 := by decide

theorem wilson_52 : verified 10190 1186 690 669000 52 10050 72 3802175040 9540610617 := by decide
theorem wilson_64 : verified 10190 1186 690 669000 64 10071 85 3528333466 28422291476 := by decide
theorem wilson_96 : verified 10190 1186 690 669000 96 10104 118 3413991767 55504695162 := by decide
theorem wilson_128 : verified 10190 1186 690 669000 128 10121 147 3510528535 68183580852 := by decide
theorem wilson_256 : verified 10190 1186 690 669000 256 10146 231 4263720975 81917596854 := by decide
theorem wilson_512 : verified 10190 1186 690 669000 512 10150 254 4524295799 82995420042 := by decide

end UnifiedTheory.Audit.WilsonLowestSite
