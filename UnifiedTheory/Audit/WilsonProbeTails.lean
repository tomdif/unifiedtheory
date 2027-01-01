/-
  Finite deductions for WILSON_RARE_PROBES.md, WILSON_BALANCED_PATCH.md
  WILSON_REMOTE_PROBES.md and WILSON_DENSE_PROBE_TAILS.md. The Wilson kernel and probability estimates
  are mathematical inputs to these deductions.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonProbeTails

open Finset Real

/-- A conditional variance decomposition, without assuming orthogonality
    across two different prediction boxes. -/
theorem prediction_square (y z : ℝ) : (y+z)^2 ≤ 2*y^2+2*z^2 := by
  nlinarith only [sq_nonneg (y-z)]

theorem two_terms {x y z : ℝ} (h : x ≤ y+z) (hx : 0 ≤ x) :
    x^2 ≤ 2*y^2+2*z^2 :=
  le_trans (pow_le_pow_left₀ hx h 2) (prediction_square _ _)

theorem same_face_factor (x : ℝ) :
    x/512/2 = (1/1024)*x := by ring

theorem weighted_entry {a b : ℝ} (x y : ℝ) (h : |a| ≤ b) :
    2*|a| * |x| * |y| ≤ b*(x^2+y^2) := by
  have t := mul_le_mul_of_nonneg_right h (show 0 ≤ x^2+y^2 by positivity)
  have u := mul_nonneg (abs_nonneg a) (sq_nonneg (|x|-|y|))
  rw [sub_sq, sq_abs, sq_abs] at u
  linarith only [t,u]

/-- Control a full quadratic form using entrywise bounds and both sums. -/
theorem matrix_bound {ι : Type*} (s : Finset ι)
    (a b : ι → ι → ℝ) (x : ι → ℝ) (k : ℝ)
    (he : ∀ i ∈ s, ∀ j ∈ s, |a i j| ≤ b i j)
    (hr : ∀ i ∈ s, ∑ j ∈ s, b i j ≤ k)
    (hc : ∀ j ∈ s, ∑ i ∈ s, b i j ≤ k) :
    ∑ i ∈ s, ∑ j ∈ s, 2*|a i j| * |x i| * |x j| ≤
        2*k*∑ i ∈ s, (x i)^2 := by
  have one : ∑ i ∈ s, ∑ j ∈ s, b i j*(x i)^2 ≤ k*∑ i ∈ s, (x i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have two : ∑ i ∈ s, ∑ j ∈ s, b i j*(x j)^2 ≤ k*∑ j ∈ s, (x j)^2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, b i j*((x i)^2+(x j)^2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact weighted_entry _ _ (he i hi j hj)
    _ ≤ _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      linarith only [one,two]

theorem entropy_charge {m a d L : ℝ} (h : m - a ≤ d) (hL : d ≤ L) :
    m ≤ a + L := by linarith

theorem sparse_mgf_factor {p w : ℝ} (hp : 0 ≤ p) (hw : w ≤ 2) :
    1+p*w ≤ Real.exp (2*p) := by
  have e := Real.add_one_le_exp (2*p)
  linarith only [e, mul_le_mul_of_nonneg_left hw hp]

theorem sparse_count (r z : ℝ) (hr : 0 < r) :
    r^4*(r^3*z/(4*r^4))^3 = r*z^3/64 ∧
    r^4*(r^3*z/(4*r^4))^4 = z^4/256 := by
  constructor <;> field_simp <;> ring

theorem endpoint_sum (r z c u : ℝ) (hr : 0 < r) :
    (r^3*z)/(16*r^4)*(c + r*z^3*u) = z*c/(16*r)+z^4*u/16 := by
  field_simp

theorem predictor_exponent :
    (4:ℝ)*(2/5) - 9/5 + 64/200000 ≤ -(19/100) := by norm_num

theorem terminal_power (b r : ℝ) :
    (b^2/r^4)^2 = b^4/r^8 := by ring

theorem exponential_threshold {x a : ℝ} (ha : 0 < a) :
    x ≤ Real.exp (a*x) / (a * Real.exp 1) := by
  apply (le_div_iff₀ (by positivity : 0 < a * Real.exp 1)).mpr
  have h := Real.add_one_le_exp (a*x-1)
  rw [Real.exp_sub] at h
  have t : a*x ≤ Real.exp (a*x) / Real.exp 1 := by linarith
  rw [le_div_iff₀ (Real.exp_pos _)] at t
  linarith only [t]

/-- Four link differences in a swap. Singles and pairs suffice up to complements. -/
theorem single_swap (a b c d : ℝ) :
    a*(b+c+d) ≤ a^2+b^2+c^2+d^2 := by
  nlinarith only [sq_nonneg (2*b-a), sq_nonneg (2*c-a),
    sq_nonneg (2*d-a),sq_nonneg a]

theorem double_swap (a b c d : ℝ) :
    (a+b)*(c+d) ≤ a^2+b^2+c^2+d^2 := by
  nlinarith only [sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (b-c),sq_nonneg (b-d)]

theorem chord_error (x y z : ℝ) :
    (x-y)^2 ≤ 2*((x-z)^2+(y-z)^2) := by
  nlinarith only [sq_nonneg (x+y-2*z)]

theorem binomial_charge {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 4) :
    (3/32)*x ≤ x/8-(x/8)^2/2 := by
  nlinarith only [mul_nonneg hx (sub_nonneg.mpr h)]

theorem pair_mgf_factor {u : ℝ} (h : 4*u < 3/32) :
    1+2*(4*u)/(3/32-4*u) ≤ (1-(128/3)*u)⁻¹^2 := by
  have k : 0 < 1-(128/3)*u := by linarith
  have a : 3/32-4*u = 3/32 * (1-(128/3)*u) := by ring
  rw [a, inv_pow, ← one_div, le_div_iff₀ (pow_pos k 2)]
  have e : (1+2*(4*u)/(3/32*(1-128/3*u)))*(1-128/3*u)^2 = 1-(128/3*u)^2 := by
    have h0 : (3:ℝ) - u*128 ≠ 0 := by linarith
    field_simp [h0]
    ring
  rw [e]
  exact sub_le_self _ (sq_nonneg _)

theorem path_mgf :
    1-(128/3:ℝ)*(3/3200) = 24/25 ∧
    (40:ℝ)/(3/3200) = 128000/3 ∧
    (25/24:ℝ)^8 < 2 := by norm_num

theorem path_step {b t : ℝ} (ht : 0 < t) (h : 65536*b ≤ t) :
    128000*b/(3*t) ≤ 125/192 := by
  apply (div_le_iff₀ (by positivity : 0 < 3*t)).mpr
  linarith

theorem path_series :
    (6/20:ℝ)*2 / (1-125/192) ≤ 2 := by norm_num

theorem cluster_mgf :
    1-(128/3:ℝ)*(1/4096+1/1024) = 91/96 ∧
    (96/91:ℝ)^8 < 2 ∧
    (122880:ℝ)*(96/91)^24/524288 ≤ 17/20 := by norm_num

theorem cluster_step {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t)
    (h : 524288*b ≤ t) :
    122880*(96/91)^24*b/t ≤ 17/20 := by
  have h1 := cluster_mgf.2.2
  have h2 := mul_le_mul_of_nonneg_right h1 hb
  apply (div_le_iff₀ ht).mpr
  linarith only [h,h2]

theorem cluster_series :
    (2:ℝ)+ 4*(17/20)/(1-17/20) ≤ 32 := by norm_num

theorem root_charge (n b : ℝ) :
    n*b ≤ (n+b)^2/4 := by
  nlinarith only [sq_nonneg (n-b)]

theorem norm_tail {t m x L : ℝ} (ht : 0 < t)
    (h : 2*x ≤ m) (hc : t*m/4096 ≤ L) :
    x ≤ 2048*L/t := by
  apply (le_div_iff₀ ht).mpr
  linarith only [hc, mul_le_mul_of_nonneg_left h ht.le]

/-- If the prefix has low cumulative cost the entire suffix test can
    start with a factor tending to one. -/
theorem product_lower {n : ℕ} (a : ℕ → ℝ)
    (h : ∀ j < n, 0 ≤ a j ∧ a j ≤ 1) :
    1 - ∑ j ∈ range n, a j ≤ ∏ j ∈ range n, (1-a j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self n)
    have e := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hz : 0 ≤ ∑ j ∈ range n, a j := by
      apply Finset.sum_nonneg
      exact fun j hj => (h j (Nat.lt_succ_of_lt (mem_range.mp hj))).1
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    nlinarith only [mul_nonneg hz hn.1,
      mul_le_mul_of_nonneg_right e (sub_nonneg.mpr hn.2)]

theorem prefix_variance {v w q L : ℝ} (hv : 0 ≤ v)
    (h : q*v ≤ w) (hp : 1-L/3 ≤ q) :
    v-w ≤ (L/3)*v := by
  linarith only [h, mul_le_mul_of_nonneg_right hp hv]

theorem total_square {ι : Type*} (s : Finset ι)
    (a z : ι → ℝ) :
    (∑ i ∈ s, a i*z i)^2 ≤ (∑ i ∈ s, (a i)^2) * ∑ i ∈ s, (z i)^2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s a z

/-- A coordinate with mean close to unit magnitude has small variance. -/
theorem budget_direction {y v d L : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v)
    (hd : 0 < d) (hL : y ≤ L) (h : y ≤ d*v) :
    y/(d*(3+v)) ≤ L/(3*d+L) := by
  have hL0 := le_trans hy hL
  apply (div_le_div_iff₀ (by positivity : 0 < d*(3+v))
    (by positivity : 0 < 3*d+L)).mpr
  linarith only [mul_le_mul_of_nonneg_left h hL0, mul_le_mul_of_nonneg_left hL hd.le]

/-- Tangent line for x/(c+x) with c = 3d. -/
theorem budget_tangent {x c a : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (ha : 0 ≤ a) :
    x/(c+x) ≤ a/(c+a) + c/(c+a)^2*(x-a) := by
  have h1 : 0 < c+x := by positivity
  have h2 : 0 < c+a := by positivity
  field_simp
  nlinarith only [mul_nonneg hc.le (sq_nonneg (x-a))]

theorem budget_average {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (hm : ∑ i ∈ s, p i*x i ≤ (∑ i ∈ s, p i)*a) :
    ∑ i ∈ s, p i*(x i/(c+x i)) ≤ (∑ i ∈ s, p i)*(a/(c+a)) := by
  have bound : ∑ i ∈ s, p i*(x i/(c+x i)) ≤
      ∑ i ∈ s, (p i*(a/(c+a)) + c/(c+a)^2*(p i*x i-p i*a)) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (budget_tangent (hx i hi) hc ha) (hp i hi)
    linarith only [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
     ← Finset.sum_mul, ← Finset.sum_mul] at bound
  linarith only [bound, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ c/(c+a)^2 by positivity)
    (sub_nonpos.mpr hm)]

theorem improved_factor {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    Real.exp (-(x/c)) ≤ 1 - x/(c+x) := by
  have he := Real.add_one_le_exp (x/c)
  rw [Real.exp_neg, ← one_div]
  have he' : 1 + x/c ≤ Real.exp (x/c) := by linarith
  calc
    _ ≤ 1/(1+x/c) := one_div_le_one_div_of_le (by positivity) he'
    _ = _ := by
      field_simp
      ring

theorem new_threshold (s t : ℝ) :
    -((6-s)*t)/3 = -(2*t)+(s/3)*t := by ring

/-- The flip kills an observable with odd parity under the involution. -/
theorem odd_average {ι : Type*} [Fintype ι] (flip : Equiv.Perm ι)
    (mass val : ι → ℝ) (hp : ∀ i, mass (flip i) = mass i)
    (hv : ∀ i, val (flip i) = -val i) :
    ∑ i, mass i * val i = 0 := by
  have eq := Equiv.sum_comp flip (fun i => mass i * val i)
  simp only [hp, hv, mul_neg, Finset.sum_neg_distrib] at eq
  linarith only [eq]

theorem outside_density {j t d n m : ℝ} (hd : 4*m < d) (hm : 0 ≤ m)
    (ht : 0 ≤ t) (hn : n ≤ t) (hj : j = t*d) :
    t ≤ (j-3*m*n)/(d-4*m) := by
  rw [le_div_iff₀ (sub_pos.mpr hd)]
  nlinarith only [hj, mul_nonneg hm (sub_nonneg.mpr hn), mul_nonneg hm ht]

theorem face_reliable {s q : ℝ} (hs : |1-s| ≤ 3/10) (hq : |q-s| ≤ 21/100) :
    0 < q := by
  linarith only [(abs_le.mp hs).2,(abs_le.mp hq).1]

theorem minor_side {m k l : ℝ} (h : m ≤ l^2) (hl : 0 ≤ l) (hk : l ≤ k) :
    m ≤ k^2 := le_trans h (pow_le_pow_left₀ hl hk 2)

theorem cycle_half {errors length : ℝ} (h : length-errors ≤ errors) :
    length/2 ≤ errors := by linarith

theorem decoder_loss {x miss cost : ℝ} (h : 1-2*miss-cost ≤ x) :
    1-x^2 ≤ 4*miss+2*cost := by
  nlinarith only [h,sq_nonneg (1-x)]

theorem good_count {p m u v a : ℝ} (hu : 0 ≤ a) (hm : a ≤ m)
    (hp : 0 ≤ p) (hcs : m^2 ≤ p*v) (h : v ≤ u) (hpos : 0 < u) :
    a^2/u ≤ p := by
  rw [div_le_iff₀ hpos]
  exact le_trans (pow_le_pow_left₀ hu hm 2)
     (le_trans hcs (mul_le_mul_of_nonneg_left h hp))

theorem patch_factor : ((1:ℝ)-1/2)*(4+132)/4 = 17 := by norm_num

/-- The covariance left after conditioning on a parity is measured
    with the larger of the two variance denominators. -/
theorem conditional_cost {w y b d : ℝ} (hy : 0 ≤ y) (hd : 0 < d)
    (h : w^2 ≤ y*b) (hb : b ≤ d) : w^2/d ≤ y :=
  (div_le_iff₀ hd).mpr (le_trans h (mul_le_mul_of_nonneg_left hb hy))

theorem telescoping_factor {q l : ℝ} (hq : 0 < q) (hl : 0 ≤ l) (hu : l ≤ 1/13) :
    (q/(1-l))^2*l/q ≤ 13/12*(q/(1-l)-q) := by
  have h : 0 < 1-l := by linarith
  have e : (q/(1-l))^2*l/q = (q/(1-l)-q)/(1-l) := by
    field_simp
    ring
  have h1 : 0 ≤ q/(1-l)-q := by
    rw [sub_nonneg, le_div_iff₀ h]
    nlinarith only [mul_nonneg hq.le hl]
  rw [e, div_le_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_left hu h1]

theorem weighted_recursion {q p x y l h c : ℝ} (hp : 0 ≤ p)
    (hq : q = p*(1-l)) (ht : x-y ≤ l*x+2*c+h) :
    q*x ≤ p*y + 2*p*c + p*h := by
  rw [hq]
  linarith only [mul_le_mul_of_nonneg_left ht hp]

theorem stop_cost {r s v h e t : ℝ} (hr : 0 ≤ s) (he : 0 ≤ e)
    (ht : 0 ≤ t) (h1 : h = r-s) (h2 : v ≤ t ∨ v ≤ s + 12*e) :
    v+h ≤ r+t+12*e := by
  rcases h2 with h2 | h2 <;> linarith

theorem absorb_mixed {x f w : ℝ} (hx : 0 ≤ x) (hw : w^2 ≤ 13/12*f*x)
    (hb : f ≤ x + 2*w) : f ≤ 25/4*x := by
  by_contra! hf
  have h1 : 0 < f- x := by linarith
  have h2 : (f-x)^2 ≤ (2*w)^2 := pow_le_pow_left₀ h1.le (by linarith) 2
  have h3 := sq_nonneg (f-25/4*x)
  have h4 := mul_nonneg (sub_nonneg.mpr hf.le) hx
  nlinarith only [h2, hw, h3, h4, sq_pos_of_pos (sub_pos.mpr hf), sq_nonneg x]

end UnifiedTheory.Audit.WilsonProbeTails
