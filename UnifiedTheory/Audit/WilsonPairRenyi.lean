/-
  The one-edge Rényi estimate, WILSON_PAIR_RENYI.md.
  Four-edge compression, analytic strip implication, and scalar comparisons.
-/
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonPairRenyi
open Finset

theorem four_factor (a b c d : ℝ) :
    4*(a*b*c*d) ≤ a^4+b^4+c^4+d^4 := by
  nlinarith only [sq_nonneg (a*b-c*d), sq_nonneg (a^2-b^2), sq_nonneg (c^2-d^2)]

theorem cycle_to_edge {ι : Type*} (s : Finset ι) (w a b c d : ι → ℝ) (I : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : (∑ i ∈ s, w i*a i^4) ≤ I) (hb : (∑ i ∈ s, w i*b i^4) ≤ I)
    (hc : (∑ i ∈ s, w i*c i^4) ≤ I) (hd : (∑ i ∈ s, w i*d i^4) ≤ I) :
    (∑ i ∈ s, w i*(a i*b i*c i*d i)) ≤ I := by
  have k (i : ι) (hi : i ∈ s) :
      4*(w i*(a i*b i*c i*d i)) ≤ w i*a i^4+w i*b i^4+w i*c i^4+w i*d i^4 := by
    linarith only [mul_le_mul_of_nonneg_left (four_factor (a i) (b i) (c i) (d i)) (hw i hi)]
  have m := sum_le_sum k
  simp only [← mul_sum, sum_add_distrib] at m
  linarith

theorem cubic_young (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3*x^2*y ≤ 2*x^3+y^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ 2*x+y by positivity)]

theorem cubic_holder {ι : Type*} (s : Finset ι) (w x y : ι → ℝ) (I M C : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hI : (∑ i ∈ s, w i*(x i^2*y i)) = I)
    (hM : (∑ i ∈ s, w i*x i^3) = M) (hC : (∑ i ∈ s, w i*y i^3) = C)
    (h : 0 < M) : I^3 ≤ M^2*C := by
  have h0 : 0 ≤ I := by
    rw [← hI]
    exact sum_nonneg fun i hi => mul_nonneg (hw i hi) (mul_nonneg (sq_nonneg _) (hy i hi))
  have a (i : ι) (hi : i ∈ s) :
      (3*I^2*M)*(w i*(x i^2*y i)) ≤ 2*I^3*(w i*x i^3) + M^3*(w i*y i^3) := by
    have u := cubic_young (I*x i) (M*y i) (mul_nonneg h0 (hx i hi))
      (mul_nonneg h.le (hy i hi))
    linarith only [mul_le_mul_of_nonneg_left u (hw i hi)]
  have k := sum_le_sum a
  simp only [sum_add_distrib, ← mul_sum, hI, hM, hC] at k
  apply le_of_mul_le_mul_left _ h
  linarith only [k]

theorem mean_square {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : (∑ i ∈ s, w i) = 1) :
    (∑ i ∈ s, w i*v i)^2 ≤ ∑ i ∈ s, w i*(v i)^2 := by
  let m := ∑ i ∈ s, w i*v i
  have h (i : ι) (hi : i ∈ s) : 2*m*(w i*v i) ≤ w i*(v i)^2 + m^2*w i := by
    nlinarith only [mul_nonneg (hw i hi) (sq_nonneg (m-v i))]
  have k := sum_le_sum h
  simp only [sum_add_distrib, ← mul_sum, ht] at k
  dsimp [m] at k
  linarith

theorem fourth_cycle {ι : Type*} (s : Finset ι) (w : ι → ℝ) (L : ι → ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : (∑ i ∈ s, w i) = 1) :
    (∑ i ∈ s, w i*(∑ j ∈ s, w j * L i j))^4 ≤
    ∑ j ∈ s, w j*(∑ k ∈ s, w k*(∑ i ∈ s, w i*(L i j*L i k))^2) := by
  let M := fun j k => ∑ i ∈ s, w i*(L i j*L i k)
  have h := mean_square s w (fun i => ∑ j ∈ s, w j*L i j) hw ht
  have e : (∑ i ∈ s, w i*(∑ j ∈ s, w j*L i j)^2) =
      ∑ j ∈ s, w j*(∑ k ∈ s, w k*M j k) := by
    simp only [sq, sum_mul_sum]
    simp only [M, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  rw [e] at h
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h 2).trans
  apply (mean_square s w (fun j => ∑ k ∈ s, w k*M j k) hw ht).trans
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (mean_square s w (M j) hw ht) (hw j hj)

theorem likelihood_compression (J I C M : ℝ) (hJ : 0 < J)
    (h : J ≤ I) (k : I^3 ≤ M^2*C) (l : C^4 ≤ J) : J^11 ≤ M^8 := by
  have a := (pow_le_pow_left₀ hJ.le h 3).trans k
  have b := pow_le_pow_left₀ (by positivity) a 4
  apply le_of_mul_le_mul_right _ hJ
  linarith only [b, mul_le_mul_of_nonneg_left l (show 0 ≤ M^8 by positivity)]

open Set Complex.HadamardThreeLines in
theorem strip_lemma (F : ℂ → ℂ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : DiffContOnCl ℂ F (verticalStrip 0 1))
    (hb : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1))
    (hl : ∀ z ∈ Complex.re ⁻¹' {0}, ‖F z‖ ≤ 1)
    (hr : ∀ z ∈ Complex.re ⁻¹' {1}, ‖F z‖ ≤ 1) :
    ‖F t‖ ≤ 1 := by
  have hz : (t : ℂ) ∈ verticalClosedStrip 0 1 := ⟨ht, ht'⟩
  have a := norm_le_interp_of_mem_verticalClosedStrip₀₁' F hz hd hb hl hr
  simpa using a

theorem strip_exponents (r t : ℝ) (hr : 2 < r) (ht : 0 < t) (ht' : t < 1) :
    let p := r/(r-t)
    let c := 1-2*t/r
    let k := 1+(1-2/r)*t
    0 < c ∧ c < 1 ∧ p*(1+c)/2 = 1 ∧
    (1-c)/2+c/r = k/r ∧ r*(p-1) = p*t ∧
    (1-c)/(2*r)+c/r = 1/(r*p) := by
  have h : 0 < r := by linarith
  have d : 0 < r-t := by linarith
  dsimp
  have ha : 0 < 2*t/r := by positivity
  have hb : 2*t/r < 1 := (div_lt_one h).mpr (by linarith)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem pair_moment_cost (T J M : ℝ) (hT : 0 < T)
    (h : T^14 ≤ J^11) (k : J^11 ≤ M^8) :
    (7/6)*Real.log T ≤ (2/3)*Real.log M := by
  have a := Real.log_le_log (show 0 < T^14 by positivity) (h.trans k)
  rw [Real.log_pow, Real.log_pow] at a
  norm_num at a
  linarith

theorem residual_exponents (q r : ℝ) (hq : 2 < q) (hr : q < r) :
    let a := (r-q)/((r-1)*(q-1))
    let e := (r-q)/(q-1)
    0 ≤ a ∧ a ≤ 1 ∧ a+(1-a)*q = (q-1)*r/(r-1) ∧
    a*(r-1)/r = e/r ∧ (1-a)*(r-1)/r - (q-1)/q = -e/(r*q) := by
  have u : 0 < q := by linarith
  have v : 0 < r := by linarith
  have b : 0 < r-1 := by linarith
  have d : 0 < q-1 := by linarith
  dsimp
  refine ⟨div_nonneg (by linarith) (by positivity), ?_, ?_, ?_, ?_⟩
  · apply (div_le_one (by positivity)).mpr
    nlinarith
  all_goals field_simp <;> ring

theorem concrete_orders :
    (1:ℝ)+(1-2/4)*(1/3) = 7/6 ∧ 4/(7/6:ℝ) = 24/7 ∧
    ((4:ℝ)-24/7)/(24/7-1) = 4/17 ∧ 4/(4-(1/3):ℝ) = 12/11 := by norm_num

def binary (r x : ℝ) : ℝ := r*Real.log (1+x) - Real.log (1+x^r)

theorem binary_mono (r : ℝ) (hr : 1 ≤ r) : MonotoneOn (binary r) (Set.Icc 0 1) := by
  let d := fun x : ℝ => r*(1/(1+x)) - (r*x^(r-1))/(1+x^r)
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : HasDerivAt (binary r) (d x) x := by
    have h : 0 ≤ x := hx.1
    have a := (hasDerivAt_id' x).const_add (1:ℝ)
    have b := (Real.hasDerivAt_rpow_const (x := x) (Or.inr hr)).const_add (1:ℝ)
    exact ((a.log (by dsimp; positivity)).const_mul r).sub (b.log (by dsimp; positivity))
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  obtain ⟨h,k⟩ := (show x ∈ Set.Icc (0:ℝ) 1 from interior_subset hx)
  have f := Real.rpow_le_one h k (sub_nonneg.mpr hr)
  have e : x^(r-1)*x = x^r := by
    rw [← Real.rpow_add_one' h (show r-1+1 ≠ 0 by linarith), sub_add_cancel]
  dsimp only [d]
  apply sub_nonneg.mpr
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left f (show 0 ≤ r by linarith),
    congrArg (fun y : ℝ => r*y) e]

theorem binary_order (u r k : ℝ) (hu : 0 ≤ u) (hk : u ≤ 1) (h : k ≤ r) (ha : 1 ≤ k) :
    binary k u ≤ binary r u := by
  have a : u^r ≤ u^k := Real.rpow_le_rpow_of_exponent_ge' hu hk (by linarith) h
  have b := Real.log_le_log (show 0 < 1+u^r by positivity)
    (show 1+u^r ≤ 1+u^k by linarith)
  exact sub_le_sub (mul_le_mul_of_nonneg_right h
    (Real.log_nonneg (by linarith : 1 ≤ 1+u))) b

theorem merged_power {ι : Type*} (s : Finset ι) (x : ι → ℝ) (r : ℝ)
    (hr : 1 ≤ r) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i^r) ≤ (∑ i ∈ s, x i)^r := by
  let u := ∑ i ∈ s, x i
  have h : 0 ≤ u := sum_nonneg hx
  have e (y : ℝ) (hy : 0 ≤ y) : y^r = y^(r-1) * y := by
    rw [← Real.rpow_add_one' hy (show r-1+1 ≠ 0 by linarith), sub_add_cancel]
  calc
    _ ≤ ∑ i ∈ s, u^(r-1)*x i := by
      refine sum_le_sum fun i hi => ?_
      rw [e _ (hx i hi)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hx i hi) (single_le_sum hx hi) (by linarith)) (hx i hi)
    _ = _ := by rw [← mul_sum]; exact (e u h).symm

theorem binary_invert (u v w r : ℝ) (hu : 0 ≤ u) (hi : u ≤ 1) (hr : 1 ≤ r)
    (hw : 0 ≤ w) (hm : w ≤ v^r) (hd : w ≤ v)
    (h : r*Real.log (1+v)-Real.log (1+w) < binary r u) : v < u := by
  by_contra! hv
  rcases le_total v 1 with low|high
  · have m := binary_mono r hr ⟨hu,hi⟩ ⟨hu.trans hv,low⟩ hv
    unfold binary at m h
    linarith only [m,h,Real.log_le_log (show 0 < 1+w by positivity) (add_le_add_right hm 1)]
  · have m := binary_mono r hr ⟨hu,hi⟩ ⟨zero_le_one,le_rfl⟩ hi
    unfold binary at m h
    rw [Real.one_rpow] at m
    have a := Real.log_le_log (by norm_num : (0:ℝ) < 1+1)
      (show 1+1 ≤ 1+v by linarith)
    have b := Real.log_le_log (show (0:ℝ) < 1+w by positivity) (add_le_add_right hd 1)
    linarith only [h,m,b,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hr)]

theorem spatial_exchange (r a b A B X Y u v t w : ℝ)
    (first : r*A ≤ (3/2)*B) (second : X = Y)
    (nA : A = Real.log (1+v)+a) (nX : X = Real.log (1+w)+r*a)
    (nB : B = Real.log (1+u)+b) (nY : Y = Real.log (1+t)+(3/2)*b)
    (ht : 0 ≤ t) :
    r*Real.log (1+v)-Real.log (1+w) ≤ (3/2)*Real.log (1+u) := by
  rw [nA,nB] at first
  linarith [Real.log_nonneg (by linarith : 1 ≤ 1+t)]

structure Spectral (r v t : ℝ) : Prop where
  earlier : 0 ≤ v
  later : 0 ≤ t
  merged : t ≤ v^r
  dec : t ≤ v

theorem first_clock {u w r v k : ℝ} (h : Spectral r v w)
    (hu : 0 ≤ u) (hi : u ≤ 1) (hk : 1 ≤ k) (hr : k ≤ r)
    (small : r*Real.log (1+v) - Real.log (1+w) < binary k u) :
    v < u := by
  exact binary_invert u v w r hu hi (hk.trans hr) h.later h.merged h.dec
    (small.trans_le (binary_order u r k hu hi hr hk))

theorem enlarge {u w r v k b y : ℝ} (h : Spectral r v w)
    (hu : 0 ≤ u) (hi : u ≤ 1) (hk : 1 ≤ k) (hr : k ≤ r)
    (hb : 0 ≤ b) (hold : b < y)
    (axis : r*Real.log (1+v) - Real.log (1+w) ≤ (3/2)*Real.log (1+b))
    (scalar : (3/2)*Real.log (1+y) < binary k u) :
    v < u := by
  have g := Real.log_le_log (show 0 < 1+b by positivity) (add_le_add_right hold.le 1)
  exact first_clock h hu hi hk hr (by linarith)

theorem quarter_ladder {r M : ℝ} (v w : ℕ → ℝ)
    (hr : 7/6 ≤ r) (h : ∀ j, j ≤ 3 → Spectral r (v j) (w j))
    (start : r*Real.log (1+v 0) - Real.log (1+w 0) ≤ (2/3)*Real.log M)
    (step : ∀ j, j < 3 → r*Real.log (1+v (j+1)) - Real.log (1+w (j+1)) ≤
      (3/2)*Real.log (1+v j))
    (m : 0 < M) (m' : M ≤ 1+3/800)
    (e₀ : (2/3)*Real.log (1+3/800) < binary (7/6) (320/100000))
    (e₁ : (3/2)*Real.log (1+320/100000) < binary (7/6) (658/100000))
    (e₂ : (3/2)*Real.log (1+658/100000) < binary (7/6) (1482/100000))
    (e₃ : (3/2)*Real.log (1+1482/100000) < binary (7/6) (3880/100000)) :
    v 3 < 3880/100000 := by
  have h₀ : v 0 < 320/100000 := first_clock (h 0 (by decide)) (by norm_num) (by norm_num)
    (by norm_num) hr (by linarith [Real.log_le_log m m'])
  have h₁ : v 1 < 658/100000 := enlarge (h 1 (by decide)) (by norm_num) (by norm_num) (by norm_num) hr
    (h 0 (by decide)).earlier h₀ (step 0 (by decide)) e₁
  have h₂ : v 2 < 1482/100000 := enlarge (h 2 (by decide)) (by norm_num) (by norm_num) (by norm_num) hr
    (h 1 (by decide)).earlier h₁ (step 1 (by decide)) e₂
  exact enlarge (h 3 (by decide)) (by norm_num) (by norm_num) (by norm_num) hr
    (h 2 (by decide)).earlier h₂ (step 2 (by decide)) e₃

theorem clock_rounding (n : ℕ) (h : 20412 ≤ n) :
    let k := (6*n+27)/28
    7*(4*k) ≥ 6*n ∧ 625*n ≥ 729*(4*k) ∧
    n < 6*k ∧ 7*(6*k) ≤ 9*n+42 := by
  dsimp
  omega

theorem residual_log (r A x : ℝ) (hr : 0 ≤ r) (ha : 1 ≤ A) (hx : 0 ≤ x) :
    r*Real.log (A+x) ≤ r*Real.log A+r*x := by
  have hp : 0 < A := by linarith
  have k := Real.log_le_sub_one_of_pos (show 0 < (A+x)/A by positivity)
  rw [Real.log_div (by positivity) hp.ne'] at k
  have w : (A+x)/A ≤ 1+x := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  linarith only [mul_le_mul_of_nonneg_left k hr, mul_le_mul_of_nonneg_left w hr]

theorem robust_threshold (a b : ℝ) (h : a ≤ 6/1000) (k : b ≤ 1/10000) :
    (1/3)*a+4*b < (2/3)*Real.log (1+3/800) := by
  have e := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1+3/800)⁻¹)
  rw [Real.log_inv] at e
  norm_num at e
  linarith

end UnifiedTheory.Audit.WilsonPairRenyi
