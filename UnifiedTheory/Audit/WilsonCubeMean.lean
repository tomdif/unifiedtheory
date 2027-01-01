/-
  The entropy, pressure, and finite sum implications of WILSON_CUBE_MEAN.md.
  Includes algebra of the two radial identities in WILSON_STRIP_RESPONSE.md.
  The Wilson transfer, analytic pressure and interval bounds are inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonCubeMean
open Real Finset

theorem product_affinity {p v : ℝ} (hv' : v ≤ 1)
    (ha : 1-v ≤ √p) (hp : 0 ≤ p) :
    1-p ≤ 2*v-v^2 := by
  nlinarith only [sq_sqrt hp, pow_le_pow_left₀ (sub_nonneg.mpr hv') ha 2]

theorem vacuum_entropy {p : ℝ} (hp : 0 < p) : -(p * log p) ≤ 1-p := by
  have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) hp.le
  rw [mul_sub, mul_inv_cancel₀ hp.ne'] at h
  linarith

/-- The tangent to log is applied to each positive square root of an excited weight. -/
theorem entropy_term (Q r : ℝ) (hr : 0 < r) :
    -(r^2 * log (r^2)) ≤ (Q+2*log 160-2)*r^2 + exp (-Q/2)*r/80 := by
  have k := Real.log_le_sub_one_of_pos (show 0 < exp (-Q/2) / (160*r) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by norm_num) hr.ne'] at k
  have h := mul_le_mul_of_nonneg_right k (sq_nonneg r)
  rw [sub_mul, sub_mul, show exp (-Q/2)/(160*r)*r^2 = exp (-Q/2)*r/160 by field_simp] at h
  rw [Real.log_pow]
  norm_num
  linarith

theorem root_budget (Q e R : ℝ) (he : 0 ≤ e) (hq : 0 ≤ Q)
    (h : 1-e+R ≤ exp (Q/2)) : exp (-Q/2)*R ≤ e+Q/2 := by
  have a := mul_le_mul_of_nonneg_left h (exp_pos (-Q/2)).le
  rw [← exp_add, show -Q/2+Q/2 = 0 by ring, exp_zero] at a
  have b := exp_le_one_iff.mpr (show -Q/2 ≤ 0 by linarith)
  linarith only [a, add_one_le_exp (-Q/2), mul_le_mul_of_nonneg_right b he]

theorem entropy_bound {ι : Type*} (s : Finset ι) (r : ι → ℝ) (p Q e : ℝ)
    (hr : ∀ i ∈ s, 0 < r i) (hp : 0 < p) (hq : 0 ≤ Q)
    (he : (∑ i ∈ s, (r i)^2) = e) (he' : e = 1-p)
    (h : p+(∑ i ∈ s, r i) ≤ exp (Q/2))
    (hl : log 160 ≤ 5.078) :
    -(p*log p)+(∑ i ∈ s, -((r i)^2 * log ((r i)^2))) ≤
      9.17*e+Q/160+e*Q := by
  have he0 : 0 ≤ e := he ▸ sum_nonneg (fun i _ => sq_nonneg (r i))
  have a := sum_le_sum (fun i hi => entropy_term Q (r i) (hr i hi))
  simp only [sum_add_distrib, ← mul_sum, div_eq_mul_inv, ← sum_mul, he] at a
  have b := root_budget Q e (∑ i ∈ s, r i) he0 hq (by linarith)
  rw [← div_eq_mul_inv (-Q) 2, ← div_eq_mul_inv] at a
  linarith only [a, b, vacuum_entropy hp, he', he0, mul_le_mul_of_nonneg_right hl he0]

theorem log_lower (x : ℝ) (hx : 0 ≤ x) : 2*x/(2+x) ≤ log (1+x) := by
  let f := fun t : ℝ => log (1+t) - 2*t/(2+t)
  have deriv (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f (1/(1+t)-4/(2+t)^2) t := by
    have hi := hasDerivAt_id' t
    convert (((hi.const_add 1).log (by dsimp; positivity)).sub
      ((hi.const_mul 2).div (hi.const_add 2) (by dsimp; positivity))) using 1
    field_simp
    ring
  have h : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht => (deriv t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (deriv t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' := (interior_subset ht).1
    rw [(deriv t ht').deriv]
    field_simp
    nlinarith [sq_nonneg t]
  have a := h (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simp only [f, add_zero, Real.log_one, mul_zero, zero_div, sub_zero] at a
  linarith

/-- x = sqrt e. This supporting line is used only if the transfer test fails. -/
theorem pressure_line (x : ℝ) (hx : 0 < x) :
    0.57 - 151*x^2 ≤ 2*0.00764/(x+0.00382)-4*x^2 := by
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (x-0.0348)) hx.le,
    sq_nonneg (x-0.0348), hx]

theorem failed_clock (x u a : ℝ) (hx : 0 < x) (hx' : x^2 < 1)
    (hu : 0 ≤ u) (ha : 0.0388 ≤ a)
    (h : a^3 * (1-x^2) ≤ u^2*x^2) :
    (1-x^2)*(1+0.00764/x) ≤ (1-x^2)+√(1-x^2)*u := by
  have h0 : 0 ≤ 1-x^2 := by linarith
  have h1 : (0.00764:ℝ)^2 ≤ a^3 := by
    exact le_trans (by norm_num : (0.00764:ℝ)^2 ≤ 0.0388^3)
      (pow_le_pow_left₀ (by norm_num) ha 3)
  have c := (mul_le_mul_of_nonneg_right h1 h0).trans h
  rw [mul_add, mul_one, ← mul_div_assoc, add_le_add_iff_left]
  apply (div_le_iff₀ hx).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt h0]
  nlinarith only [mul_le_mul_of_nonneg_left c h0]

theorem pressure_bound (x Q : ℝ) (hx : 0 < x) (hq : 0 ≤ Q)
    (h : (1-x^2)*(1+0.00764/x) ≤ exp (Q/2)) :
    0.57-151*x^2 ≤ Q := by
  by_cases hs : x^2 ≤ 1/2
  · have hp : 0 < 1-x^2 := by linarith
    have k := log_le_log (show 0 < (1-x^2)*(1+0.00764/x) by positivity) h
    rw [log_mul hp.ne' (by positivity), log_exp] at k
    have b : -2*x^2 ≤ log (1-x^2) := by
      apply le_trans _ (one_sub_inv_le_log_of_pos hp)
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg x)]
    have u := log_lower (0.00764/x) (by positivity)
    rw [show 2*(0.00764/x)/(2+0.00764/x) = 0.00764/(x+0.00382) by
      field_simp
      ring] at u
    have c := pressure_line x hx
    rw [mul_div_assoc] at c
    linarith only [k, b, u, c]
  · linarith

theorem entropy_vs_pressure (H Q : ℝ) (h : H ≤ Q) (hQ : 0 ≤ Q) :
    4*(Q+H) ≤ 8*Q ∧ 0 ≤ 8*Q := by constructor <;> linarith

theorem window_weight (z : ℝ) (hz : 0.757 ≤ z) :
    0.202 ≤ (57*z-32)/55 := by linarith

theorem window_bound (B Q I : ℝ) (hi : 0 ≤ I)
    (hb : 0.202*I ≤ B) (hq : Q ≤ 64*I) :
    1.006*Q ≤ 320*B := by linarith

/-- The boundary term is kept when the old part of the pressure drops in one cell. -/
theorem cell (h B C H Q J : ℝ) (hh : 0 ≤ h) (hs : h ≤ 0.001)
    (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (hg : C ≤ (1-0.399*h)*B + h*(1.006*H+0.0056*Q)
      - 0.04*0.9996*h*Q + (64*0.04*h-0.202*0.9996)*J) :
    C-B ≤ h*(1.006*H-0.034*Q-0.399*B) := by
  linarith only [hg, mul_nonneg hh hq, mul_le_mul_of_nonneg_right hs hj, hj]

theorem drift (H Q e B : ℝ) (he : 0 ≤ e) (hb : 0 ≤ B)
    (hw : 1.006*Q ≤ 320*B) (hp : 0.57-151*e ≤ Q)
    (hc : H ≤ 9.17*e+Q/160+e*Q) :
    1.006*H-0.034*Q-0.399*B ≤ (B+0.042)*(320*e-0.375) := by
  linarith only [he, hb, hc, hp, mul_le_mul_of_nonneg_left hw he]

theorem log_increment (a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : b-a ≤ a*t) : log b-log a ≤ t := by
  rw [← Real.log_div hb.ne' ha.ne']
  refine (log_le_sub_one_of_pos (div_pos hb ha)).trans ?_
  field_simp
  linarith

theorem log_cell (h B C H Q e : ℝ)
    (hh : 0 ≤ h) (he : 0 ≤ e) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hw : 1.006*Q ≤ 320*B) (hp : 0.57-151*e ≤ Q)
    (hH : H ≤ 9.17*e+Q/160+e*Q)
    (hC : C-B ≤ h*(1.006*H-0.034*Q-0.399*B)) :
    log (C+0.042)-log (B+0.042) ≤ h*(320*e-0.375) := by
  apply log_increment _ _ _ (by positivity) (by positivity)
  linarith only [hC, mul_le_mul_of_nonneg_left (drift H Q e B he hb hw hp hH) hh]

theorem clipped_drift (H Q I B : ℝ)
    (hb : 0 ≤ B) (hq : 0.19337 ≤ Q) (hi : 0 ≤ I)
    (hw : 1.006*Q ≤ 320*B) (h : H ≤ Q) (hI : H ≤ I) :
    1.006*H-0.034*Q-0.399*B ≤ (B+0.0175)*(min 320 (57.5*I)-0.375) := by
  rcases le_total 320 (57.5*I) with k|k
  · rw [min_eq_left k]
    linarith
  · rw [min_eq_right k]
    linarith only [hb, hq, hi, hI, mul_nonneg hb hi]

theorem finite_budget (n : ℕ) (b : ℝ) (B h u : ℕ → ℝ)
    (hb : 0 < b) (hn : 0 ≤ B n)
    (hcell : ∀ i < n, log (B (i+1)+b)-log (B i+b) ≤ h i*(u i-0.375)) :
    0.375*(∑ i ∈ range n, h i) ≤
      log (B 0+b)-log b+∑ i ∈ range n, h i*u i := by
  have he := sum_le_sum (s := range n) (fun i hi => hcell i (mem_range.mp hi))
  have k := sum_range_sub (fun i => log (B i+b)) n
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at he k
  linarith only [he, k, Real.log_le_log hb (show b ≤ B n+b by linarith)]

theorem tv_budget (n : ℕ) (B h v : ℕ → ℝ)
    (hn : 0 ≤ B n)
    (hcell : ∀ i < n, log (B (i+1)+0.042)-log (B i+0.042) ≤
      h i*(640*v i-0.375)) :
    (3/5120)*(∑ i ∈ range n, h i) ≤
      (log (B 0+0.042)-log 0.042)/640+∑ i ∈ range n, h i*v i := by
  have g := finite_budget n 0.042 B h (fun i => 640*v i) (by norm_num) hn hcell
  have a (i : ℕ) : h i * (640 * v i) = 640 * (h i * v i) := by ring
  simp only [a, ← mul_sum] at g
  linarith

theorem sign_to_probability (e a S t Q : ℝ) (hs : S ≤ 0.0003)
    (hs0 : 0 ≤ S) (ha : a ≤ 1.6) (hf : e ≤ a*S+t*Q) :
    e ≤ 0.00048+t*Q := by
  linarith only [mul_le_mul_of_nonneg_right ha hs0, hf, hs]

theorem sign_to_entropy (e Q H t A : ℝ)
    (hA : 1 ≤ A) (ht : 0 ≤ t) (ht' : t*A ≤ 0.001)
    (hq : 0 ≤ Q) (hu : Q ≤ 15*A)
    (he : e ≤ 0.00048+t*Q) (hp : 0.57-151*e ≤ Q)
    (hh : H ≤ 9.17*e+Q/160+e*Q) :
    0.43 ≤ Q ∧ H ≤ 0.042*Q := by
  have a : t ≤ 0.001 := by
    linarith only [mul_le_mul_of_nonneg_left hA ht, ht']
  have b : e ≤ 0.00048+0.001*Q := by
    linarith only [he, mul_le_mul_of_nonneg_right a hq]
  have c : e ≤ 0.016 := by
    linarith only [he, ht', mul_le_mul_of_nonneg_left hu ht]
  have d : 0.43 ≤ Q := by linarith only [b, hp]
  exact ⟨d, by linarith only [b, d, hh, mul_le_mul_of_nonneg_right c hq]⟩

theorem sign_cell (M Q H H' : ℝ) (hm : 0 ≤ M)
    (hq : Q ≤ 15*M) (hs : H ≤ 0.042*Q)
    (hg : H' ≤ 1.012*(H+0.011*Q)) : H' ≤ 0.81*M := by
  linarith

theorem sign_terminal (Q M : ℝ) (hu : Q ≤ 15*M) (hl : 0.43 ≤ Q)
    (hm : 15*M < 0.43) : False := by linarith

theorem heat_exponent (r y d : ℝ) (hr : 0 < r) (hy : 0 < y)
    (hd : y/2 ≤ d) :
    -(48/y)*d + 2*r*(48/y)^2*(y^2/(512*r)) ≤ -15 := by
  field_simp
  linarith

theorem event_cost (err v h : ℝ) (he : err ≤ 0.00025)
    (hv : v ≤ 0.000046) (hh : h ≤ 0.000002) :
    err+v+h ≤ 0.0003 := by linarith

theorem grid_mean (D S C L J : ℝ) (h : 0 ≤ D) (hj : 0 ≤ J)
    (h1 : D ≤ 0.001)
    (upper : S ≤ C+11*D*(16*S+15*J))
    (lower : 0.19337*L ≤ 15*(S+J)) :
    (1-176*D)*0.19337*L ≤ 15*(C+J) := by
  have hp : 0 ≤ 1-176*D := by linarith
  linarith only [upper, mul_le_mul_of_nonneg_left lower hp, mul_nonneg h hj]


/-- The chain rule for an array of joint entropies of two prefixes. -/
theorem prefix_rectangle (n m : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ range n, ∑ j ∈ range m,
      ((F (i+1) j - F i j) - (F (i+1) (j+1) - F i (j+1)))) =
        F n 0 + F 0 m - F 0 0 - F n m := by
  have row (i : ℕ) : (∑ j ∈ range m,
      ((F (i+1) j - F i j) - (F (i+1) (j+1) - F i (j+1)))) =
      (F (i+1) 0 - F i 0) - (F (i+1) m - F i m) := by
    have k := sum_range_sub (fun j => F (i+1) j - F i j) m
    simp only [sum_sub_distrib] at k ⊢
    linarith only [k]
  simp only [row]
  rw [sum_sub_distrib, sum_range_sub (fun i => F i 0), sum_range_sub (fun i => F i m)]
  ring

/-- One coordinate of the second derivative of b²/a. -/
theorem score_hessian (a b da db dda ddb : ℝ) (ha : 0 < a) :
    2*(db^2+b*ddb)/a - 4*b*db*da/a^2 + 2*b^2*da^2/a^3 - b^2*dda/a^2 =
    (2*b/a)*ddb - (b^2/a^2)*dda + 2*a*(db/a-b*da/a^2)^2 := by
  field_simp
  ring

theorem score_trace {ι : Type*} (s : Finset ι) (a b : ℝ) (ha : 0 < a)
    (dda ddb c : ι → ℝ) (ha' : ∑ i ∈ s, dda i = a) (hb' : ∑ i ∈ s, ddb i = b) :
    (∑ i ∈ s, ((2*b/a)*ddb i - (b^2/a^2)*dda i + 2*a*(c i)^2)) - b^2/a =
      2*a*∑ i ∈ s, (c i)^2 := by
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ha', hb']
  field_simp
  ring

theorem projection_variance {ι : Type*} (s : Finset ι) (p f : ι → ℝ) (m : ℝ)
    (hp : ∑ i ∈ s, p i = 1) (hf : ∑ i ∈ s, p i * f i = m) :
    (∑ i ∈ s, p i*(f i-m)^2) = (∑ i ∈ s, p i*(f i)^2) - m^2 := by
  have k (i : ι) : p i*(f i-m)^2 = p i*(f i)^2-2*m*(p i*f i)+m^2*p i := by ring
  simp only [k, sum_add_distrib, sum_sub_distrib, ← mul_sum, hf, hp]
  ring

theorem covariance_replacement (x y d : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hd : |x-y| ≤ d) :
    |x^2-y^2| ≤ 2*d := by
  rw [sq_sub_sq, abs_mul]
  have k : |x+y| ≤ 2 := (abs_add_le x y).trans (by linarith)
  calc
    _ ≤ 2*d := mul_le_mul k hd (abs_nonneg _) (by norm_num)

theorem response_constant (K k J : ℝ) (hK : 0 ≤ K)
    (h : 2*K ≤ k) (hJ : 0 ≤ J) :
    2*K^2*J ≤ (k^2/2)*J := by
  apply mul_le_mul_of_nonneg_right _ hJ
  linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2*K) h 2]


/-- Combine the pair KL lower bound and the grouped cut inequality. -/
theorem pair_bonus (r H I Y D : ℝ) (hr : 0 < r)
    (h : (r/2-1)*H ≤ D-r/2*I) (hk : D+Y ≤ r*I) :
    ((r-2)*H+2*Y)/r ≤ I := by
  apply (div_le_iff₀ hr).mpr
  linarith only [h,hk]

/-- Pass from scalar costs on individual eigenvalues to the normalized sum. -/
theorem sum_scalar_costs {ι : Type*} (s : Finset ι) (p a b c : ι → ℝ)
    (t m u B H Y Q A T : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hu : 0 ≤ m+u-t)
    (ha : ∑ i ∈ s, p i*a i ≤ A) (hb : ∑ i ∈ s, p i*b i ≤ Y)
    (hc : ∑ i ∈ s, p i*c i ≤ B) (hq : 2*A-Y ≤ Q) (hh : Y+B ≤ H)
    (hk : ∀ i ∈ s, T ≤ 2*t*a i+(m+u-t)*b i+m*c i) :
    T ≤ m*H + u*Y + t*Q := by
  have aux (i : ι) (hi : i ∈ s) :
      p i*T ≤ 2*t*(p i*a i)+(m+u-t)*(p i*b i)+m*(p i*c i) := by
    linarith only [mul_le_mul_of_nonneg_left (hk i hi) (hp i hi)]
  have k := sum_le_sum aux
  rw [← sum_mul, hp1, one_mul, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum] at k
  linarith only [k, mul_le_mul_of_nonneg_left ha ht, mul_le_mul_of_nonneg_left hb hu,
    mul_le_mul_of_nonneg_left hc hm, mul_le_mul_of_nonneg_left hq ht,
    mul_le_mul_of_nonneg_left hh hm]

theorem grid_pressure (d S J C Q : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 0.001)
    (h : S ≤ C + 11*d*(16*S+15*J)) (hq : Q ≤ (15+64*d)*(S+J))
    (hj : 0 ≤ J) : (1-176*d)*Q ≤ (15+64*d)*(C+J) := by
  have a : 0 ≤ 1-176*d := by linarith
  have b : S*(1-176*d)+J*(1-176*d) ≤ C+J := by
    linarith only [h, mul_nonneg hd hj]
  linarith only [mul_le_mul_of_nonneg_left hq a,
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 15+64*d)]

theorem quarter_total (H Y Q I T J d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 0.001)
    (hy : 0 ≤ Y) (hm : H+Y ≤ 2*I)
    (h : 0.0223*T ≤ 0.325*H+Y+0.045*Q)
    (hq : (1-176*d)*Q ≤ (15+64*d)*(H+J)) :
    (1-176*d)*0.0223*T ≤
      2*(0.325*(1-176*d)+0.045*(15+64*d))*I + 0.045*(15+64*d)*J := by
  have a : 0 ≤ 1-176*d := by linarith
  have b : 0 ≤ 0.325*(1-176*d)+0.045*(15+64*d) := by linarith
  linarith only [mul_le_mul_of_nonneg_left h a, hq, mul_le_mul_of_nonneg_left hm b,
    mul_nonneg hd hy]

end UnifiedTheory.Audit.WilsonCubeMean
