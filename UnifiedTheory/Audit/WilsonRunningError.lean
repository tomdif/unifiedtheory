/-
Finite comparison in WILSON_SYM27_RUNNING_ERROR.md, sections 2 and 4-5.
Analytic estimates on coefficients, norms, projection, and the actual
conditional measures are external hypotheses.
-/
import UnifiedTheory.Audit.WilsonSmoothFlow

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonRunningError

/-- The bounded determinant endpoints cancel in the compensated parameter. -/
theorem compensate {b b' u v κ C e : ℝ}
    (h : b' = b - κ + 2*u - 2*v + e) :
    (b + 2*u + C) - (b' + 2*v + C) = κ - e := by linarith

/-- For q = P-1 this gives the relative gain in x^(-q). -/
theorem reciprocal_tangent {x y σ : ℝ} (hy : 0 < y) (hs : 0 ≤ σ)
    (h : y + σ ≤ x) (q : ℕ) :
    (1 + (q:ℝ) * (σ / x)) * (1 / x)^q ≤ (1 / y)^q := by
  have hx : 0 < x := by linarith
  have hbase : 1 + σ / x ≤ x / y := by
    have h1 := div_le_div_of_nonneg_left hs hy (show y ≤ x by linarith)
    have h2 : 1 + σ / y ≤ x / y := by
      field_simp
      linarith
    linarith
  have hsx : 0 ≤ σ/x := by positivity
  have hb := (one_add_mul_le_pow (show -2 ≤ σ/x by linarith) q).trans
    (pow_le_pow_left₀ (by positivity) hbase q)
  apply (mul_le_mul_of_nonneg_right hb (show 0 ≤ (1/x)^q by positivity)).trans
  rw [← mul_pow, show x/y * (1/x) = 1/y by field_simp]

theorem gain {x y σ C : ℝ} {q : ℕ} (hy : 0 < y) (hs : 0 ≤ σ)
    (h : y + σ ≤ x) (horder : C + 2 ≤ (q:ℝ)*σ) :
    (1 + (C+2) * (1/x)) * (1/x)^q ≤ (1/y)^q := by
  have hx : 0 < x := by linarith
  apply le_trans _ (reciprocal_tangent hy hs h q)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show (q : ℝ)*(σ/x) = (q:ℝ)*σ*(1/x) by ring]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right horder (by positivity))

/-- Coupling of the stable error into the flux drift, with the
higher-order constants paid by smallness at the stopping scale. -/
theorem flux_step {p g p' w w' u C D E K L : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hc : 0 ≤ C) (hd : 0 ≤ D) (hk : 0 ≤ K)
    (hsmall : D*L+E ≤ 2*K)
    (hp : p ≤ K*w) (hg : g ≤ L*w) (hcmp : (1+(C+2)*u)*w ≤ w')
    (hstep : p' ≤ (1+C*u)*p+D*u*g+E*u*w) :
    p' ≤ K*w' := by
  have a := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+C*u by positivity)
  have b := mul_le_mul_of_nonneg_left hg (show 0 ≤ D*u by positivity)
  have c := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ u*w by positivity)
  have d := mul_le_mul_of_nonneg_left hcmp hk
  linarith

/-- A completed group has the contracting factor 1/2. A prefix uses
the larger fixed norm constant R. Both can use the last group boundary. -/
theorem stable_step {z z' g' w J L R a : ℝ} (hw : 0 ≤ w) (hR : 0 ≤ R)
    (hz : z ≤ J*w) (ha : a ≤ J/2*w) (hc : R*J + J/2 ≤ L)
    (hstep : z' ≤ z/2+a) (hpref : g' ≤ R*z+a) :
    z' ≤ J*w ∧ g' ≤ L*w := by
  constructor
  · linarith
  · linarith [mul_le_mul_of_nonneg_left hz hR, mul_le_mul_of_nonneg_right hc hw]

/-- Coupled comparison along a decreasing-parameter trajectory.
p is the flux norm, g the stable error at each step. z can equal the
group norm at completed boundaries and zero at other steps.
hblock states the finite-prefix estimates after bounding all earlier
fluxes by K times the current weight. -/
theorem running {n : ℕ} {p g z w u : ℕ → ℝ} {C D E K J L R : ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hk : 0 ≤ K) (hj : 0 ≤ J)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (hsmall : D*L+E ≤ 2*K)
    (hpref : R*J+J/2 ≤ L)
    (hw : ∀ i ≤ n, 0 ≤ w i) (hmono : Monotone w)
    (hu : ∀ i < n, 0 ≤ u i) (hcmp : ∀ i < n, (1+(C+2)*u i)*w i ≤ w (i+1))
    (h0 : p 0 = 0 ∧ g 0 = 0 ∧ z 0 = 0)
    (hflux : ∀ i < n, p (i+1) ≤ (1+C*u i)*p i + D*u i*g i + E*u i*w i)
    (hblock : ∀ i < n, (∀ j ≤ i, p j ≤ K*w (i+1)) →
       ∃ k ≤ i, ∃ a ≤ J/2*w (i+1),
              z (i+1) ≤ z k/2+a ∧ g (i+1) ≤ R*z k+a) :
    ∀ i ≤ n, p i ≤ K*w i ∧ g i ≤ L*w i ∧ z i ≤ J*w i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero =>
      obtain ⟨hp,hg,hz⟩ := h0
      rw [hp,hg,hz]
      exact ⟨mul_nonneg hk (hw 0 hi),mul_nonneg hl (hw 0 hi),mul_nonneg hj (hw 0 hi)⟩
    | succ i =>
      have hlt : i < n := by omega
      obtain ⟨hp,hg,_⟩ := ih i (by omega) (by omega)
      have step := flux_step (hu i hlt) (hw i hlt.le) hc hd hk hsmall hp hg
        (hcmp i hlt) (hflux i hlt)
      obtain ⟨k,hk',a,ha,hz,hg'⟩ := hblock i hlt (fun j hj' =>
        (ih j (by omega) (by omega)).1.trans
          (mul_le_mul_of_nonneg_left (hmono (show j ≤ i+1 by omega)) hk))
      have h := (ih k (by omega) (by omega)).2.2.trans
        (mul_le_mul_of_nonneg_left (hmono (show k ≤ i+1 by omega)) hj)
      obtain ⟨zs,gs⟩ := stable_step (hw _ hi) hr h ha hpref hz hg'
      exact ⟨step,gs,zs⟩

/-- Summing the terminal power at most a times bounds a group source. -/
theorem source_sum {n : ℕ} (s : Finset ℕ) (f : ℕ → ℝ) (b d K : ℝ)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hk : 0 ≤ K)
    (hs : s.card ≤ n) (h : ∀ i ∈ s, f i ≤ d * (K+1)*b) :
    ∑ i ∈ s, f i ≤ (n:ℝ)*d*(K+1)*b := by
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  have a : (s.card:ℝ) ≤ (n:ℝ) := by exact_mod_cast hs
  linarith [mul_le_mul_of_nonneg_right a (show 0 ≤ d*(K+1)*b by positivity)]

/-- Small strong-norm bootstrap after setting A=u^10. -/
theorem strong_norm {u c : ℝ} (hc : 0 ≤ c) (h : 2*c ≤ u) (h1 : 1 ≤ u) :
    c*u^9 + c ≤ u^10 := by
  have hp := one_le_pow₀ h1 (n := 9)
  have a := mul_le_mul_of_nonneg_right h (show 0 ≤ u^9 by linarith)
  have b := mul_le_mul_of_nonneg_left hp hc
  rw [show u^10 = u^9*u by ring]
  linarith

end UnifiedTheory.Audit.WilsonRunningError
