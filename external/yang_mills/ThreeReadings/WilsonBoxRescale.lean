import WilsonBoxMark

/-!
Every pressure certificate gives a continuum of certificates. A
threshold proportional to exp(-2 R E) forces a mass strictly above E.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

theorem scaled_cap {t H U K : ℝ} (ht : 0 < t) (hs : t ≤ 1)
    (h : Safe H U) (hK : K ≤ H*t) : Safe K (U*t) ∧
    advance K (U*t) ≤ advance H U * t := by
  obtain ⟨hu,h1,hh,hc⟩ := h
  have hut := mul_le_of_le_one_right hu hs
  have ht' := mul_nonneg hu ht.le
  have hsq := pow_le_pow_left₀ ht' hut 2
  have hsq' : (U*t)^2 ≤ U^2*t := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg U)
  have hc' : K * (1+U*t+(U*t)^2) ≤ 2*(U*t) := by
    by_cases hk : 0 ≤ K
    · have hv := mul_le_mul hK (show 1+U*t+(U*t)^2 ≤ 1+U+U^2 by linarith only [hut,hsq])
        (by positivity) (hk.trans hK)
      linarith only [hv, mul_le_mul_of_nonneg_right hc ht.le]
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hk) (by positivity)).trans
        (by positivity)
  have hK' : K ≤ 1/2 := by linarith only [hK, mul_le_mul_of_nonneg_right hh ht.le, hs]
  refine ⟨⟨ht',hut.trans_lt h1,hK',hc'⟩,?_⟩
  unfold advance
  linarith only [hK,hsq']

def scaled (B : Row) (t : ℝ) (ht : 0 < t) (hs : t ≤ 1) : Row where
  size := B.size*t
  q := B.q*t
  pos := mul_pos B.pos ht
  small := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right B.small ht.le
  contracts := (mul_le_of_le_one_right (q_pos B).le hs).trans_lt B.contracts
  cert := by
    obtain ⟨u,v,w,x,h₀,h₁,h₂,h₃,h₄⟩ := B.cert
    obtain ⟨hu,h⟩ := scaled_cap ht hs h₀ le_rfl
    obtain ⟨hv,h'⟩ := scaled_cap ht hs h₁ h
    obtain ⟨hw,h''⟩ := scaled_cap ht hs h₂ h'
    obtain ⟨hx,_⟩ := scaled_cap ht hs h₃ h''
    refine ⟨u*t,v*t,w*t,x*t,hu,hv,hw,hx,?_⟩
    linarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg t)]

def shrink (E : ℝ) (R : ℕ) := Real.exp (-(2*(R:ℝ))*E)

theorem shrink_le {E : ℝ} (h : 0 ≤ E) (R : ℕ) : shrink E R ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) h)

theorem gain (B : Row) {E : ℝ} (h : 0 ≤ E) {R : ℕ} (hR : 0 < R) :
    mass (scaled B (shrink E R) (Real.exp_pos _) (shrink_le h R)) R =
      mass B R + E := by
  have hq := (q_pos B).ne'
  change -Real.log (B.q * Real.exp (-(2*(R:ℝ))*E)) / (2*(R:ℝ)) = _
  rw [Real.log_mul hq (Real.exp_pos _).ne', Real.log_exp]
  unfold mass
  field_simp
  ring

end UnifiedTheory.Clay.YangMills.WilsonBox
end
