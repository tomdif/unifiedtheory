import Mathlib.Tactic

/-! Curvature test for positive mixtures of the directional exchange in §39.
The polynomials use the central cubic and curvature calibrations. -/
namespace KFTripletExchangeCurvature
open Polynomial

/-- Plane angular-to-radial ratio for the three bond orbits. -/
noncomputable def bondRatio (u : ℝ) : ℝ :=
  ((2/21)*(2*u)^2 + (8/105)*4*(1/2)*(2*u+1/2)^2
    + (9/140)*4*(1/3)*(2*u+2/3)^2)/8/(2/63)

theorem mixed_bond_curvature {ι : Type*} [Fintype ι] (w u : ι → ℝ)
    (norm : ∑ i, w i = 1) (centered : ∑ i, w i*(u i+4/7) = 0) :
    ∑ i, w i*bondRatio (u i) = 57/70 + 21/4 * ∑ i, w i*(u i+4/7)^2 := by
  have identity (i : ι) : w i*bondRatio (u i) =
      (57/70)*w i - (39/10)*(w i*(u i+4/7)) + (21/4)*(w i*(u i+4/7)^2) := by
    unfold bondRatio
    ring
  simp_rw [identity]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, norm, centered]
  ring

def p {A : Type*} [CommRing A] (k : A) : A :=
  18*k^3-750*k^2+500*k+1875

def q {A : Type*} [CommRing A] (k : A) : A :=
  36*k^5-2400*k^4+21100*k^3-78750*k^2+10625*k+93750

/-- First integral for the circumference in proper radial distance, with common denominators cleared. -/
def numerator {A : Type*} [CommRing A] (k x : A) : A :=
  let v := 1+x
  let a := (1-k)*v^2+k
  let b := 75*(1-k)*v^2+k*(75+(100+6*k)*x)
  let u := (1-x)*b+x*v*(150*(1-k)*v+k*(100+6*k))
  25*u^2-a*b*(1875*v^2+6*k^2*x*b)

theorem curvature_expansion {A : Type*} [CommRing A] (k x : A) :
    ∃ t : A, numerator k x = x^2*(-100*k*p k) + x^3*(-6*k*q k) + x^4*t := by
  refine ⟨12*k*(k-1)*(36*k^5-600*k^4+5200*k^3-33750*k^2+56250*k+46875)
    + x*6*k*(k-1)*(36*k^5-2400*k^4+21100*k^3-91875*k^2+86250*k+31250)
    - x^2*900*k^2*(k-1)^2*(6*k^2-125*k+225) + x^3*33750*k^2*(k-1)^3, ?_⟩
  unfold numerator p q
  ring

theorem no_common_root (k : ℝ) (hp : p k = 0) (hq : q k = 0) : False := by
  have cert : (9713412*k^4-563064600*k^3+147183700*k^2+22739017500*k-148907475625)
      * (-4*p k) + (-9713412*k^2+320229300*k+3163733000)*(-2*q k)
      = 523606129687500 := by unfold p q; ring
  rw [hp,hq] at cert
  norm_num at cert

theorem calibrated_exchange_fails_third_jet (k : ℝ) (hk : k ≠ 0) :
    ¬ ((X : ℝ[X])^4 ∣ numerator (C k) X) := by
  rintro ⟨f,hf⟩
  obtain ⟨t,ht⟩ := curvature_expansion (C k) X
  have hpmap : p (C k) = C (p k) := by simp [p, C_ofNat]
  have hqmap : q (C k) = C (q k) := by simp [q, C_ofNat]
  rw [hpmap,hqmap] at ht
  have h := ht.symm.trans hf
  have h2 := congrArg (fun z : ℝ[X] => z.coeff 2) h
  have h3 := congrArg (fun z : ℝ[X] => z.coeff 3) h
  norm_num [coeff_X_pow_mul', ← map_mul] at h2 h3
  exact no_common_root k (by rcases h2 with h | h <;> simp_all)
    (by rcases h3 with h | h <;> simp_all)

end KFTripletExchangeCurvature

#print axioms KFTripletExchangeCurvature.mixed_bond_curvature
#print axioms KFTripletExchangeCurvature.calibrated_exchange_fails_third_jet
