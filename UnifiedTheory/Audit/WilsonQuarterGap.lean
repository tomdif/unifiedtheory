/-
Scalar implications in WILSON_SECTOR_SECANT.md and WILSON_QUARTER_GAP.md.
No hypothesis about the Wilson dynamics is discharged here. In particular
the angular theorem, holomorphic extension, Herglotz representation,
pressure estimates, and the all-sector gap test are analytic inputs.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonQuarterGap

/-- The lower of the two angular inequalities suffices.
The first complex number stands for the cotangent. -/
theorem sign_product (p q a b : ℝ)
    (h : -(q * a) ≤ p * b) :
    0 ≤ (((⟨p,q⟩ : ℂ) * (⟨a,b⟩ : ℂ))).im := by
  simp only [Complex.mul_im]
  linarith

/-- Each point of the positive measure on the omitted half-line
    contributes a nonnegative increasing derivative. -/
theorem kernel_order (x y t : ℝ) (hxy : x ≤ y) (hyt : y < t) :
    0 ≤ 1 / (t-x)^2 ∧ 1 / (t-x)^2 ≤ 1 / (t-y)^2 := by
  constructor
  · positivity
  · exact one_div_le_one_div_of_le (sq_pos_of_pos (sub_pos.mpr hyt))
      (by nlinarith)

/-- Convexity of one Herglotz kernel on the negative interval. -/
theorem kernel_secant {x y z t : ℝ}
    (hxy : x ≤ y) (hyz : y ≤ z) (hzt : z < t) :
    (1/(t-y)-1/(t-x)) * (z-y) ≤ (1/(t-z)-1/(t-y)) * (y-x) := by
  have hx : 0 < t-x := by linarith
  have hy : 0 < t-y := by linarith
  have hz : 0 < t-z := by linarith
  field_simp
  nlinarith [mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz))
    (sub_nonneg.mpr (hxy.trans hyz))]

/-- J(v) = -((v/S)^2+(S/v)^2). -/
def J (S v : ℝ) := -((v/S)^2+(S/v)^2)

theorem J_difference {S v w : ℝ} (hs : 0 < S) (hv : 0 < v) (hw : 0 < w) :
    J S w - J S v =
      (S^2/v^2-S^2/w^2)*(1-v^2*w^2/S^4) := by
  unfold J
  field_simp
  ring

theorem J_increase {S v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) (hw : w ≤ S) :
    J S v ≤ J S w := by
  have hw' := hv.trans_le hvw
  have hs := hw'.trans_le hw
  rw [← sub_nonneg, J_difference hs hv hw']
  apply mul_nonneg
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg S)
      (by positivity) (by nlinarith))
  · rw [sub_nonneg, div_le_one (by positivity : 0 < S^4)]
    calc
      v^2*w^2 ≤ S^2*S^2 := by gcongr; exact hvw.trans hw
      _ = S^4 := by ring

/-- The exact inverse of Phi is only needed through these bounds. -/
theorem inverse_bounds {d x v : ℝ}
    (hd : 0 < d) (hdx : d ≤ x) (hv : 0 ≤ v)
    (heq : x = v + Real.sqrt (d*v)) : x/4 ≤ v ∧ v ≤ x := by
  have hp := Real.sqrt_nonneg (d*v)
  have hs := Real.sq_sqrt (mul_nonneg hd.le hv)
  have hx := hd.trans_le hdx
  constructor
  · by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right hdx hv, mul_lt_mul_of_pos_left h hx,
      sq_nonneg (Real.sqrt (d*v)-x/2)]
  · linarith

/-- Separation of the two long inverse images. -/
theorem inverse_spacing {d R y z : ℝ}
    (hd : 0 < d) (hy : d/4 ≤ y) (hz : d/4 ≤ z)
    (hey : R = y + Real.sqrt (d*y))
    (hez : 2*R = z + Real.sqrt (d*z)) :
    R/2 ≤ z-y := by
  have h1 : d/2 ≤ Real.sqrt (d*y) := by
    rw [Real.le_sqrt (by positivity) (by nlinarith)]
    nlinarith
  have h2 : d/2 ≤ Real.sqrt (d*z) := by
    rw [Real.le_sqrt (by positivity) (by nlinarith)]
    nlinarith
  by_contra! h
  have hp : Real.sqrt (d*z) - Real.sqrt (d*y) > R/2 := by linarith
  have h3 := mul_lt_mul_of_pos_right hp (by linarith : 0 < d)
  have h4 := mul_le_mul_of_nonneg_left (show d ≤ Real.sqrt (d*z)+Real.sqrt (d*y)
    by linarith) (by linarith : 0 ≤ Real.sqrt (d*z) - Real.sqrt (d*y))
  nlinarith [Real.sq_sqrt (show 0 ≤ d*y by nlinarith),
    Real.sq_sqrt (show 0 ≤ d*z by nlinarith),
    mul_lt_mul_of_pos_left h hd]

theorem J_short {R d x y : ℝ} (hd : 0 < d) (hr : 0 < R)
    (hx : d/4 ≤ x) (hxy : x ≤ y) :
    J (8*R) y - J (8*R) x ≤ 1024*R^2/d^2 := by
  have hx' : 0 < x := by linarith
  have hy' := hx'.trans_le hxy
  unfold J
  have l : (x/(8*R))^2 ≤ (y/(8*R))^2 := by gcongr
  have m : (8*R/x)^2 ≤ (8*R/(d/4))^2 := by gcongr
  have n : (8*R/(d/4))^2 = 1024*R^2/d^2 := by field_simp; ring
  nlinarith [sq_nonneg (8*R/y)]

theorem J_long {R y z : ℝ} (hr : 0 < R) (hy : 0 < y)
    (hy' : y ≤ R) (hz : z ≤ 2*R) (hyz : R/2 ≤ z-y) :
    1 ≤ J (8*R) z - J (8*R) y := by
  have hz' : 0 < z := by linarith
  have hrat : 3/2 ≤ z/y := by
    rw [le_div_iff₀ hy]; linarith
  have hq : 4 ≤ 8*R/z := by
    rw [le_div_iff₀ hz']; linarith
  have hq' : 0 ≤ z/(8*R) := by positivity
  have hk : z/(8*R) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have ht : 3/2 * (8*R/z) ≤ 8*R/y := calc
    _ ≤ z/y * (8*R/z) := mul_le_mul_of_nonneg_right hrat (by positivity)
    _ = _ := by field_simp
  unfold J
  have ht' := mul_self_le_mul_self (by positivity : 0 ≤ 3/2 * (8*R/z)) ht
  nlinarith [sq_nonneg (y/(8*R)), sq_nonneg (8*R/z - 4)]

theorem sector_secant {d R u v w g h k : ℝ}
    (hd : 0 < d) (dr : d ≤ R) (hx : d/4 ≤ u)
    (huv : u ≤ v) (hv : v ≤ R) (hw : w ≤ 2*R) (hvw : R/2 ≤ w-v)
    (hg : g ≤ h) (hh : h ≤ k)
    (hconv : (h-g)*(J (8*R) w - J (8*R) v) ≤
             (k-h)*(J (8*R) v - J (8*R) u)) :
    (h-g)*d^2 ≤ 1024*R^2*(k-h) := by
  have hr := hd.trans_le dr
  have hp : 0 < v := by linarith
  have h1 := J_short hd hr hx huv
  have h2 := J_long hr hp hv hw hvw
  have h3 : h-g ≤ (k-h)*(1024*R^2/d^2) := calc
    _ ≤ _ := le_mul_of_one_le_right (sub_nonneg.mpr hg) h2
    _ ≤ _ := hconv
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hh)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < d^2)] at h3
  linarith


/-- The price of the inverse change of coordinate remains quadratic. -/
theorem deformation_height {d x w r : ℝ} (hd : 0 ≤ d)
    (hr : r ≤ 2*w) (hx : d*w/2 ≤ x^2) : d*r/4 ≤ x^2 := by
  nlinarith

/-- Testing x = eps/(2M) in the maximum. -/
theorem transition_floor {M eps value peak : ℝ}
    (hm : 0 < M) (hv : eps - M*(eps/(2*M)) ≤ value)
    (hp : (eps/(2*M))^2 * value ≤ peak) :
    eps^3 ≤ 8*M^2*peak := by
  have hk : M*(eps/(2*M)) = eps/2 := by field_simp
  have h : (eps/(2*M))^2 * (eps/2) ≤ peak :=
    (mul_le_mul_of_nonneg_left (by linarith : eps/2 ≤ value)
      (sq_nonneg _)).trans hp
  field_simp at h
  nlinarith

/-- The exact comparison used in (8) when H drops by a fixed factor. -/
theorem relative_to_peak {R a C hr hhalf peak err : ℝ}
    (hC : 0 ≤ C) (hs : hr ≤ C*hhalf+err) (hh : (R/2)^2*hhalf ≤ peak)
    (hc : 4*C*peak ≤ a*peak/2) (he : R^2*err ≤ a*peak/2) :
    R^2*hr ≤ a*peak := by
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg R),
    mul_le_mul_of_nonneg_left hh hC]

/-- Transition exclusion with an abstract coefficient in the derivative
    comparison. B collects the fixed powers of the large numerical radius. -/
theorem transition_ceiling {peak B M A C tail : ℝ}
    (ha : 0 < A) (h : peak ≤ C*(M*B/A^2 + tail))
    (ht : 2*C*tail ≤ peak) : A^2*peak ≤ 2*C*M*B := by
  have hx : peak ≤ 2*C*(M*B/A^2) := by linarith
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < A^2)] at hx
  linarith

theorem cubic_transition {A M peak eps K : ℝ}
    (h1 : eps^3 ≤ 8*M^2*peak) (h2 : A^2*peak ≤ K*M) :
    eps^3*A^2 ≤ 8*K*M^3 := by
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg A),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg M)]

/-- Put q = Q^(1/3). The threshold P ≤ c Q^(8/3) has no fractional powers
    in this parametrization. -/
theorem normalized_budget {P M c q : ℝ}
    (hq : 0 < q) (hp : P ≤ c*q^8) (hm : M ≤ 1+16*P/(q^3)^2) :
    M ≤ 1+16*c*q^2 := by
  refine hm.trans (add_le_add_right ?_ _)
  rw [div_le_iff₀ (by positivity : 0 < (q^3)^2)]
  linarith

theorem impossible_transition {C M q c : ℝ}
    (hC : 0 < C) (hq : 0 < q) (he : (q^3/8)^2 ≤ C*M^3)
    (hm : M ≤ 1+16*c*q^2) (ht : C*(q⁻¹^2 + 16*c)^3 < 1/64) :
    False := by
  have hl : M^3 ≤ (1+16*c*q^2)^3 := by
    exact (Odd.strictMono_pow (by decide : Odd 3)).monotone hm
  have hx := he.trans (mul_le_mul_of_nonneg_left hl hC.le)
  have hy : (q⁻¹^2+16*c)*q^2 = 1+16*c*q^2 := by field_simp
  rw [← hy, mul_pow] at hx
  nlinarith [mul_lt_mul_of_pos_right ht (show 0 < (q^2)^3 by positivity)]

/-- r = l^4, Q = a^3 l^3. The reference trace bound P ≤ C r^2 uses
    the same constant at all sufficiently large r. -/
theorem quarter_scale {P C a l c : ℝ}
    (hp : P ≤ C*(l^4)^2) (hc : C ≤ c*a^8) :
    P ≤ c*(a*l)^8 := by
  rw [mul_pow, ← mul_assoc]
  rw [← pow_mul] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right hc (show 0 ≤ l^8 by positivity))

theorem quarter_input {l a gap : ℝ} (hl : 0 < l)
    (h : a^3 / l ≤ gap) : (a*l)^3 ≤ l^4*gap := by
  rw [div_le_iff₀ hl] at h
  nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg hl.le 3)]

end UnifiedTheory.Audit.WilsonQuarterGap
