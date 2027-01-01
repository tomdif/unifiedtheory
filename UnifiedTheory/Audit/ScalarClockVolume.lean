/-
Supporting algebra for SCALAR_CLOCK_VOLUME.md. Geometry, the spectral
limit and the relation to the gravitational equations are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.ScalarClockVolume
open scoped BigOperators

section Operator
variable {R : Type*} [Ring R]

def br (a b : R) := a*b-b*a

theorem deriv_left (a b c : R) : br a (b*c) = br a b*c + b*br a c := by
  unfold br
  noncomm_ring

theorem deriv_right (a b c : R) : br (a*b) c = a*br b c + br a c*b := by
  unfold br
  noncomm_ring

/-- The signed double commutator on one spin, with i² = -1. -/
theorem spin_algebra (x y z i : R)
    (hi : i*i = -1) (hy : y*i = i*y) (ha : br x y = i*z) (hb : br y z = i*x) :
    br y (br x y) = -x := by
  have he : br y i = 0 := sub_eq_zero.mpr hy
  rw [ha,deriv_left,he,hb,← mul_assoc i i x,hi]
  simp

/-- Drop the overall coupling. The second spin commutes with the measured Y. -/
theorem spin_bond (x y u v : R) (hu : br u y = 0) (hv : br v y = 0)
    (hs : br y (br x y) = -x) :
    br y (br (-(x*u + y*v)) y) = x*u := by
  have hu' : br y u = 0 := sub_eq_zero.mpr (sub_eq_zero.mp hu).symm
  have h : br (-(x*u+y*v)) y = -(br x y * u) := by
    have heu := sub_eq_zero.mp hu
    have hev := sub_eq_zero.mp hv
    unfold br
    simp only [neg_mul,mul_neg,add_mul,mul_add,mul_assoc,heu,hev]
    noncomm_ring
  rw [h,show br y (-(br x y * u)) = -br y (br x y * u) by unfold br; noncomm_ring,
    deriv_left,hs,hu']
  simp

/-- Scalar double commutator, where [Q,P] = i is central. -/
theorem scalar_kinetic (q p i : R) (hi : i*i = -1)
    (hp : p*i = i*p) (hq : q*i = i*q) (h : br q p = i) :
    br q (br (p*p) q) = 1+1 := by
  have hh : br p q = -i := by rw [← h]; unfold br; noncomm_ring
  have hz : br q i = 0 := sub_eq_zero.mpr hq
  have hk : br (p*p) q = -(i*p+i*p) := by
    rw [deriv_right,hh,mul_neg,neg_mul,hp]
    rw [neg_add]
  rw [hk,show br q (-(i*p+i*p)) = -(br q (i*p) + br q (i*p)) by unfold br; noncomm_ring,
    deriv_left,hz,h,hi]
  simp
end Operator

/-- The ratio of the kick to the square of the symmetry response removes
a site gain. Here c is inverse susceptibility. -/
theorem gain_cancellation (c g : ℝ) (hg : g ≠ 0) : (g^2*c)/g^2 = c := by
  field_simp

theorem calibration {N V d χ : ℝ} (hn : 0 < N) (hv : 0 < V)
    (hd : d = N^3/V) (hc : χ = V/N) :
    d*χ = N^2 ∧ d*χ^2 = N*V ∧ d*V = N^3 := by
  rw [hd,hc]
  constructor
  · field_simp
  constructor <;> field_simp

theorem calibration_unique {d χ N V m u : ℝ}
    (hn : 0 < N) (hm : 0 < m) (hn1 : N^2 = d*χ) (hm1 : m^2 = d*χ)
    (hv : V = χ*N) (hu : u = χ*m) : N = m ∧ V = u := by
  have hf : (N-m)*(N+m) = 0 := by nlinarith
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by positivity))
  exact ⟨eq,by rw [hv,hu,eq]⟩

theorem screen_check {N V d : ℝ} (h : d*V = N^3) :
    d*V^4 = (N*V)^3 := by rw [mul_pow,← h]; ring

theorem mass_check {N V d : ℝ} (hd : 0 < d) (h : d*V = N^3) :
    N^4/d = N*V := by
  apply (div_eq_iff hd.ne').mpr
  linarith only [congrArg (fun a => N*a) h]

theorem local_scale_change (N V s : ℝ) (hn : 0 < N) (hv : 0 < V) (hs : 0 < s) :
    (s*N)^3/(s^3*V) = N^3/V ∧ (s^3*V)/(s*N) = s^2*(V/N) ∧
    (s*N)*(s^3*V) = s^4*(N*V) := by
  constructor
  · field_simp
  constructor
  · field_simp
  · ring

theorem finite_spin_ratio {x y k l : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hx : l ≤ x) (hx' : x ≤ 1) (hy : l^2 ≤ y) (hy' : y ≤ 1) :
    k*l^2 ≤ k*y/x^2 ∧ k*y/x^2 ≤ k/l^2 := by
  have hpx : 0 < x := hl.trans_le hx
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < x^2)).mpr
    have h1 : x^2 ≤ 1 := by nlinarith
    exact (mul_le_of_le_one_right (by positivity) h1).trans
      (mul_le_mul_of_nonneg_left hy hk.le)
  · apply (div_le_div_iff₀ (by positivity : 0 < x^2) (by positivity : 0 < l^2)).mpr
    calc
      _ ≤ k*l^2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hk.le hy') (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hx 2) hk.le

theorem overread (k : ℝ) : (k/2)/(1/8:ℝ)^2 = 32*k := by ring

section Mean
variable {ι : Type*} [Fintype ι]

/-- Pairwise orthogonal sign columns cancel all cross terms, including
operator-valued ones after taking any fixed matrix component. -/
theorem sign_average {α : Type*} [Fintype α] [DecidableEq ι]
    (s : α → ι → ℝ) (b : ι → ι → ℝ) (a : ℝ)
    (h : ∀ i j, (∑ p, s p i * s p j) = if i = j then a else 0) :
    (∑ p, ∑ i, ∑ j, s p i * s p j * b i j) = a * ∑ i, b i i := by
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,h]
  simp

/-- Trace cancellation of all unequal neighbor pairs after local rotations. -/
theorem neighbor_sum [DecidableEq ι] (u : ℝ) :
    (∑ i : ι, ∑ j : ι, if i = j then u else 0) = (Fintype.card ι : ℝ)*u := by
  simp

/-- The positive square is sufficient to extract degree times coupling. -/
theorem rotation_calibration {C R g k d u : ℝ}
    (hg : g ≠ 0) (hu : 0 < u)
    (hc : C = g^4*k^2*d*u^2) (hr : R = g^2*u) :
    d*C / R^2 = (d*k)^2 := by
  rw [hc,hr]
  field_simp

theorem constant_solution (L : ι → ι → ℝ) (hL : ∀ i, ∑ j, L i j = 0)
    (c : ℝ) (i : ι) : ∑ j, L i j*c = 0 := by
  rw [← Finset.sum_mul,hL,zero_mul]

/-- Diagonal entries of the rank-one projection are unchanged under
nonzero diagonal similarities. -/
theorem zero_mode_entry {r a m g : ℝ} (hg : g ≠ 0) (hm : 0 < m)
    (hr : r^2 = a) : g*(r*r/m)/g = a/m := by
  rw [← pow_two,hr]
  field_simp

theorem zero_mode_ratio {a b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    (a/m)/(b/m) = a/b := by field_simp

/-- For a filtered return, residual multipliers are nonnegative and
bounded by delta. Spectral weights include only nonzero modes. -/
theorem filter_bounds (w f : ι → ℝ) (p δ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ δ)
    (hs : ∑ i, w i = 1-p) :
    p ≤ p + ∑ i, w i*f i ∧ p + ∑ i, w i*f i ≤ p + (1-p)*δ := by
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hf i).1))
  · rw [← hs, Finset.sum_mul]
    exact add_le_add le_rfl (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hf i).2 (hw i)))

/-- Reweighting a massless node by a positive solution of the original
wave equation removes the extra onsite term. -/
theorem wave_reweighting (x xd xdd c cd u ud udd force : ℝ)
    (hu : cd*ud+c*udd+force=0) :
    u*(cd*(ud*x+u*xd)+c*(udd*x+2*ud*xd+u*xdd)) =
    (cd*u^2+2*c*u*ud)*xd+c*u^2*xdd-u*x*force := by
  linarith only [congrArg (fun v => u*x*v) hu]

theorem edge_reweighting (w u v x y : ℝ) :
    u*w*(u*x-v*y) - u*x*w*(u-v) = w*u*v*(x-y) := by ring
end Mean

/-- Symmetric first-order terms in a common radial projection cannot
persist if the time reading must be nonnegative on both sides. -/
theorem opposite_ray_bound (a r c f g : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hp : f ≤ r*a+c*r^2) (hm : g ≤ -r*a+c*r^2) :
    f ≤ 2*c*r^2 ∧ g ≤ 2*c*r^2 := by constructor <;> linarith

theorem cost_of_collapse {A χ c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (ha : 0 < A) (hi : A*χ = 1) (hx : χ ≤ c*r^2) :
    1/(c*r^2) ≤ A := by
  rw [div_le_iff₀ (by positivity : 0 < c*r^2)]
  exact hi.symm.le.trans (mul_le_mul_of_nonneg_left hx ha.le)

theorem scale_dressing {Z χ s : ℝ} (hs : 0 < s) :
    Z/s^2*(s^2*χ)=Z*χ := by field_simp

theorem bound_direction_gap {x y c : ℝ} (hx : x ≤ -c) (hy : 0 ≤ y) : c ≤ y-x :=
  by linarith

theorem clock_shell_fourth {a b k : ℝ} (ha : 0 ≤ a)
    (hb : 2*k^2*a ≤ b) : 4*k^4*a^2 ≤ b^2 := by
  have hp : 0 ≤ 2*k^2*a := by positivity
  linarith only [pow_le_pow_left₀ hp hb 2]

/-- Area of the two smallest principal axes multiplied out using ADM data.
Here l is the third (largest) eigenvalue of the spatial metric. -/
theorem adm_area {N V l χ b a : ℝ} (hn : 0 < N) (hl : 0 < l)
    (hc : χ = V/N) (hb : b = N*V/l) (ha : a^2*l = V^2) :
    a^2 = χ*b := by
  rw [hc,hb]
  field_simp
  nlinarith

/-- Each pair contributes at most the larger of the two available
Rayleigh bounds. The dimension argument producing those bounds is external. -/
theorem pair_area {a b c d e f D : ℝ}
    (ha : a^2 = c*e) (hb : b^2 = d*f) (hc : 0 < c) (hd : 0 < d)
    (h1 : c+d ≤ D) (h2 : e+f ≤ D) : a+b ≤ D := by
  have h : 2*a ≤ c+e := by
    apply le_of_mul_le_mul_left _ hc
    nlinarith [sq_nonneg (a-c)]
  have k : 2*b ≤ d+f := by
    apply le_of_mul_le_mul_left _ hd
    nlinarith [sq_nonneg (b-d)]
  linarith

/-- The two widest screen moments already cost at least the reciprocal
area, before including the narrow direction and the gradient energy. -/
theorem screen_area {a x y w : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (hm : a^2*x*y = 1) (hw : x+y+2 ≤ 4*w+6) :
    1 ≤ a*(2*w+2) := by
  have h : 2 ≤ a*(x+y) := by
    have hq : 4 ≤ (a*(x+y))^2 := by
      nlinarith only [sq_nonneg (a*x-a*y),hm]
    have : 0 < a*(x+y) := by positivity
    nlinarith
  nlinarith only [h,mul_le_mul_of_nonneg_left hw ha.le]

theorem screen_cutoff {a w D : ℝ} (ha : 0 < a) (hd : 0 < D)
    (h : 1 ≤ a*(2*w+2)) (hp : a ≤ D) : 1/(2*D)-1 ≤ w := by
  have hw : 0 < 2*w+2 := pos_of_mul_pos_right (by linarith : 0 < a*(2*w+2)) ha.le
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < 2*D)]
  nlinarith only [h,mul_le_mul_of_nonneg_right hp hw.le]

/-- Squared product of the gaps to the timelike eigenspace. The
volume squared equals c*v, where v is the density of four-volume. -/
theorem gap_product {a x y z c v : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hca : c ≤ a) (hv : 0 < v) (hd : v^2 = a*x*y*z) :
    8*(c*v) ≤ (a+x)*(a+y)*(a+z) := by
  have h (t : ℝ) : 4*a*t ≤ (a+t)^2 := by nlinarith [sq_nonneg (a-t)]
  have hxy := mul_le_mul (h x) (h y) (by positivity) (by positivity)
  have hxyz := mul_le_mul hxy (h z) (by positivity) (by positivity)
  have hs : (8*(a*v))^2 ≤ ((a+x)*(a+y)*(a+z))^2 := by
    rw [mul_pow 8,mul_pow a v,hd]
    nlinarith only [hxyz]
  have hp : 0 < (a+x)*(a+y)*(a+z) := by positivity
  have h0 : 0 < 8*(a*v) := by positivity
  have hv' : 8*(a*v) ≤ (a+x)*(a+y)*(a+z) := by nlinarith
  exact le_trans (by nlinarith) hv'

theorem relative_gap_scale {s c v : ℝ} (hs : 0 < s) (hc : 0 < c) (hv : 0 < v)
    (a x y z : ℝ) :
    ((s*a+s*x)*(s*a+s*y)*(s*a+s*z))/(8*((s*c)*(s^2*v))) =
    ((a+x)*(a+y)*(a+z))/(8*(c*v)) := by field_simp

theorem shell_constants (b : ℝ) :
    (2*3*4)^2 * (2*b) = 1152*b ∧ 4*(1152*b) = 4608*b := by
  constructor <;> ring

end UnifiedTheory.Audit.ScalarClockVolume
