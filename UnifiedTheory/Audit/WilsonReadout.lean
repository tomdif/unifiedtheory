/-
Finite calculations for the Wilson inverse kernels, posterior switch,
polynomial readout and two spectral tests. The Wilson measure, conditional
estimates and analytic flow are not formalized here.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonReadout

theorem derivative_cancel (a b g h x y : ℝ) :
   (a + g*x + h*y + b) + (a - g*x - h*y + b) = 2*(a+b) := by ring

theorem pair_range {A B l m u v w z t : ℝ}
    (ha : A = l+m+u + (l-m+v)) (hb : B = l+t+w + (l-t+z))
    {δ : ℝ} (hu : |u| ≤ δ) (hv : |v| ≤ δ)
    (hw : |w| ≤ δ) (hz : |z| ≤ δ) : |A-B| ≤ 4*δ := by
  rw [abs_le] at hu hv hw hz ⊢
  constructor <;> linarith

theorem channel_swap (a b x y : ℝ) :
    (a*x)*(b*y) = (a*y)*(b*x) := by ring

theorem active_split {h l : ℝ} (a : 0 ≤ l) (b : l ≤ h) :
    0 ≤ h-l ∧ l+(h-l)=h ∧ 0 ≤ h := by
  constructor
  · linarith
  exact ⟨by ring, a.trans b⟩

/-- The activation probability times the original pair factor. -/
theorem activation_mass {h l u : ℝ} (h0 : 0 < h)
    (defn : u = 1-l/h) : h*u = h-l := by
  rw [defn, mul_sub, mul_one, mul_div_cancel₀ _ h0.ne']

theorem weight_under_switch {a b a' b' l : ℝ}
    (hs : a*b = a'*b') : a*b-l = a'*b'-l := by rw [hs]

/-- A weight-preserving permutation with a failure set, for arbitrary
real tests whose pointwise discrepancy is dominated by a budget. -/
theorem exchange_bound {ι : Type*} [Fintype ι] (e : ι ≃ ι)
    (w f g b : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pres : ∀ i, w (e i) = w i)
    (good : ∀ i, |f (e i) - g i| ≤ b i) :
    |(∑ i, w i * f i) - (∑ i, w i * g i)| ≤ ∑ i, w i * b i := by
  have h : (∑ i, w i * f i) = ∑ i, w i * f (e i) := by
    calc
      _ = ∑ i, w (e i) * f (e i) := (Equiv.sum_comp e (fun i => w i * f i)).symm
      _ = _ := by simp_rw [pres]
  rw [h, ← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (good i) (hw i)

theorem posterior_chain {a b c d x y z : ℝ}
    (h : |a-b| ≤ x) (j : |b-c| ≤ y) (k : |c-d| ≤ z) :
    |a-d| ≤ x+y+z := by
  rw [abs_le] at h j k ⊢
  constructor <;> linarith

theorem paid_path {up down paid height : ℕ}
    (h : height + down = up) (hp : 4*paid ≤ height) :
    up + down ≤ 4*(up-paid) := by omega

theorem budget_strict {z w : ℕ} (h : z + 1 ≤ w) : z+1 < w+1 := by omega

theorem unequal_columns {g t s : ℕ} (h : g ≤ t) (hs : t ≤ s) :
    g ≤ s ∧ s ≤ s+g ∧ s+g ≤ s+t ∧
    g+(s-g)+g+(t-g)=s+t := by omega

theorem capped_conditional {q f g cap err : ℝ}
    (hq : 0 ≤ q) (hc : q ≤ cap) (hg : 0 ≤ g)
    (h : f-err ≤ g) : q*max (f-err) 0 ≤ cap*g := by
  have hm : max (f-err) 0 ≤ g := max_le h hg
  exact (mul_le_mul_of_nonneg_left hm hq).trans
        (mul_le_mul_of_nonneg_right hc hg)

/-- The additive inverse error is paid only once, outside the likelihood ratio. -/
theorem positive_part_first {n a f b d loss e : ℝ}
    (h : f ≤ b+e) (h0 : 0 < n) (h1 : n*(b-d) ≤ a)
    (h2 : a ≤ n*loss) : f ≤ loss+d+e := by
  have h3 := le_of_mul_le_mul_left (h1.trans h2) h0
  linarith

theorem trace_ratio {z w : ℝ} (h : 0 < w) (hw : w ≤ z) :
    z ≤ z^2/w := by
  apply (le_div_iff₀ h).mpr
  nlinarith [mul_le_mul_of_nonneg_left hw (le_trans h.le hw)]

theorem indexed_projector {ι : Type*} (s : Finset ι) (c v : ι → ℝ)
    (h : ∑ i ∈ s, c i ^ 2 = 1) :
    (∑ i ∈ s, c i * v i)^2 ≤ ∑ i ∈ s, v i^2 := by
  simpa only [h, one_mul] using sum_mul_sq_le_sq_mul_sq s c v

theorem quadratic_test {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i*b i)^2 ≤ (∑ i ∈ s, a i^2)*(∑ i ∈ s, b i^2) :=
  sum_mul_sq_le_sq_mul_sq s a b

theorem support_profile {w p z : ℝ} (hw : w ≤ 1/2)
    (h1 : p ≤ 1) (h : z ≤ w+p*(1-w)) :
    z ≤ (1+p)/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hw)]

theorem overlap_norm {d v a e : ℝ} (h : d ≤ v+a)
    (he : a ≤ e*d) : (1-e)*d ≤ v := by nlinarith

theorem spectral_sandwich {a b d e t : ℝ}
    (ht : 0 ≤ t) (h : (1-e)^2*t ≤ a) (h' : a-b ≤ d)
    (hd : d ≤ e*t) : (1-3*e)*t ≤ b := by
  nlinarith only [h, h', hd, mul_nonneg (sq_nonneg e) ht]

theorem window_margin {a s r : ℕ} (ha : 2*a ≤ 5*r) (hs : 12*r ≤ s) :
    16*r+8*a ≤ 3*s := by omega

theorem fourth_root_loss {x y e : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (h : x-y ≤ e) (he : 0 ≤ e) :
    x^4-y^4 ≤ 4*e := by
  have ha : x^2 ≤ 1 := by nlinarith
  have hb : y^2 ≤ 1 := by nlinarith
  have hc : x^3+x^2*y+x*y^2+y^3 ≤ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hx' (sq_nonneg x),
      mul_le_mul_of_nonneg_left hy' (sq_nonneg y),
      mul_le_mul_of_nonneg_left hy' (sq_nonneg x),
      mul_le_mul_of_nonneg_left hx' (sq_nonneg y)]
  have h0 : 0 ≤ x^3+x^2*y+x*y^2+y^3 := by positivity
  calc
    _ = (x-y)*(x^3+x^2*y+x*y^2+y^3) := by ring
    _ ≤ e*(x^3+x^2*y+x*y^2+y^3) := mul_le_mul_of_nonneg_right h h0
    _ ≤ e*4 := mul_le_mul_of_nonneg_left hc he
    _ = _ := by ring

theorem purity_cutoff {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : x-y ≤ 1/1000) (p : 945/1000 ≤ x^4) :
    94/100 ≤ y^4 := by
  linarith [fourth_root_loss hx hx' hy hy' h (by norm_num)]

theorem tv_cutoff : (94:ℝ)/100 < (1-1/100-5/1000)^4 := by norm_num

end UnifiedTheory.Audit.WilsonReadout
