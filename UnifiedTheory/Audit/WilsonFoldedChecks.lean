/-
   Clipped log-likelihood comparison for a finite weighted swap.
   The finite type can be the set of all triples.  The matrix and
   gauge applications and the Gaussian rounding are separate proofs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonFoldedChecks

def clip (m a : ℝ) := max (-1) (min 1 (Real.log a - m))

theorem clip_range (m a c : ℝ) (hc : 0 < c) (h : c ≤ a) :
    0 ≤ clip m a - clip m c ∧ clip m a - clip m c ≤ 2 ∧
    clip m a - clip m c ≤ Real.log a - Real.log c := by
  have hx := Real.log_le_log hc h
  unfold clip
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> first | linarith | constructor <;> linarith

theorem exp_clip (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 2) :
    1 ≤ (1-2*t/5)*Real.exp t := by
  have he := Real.quadratic_le_exp_of_nonneg ht
  have hp : 0 ≤ 1-2*t/5 := by linarith
  have hm := mul_le_mul_of_nonneg_left he hp
  have hq : 0 ≤ t * (2-t) * (2*t+3) := by
    have hh : 0 ≤ 2-t := by linarith
    positivity
  nlinarith

theorem drop_log (m a c : ℝ) (hc : 0 < c) (h : c ≤ a) :
    2/5 * a * (clip m a - clip m c) ≤ a-c := by
  obtain ⟨ht,hu,hv⟩ := clip_range m a c hc h
  have ha := hc.trans_le h
  have he := Real.exp_le_exp.mpr hv
  rw [Real.exp_sub (Real.log a) (Real.log c), Real.exp_log ha, Real.exp_log hc] at he
  have hp : 0 ≤ 1-2*(clip m a - clip m c)/5 := by linarith
  have hw := (exp_clip _ ht hu).trans (mul_le_mul_of_nonneg_left he hp)
  rw [← mul_div_assoc] at hw
  have := (le_div_iff₀ hc).mp hw
  nlinarith

theorem clip_square (m a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    2/5*a*(clip m a - clip m c)^2 ≤ (a-c)*(clip m a - clip m c) := by
  rcases le_total c a with h|h
  · have hd := (clip_range m a c hc h).1
    nlinarith [mul_le_mul_of_nonneg_right (drop_log m a c hc h) hd]
  · have hd := (clip_range m c a ha h).1
    have hs : 2/5*a*(clip m c - clip m a) ≤ 2/5*c*(clip m c - clip m a) :=
      mul_le_mul_of_nonneg_right (by linarith) hd
    nlinarith [mul_le_mul_of_nonneg_right (hs.trans (drop_log m c a ha h)) hd]

variable {ι : Type} [Fintype ι]

theorem swap_sum (σ : Equiv.Perm ι) (a b u : ι → ℝ)
    (hb : ∀ i, b (σ i) = b i) (hi : ∀ i, σ (σ i) = i) :
    ∑ i, b i * ((a i - a (σ i)) * (u i - u (σ i))) =
      2 * ∑ i, b i * a i * (u i - u (σ i)) := by
  let f (i : ι) := b i * a i * (u i - u (σ i))
  have he : (∑ i, f (σ i)) = ∑ i, f i := Equiv.sum_comp σ f
  calc
    _ = ∑ i, (f i + f (σ i)) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [f]
      rw [hi i, hb i]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, he, two_mul]

theorem finite_likelihood (σ : Equiv.Perm ι) (a b : ι → ℝ) (m δ : ℝ)
    (ha : ∀ i, 0 < a i) (hn : ∀ i, 0 ≤ b i)
    (hb : ∀ i, b (σ i) = b i) (hi : ∀ i, σ (σ i) = i)
    (h : ∑ i, b i * a i * (clip m (a i) - clip m (a (σ i))) ≤ 2*δ) :
    ∑ i, b i * a i * (clip m (a i) - clip m (a (σ i)))^2 ≤ 10*δ := by
  have he := swap_sum σ a b (fun i => clip m (a i)) hb hi
  have hp : (2/5 : ℝ) * (∑ i, b i * a i * (clip m (a i) - clip m (a (σ i)))^2)
      ≤ ∑ i, b i * ((a i - a (σ i)) * (clip m (a i) - clip m (a (σ i)))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [mul_le_mul_of_nonneg_left (clip_square m _ _ (ha i) (ha (σ i))) (hn i)]
  rw [he] at hp
  linarith

theorem hinge_square (a b c : ℝ) :
    (a-b)^2 ≤ 2*(a-c)^2+2*(b-c)^2 := by
  nlinarith [sq_nonneg (a+b-2*c)]

theorem shared_middle (δ p q v : ℝ) (ha : p ≤ 10*δ) (hb : q ≤ 10*δ)
    (h : 2*v ≤ 2*p+2*q) : v ≤ 20*δ := by linarith

theorem mean_square (δ D v w r t : ℝ)
    (hv : v ≤ 20*δ) (hw : w ≤ D+2*v)
    (hr : r = v+w) (ht : t ≤ 3*r) : t ≤ 3*D+180*δ := by linarith

theorem median_moment (u m v : ℝ) (h : m^2/2 ≤ v)
    (ht : u = v+m^2) : u ≤ 3*v := by linarith

theorem transition_rows (u a b δ D r : ℝ) (hu : u ≤ a+b)
    (ha : a^2 ≤ 3*D+180*δ) (hb : b^2 ≤ 3*D+181*δ)
    (hd : 0 ≤ δ) (hr : r^2 = 3*D+181*δ) (hn : 0 ≤ r) :
    u ≤ 2*r := by
  have : a ≤ r := by nlinarith
  have : b ≤ r := by nlinarith
  linarith

theorem affinity (b u n p D r : ℝ) (hr : u ≤ 2*r)
    (hc : 1-n ≤ u+p*D/2) (hb : n ≤ b) :
    1-b ≤ 2*r+p*D/2 := by linarith

theorem arc_replacement (a b c d r : ℝ)
    (ha : a ≤ r) (hb : b ≤ r) (hc : c ≤ r) (hd : d ≤ r) :
    (a+b+c+d)/2 ≤ 2*r := by linarith

theorem folded_kernel (e δ a b c : ℝ) (h : δ ≤ a+b+c)
    (ha : a ≤ 2*e) (hb : b ≤ e) (hc : c ≤ e) : δ ≤ 4*e := by linarith

theorem quotient_bound (e δ d : ℝ) (h : δ ≤ 4*e) (hd : d ≤ δ) :
    d ≤ 4*e := by linarith

theorem root_constant (s t v : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : v^2 ≤ 3*s^2+181*4*24*t^2) : v ≤ 2*s+132*t := by
  nlinarith [mul_nonneg hs ht, sq_nonneg t, sq_nonneg s]

theorem folded_constant (s t v b w y D : ℝ) (ht : 0 ≤ t)
    (hv : v ≤ 2*s+132*t) (hw : w^2 ≤ 48*t^2)
    (h : 1-b ≤ 2*v+2*D) (hy : b ≤ y+w) :
    1-y ≤ 4*s+2*D+300*t := by
  have : w ≤ 7*t := by nlinarith [sq_nonneg t]
  linarith

end UnifiedTheory.Audit.WilsonFoldedChecks
