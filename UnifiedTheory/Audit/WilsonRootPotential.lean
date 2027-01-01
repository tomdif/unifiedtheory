/-
Finite inequalities for WILSON_ROOT_POTENTIAL.md and WILSON_TUBE_HALF.md.
The Green representation, root continuation and Wilson assumptions are
analytic inputs. In particular this file does not prove a physical gap.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonRootPotential

/-- Replace angle addition by a telescoping relative norm bound. -/
theorem single_factor {z : ℂ} (hz : 0 ≤ z.re) :
    ‖z - (‖z‖ : ℂ)‖ ≤ 2 * |z.im| := by
  have hu := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hz] at hu
  have hv := Complex.norm_le_abs_re_add_abs_im (z - (‖z‖ : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
    sub_zero, abs_of_nonpos (sub_nonpos.mpr (Complex.re_le_norm z))] at hv
  linarith

theorem product_error {l : List ℂ} {δ : ℝ}
    (h : ∀ a ∈ l, 0 ≤ a.re ∧ |a.im| ≤ δ * ‖a‖) :
    ‖l.prod - (‖l.prod‖ : ℂ)‖ ≤ 2 * l.length * δ * ‖l.prod‖ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hb := ih (fun x hx => h x (by simp [hx]))
    have hc := (single_factor ha.1).trans (mul_le_mul_of_nonneg_left ha.2 (by norm_num))
    simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have he : a * l.prod - (‖a * l.prod‖ : ℂ) =
        a * (l.prod - (‖l.prod‖ : ℂ)) +
        (a - (‖a‖ : ℂ)) * (‖l.prod‖ : ℂ) := by
      rw [norm_mul, Complex.ofReal_mul]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul a, norm_mul (a - _), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), norm_mul a]
    exact (add_le_add (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))).trans (le_of_eq (by ring))

theorem product_real {l : List ℂ} {δ : ℝ}
    (h : ∀ a ∈ l, 0 ≤ a.re ∧ |a.im| ≤ δ * ‖a‖)
    (hδ : l.length * δ ≤ 1/4) : ‖l.prod‖ ≤ 2 * l.prod.re := by
  have hu := (Complex.abs_re_le_norm _).trans (product_error h)
  rw [Complex.sub_re, Complex.ofReal_re] at hu
  have hv := neg_le_abs (l.prod.re - ‖l.prod‖)
  nlinarith only [hu, hv, mul_le_mul_of_nonneg_right hδ (norm_nonneg l.prod)]

theorem inverse_real {z : ℂ} (h : ‖z‖ ≤ 2 * z.re) : ‖z⁻¹‖ ≤ 2 * z⁻¹.re := by
  by_cases hz : z = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  rw [norm_inv, Complex.inv_re, Complex.normSq_eq_norm_sq]
  field_simp
  linarith

def factor (s : ℂ) (t : ℝ) : ℂ := t - s
def kernel (s : ℂ) (l : List ℝ) : ℂ := ((l.map (factor s)).prod)⁻¹

theorem norm_shift {s : ℂ} {t : ℝ} (hs : s.re ≤ 0) (ht : 0 ≤ t) :
    ‖s‖ ≤ ‖factor s t‖ := by
  have h : ‖s‖^2 ≤ ‖factor s t‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, factor, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht hs]
  nlinarith [norm_nonneg (factor s t)]

theorem factor_cone {s : ℂ} {t δ : ℝ} (hs : s.re ≤ 0) (ht : 0 ≤ t)
    (hδ : 0 ≤ δ) (him : |s.im| ≤ δ * ‖s‖) :
    0 ≤ (factor s t).re ∧ |(factor s t).im| ≤ δ * ‖factor s t‖ := by
  constructor
  · simp only [factor, Complex.sub_re, Complex.ofReal_re]
    linarith
  · have hi : (factor s t).im = -s.im := by simp [factor]
    rw [hi, abs_neg]
    exact him.trans (mul_le_mul_of_nonneg_left (norm_shift hs ht) hδ)

theorem kernel_real {s : ℂ} {l : List ℝ} {δ : ℝ}
    (hs : s.re ≤ 0) (ht : ∀ t ∈ l, 0 ≤ t)
    (hδ : 0 ≤ δ) (him : |s.im| ≤ δ * ‖s‖)
    (hlen : l.length * δ ≤ 1/4) : ‖kernel s l‖ ≤ 2 * (kernel s l).re := by
  unfold kernel
  apply inverse_real
  apply product_real (δ := δ)
  · intro z hz
    obtain ⟨t, h, rfl⟩ := List.mem_map.mp hz
    exact factor_cone hs (ht _ h) hδ him
  · simpa using hlen

theorem node_ratio {s : ℂ} {d v : ℝ} (hs : s.re ≤ 0) (hd : 0 < d)
    (hv : d ≤ v) : d * ‖factor s v‖ ≤ v * ‖factor s d‖ := by
  have he : factor s v = factor s d + ((v-d : ℝ) : ℂ) := by
    simp only [factor, Complex.ofReal_sub]
    ring
  have h := norm_add_le (factor s d) (((v-d : ℝ)) : ℂ)
  rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hv)] at h
  have hmin : d ≤ ‖factor s d‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [factor, Complex.sub_re, Complex.ofReal_re]
    linarith
  nlinarith only [mul_le_mul_of_nonneg_left h hd.le,
    mul_le_mul_of_nonneg_left hmin (sub_nonneg.mpr hv)]

theorem factor_pos {s : ℂ} {d : ℝ} (hs : s.re ≤ 0) (hd : 0 < d) :
    0 < ‖factor s d‖ := by
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  simp only [factor, Complex.sub_re, Complex.ofReal_re]
  linarith

theorem kernel_norm_ratio {s : ℂ} {d v : ℝ} (l : List ℝ) (hs : s.re ≤ 0)
    (hd : 0 < d) (hv : d ≤ v) :
    ‖kernel s (d :: l)‖ ≤ (v/d) * ‖kernel s (v :: l)‖ := by
  have ha := factor_pos hs hd
  have hb := factor_pos hs (hd.trans_le hv)
  have h : ‖factor s d‖⁻¹ ≤ v/d * ‖factor s v‖⁻¹ := by
    field_simp
    first | exact node_ratio hs hd hv | linarith [node_ratio hs hd hv]
  simp only [kernel, List.map_cons, List.prod_cons, norm_inv, norm_mul, mul_inv_rev]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖(l.map (factor s)).prod‖⁻¹)).trans
    (le_of_eq (by ring))

/-- Sign and comparison at each point of a vertical segment of the
interior Green kernel. Real parts commute with the eventual integration. -/
theorem interior_kernel {s : ℂ} {l : List ℝ} {d v δ : ℝ}
    (hs : s.re ≤ 0) (hd : 0 < d) (hv : d ≤ v) (ht : ∀ t ∈ l, 0 ≤ t)
    (hδ : 0 ≤ δ) (him : |s.im| ≤ δ * ‖s‖)
    (hlen : (l.length + (1:ℝ)) * δ ≤ 1/4) :
    0 ≤ (kernel s (d :: l)).re ∧
      (kernel s (d :: l)).re ≤ 2 * (v/d) * (kernel s (v :: l)).re := by
  have hg : ∀ a : ℝ, d ≤ a → ‖kernel s (a :: l)‖ ≤ 2 * (kernel s (a :: l)).re := by
    intro a h
    apply kernel_real hs _ hδ him
    · simpa using hlen
    · intro t hmem
      rcases List.mem_cons.mp hmem with rfl|hmem
      · exact hd.le.trans h
      · exact ht t hmem
  constructor
  · linarith [hg d le_rfl, norm_nonneg (kernel s (d :: l))]
  · have ha := hg v hv
    have hb := mul_le_mul_of_nonneg_left ha (div_nonneg (hd.le.trans hv) hd.le)
    exact (Complex.re_le_norm _).trans ((kernel_norm_ratio l hs hd hv).trans
      (hb.trans (le_of_eq (by ring))))

def cdiff : List ℝ → (ℝ → ℂ) → ℝ → ℂ
  | [], f, x => f x
  | y :: l, f, x => cdiff l (fun t => (f t - f y) / ((t : ℂ)-y)) x

theorem cdiff_congr {l : List ℝ} {f g : ℝ → ℂ} {x : ℝ}
    (h : ∀ t ∈ x :: l, f t = g t) : cdiff l f x = cdiff l g x := by
  induction l generalizing f g with
  | nil => exact h x (by simp)
  | cons y l ih =>
    simp only [cdiff]
    apply ih
    intro t ht
    rw [h y (by simp), h t (by simp at ht ⊢; tauto)]

theorem complex_cauchy {l : List ℝ} {x : ℝ} {s : ℂ} (a : ℂ)
    (hd : (x :: l).Nodup) (hne : ∀ t ∈ x :: l, s ≠ (t : ℂ)) :
    cdiff l (fun t => a/(s-t)) x =
      a / ((s-x) * (l.map (fun (t : ℝ) => s-(t : ℂ))).prod) := by
  induction l generalizing a with
  | nil => simp [cdiff]
  | cons y l ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd
    have hy : s ≠ y := hne y (by simp)
    have h' : ∀ t ∈ x :: l, s ≠ (t : ℂ) := by
      intro t ht
      exact hne t (by simp at ht ⊢; tauto)
    simp only [cdiff, List.map_cons, List.prod_cons]
    refine (cdiff_congr (g := fun t => (a/(s-y))/(s-t)) ?_).trans ?_
    · intro t ht
      have hty : (t : ℂ) ≠ y := by
        intro h
        have he : t = y := Complex.ofReal_injective h
        subst t
        simp at ht
        rcases ht with h|h
        · exact hd.1.1 h.symm
        · exact hd.2.1 h
      have h1 := sub_ne_zero.mpr (h' t ht)
      have h2 := sub_ne_zero.mpr hy
      have h3 := sub_ne_zero.mpr hty
      field_simp
      ring
    · rw [ih _ (List.nodup_cons.mpr ⟨hd.1.2, hd.2.2⟩) h']
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem odd_kernel {l : List ℝ} {x : ℝ} {s : ℂ}
    (ho : Odd l.length) (hd : (x :: l).Nodup) (hne : ∀ t ∈ x :: l, s ≠ (t : ℂ)) :
    cdiff l (fun t => 1/(s-t)) x = kernel s (x :: l) := by
  have hp := List.prod_map_neg (l.map (factor s))
  rw [List.length_map, ho.neg_one_pow, neg_one_mul] at hp
  simp only [List.map_map, Function.comp_def, factor, neg_sub] at hp
  rw [complex_cauchy _ hd hne, hp]
  simp only [kernel, List.map_cons, List.prod_cons, factor, one_div]
  congr 1
  ring

theorem vertical_cone {x y h δ : ℝ} (hd : 0 ≤ δ)
    (h1 : |h| ≤ y) (h2 : y ≤ δ * ‖(⟨x, y⟩ : ℂ)‖) :
    |h| ≤ δ * ‖(⟨x, h⟩ : ℂ)‖ := by
  by_cases hu : 1 ≤ δ
  · have hs := Complex.abs_im_le_norm (⟨x,h⟩ : ℂ)
    exact hs.trans (le_mul_of_one_le_left (norm_nonneg _) hu)
  have hs : h^2 ≤ y^2 := by nlinarith [sq_abs h, abs_nonneg h]
  have h3 := pow_le_pow_left₀ ((abs_nonneg h).trans h1) h2 2
  rw [mul_pow, Complex.sq_norm, Complex.normSq_apply] at h3
  change y^2 ≤ δ^2*(x*x+y*y) at h3
  have h4 : h^2 ≤ (δ * ‖(⟨x,h⟩ : ℂ)‖)^2 := by
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    change h^2 ≤ δ^2*(x*x+h*h)
    nlinarith only [h3, mul_nonneg (show 0 ≤ 1-δ^2 by nlinarith) (sub_nonneg.mpr hs)]
  nlinarith only [h4, sq_abs h, abs_nonneg h, mul_nonneg hd (norm_nonneg (⟨x,h⟩ : ℂ))]

theorem green_primitive {X y : ℝ} (h : 0 < y) :
    1 / (X - y * Complex.I) - 1 / (X + y * Complex.I) =
      (2*y*Complex.I)/(X^2 + (y^2 : ℝ) : ℂ) := by
  have h1 : (X : ℂ) - y * Complex.I ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp at hh
    linarith
  have h2 : (X : ℂ) + y * Complex.I ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp at hh
    linarith
  have he : ((X^2 + (y^2 : ℝ) : ℝ) : ℂ) =
      ((X : ℂ) - y * Complex.I)*((X : ℂ) + y * Complex.I) := by
    push_cast
    rw [mul_comm ((X : ℂ) - _), ← sq_sub_sq, mul_pow, Complex.I_sq]
    ring
  push_cast at he ⊢
  rw [he]
  field_simp
  ring

theorem log_budget {q a p m k : ℝ} (hq : 0 < q)
    (hp : p * a^2 ≤ k*q^4) (hm : m ≤ 1+16*p/q^2) :
    m*a^2 ≤ a^2 + 16*k*q^2 := by
  have hx := mul_le_mul_of_nonneg_right hm (sq_nonneg a)
  have ht : (1+16*p/q^2)*a^2 ≤ a^2 + 16*k*q^2 := by
    field_simp
    nlinarith
  exact hx.trans ht

end UnifiedTheory.Audit.WilsonRootPotential
