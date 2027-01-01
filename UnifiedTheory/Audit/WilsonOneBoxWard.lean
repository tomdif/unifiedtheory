/-
Ward identity for one gauge-fixed link.

A link in direction `1` or `2` away from the tree is rotated in the frame of the origin. The
rotation preserves Haar measure, multiplies the gauge-fixed link by `exp (s e_a)`, and leaves all
other gauge-fixed links of the box unchanged. Differentiating gives an exact identity.
-/
import UnifiedTheory.Audit.WilsonOneBoxGauge
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
set_option linter.style.whitespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open MeasureTheory Filter Topology
open UnifiedTheory.Clay.YangMills
open UnifiedTheory.Clay.YangMills.RegulatedGauge
open UnifiedTheory.Clay.YangMills.SU2QuaternionEquivalence
open Forms (Z4 ee)

/-! ### Differentiating an invariant integral -/
section flow
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem flow_zero {T : ℝ → X → X} (hTc : ∀ s, Continuous (T s))
    (hTm : ∀ s, ∀ F : X → ℝ, Continuous F → ∫ x, F (T s x) ∂μ = ∫ x, F x ∂μ)
    (hT0 : ∀ x, T 0 x = x) (hTa : ∀ s t x, T (s+t) x = T t (T s x)) {φ φ' : X → ℝ}
    (hφ : Continuous φ) (hφ' : Continuous φ')
    (hd : ∀ x, HasDerivAt (fun s => φ (T s x)) (φ' x) 0) : ∫ x, φ' x ∂μ = 0 := by
  have hd' : ∀ x s, HasDerivAt (fun s => φ (T s x)) (φ' (T s x)) s := by
    intro x s
    have h := hd (T s x)
    rw [← sub_self s] at h
    have h2 := HasDerivAt.comp_sub_const s s h
    convert h2 using 1
    funext r
    rw [← hTa]; congr 2; ring
  obtain ⟨C, hC⟩ := (isCompact_range hφ').isBounded.exists_norm_le
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ) (s := Set.univ)
    (x₀ := (0:ℝ)) (F := fun s x => φ (T s x)) (F' := fun s x => φ' (T s x)) (bound := fun _ => C)
    univ_mem (Eventually.of_forall fun s => (hφ.comp (hTc s)).aestronglyMeasurable)
    (integrable_of_cont _ (hφ.comp (hTc 0))) (hφ'.comp (hTc 0)).aestronglyMeasurable
    (Eventually.of_forall fun x s _ => hC _ ⟨_, rfl⟩) (integrable_const _)
    (Eventually.of_forall fun x s _ => hd' x s)).2
  have e : (fun s : ℝ => ∫ x, φ (T s x) ∂μ) = fun _ => ∫ x, φ x ∂μ := funext fun s => hTm s φ hφ
  rw [e] at key
  have h0 := key.unique (hasDerivAt_const _ _)
  simpa only [hT0] using h0
end flow

/-! ### Multiplying one link by a function of the other links -/
section twist
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Λ : Type} [Fintype Λ] [DecidableEq Λ]

lemma twist (l : Λ) {k : (Λ → G) → G} (hk : Continuous k) (hki : ∀ U v, k (Function.update U l v) = k U)
    {F : (Λ → G) → ℝ} (hF : Continuous F) :
    ∫ U, F (Function.update U l (k U * U l)) ∂(Measure.pi fun _ => compactHaar G)
      = ∫ U, F U ∂(Measure.pi fun _ => compactHaar G) := by
  have hR : ∀ h : G, MeasurePreserving (fun U : Λ → G => Function.update U l (h * U l))
      (Measure.pi fun _ => compactHaar G) (Measure.pi fun _ => compactHaar G) := by
    intro h
    have e : (fun U : Λ → G => Function.update U l (h * U l))
        = fun U m => (if m = l then h * U m else U m) := by
      funext U m; by_cases hm : m = l
      · subst hm; simp
      · simp [hm]
    rw [e]
    refine measurePreserving_pi (fun _ : Λ => compactHaar G) (fun _ => compactHaar G)
      (f := fun m x => if m = l then h * x else x) fun m => ?_
    by_cases hm : m = l
    · simp only [hm, if_true]; exact measurePreserving_mul_left (compactHaar G) h
    · simp only [hm, if_false]; exact MeasurePreserving.id _
  have hu : Continuous fun U : Λ → G => Function.update U l (k U * U l) :=
    continuous_id.update l (hk.mul (continuous_apply l))
  have hj : Continuous fun p : (Λ → G) × G => F (Function.update p.1 l (p.2 * p.1 l)) :=
    hF.comp (continuous_fst.update l (continuous_snd.mul ((continuous_apply l).comp continuous_fst)))
  have hj2 : Continuous fun p : (Λ → G) × G => F (Function.update p.1 l (k p.1 * p.2 * p.1 l)) :=
    hF.comp (continuous_fst.update l (((hk.comp continuous_fst).mul continuous_snd).mul
      ((continuous_apply l).comp continuous_fst)))
  have a1 : ∀ h : G, ∫ U, F (Function.update U l (k U * h * U l)) ∂(Measure.pi fun _ => compactHaar G)
      = ∫ U, F (Function.update U l (k U * U l)) ∂(Measure.pi fun _ => compactHaar G) := by
    intro h
    rw [← integral_preserving (hR h) (F := fun U => F (Function.update U l (k U * U l))) (hF.comp hu)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp [hki, mul_assoc]
  have a2 : ∀ h : G, ∫ U, F (Function.update U l (h * U l)) ∂(Measure.pi fun _ => compactHaar G)
      = ∫ U, F U ∂(Measure.pi fun _ => compactHaar G) := fun h => integral_preserving (hR h) hF
  have b1 : ∫ U, ∫ h, F (Function.update U l (k U * h * U l)) ∂(compactHaar G)
      ∂(Measure.pi fun _ => compactHaar G)
      = ∫ U, F (Function.update U l (k U * U l)) ∂(Measure.pi fun _ => compactHaar G) := by
    rw [integral_integral_swap (integrable_of_cont _ hj2)]
    simp_rw [a1]; rw [integral_const, probReal_univ, one_smul]
  have b2 : ∫ U, ∫ h, F (Function.update U l (h * U l)) ∂(compactHaar G)
      ∂(Measure.pi fun _ => compactHaar G)
      = ∫ U, F U ∂(Measure.pi fun _ => compactHaar G) := by
    rw [integral_integral_swap (integrable_of_cont _ hj)]
    simp_rw [a2]; rw [integral_const, probReal_univ, one_smul]
  rw [← b1, ← b2]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  exact integral_mul_left_eq_self (fun h => F (Function.update U l (h * U l))) (k U)
end twist

namespace SU2
variable {N : ℕ}

lemma qq_inj {A B : SU2} (h : qq A = qq B) : A = B := by
  apply Subtype.ext; rw [← toMatrix_qq A, ← toMatrix_qq B, h]
/-- `exp (s e_a)`. -/
def ex (a : Fin 3) (s : ℝ) : SU2 := rot a (Real.cos s) (Real.sin s) (Real.cos_sq_add_sin_sq s)
lemma qq_ex (a s) : qq (ex a s) = (Real.cos s : HH) + (Real.sin s : HH) * eu a := qq_rot _ _ _ _
lemma ex_zero (a) : ex a 0 = 1 := qq_inj (by rw [qq_ex, qq_one]; simp)
lemma eu_sq (a) : eu a * eu a = -1 := by
  fin_cases a <;> ext <;> simp [eu]
lemma ex_add (a s t) : ex a (s+t) = ex a t * ex a s := by
  apply qq_inj
  rw [qq_mul, qq_ex, qq_ex, qq_ex, Real.cos_add, Real.sin_add]
  fin_cases a <;> ext <;> simp [eu] <;> ring

/-! ### Derivatives of quaternion coordinates -/
def reL : HH →L[ℝ] ℝ := LinearMap.mkContinuous
  { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
  (fun q => by rw [one_mul]; exact re_le q)
def imL (a : Fin 3) : HH →L[ℝ] ℝ := LinearMap.mkContinuous
  { toFun := im a, map_add' := im_add a
    map_smul' := fun c q => by fin_cases a <;> simp [im] } 1
  (fun q => by rw [one_mul]; exact im_le a q)
def stL : HH →L[ℝ] HH := LinearMap.mkContinuous
  { toFun := fun q => star q, map_add' := fun p q => star_add p q
    map_smul' := fun c q => by ext <;> simp } 1
  (fun q => by rw [one_mul]; exact (norm_star q).le)
lemma hd_star {f : ℝ → HH} {f' : HH} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun s => star (f s)) (star f') x := stL.hasFDerivAt.comp_hasDerivAt x h
lemma hd_re {f : ℝ → HH} {f' : HH} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun s => (f s).re) f'.re x := reL.hasFDerivAt.comp_hasDerivAt x h
lemma hd_im (a) {f : ℝ → HH} {f' : HH} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun s => im a (f s)) (im a f') x := (imL a).hasFDerivAt.comp_hasDerivAt x h
lemma hd_ex (a) : HasDerivAt (fun s => qq (ex a s)) (eu a) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => Real.cos s • (1 : HH) + Real.sin s • eu a)
      (-Real.sin 0 • (1:HH) + Real.cos 0 • eu a) 0 :=
    ((Real.hasDerivAt_cos 0).smul_const _).add ((Real.hasDerivAt_sin 0).smul_const _)
  have e : (fun s => qq (ex a s)) = fun s : ℝ => Real.cos s • (1 : HH) + Real.sin s • eu a := by
    funext s; rw [qq_ex]
    ext <;> simp
  rw [e]; simpa using h1

/-! ### The rotation of one link -/
/-- Admissible links: direction `1` or `2`, one step inside the box. -/
structure Adm (N : ℕ) (y : Z4) (j : Fin 4) : Prop where
  dir : j = 1 ∨ j = 2
  lo : ∀ m, 1 ≤ y m
  hi : ∀ m, y m + 1 ≤ N

/-- Frame-rotated factor. -/
def fr (M : ℤ) (i : Idx N) (y : Z4) (a : Fin 3) (s : ℝ) (U : Cfg i) : SU2 :=
  (ga (li M i U) y)⁻¹ * ex a s * ga (li M i U) y
/-- Rotate the link `(y, j)` by `exp (s e_a)` in the frame of the origin. -/
def ki (M : ℤ) (i : Idx N) (y : Z4) (j : Fin 4) (a : Fin 3) (s : ℝ) (U : Cfg i) : Cfg i :=
  Function.update U (io M i y, j) (fr M i y a s U * U (io M i y, j))

section kick
variable {y : Z4} {j : Fin 4} (hy : Adm N y j) (M : ℤ) (i : Idx N)
include hy

lemma Adm.box : y ∈ Box N := fun m => ⟨by have := hy.lo m; omega, by have := hy.hi m; omega⟩
lemma Adm.box_add (k : Fin 4) : y + ee k ∈ Box N := fun m => by
  have h1 := hy.lo m; have h2 := hy.hi m
  simp only [Pi.add_apply, ee, Pi.single_apply]; split_ifs <;> omega
lemma Adm.box_sub (k : Fin 4) : y - ee k ∈ Box N := fun m => by
  have h1 := hy.lo m; have h2 := hy.hi m
  simp only [Pi.sub_apply, ee, Pi.single_apply]; split_ifs <;> omega

lemma li_update (U : Cfg i) (v : SU2) {z : Z4} (hz : z ∈ Box N) (k : Fin 4) :
    li M i (Function.update U (io M i y, j) v) z k = if z = y ∧ k = j then v else li M i U z k := by
  unfold li
  by_cases h : z = y ∧ k = j
  · rw [if_pos h, h.1, h.2, Function.update_self]
  · rw [if_neg h, Function.update_of_ne]
    intro h2
    rw [Prod.mk.injEq] at h2
    exact h ⟨io_inj M i hz hy.box h2.1, h2.2⟩

/-- The tree does not contain admissible links. -/
lemma ga_update (U : Cfg i) (v : SU2) {z : Z4} (hz : z ∈ Box N) :
    ga (li M i (Function.update U (io M i y, j) v)) z = ga (li M i U) z := by
  have hj0 : (0 : Fin 4) ≠ j := by rcases hy.dir with h | h <;> rw [h] <;> decide
  have hj3 : (3 : Fin 4) ≠ j := by rcases hy.dir with h | h <;> rw [h] <;> decide
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have y3 := hy.lo 3
  have hN0 : (0:ℤ) ≤ N := by positivity
  have mk : ∀ p q r s : ℤ, 0 ≤ p → p ≤ N → 0 ≤ q → q ≤ N → 0 ≤ r → r ≤ N → 0 ≤ s → s ≤ N →
      (![p, q, r, s] : Z4) ∈ Box N := by
    intro p q r s a1 a2 b1 b2 c1 c2 d1 d2 m
    fin_cases m
    · exact ⟨a1, a2⟩
    · exact ⟨b1, b2⟩
    · exact ⟨c1, c2⟩
    · exact ⟨d1, d2⟩
  unfold ga
  congr 1
  · congr 1
    · congr 1
      · refine hol_congr _ fun s hs => ?_
        rw [li_update hy M i U v (mk _ _ _ _ (by omega) (by omega) le_rfl hN0 le_rfl hN0 le_rfl hN0),
          if_neg fun h => hj0 h.2]
      · refine hol_congr _ fun s hs => ?_
        rw [li_update hy M i U v (mk _ _ _ _ h0.1 h0.2 le_rfl hN0 (by omega) (by omega) le_rfl hN0),
          if_neg fun h => ?_]
        have := congrFun h.1 3
        simp only [Matrix.cons_val] at this; omega
    · refine hol_congr _ fun s hs => ?_
      rw [li_update hy M i U v (mk _ _ _ _ h0.1 h0.2 (by omega) (by omega) h2.1 h2.2 le_rfl hN0),
        if_neg fun h => ?_]
      have := congrFun h.1 3
      simp only [Matrix.cons_val] at this; omega
  · refine hol_congr _ fun s hs => ?_
    rw [li_update hy M i U v (mk _ _ _ _ h0.1 h0.2 h1.1 h1.2 h2.1 h2.2 (by omega) (by omega)),
      if_neg fun h => hj3 h.2]

lemma ga_kick (a s) (U : Cfg i) {z : Z4} (hz : z ∈ Box N) :
    ga (li M i (ki M i y j a s U)) z = ga (li M i U) z := ga_update hy M i U _ hz

/-- **Only one gauge-fixed link moves.** -/
lemma hat_kick (a s) (U : Cfg i) {z : Z4} (k : Fin 4) (hz : z ∈ Box N) (hz' : z + ee k ∈ Box N) :
    hat (li M i (ki M i y j a s U)) z k
      = if z = y ∧ k = j then ex a s * hat (li M i U) z k else hat (li M i U) z k := by
  unfold hat
  rw [ga_kick hy M i a s U hz, ga_kick hy M i a s U hz']
  unfold ki
  rw [li_update hy M i U _ hz]
  by_cases h : z = y ∧ k = j
  · rw [if_pos h, if_pos h, h.1, h.2]; unfold fr li; group
  · rw [if_neg h, if_neg h]

lemma fr_cont (a s) : Continuous (fr M i y a s) :=
  ((ga_cont M i y).inv.mul continuous_const).mul (ga_cont M i y)
lemma ki_cont (a s) : Continuous (ki M i y j a s) :=
  continuous_id.update _ ((fr_cont hy M i a s).mul (continuous_apply _))
lemma ki_int (a s) (F : Cfg i → ℝ) (hF : Continuous F) :
    ∫ U, F (ki M i y j a s U) ∂(Measure.pi fun _ => compactHaar SU2)
      = ∫ U, F U ∂(Measure.pi fun _ => compactHaar SU2) :=
  twist (io M i y, j) (fr_cont hy M i a s) (fun U v => by
    unfold fr; rw [ga_update hy M i U v hy.box]) hF
lemma ki_zero (a) (U : Cfg i) : ki M i y j a 0 U = U := by
  unfold ki fr; rw [ex_zero]; simp
lemma ki_add (a s t) (U : Cfg i) : ki M i y j a (s+t) U = ki M i y j a t (ki M i y j a s U) := by
  have h := ga_kick hy M i a s U hy.box
  conv_rhs => unfold ki fr
  change _ = Function.update (ki M i y j a s U) _ ((ga (li M i (ki M i y j a s U)) y)⁻¹ * ex a t *
    ga (li M i (ki M i y j a s U)) y * (ki M i y j a s U) (io M i y, j))
  rw [h]
  unfold ki fr
  rw [Function.update_self, Function.update_idem, ex_add]
  congr 1; group

/-! ### Derivative of the action -/
/-- Generator in the frame of the site. -/
def ge (M : ℤ) (i : Idx N) (y : Z4) (a : Fin 3) (U : Cfg i) : HH :=
  star (qq (ga (li M i U) y)) * eu a * qq (ga (li M i U) y)
omit hy in
lemma ge_star (a) (U : Cfg i) : star (ge M i y a U) = - ge M i y a U := by
  have h : star (eu a) = - eu a := by fin_cases a <;> ext <;> simp [eu]
  unfold ge; rw [star_mul, star_mul, star_star, h]; noncomm_ring

lemma hd_link (a) (U : Cfg i) (l : Sit i × Fin 4) :
    HasDerivAt (fun s => qq (ki M i y j a s U l))
      (if l = (io M i y, j) then ge M i y a U * qq (U l) else 0) 0 := by
  by_cases h : l = (io M i y, j)
  · subst h
    rw [if_pos rfl]
    have e : (fun s => qq (ki M i y j a s U (io M i y, j)))
        = fun s => star (qq (ga (li M i U) y)) * qq (ex a s) * qq (ga (li M i U) y)
          * qq (U (io M i y, j)) := by
      funext s; unfold ki fr; rw [Function.update_self, qq_mul, qq_mul, qq_mul, qq_inv]
    rw [e]
    exact (((hd_ex a).const_mul _).mul_const _).mul_const _
  · rw [if_neg h]
    have e : (fun s => qq (ki M i y j a s U l)) = fun _ => qq (U l) := by
      funext s; unfold ki; rw [Function.update_of_ne h]
    rw [e]; exact hasDerivAt_const _ _

omit hy in
lemma re_comm (p q : HH) : (p * q).re = (q * p).re := by simp; ring
omit hy in
lemma re_star (p : HH) : (star p).re = p.re := by simp

/-- Forces at the two ends of a plaquette. -/
def om (M : ℤ) (i : Idx N) (y : Z4) (a : Fin 3) (U : Cfg i) (x : Sit i) (m k : Fin 4) : ℝ :=
  2 * (ge M i y a U * qq (plaq (stp i) U x m k)).re
def nu (M : ℤ) (i : Idx N) (y : Z4) (a : Fin 3) (U : Cfg i) (x : Sit i) (m k : Fin 4) : ℝ :=
  2 * (ge M i y a U * (star (qq (U (x, m))) * qq (plaq (stp i) U x m k) * qq (U (x, m)))).re

omit hy in
lemma alg1 (X p q r t : HH) :
    (X * p * q * star r * star t).re = (X * (p * q * star r * star t)).re := by
  simp only [mul_assoc]
omit hy in
lemma alg2 (X p q r t : HH) (u1 : star p * p = 1) : (p * (X * q) * star r * star t).re
    = (X * (star p * (p * q * star r * star t) * p)).re := by
  have h1 : star p * (p * q * star r * star t) * p = (star p * p) * (q * star r * star t * p) := by
    simp only [mul_assoc]
  calc (p * (X * q) * star r * star t).re = (p * (X * q * star r * star t)).re := by
        simp only [mul_assoc]
    _ = ((X * q * star r * star t) * p).re := re_comm _ _
    _ = (X * (q * star r * star t * p)).re := by simp only [mul_assoc]
    _ = _ := by rw [h1, u1, one_mul]
omit hy in
lemma alg3 (X p q r t : HH) (u4 : star t * t = 1) : (p * q * star (X * r) * star t).re
    = (X * (star t * (t * r * star q * star p) * t)).re := by
  have h1 : star t * (t * r * star q * star p) * t = (star t * t) * (r * star q * star p * t) := by
    simp only [mul_assoc]
  calc (p * q * star (X * r) * star t).re = (star (p * q * star (X * r) * star t)).re :=
        (re_star _).symm
    _ = (t * (X * r * star q * star p)).re := by
        rw [star_mul (p * q * star (X * r)), star_star, star_mul (p * q), star_star, star_mul p q]
        simp only [mul_assoc]
    _ = ((X * r * star q * star p) * t).re := re_comm _ _
    _ = (X * (r * star q * star p * t)).re := by simp only [mul_assoc]
    _ = _ := by rw [h1, u4, one_mul]
omit hy in
lemma alg4 (X p q r t : HH) : (p * q * star r * star (X * t)).re
    = (X * (t * r * star q * star p)).re := by
  calc (p * q * star r * star (X * t)).re = (star (p * q * star r * star (X * t))).re :=
        (re_star _).symm
    _ = _ := by
        rw [star_mul (p * q * star r), star_star, star_mul (p * q), star_star, star_mul p q]
        simp only [mul_assoc]
omit hy in
lemma alg5 (p q r t d1 d2 d3 d4 : HH) :
    2 * (((d1 * q + p * d2) * star r + p * q * star d3) * star t
      + p * q * star r * star d4).re = 2 * (d1 * q * star r * star t).re
        + 2 * (p * q * star r * star d4).re + 2 * (p * d2 * star r * star t).re
        + 2 * (p * q * star d3 * star t).re := by
  have e : ((d1 * q + p * d2) * star r + p * q * star d3) * star t + p * q * star r * star d4
      = d1 * q * star r * star t + p * d2 * star r * star t + p * q * star d3 * star t
        + p * q * star r * star d4 := by noncomm_ring
  have ha : ∀ u v : HH, (u + v).re = u.re + v.re := fun u v => rfl
  rw [e, ha, ha, ha]; ring

omit hy in
/-- Derivative of the trace of a product of four rotated factors. -/
lemma hd_abs {c1 c2 c3 c4 : Prop} [Decidable c1] [Decidable c2] [Decidable c3] [Decidable c4]
    {A B C D : ℝ → HH} {X p q r t : HH} (hA : A 0 = p) (hB : B 0 = q) (hC : C 0 = r) (hD : D 0 = t)
    (u1 : star p * p = 1) (u4 : star t * t = 1)
    (d1 : HasDerivAt A (if c1 then X * p else 0) 0) (d2 : HasDerivAt B (if c2 then X * q else 0) 0)
    (d3 : HasDerivAt C (if c3 then X * r else 0) 0) (d4 : HasDerivAt D (if c4 then X * t else 0) 0) :
    HasDerivAt (fun s => 2 * (A s * B s * star (C s) * star (D s)).re)
      ((if c1 then 2 * (X * (p * q * star r * star t)).re else 0)
        + (if c4 then 2 * (X * (t * r * star q * star p)).re else 0)
        + (if c2 then 2 * (X * (star p * (p * q * star r * star t) * p)).re else 0)
        + (if c3 then 2 * (X * (star t * (t * r * star q * star p) * t)).re else 0)) 0 := by
  have d := (hd_re (((d1.mul d2).mul (hd_star d3)).mul (hd_star d4))).const_mul (2:ℝ)
  refine d.congr_deriv ?_
  simp only [Pi.mul_apply, hA, hB, hC, hD]
  refine (alg5 _ _ _ _ _ _ _ _).trans ?_
  have z0 : (0 : HH).re = 0 := rfl
  have t1 := alg1 X p q r t
  have t2 := alg2 X p q r t u1
  have t3 := alg3 X p q r t u4
  have t4 := alg4 X p q r t
  congr 1
  · congr 1
    · congr 1
      · split_ifs
        · rw [t1]
        · rw [zero_mul, zero_mul, zero_mul, z0, mul_zero]
      · split_ifs
        · rw [t4]
        · rw [star_zero, mul_zero, z0, mul_zero]
    · split_ifs
      · rw [t2]
      · rw [mul_zero, zero_mul, zero_mul, z0, mul_zero]
  · split_ifs
    · rw [t3]
    · rw [star_zero, mul_zero, zero_mul, z0, mul_zero]

omit hy in
lemma qq_plaq (U : Cfg i) (x : Sit i) (m k : Fin 4) : qq (plaq (stp i) U x m k)
    = qq (U (x, m)) * qq (U (stp i m x, k)) * star (qq (U (stp i k x, m))) * star (qq (U (x, k))) := by
  unfold plaq; rw [qq_mul, qq_mul, qq_mul, qq_inv, qq_inv]
omit hy in
lemma qq_unit (A : SU2) : star (qq A) * qq A = 1 := by rw [← qq_inv, ← qq_mul, inv_mul_cancel, qq_one]

lemma hd_plaq (a) (U : Cfg i) (x : Sit i) (m k : Fin 4) :
    HasDerivAt (fun s => chi defining (plaq (stp i) (ki M i y j a s U) x m k))
      ((if (x, m) = (io M i y, j) then om M i y a U x m k else 0)
        + (if (x, k) = (io M i y, j) then om M i y a U x k m else 0)
        + (if (stp i m x, k) = (io M i y, j) then nu M i y a U x m k else 0)
        + (if (stp i k x, m) = (io M i y, j) then nu M i y a U x k m else 0)) 0 := by
  have h := hd_abs (X := ge M i y a U) (congrArg (fun V => qq (V (x, m))) (ki_zero hy M i a U))
    (congrArg (fun V => qq (V (stp i m x, k))) (ki_zero hy M i a U))
    (congrArg (fun V => qq (V (stp i k x, m))) (ki_zero hy M i a U))
    (congrArg (fun V => qq (V (x, k))) (ki_zero hy M i a U)) (qq_unit _) (qq_unit _)
    (hd_link hy M i a U (x, m)) (hd_link hy M i a U (stp i m x, k))
    (hd_link hy M i a U (stp i k x, m)) (hd_link hy M i a U (x, k))
  have e : (fun s => chi defining (plaq (stp i) (ki M i y j a s U) x m k))
      = fun s => 2 * (qq (ki M i y j a s U (x, m)) * qq (ki M i y j a s U (stp i m x, k))
        * star (qq (ki M i y j a s U (stp i k x, m))) * star (qq (ki M i y j a s U (x, k)))).re := by
    funext s; rw [chi_qq, qq_plaq]
  rw [e]
  unfold om nu
  rw [qq_plaq i U x m k, qq_plaq i U x k m]
  exact h

omit hy in
lemma stp_inj (m : Fin 4) {x x' : Sit i} (h : stp i m x = stp i m x') : x = x' := by
  obtain ⟨p, q, r, s⟩ := x
  obtain ⟨p', q', r', s'⟩ := x'
  fin_cases m
  · have h' : (p + 1, (q, r, s)) = (p' + 1, (q', r', s')) := h
    simp only [Prod.mk.injEq, add_left_inj] at h' ⊢; exact h'
  · have h' : (p, (q + 1, r, s)) = (p', (q' + 1, r', s')) := h
    simp only [Prod.mk.injEq, add_left_inj] at h' ⊢; exact h'
  · have h' : (p, (q, r + 1, s)) = (p', (q', r' + 1, s')) := h
    simp only [Prod.mk.injEq, add_left_inj] at h' ⊢; exact h'
  · have h' : (p, (q, r, s + 1)) = (p', (q', r', s' + 1)) := h
    simp only [Prod.mk.injEq, add_left_inj] at h' ⊢; exact h'

omit hy in
lemma sum_symm4 (f : Fin 4 → Fin 4 → ℝ) (hf : ∀ m k, f k m = f m k) :
    ∑ m, ∑ k, (if m < k then f m k else 0) = (∑ m, ∑ k, f m k - ∑ m, f m m) / 2 := by
  simp only [Fin.sum_univ_four]
  rw [hf 0 1, hf 0 2, hf 0 3, hf 1 2, hf 1 3, hf 2 3]
  simp; ring

/-- Force on the link `(y, j)`. -/
def fo (M : ℤ) (i : Idx N) (y : Z4) (j : Fin 4) (a : Fin 3) (U : Cfg i) : ℝ :=
  ∑ k, om M i y a U (io M i y) j k + ∑ k, nu M i y a U (io M i (y - ee k)) k j

lemma hd_action (a) (U : Cfg i) :
    HasDerivAt (fun s => action defining (stp i) (ki M i y j a s U)) (fo M i y j a U) 0 := by
  classical
  set D : Sit i → Fin 4 → Fin 4 → ℝ := fun x m k =>
      ((if (x, m) = (io M i y, j) then om M i y a U x m k else 0)
        + (if (x, k) = (io M i y, j) then om M i y a U x k m else 0)
        + (if (stp i m x, k) = (io M i y, j) then nu M i y a U x m k else 0)
        + (if (stp i k x, m) = (io M i y, j) then nu M i y a U x k m else 0)) with hD
  have e : (fun s => action defining (stp i) (ki M i y j a s U)) = fun s =>
      ∑ x : Sit i, (∑ m, ∑ k, chi defining (plaq (stp i) (ki M i y j a s U) x m k)
        - ∑ m, chi defining (plaq (stp i) U x m m)) / 2 := by
    funext s; unfold action
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_symm4 (fun m k => chi defining (plaq (stp i) (ki M i y j a s U) x m k))
      (fun m k => plaq_symm defining (stp i) _ x m k)]
    simp only [plaq_diag]
  rw [e]
  have hd : HasDerivAt (fun s => ∑ x : Sit i,
      (∑ m, ∑ k, chi defining (plaq (stp i) (ki M i y j a s U) x m k)
        - ∑ m, chi defining (plaq (stp i) U x m m)) / 2)
      (∑ x : Sit i, (∑ m, ∑ k, D x m k) / 2) 0 :=
    HasDerivAt.fun_sum fun x _ => ((HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun k _ =>
      hd_plaq hy M i a U x m k).sub_const _).div_const 2
  refine hd.congr_deriv ?_
  have hsymm : ∀ x, (∑ m, ∑ k, D x m k) / 2 = ∑ m, ∑ k,
      ((if (x, m) = (io M i y, j) then om M i y a U x m k else 0)
        + (if (stp i m x, k) = (io M i y, j) then nu M i y a U x m k else 0)) := by
    intro x
    have h1 : ∑ m, ∑ k, D x m k = ∑ m, ∑ k,
        ((if (x, m) = (io M i y, j) then om M i y a U x m k else 0)
          + (if (stp i m x, k) = (io M i y, j) then nu M i y a U x m k else 0))
        + ∑ m, ∑ k, ((if (x, k) = (io M i y, j) then om M i y a U x k m else 0)
          + (if (stp i k x, m) = (io M i y, j) then nu M i y a U x k m else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [hD]; ring
    rw [h1, Finset.sum_comm (f := fun m k =>
      ((if (x, k) = (io M i y, j) then om M i y a U x k m else 0)
          + (if (stp i k x, m) = (io M i y, j) then nu M i y a U x k m else 0)))]
    ring
  simp_rw [hsymm, Finset.sum_add_distrib]
  unfold fo
  congr 1
  · rw [Finset.sum_eq_single_of_mem (io M i y) (Finset.mem_univ _), Finset.sum_eq_single_of_mem j
      (Finset.mem_univ _)]
    · simp
    · intro m _ hm; simp [hm]
    · intro x _ hx; simp [hx]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hs : stp i m (io M i (y - ee m)) = io M i y := by rw [io_step, sub_add_cancel]
    rw [Finset.sum_eq_single_of_mem (io M i (y - ee m)) (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [hs]
    · intro k _ hk; simp [hk]
    · intro x _ hx
      have : stp i m x ≠ io M i y := fun h => hx (stp_inj i m (h.trans hs.symm))
      simp [this]

omit hy in
lemma ga_back (U : Cfg i) (k : Fin 4) : ga (li M i U) y * (U (io M i (y - ee k), k))⁻¹
    = (hat (li M i U) (y - ee k) k)⁻¹ * ga (li M i U) (y - ee k) := by
  unfold hat; rw [sub_add_cancel]; unfold li; group

set_option maxHeartbeats 1000000 in
omit hy in
/-- The force in gauge-fixed variables. -/
lemma fo_eq (a) (U : Cfg i) : fo M i y j a U =
    -2 * ∑ k, (im a (qq (pl (hat (li M i U)) y j k))
      + im a (qq ((hat (li M i U) (y - ee k) k)⁻¹ * pl (hat (li M i U)) (y - ee k) k j
        * hat (li M i U) (y - ee k) k))) := by
  have key : ∀ A : SU2, 2 * (ge M i y a U * qq A).re
      = -2 * im a (qq (ga (li M i U) y * A * (ga (li M i U) y)⁻¹)) := by
    intro A
    have h1 : (ge M i y a U * qq A).re = (eu a * qq (ga (li M i U) y * A * (ga (li M i U) y)⁻¹)).re := by
      unfold ge; rw [qq_mul, qq_mul, qq_inv]
      generalize qq (ga (li M i U) y) = g
      have : star g * eu a * g * qq A = star g * (eu a * g * qq A) := by simp only [mul_assoc]
      rw [this, re_comm]; simp only [mul_assoc]
    rw [h1, re_eu_mul]; ring
  unfold fo
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have o1 : om M i y a U (io M i y) j k = -2 * im a (qq (pl (hat (li M i U)) y j k)) := by
    unfold om; rw [key, pl_hat, pl_li]
  have o2 : nu M i y a U (io M i (y - ee k)) k j = -2 * im a
      (qq ((hat (li M i U) (y - ee k) k)⁻¹ * pl (hat (li M i U)) (y - ee k) k j
        * hat (li M i U) (y - ee k) k)) := by
    unfold nu
    have h2 : star (qq (U (io M i (y - ee k), k))) * qq (plaq (stp i) U (io M i (y - ee k)) k j)
        * qq (U (io M i (y - ee k), k)) = qq ((U (io M i (y - ee k), k))⁻¹
          * plaq (stp i) U (io M i (y - ee k)) k j * U (io M i (y - ee k), k)) := by
      rw [qq_mul, qq_mul, qq_inv]
    rw [h2, key, pl_hat, pl_li]
    have h3 := ga_back (y := y) M i U k
    have h4 : ∀ g u P h g' : SU2, g * u⁻¹ = h⁻¹ * g' →
        g * (u⁻¹ * P * u) * g⁻¹ = h⁻¹ * (g' * P * g'⁻¹) * h := by
      intro g u P h g' hg
      have e : g * (u⁻¹ * P * u) * g⁻¹ = (g * u⁻¹) * P * (g * u⁻¹)⁻¹ := by group
      rw [e, hg]; group
    rw [h4 _ _ _ _ _ h3]
  rw [o1, o2]; ring

omit hy in
lemma fo_cont (a) : Continuous (fo M i y j a) := by
  have : fo M i y j a = fun U => _ := funext fun U => fo_eq M i a U
  rw [this]
  refine continuous_const.mul (continuous_finset_sum _ fun k _ => ?_)
  exact ((im_continuous a).comp (qq_continuous.comp (pl_hat_cont M i y j k))).add
    ((im_continuous a).comp (qq_continuous.comp (((hat_cont M i _ _).inv.mul
      (pl_hat_cont M i _ k j)).mul (hat_cont M i _ _))))
end kick

/-! ### The identity for families -/
/-- `K` is the scaled derivative of `H` under rotation of the link `(y, j)`. -/
def Der (M : ℤ) (y : Z4) (j : Fin 4) (a : Fin 3) (H K : Fam N) : Prop :=
  ∀ i U, HasDerivAt (fun s => H i (ki M i y j a s U)) (√i.β * K i U) 0
/-- Current through the link `(y, j)`. -/
def Jc (M : ℤ) (y : Z4) (j : Fin 4) (a : Fin 3) : Fam N := fun i U =>
  2 * ∑ k, (√i.β * im a (qq (pl (hat (li M i U)) y j k))
      + √i.β * im a (qq ((hat (li M i U) (y - ee k) k)⁻¹ * pl (hat (li M i U)) (y - ee k) k j
        * hat (li M i U) (y - ee k) k)))

/-- **Exact Ward identity.** -/
theorem ward {y : Z4} {j : Fin 4} (hy : Adm N y j) (M : ℤ) (a : Fin 3) {H K : Fam N}
    (hH : ∀ i, Continuous (H i)) (hK : ∀ i, Continuous (K i)) (hd : Der M y j a H K) (i : Idx N) :
    EE i (K i) = EE i (fun U => H i U * Jc M y j a i U) := by
  have hb : 0 < √i.β := by linarith [sb i]
  have hbs : √i.β * √i.β = i.β := Real.mul_self_sqrt (by linarith [i.hβ])
  have hw := weight_continuous defining chi_defining_continuous i.β (stp i)
  have hfo := fo_cont (y := y) (j := j) M i a
  have hJ : ∀ U, √i.β * Jc M y j a i U = - (i.β * fo M i y j a U) := by
    intro U; rw [fo_eq]; unfold Jc
    simp only [← mul_add, ← Finset.mul_sum]
    linear_combination (2 * ∑ k, (im a (qq (pl (hat (li M i U)) y j k))
      + im a (qq ((hat (li M i U) (y - ee k) k)⁻¹ * pl (hat (li M i U)) (y - ee k) k j
        * hat (li M i U) (y - ee k) k)))) * hbs
  have hJc : Continuous (Jc M y j a i) := by
    have : Jc M y j a i = fun U => (√i.β)⁻¹ * (-(i.β * fo M i y j a U)) := by
      funext U; rw [← hJ, inv_mul_cancel_left₀ hb.ne']
    rw [this]; fun_prop
  have hHi := hH i
  have hKi := hK i
  have h0 := flow_zero (μ := Measure.pi fun _ : Sit i × Fin 4 => compactHaar SU2)
    (T := ki M i y j a) (ki_cont hy M i a) (ki_int hy M i a) (ki_zero hy M i a) (ki_add hy M i a)
    (φ := fun U => H i U * Real.exp (i.β * action defining (stp i) U))
    (φ' := fun U => √i.β * (K i U * Real.exp (i.β * action defining (stp i) U)
      - H i U * Jc M y j a i U * Real.exp (i.β * action defining (stp i) U)))
    (hHi.mul hw) (by fun_prop) (fun U => by
      have h1 := (hd i U).mul (((hd_action hy M i a U).const_mul i.β).exp)
      refine h1.congr_deriv ?_
      simp only [ki_zero hy M i]
      have := hJ U
      linear_combination (H i U * Real.exp (i.β * action defining (stp i) U)) * this)
  have hs := integral_sub (wc i hKi) (wc i (F := fun U => H i U * Jc M y j a i U) (hHi.mul hJc))
  rw [integral_const_mul, hs] at h0
  have h1 := (mul_eq_zero.mp h0).resolve_left hb.ne'
  unfold EE Ex
  rw [sub_eq_zero.mp h1]

/-! ### Calculus of scaled derivatives -/
section der
variable {M : ℤ} {y : Z4} {j : Fin 4} {a : Fin 3} {H K H' K' : Fam N}
lemma Der.add (h : Der M y j a H K) (h' : Der M y j a H' K') :
    Der M y j a (fun i U => H i U + H' i U) (fun i U => K i U + K' i U) := fun i U => by
  have := (h i U).add (h' i U)
  exact this.congr_deriv (by ring)
lemma Der.mul (hy : Adm N y j) (h : Der M y j a H K) (h' : Der M y j a H' K') :
    Der M y j a (fun i U => H i U * H' i U) (fun i U => K i U * H' i U + H i U * K' i U) :=
  fun i U => by
    have := (h i U).mul (h' i U)
    refine this.congr_deriv ?_
    simp only [ki_zero hy M i]; ring
lemma Der.cmul (c : ℝ) (h : Der M y j a H K) :
    Der M y j a (fun i U => c * H i U) (fun i U => c * K i U) := fun i U =>
  ((h i U).const_mul c).congr_deriv (by ring)
lemma Der.zero : Der (N := N) M y j a (fun _ _ => 0) (fun _ _ => 0) := fun i U =>
  (hasDerivAt_const _ _).congr_deriv (by ring)
lemma Der.sum {ι : Type} (s : Finset ι) {H K : ι → Fam N} (h : ∀ l ∈ s, Der M y j a (H l) (K l)) :
    Der M y j a (fun i U => ∑ l ∈ s, H l i U) (fun i U => ∑ l ∈ s, K l i U) := fun i U =>
  (HasDerivAt.fun_sum fun l hl => h l hl i U).congr_deriv (Finset.mul_sum _ _ _).symm

/-- Scaled derivative of a link field. -/
def dfx (M : ℤ) (y : Z4) (j : Fin 4) (a b : Fin 3) (k : Fin 4) (z : Z4) : Fam N := fun i U =>
  if z = y ∧ k = j then im b (eu a * qq (hat (li M i U) z k)) else 0
lemma der_fx (hy : Adm N y j) (b : Fin 3) (k : Fin 4) {z : Z4} (hz : z ∈ Box N)
    (hz' : z + ee k ∈ Box N) : Der M y j a (fx (N := N) M b k z) (dfx M y j a b k z) := by
  intro i U
  unfold fx dfx
  simp only [hat_kick hy M i a _ U k hz hz']
  by_cases h : z = y ∧ k = j
  · simp only [if_pos h, qq_mul]
    exact (hd_im b ((hd_ex a).mul_const _)).const_mul _
  · simp only [if_neg h, mul_zero]; exact hasDerivAt_const _ _
lemma dfx_cont (b k z) (i : Idx N) : Continuous (dfx (N := N) M y j a b k z i) := by
  unfold dfx; split_ifs
  · exact (im_continuous b).comp (continuous_const.mul (hq_cont M i z k))
  · exact continuous_const
lemma eu_norm (a) : ‖eu a‖ = 1 := by
  have h : Quaternion.normSq (eu a) = 1 := by
    rw [Quaternion.normSq_def']; fin_cases a <;> simp [eu]
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (eu a)]
lemma im_eu (a b : Fin 3) : im b (eu a) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [im, eu]
/-- To leading order the derivative is a Kronecker delta. -/
lemma dfx_sm (hN : 2 ≤ N) (b k) (z : Z4) (hz : ∀ m, 0 ≤ z m) : Sm (N := N) (fun i U =>
    dfx M y j a b k z i U - (if z = y ∧ k = j then (if a = b then 1 else 0) else 0)) := by
  refine (lk_bd hN M z hz k).of_le (fun i => continuous_const.mul
    ((dfx_cont b k z i).sub continuous_const)) fun i U => ?_
  rw [abs_of_nonneg (lk_nonneg _ _ _ _ _), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  unfold lk
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  unfold dfx
  by_cases h : z = y ∧ k = j
  · simp only [if_pos h]
    have : im b (eu a * qq (hat (li M i U) z k)) - (if a = b then 1 else 0)
        = im b (eu a * (qq (hat (li M i U) z k) - 1)) := by
      rw [mul_sub, mul_one, im_sub, im_eu]
    rw [this]
    refine (im_le _ _).trans ?_
    rw [norm_mul, eu_norm, one_mul]; rfl
  · simp only [if_neg h, sub_self, abs_zero]; exact dd_nonneg _
end der

/-- **The current is the lattice Maxwell operator of the links up to `β^{-1/2}`.** -/
theorem current_sm (hN : 2 ≤ N) (M : ℤ) (a : Fin 3) {y : Z4} {j : Fin 4} (hy : Adm N y j) :
    Sm (N := N) (fun i U => Jc M y j a i U
      - 2 * ∑ k, (cl (fun j z => fx M a j z i U) j k y + cl (fun j z => fx M a j z i U) k j (y - ee k))) := by
  have hy0 : ∀ m, 0 ≤ y m := fun m => (hy.box m).1
  have hys : ∀ k m, 0 ≤ (y - ee k) m := fun k m => (hy.box_sub k m).1
  -- transport of the backward plaquettes costs a factor `β^{-1/2}`
  have tr : ∀ k, Sm (N := N) (fun i U => √i.β * im a (qq ((hat (li M i U) (y - ee k) k)⁻¹
      * pl (hat (li M i U)) (y - ee k) k j * hat (li M i U) (y - ee k) k))
      - fF M a k j (y - ee k) i U) := by
    intro k
    have hB : Bd (N := N) (fun i U => 2 * (pk M (y - ee k) k j i U * lk M (y - ee k) k i U)) := by
      by_cases hkj : k = j
      · have : pk (N := N) M (y - ee k) k j = fun _ _ => 0 := by
          funext i U; rw [pk_eq, hkj, plaq_diag, qq_one, sub_self, norm_zero, mul_zero]
        rw [this]; simpa using Bd.const (N := N) 0
      · exact ((pk_bd hN M _ hkj).mul (lk_bd hN M _ (hys k) k)).cmul 2
    refine hB.of_le (fun i => ?_) fun i U => ?_
    · exact continuous_const.mul ((continuous_const.mul ((im_continuous a).comp (qq_continuous.comp
        (((hat_cont M i _ _).inv.mul (pl_hat_cont M i _ k j)).mul (hat_cont M i _ _))))).sub
          (fF_cont M a k j _ i))
    · refine le_trans ?_ (le_abs_self _)
      have hbs : √i.β * √i.β = i.β := Real.mul_self_sqrt (by linarith [i.hβ])
      unfold fF pk lk
      beta_reduce
      generalize hat (li M i U) (y - ee k) k = h
      generalize pl (hat (li M i U)) (y - ee k) k j = p
      have e1 : √i.β * (√i.β * im a (qq (h⁻¹ * p * h)) - √i.β * im a (qq p))
          = √i.β * √i.β * im a (qq (h⁻¹ * p * h) - qq p) := by rw [im_sub]; ring
      have e2 : qq (h⁻¹ * p * h) - qq p
          = qq h⁻¹ * ((qq p - 1) * (qq h - 1) - (qq h - 1) * (qq p - 1)) := by
        have h1 : qq h⁻¹ * qq h = 1 := by rw [← qq_mul, inv_mul_cancel, qq_one]
        have h2 : (qq p - 1) * (qq h - 1) - (qq h - 1) * (qq p - 1) = qq p * qq h - qq h * qq p := by
          noncomm_ring
        rw [h2, mul_sub, ← mul_assoc, ← mul_assoc, h1, one_mul, qq_mul, qq_mul]
      rw [e1, abs_mul, abs_of_nonneg (mul_self_nonneg _), e2]
      have h3 : |im a (qq h⁻¹ * ((qq p - 1) * (qq h - 1) - (qq h - 1) * (qq p - 1)))|
          ≤ 2 * (dd p * dd h) := by
        refine (im_le _ _).trans ?_
        rw [norm_mul, qq_norm, one_mul]
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul]; unfold dd; ring
      refine (mul_le_mul_of_nonneg_left h3 (mul_self_nonneg _)).trans (le_of_eq ?_)
      ring
  have hs := Sm.sum (N := N) Finset.univ (Y := fun k i U =>
      (fF M a j k y i U - cl (fun j z => fx M a j z i U) j k y)
      + ((√i.β * im a (qq ((hat (li M i U) (y - ee k) k)⁻¹
        * pl (hat (li M i U)) (y - ee k) k j * hat (li M i U) (y - ee k) k))
        - fF M a k j (y - ee k) i U)
      + (fF M a k j (y - ee k) i U - cl (fun j z => fx M a j z i U) k j (y - ee k))))
    fun k _ => (curl_sm hN M a j k y hy0).add ((tr k).add (curl_sm hN M a k j _ (hys k)))
  have h2 := Sm.bmul (Bd.const (N := N) 2) hs
  have e : (fun (i : Idx N) (U : Cfg i) => Jc M y j a i U
      - 2 * ∑ k, (cl (fun j z => fx M a j z i U) j k y + cl (fun j z => fx M a j z i U) k j (y - ee k)))
      = fun i U => 2 * ∑ k, ((fF M a j k y i U - cl (fun j z => fx M a j z i U) j k y)
      + ((√i.β * im a (qq ((hat (li M i U) (y - ee k) k)⁻¹
        * pl (hat (li M i U)) (y - ee k) k j * hat (li M i U) (y - ee k) k))
        - fF M a k j (y - ee k) i U)
      + (fF M a k j (y - ee k) i U - cl (fun j z => fx M a j z i U) k j (y - ee k)))) := by
    funext i U; unfold Jc
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by unfold fF; ring
  rw [e]; exact h2

end SU2
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.ward
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.current_sm
