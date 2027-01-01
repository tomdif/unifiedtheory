import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! Algebraic tests for shared proper-clock offsets, jointly measured moments
and reconstruction from positive material propagation rates. A compression into
a Hilbert-space code is identified with the corner of its range projection. -/

set_option autoImplicit false

namespace UnifiedTheory.Audit.ProperClockWindowClosure

def bracket {R : Type*} [Ring R] (A B : R) : R := A*B-B*A

/-- One common zero mode cancels from the cyclic commutator sum, even when it
commutes with none of the three measured windows. -/
theorem cyclic_offset {R : Type*} [Ring R] (Z A B C : R) :
    bracket (Z+A) (Z+B) + bracket (Z+B) (Z+C) + bracket (Z+C) (Z+A)
      = bracket (A-C) (B-C) := by
  unfold bracket
  noncomm_ring

/-- At least one absolute window pair carries one third of the relative signal. -/
theorem cyclic_pair_floor {R : Type*} [NormedRing R] (Z A B C : R) :
    ‖bracket (A-C) (B-C)‖ / 3 ≤
      max ‖bracket (Z+A) (Z+B)‖ (max ‖bracket (Z+B) (Z+C)‖ ‖bracket (Z+C) (Z+A)‖) := by
  let x := bracket (Z+A) (Z+B)
  let y := bracket (Z+B) (Z+C)
  let z := bracket (Z+C) (Z+A)
  rw [← cyclic_offset Z A B C]
  change ‖x+y+z‖/3 ≤ max ‖x‖ (max ‖y‖ ‖z‖)
  have ht : ‖x+y+z‖ ≤ ‖x‖+‖y‖+‖z‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le x y) le_rfl)
  have hx := le_max_left ‖x‖ (max ‖y‖ ‖z‖)
  have hy := (le_max_left ‖y‖ ‖z‖).trans (le_max_right ‖x‖ (max ‖y‖ ‖z‖))
  have hz := (le_max_right ‖y‖ ‖z‖).trans (le_max_right ‖x‖ (max ‖y‖ ‖z‖))
  linarith

section Compression

variable {R : Type*} [Ring R] [StarRing R]

def reading (P A : R) : R := P*A*P

def leakage (P A : R) : R := (1-P)*A*P

def noise (P A : R) : R := reading P (A*A) - reading P A * reading P A

/-- The difference between the measured joint moment and the product of the
first moments is exactly the mixed outgoing-amplitude Gram operator. -/
theorem mixed_noise (P A B : R) (hp : P*P = P) (hps : star P = P) (ha : star A = A) :
    reading P (A*B) - reading P A * reading P B = star (leakage P A) * leakage P B := by
  have hc : (1-P)*(1-P) = 1-P := by noncomm_ring [hp]
  have h1 : (P*A*P)*(P*B*P) = P*A*(P*P)*B*P := by noncomm_ring
  unfold reading leakage
  simp only [star_mul, star_sub, star_one, hps, ha]
  rw [h1, hp]
  calc
    _ = P*A*(1-P)*B*P := by noncomm_ring
    _ = P*A*((1-P)*(1-P))*B*P := by rw [hc]
    _ = _ := by noncomm_ring

theorem self_noise (P A : R) (hp : P*P = P) (hps : star P = P) (ha : star A = A) :
    noise P A = star (leakage P A) * leakage P A := mixed_noise P A A hp hps ha

theorem compressed_commutator (P A B : R) (hp : P*P = P) (hps : star P = P)
    (ha : star A = A) (hb : star B = B) (hab : A*B = B*A) :
    bracket (reading P A) (reading P B) =
      star (leakage P B)*leakage P A - star (leakage P A)*leakage P B := by
  rw [← mixed_noise P A B hp hps ha, ← mixed_noise P B A hp hps hb, hab]
  unfold bracket
  abel

end Compression

/-- A commuting extension must pay in excess second moments when its
compressed observables have a nonzero commutator. -/
theorem commutator_noise_bound {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
    (P A B : R) (hp : P*P = P) (hps : star P = P) (ha : star A = A)
    (hb : star B = B) (hab : A*B = B*A) :
    ‖bracket (reading P A) (reading P B)‖^2 ≤ 4*‖noise P A‖*‖noise P B‖ := by
  have h := compressed_commutator P A B hp hps ha hb hab
  have bound : ‖bracket (reading P A) (reading P B)‖ ≤
      2*‖leakage P A‖*‖leakage P B‖ := by
    rw [h]
    calc
      _ ≤ ‖star (leakage P B)*leakage P A‖ + ‖star (leakage P A)*leakage P B‖ := norm_sub_le _ _
      _ ≤ ‖star (leakage P B)‖*‖leakage P A‖ + ‖star (leakage P A)‖*‖leakage P B‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = _ := by simp only [norm_star]; ring
  rw [self_noise P A hp hps ha, self_noise P B hp hps hb,
      CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self]
  calc
    _ ≤ (2*‖leakage P A‖*‖leakage P B‖)^2 := pow_le_pow_left₀ (norm_nonneg _) bound 2
    _ = _ := by ring

/-- A common upper bound on the three excess second moments controls even the
relative commutator in which the unmeasured common zero mode disappears. -/
theorem three_window_noise {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
    (P A B C : R) (hp : P*P = P) (hps : star P = P)
    (ha : star A = A) (hb : star B = B) (hc : star C = C)
    (hab : A*B = B*A) (hbc : B*C = C*B) (hca : C*A = A*C)
    (δ : ℝ) (na : ‖noise P A‖ ≤ δ) (nb : ‖noise P B‖ ≤ δ) (nc : ‖noise P C‖ ≤ δ) :
    ‖bracket (reading P A-reading P C) (reading P B-reading P C)‖ ≤ 6*δ := by
  have hd := (norm_nonneg _).trans na
  have pair (X Y : R) (hx : star X = X) (hy : star Y = Y) (hxy : X*Y=Y*X)
      (nx : ‖noise P X‖ ≤ δ) (ny : ‖noise P Y‖ ≤ δ) :
      ‖bracket (reading P X) (reading P Y)‖ ≤ 2*δ := by
    have h := commutator_noise_bound P X Y hp hps hx hy hxy
    have hprod := mul_le_mul nx ny (norm_nonneg _) hd
    by_contra! hbig
    have hsq := mul_pos (sub_pos.mpr hbig)
      (show 0 < ‖bracket (reading P X) (reading P Y)‖ + 2*δ by linarith)
    nlinarith only [h, hprod, hsq]
  have hfloor := cyclic_pair_floor (0 : R) (reading P A) (reading P B) (reading P C)
  simp only [zero_add] at hfloor
  have hs := hfloor.trans (max_le (pair A B ha hb hab na nb)
    (max_le (pair B C hb hc hbc nb nc) (pair C A hc ha hca nc na)))
  linarith

/-- Opposite transverse eigen-directions determine the longitudinal factor
and the polarized wave without a sign choice. -/
theorem polarized_ports (T c p : ℝ) (ht : 0 < T) :
    let A := Real.exp (2*c-p)/T
    let B := Real.exp (2*c+p)/T
    0 < A ∧ 0 < B ∧ T * Real.sqrt (A*B) = Real.exp (2*c) ∧ Real.log (B/A)/2 = p := by
  dsimp
  have he : Real.exp (2*c-p)*Real.exp (2*c+p) = Real.exp (2*c)*Real.exp (2*c) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hprod : Real.exp (2*c-p)/T * (Real.exp (2*c+p)/T) = (Real.exp (2*c)/T)^2 := by
    rw [div_mul_div_comm, div_pow, he, sq, sq]
  have ha := div_pos (Real.exp_pos (2*c-p)) ht
  have hb := div_pos (Real.exp_pos (2*c+p)) ht
  refine ⟨ha, hb, ?_, ?_⟩
  · rw [hprod, Real.sqrt_sq (div_pos (Real.exp_pos _) ht).le]
    field_simp
  · have hr : Real.exp (2*c+p)/T / (Real.exp (2*c-p)/T) = Real.exp (2*p) := by
      apply (div_eq_iff ha.ne').2
      rw [show 2*c+p = 2*p+(2*c-p) by ring, Real.exp_add]
      ring
    rw [hr, Real.log_exp]
    ring

/-- If the measured propagation cometric is `N² q⁻¹`, its determinant and
the measured volume determine the sixth power of the positive lapse. -/
theorem three_axis_lapse (M q : Matrix (Fin 3) (Fin 3) ℝ) (N volume : ℝ)
    (hm : M*q = (N^2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (hv : volume^2 = q.det) :
    N^6 = volume^2 * M.det := by
  have h := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, ← hv] at h
  calc
    N^6 = (N^2)^3 := by ring
    _ = M.det * volume^2 := h.symm
    _ = _ := mul_comm _ _

theorem positive_lapse_unique (N M : ℝ) (hn : 0 < N) (hm : 0 < M)
    (he : N^6 = M^6) : N = M := by
  rcases lt_trichotomy N M with h | h | h
  · have ht := pow_lt_pow_left₀ h hn.le (by decide : (6 : ℕ) ≠ 0)
    linarith
  · exact h
  · have ht := pow_lt_pow_left₀ h hm.le (by decide : (6 : ℕ) ≠ 0)
    linarith

end UnifiedTheory.Audit.ProperClockWindowClosure
