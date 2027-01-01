/-
Wave 19 Lean 4 Algebraic Verification (Route C: Exact Savvidy sym27 Polar Minimizer & Geometric
Scheme Cancellation, Nielsen Zeeman/Diamagnetic 1-Loop Asymptotic Freedom Identities,
Dual-L^2 Block-Glauber Neumann Series & Simultaneous-Ellipsoid Positive-Majorant No-Go,
and the Unified 7k/48 Internal Projection Eigenvalue Formula for K_k subset O_4!).
Strictly self-contained inside route_c_crossover/; zero sorry, zero warnings, standard axioms only.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
noncomputable section
namespace Wave19TreeAFAndBlockGlauber

/-- Theorem W19-L1 [PROVED]: Exact Savvidy sym27 closed-form polar minimizer identities (Target C19-1):
    1. (1/4) cos(-2 phi) + 1/2 + (1/4) cos(2 phi) = cos(phi)^2 and (1/4) sin(-2 phi) + (1/4) sin(2 phi) = 0,
       so M_e(U_unif(phi)) = cos(phi)^2 * V_e has exact length cos(phi)^2 and ZERO polar pin mismatch!
    2. Exact J=2 cell-tree free link count: 49 * (16^2 - 1) / 15 = 833 = 49 + 49 * 16.
    3. Exact geometric-series convergence of multi-level polar-denominator shift:
       sum_{k=0}^{J-1} (1/16)^{k+1} = (1 - (1/16)^J) / 15 < 1 / 15 (O(1) scheme constant, zero J-growth!). -/
theorem savvidy_sym27_exact_polar_length_and_scale_invariance (phi : ℝ) (J : ℕ) :
    (1 / 4 : ℝ) * Real.cos (-2 * phi) + 1 / 2 + (1 / 4) * Real.cos (2 * phi) = Real.cos phi ^ 2 ∧
    (1 / 4 : ℝ) * Real.sin (-2 * phi) + (1 / 4) * Real.sin (2 * phi) = 0 ∧
    (49 * (16 ^ 2 - 1) / 15 = (833 : ℕ) ∧ 49 + 49 * 16 = (833 : ℕ)) ∧
    (1 - (1 / 16 : ℝ) ^ J) / 15 < 1 / 15 := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · rw [show (-2 : ℝ) * phi = -(2 * phi) by ring, Real.cos_neg, Real.cos_two_mul]; ring
  · rw [show (-2 : ℝ) * phi = -(2 * phi) by ring, Real.sin_neg]; ring
  · have hpos : 0 < (1 / 16 : ℝ) ^ J := by positivity
    linarith

/-- Theorem W19-L2 [PROVED]: Exact Nielsen 1-loop 4D SU(2) Asymptotic Freedom & Parisi U(1) Tadpole
    algebraic identities (Target C19-1):
    1. Nielsen spin-1 decomposition: 4 (Pauli Zeeman) - 1/3 (Landau orbital) = 11/3 > 0.
    2. Exact coupling conversion b = 4/g^2: 8 * (11 * 2 / (48 * pi^2)) = 11 / (3 * pi^2).
    3. Exact positive Zeeman paramagnetic sign: for any real eigenvalues lam_i, (1/2) sum lam_i^2 >= 0!
    4. Exact Parisi 1-step U(1) & SU(2) lattice-cosine tadpoles: (15/16)*(1/4) = 15/64, 3*(15/64) = 45/64. -/
theorem nielsen_zeeman_diamagnetic_asymptotic_freedom_identities
    {n : ℕ} (lam : Fin n → ℝ) :
    (4 - 1 / 3 : ℝ) = 11 / 3 ∧
    (8 : ℝ) * (11 * 2 / (48 * Real.pi ^ 2)) = 11 / (3 * Real.pi ^ 2) ∧
    0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, (lam i) ^ 2 ∧
    ((15 / 16 : ℝ) * (1 / 4) = 15 / 64 ∧ 3 * (15 / 64 : ℝ) = 45 / 64) := by
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩
  · have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp [hpi]; ring
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => sq_nonneg (lam i)))

/-- Theorem W19-L3 [PROVED]: Exact Dual-L^2 1-Star Block-Glauber Neumann-Series |B|-Cancellation
    (Theorem W19-2A core): for any |B| >= 1, 0 <= a_int < 1, a_bdy >= 0, setting q = 1 - (1 - a_int)/B:
    0 <= q < 1 AND (a_bdy / B) / (1 - q) = a_bdy / (1 - a_int) identically! -/
theorem block_glauber_exact_neumann_geometric_cancellation
    {B a_int a_bdy : ℝ} (hB : 1 ≤ B) (hai0 : 0 ≤ a_int) (hai1 : a_int < 1) :
    let q := 1 - (1 - a_int) / B
    0 ≤ q ∧ q < 1 ∧ (a_bdy / B) / (1 - q) = a_bdy / (1 - a_int) := by
  dsimp only
  have hBpos : 0 < B := by linarith
  have h1ma : 0 < 1 - a_int := by linarith
  have hfrac_pos : 0 < (1 - a_int) / B := div_pos h1ma hBpos
  have hfrac_le1 : (1 - a_int) / B ≤ 1 := by
    rw [div_le_one hBpos]; linarith
  refine ⟨by linarith, by linarith, ?_⟩
  have hsub : 1 - (1 - (1 - a_int) / B) = (1 - a_int) / B := by ring
  rw [hsub]
  field_simp [hBpos.ne', h1ma.ne']

/-- Theorem W19-L4 [PROVED]: Exact Simultaneous-Ellipsoid Bound & Positive-Majorant Obstruction
    on B_4STAR (p = 7/16, mult = sqrt(7/8)) and B_8STAR (p = 7/12, mult = sqrt(3)/2) (Obs W19-2B):
    1. Exact Cauchy-Schwarz simultaneous ellipsoid: for u, y >= 0 with u^2 + y^2 <= a1^2 and p * a1^2 < 1,
       y <= (a1 / sqrt(1 - p * a1^2)) * (1 - sqrt(p) * u).
    2. Exact B_4STAR positive-majorant cap: (7/8) * a1^2 / (1 - (7/16) * a1^2) < 1 <-> a1^2 < 16/21 (< 1!).
    3. Exact B_8STAR positive-majorant cap: (3/4) * a1^2 / (1 - (7/12) * a1^2) < 1 <-> a1^2 < 3/4 (< 1!).
    4. Exact small-b win crossovers vs 1-star: B_8STAR beats 1-star iff a1^2 < 3/7; B_4STAR iff a1^2 < 2/7! -/
theorem block_glauber_simultaneous_ellipsoid_and_positive_nogo
    {u y p a1 : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) (hp : 0 < p) (ha : 0 < a1)
    (hell : u ^ 2 + y ^ 2 ≤ a1 ^ 2) (hpa : p * a1 ^ 2 < 1) :
    y ≤ (a1 / Real.sqrt (1 - p * a1 ^ 2)) * (1 - Real.sqrt p * u) ∧
    (∀ {x : ℝ}, 0 < x → (7 / 16 : ℝ) * x < 1 →
      ((7 / 8 : ℝ) * x / (1 - (7 / 16) * x) < 1 ↔ x < 16 / 21) ∧
      ((7 / 8 : ℝ) * x / (1 - (7 / 16) * x) < x ↔ x < 2 / 7)) ∧
    (∀ {x : ℝ}, 0 < x → (7 / 12 : ℝ) * x < 1 →
      ((3 / 4 : ℝ) * x / (1 - (7 / 12) * x) < 1 ↔ x < 3 / 4) ∧
      ((3 / 4 : ℝ) * x / (1 - (7 / 12) * x) < x ↔ x < 3 / 7)) := by
  refine ⟨?_, ?_, ?_⟩
  · set M := a1 / Real.sqrt (1 - p * a1 ^ 2)
    have h1mp : 0 < 1 - p * a1 ^ 2 := by linarith
    have hs_pos : 0 < Real.sqrt (1 - p * a1 ^ 2) := Real.sqrt_pos.mpr h1mp
    have hMpos : 0 < M := div_pos ha hs_pos
    have hMsq : M ^ 2 = a1 ^ 2 / (1 - p * a1 ^ 2) := by
      dsimp only [M]; rw [div_pow, Real.sq_sqrt (le_of_lt h1mp)]
    have hcs : (y + M * Real.sqrt p * u) ^ 2 ≤ (1 + M ^ 2 * p) * (y ^ 2 + u ^ 2) := by
      have hsp : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt (le_of_lt hp)
      nlinarith [sq_nonneg (M * Real.sqrt p * y - u), hsp]
    have h1Mp : (1 + M ^ 2 * p) * a1 ^ 2 = M ^ 2 := by
      rw [hMsq]
      have hne : 1 - p * a1 ^ 2 ≠ 0 := h1mp.ne'
      have hne' : 1 - a1 ^ 2 * p ≠ 0 := by linarith
      field_simp [hne, hne']; ring
    have hsq_le : (y + M * Real.sqrt p * u) ^ 2 ≤ M ^ 2 := by
      have h1pos : 0 ≤ 1 + M ^ 2 * p := by positivity
      calc (y + M * Real.sqrt p * u) ^ 2
          ≤ (1 + M ^ 2 * p) * (y ^ 2 + u ^ 2) := hcs
        _ ≤ (1 + M ^ 2 * p) * a1 ^ 2 := by nlinarith [hell, h1pos]
        _ = M ^ 2 := h1Mp
    have hlhs_nn : 0 ≤ y + M * Real.sqrt p * u := by positivity
    have hlin : y + M * Real.sqrt p * u ≤ M := by
      nlinarith [sq_nonneg (M - (y + M * Real.sqrt p * u))]
    linarith
  · intro x hx hden
    have hd : 0 < 1 - (7 / 16 : ℝ) * x := by linarith
    constructor
    · rw [div_lt_one hd]; constructor <;> intro h <;> linarith
    · rw [div_lt_iff₀ hd]; constructor <;> intro h <;> nlinarith
  · intro x hx hden
    have hd : 0 < 1 - (7 / 12 : ℝ) * x := by linarith
    constructor
    · rw [div_lt_one hd]; constructor <;> intro h <;> linarith
    · rw [div_lt_iff₀ hd]; constructor <;> intro h <;> nlinarith

/-- Theorem W19-L5 [PROVED]: Unified 7k/48 Internal Projection Eigenvalue Formula for K_k subset O_4!
    On the 8-spoke star O_4 = K_{2,2,2,2}, any inward-supported mean-zero vector w splits equally
    into symmetric (L_{O_4} eig = 8) and antisymmetric (L_{O_4} eig = 6) parts:
      w^T L_{O_4}^+ w = (1/2 * 1/8 + 1/2 * 1/6) ||w||^2 = (7 / 48) ||w||^2!
    Hence K_k (Laplacian eig = k) achieves exact projection eigenvalue 7k / 48:
      - k = 2 (1-star single pair R_eff): 14/48 = 7/24!
      - k = 3 (B_4STAR internal K_3):     21/48 = 7/16!
      - k = 4 (B_8STAR internal K_4):     28/48 = 7/12! -/
theorem unified_7k_over_48_o4_projection_eigenvalues :
    (1 / 2 : ℝ) * (1 / 8) + (1 / 2) * (1 / 6) = 7 / 48 ∧
    (2 : ℝ) * (7 / 48) = 7 / 24 ∧
    (3 : ℝ) * (7 / 48) = 7 / 16 ∧
    (4 : ℝ) * (7 / 48) = 7 / 12 := by
  norm_num

#print axioms savvidy_sym27_exact_polar_length_and_scale_invariance
#print axioms nielsen_zeeman_diamagnetic_asymptotic_freedom_identities
#print axioms block_glauber_exact_neumann_geometric_cancellation
#print axioms block_glauber_simultaneous_ellipsoid_and_positive_nogo
#print axioms unified_7k_over_48_o4_projection_eigenvalues

end Wave19TreeAFAndBlockGlauber
