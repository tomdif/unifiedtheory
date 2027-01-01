/-
Finite iteration of the conditional bounds in WILSON_SYM27_SMOOTH_TRANSPORT,
WILSON_SYM27_RESPONSE and WILSON_SYM27_EXPONENTIAL. In particular this
does not supply the hypotheses on the smooth Wilson densities.
-/
import UnifiedTheory.Audit.WilsonMasked
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSmoothFlow

/-- The contribution of a constant flux, tested as an arbitrary bilinear
entry, includes one factor for each of the two tangent slots. -/
theorem flux (L : ℝ) (hL : 0 < L) (m : ℝ) :
    L^4 * ((1 / L^2) * m * (1 / L^2)) = m := by
  field_simp

/-- Local replacement cost for the two legs of the flat Hessian. -/
theorem legs {a b c d s t r u : ℝ}
    (hac : |a-c| ≤ s) (hbd : |b-d| ≤ t) (hb : |b| ≤ r) (hc : |c| ≤ u) :
    |a*b - c*d| ≤ s*r + u*t := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hac hb (abs_nonneg _) ((abs_nonneg _).trans hac))
    (mul_le_mul hc hbd (abs_nonneg _) ((abs_nonneg _).trans hc))

/-- The fourth-root stencil scale uses the fifth derivative only after
moving one derivative onto the probability density. -/
theorem stencil {A u : ℝ} (hu : 0 < u) :
    A*u^4 / u^3 + A*u = 2*A*u := by
  field_simp
  ring

/-- Energy controlling the six-dimensional quadratic response m and the
weighted norm z. The small x represents an upper bound on 1/b. -/
def energy (C x m z : ℝ) := m + 2*C*x*z

theorem step {C x m z p q d : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hm : p ≤ m+C*x*z+d) (hn : q ≤ z/2 + C*m+d) :
    energy C x p q ≤ (1+2*C^2*x)*energy C x m z + (1+2*C*x)*d := by
  unfold energy
  have a := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*C*x by positivity)
  have b : 0 ≤ 4*C^3*x^2*z := by positivity
  linarith

theorem affine {v : ℕ → ℝ} {a d : ℝ}
    (ha : 1 ≤ a) (hd : 0 ≤ d) (h0 : v 0 = 0) {n : ℕ}
    (h : ∀ j < n, v (j+1) ≤ a*v j+d) :
    v n ≤ (n : ℝ)*d*a^n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have r := ih (fun i hi => h i (by omega))
    have h1 := mul_le_mul_of_nonneg_left r (show 0 ≤ a by linarith)
    have h2 := mul_le_mul_of_nonneg_left (one_le_pow₀ ha (n := n+1)) hd
    have h3 := h n (by omega)
    rw [pow_succ] at h2 ⊢
    push_cast
    linarith

/-- Uniform exponential bound on the cost of O(B) iterations. -/
theorem cost {C x k : ℝ} {n : ℕ} (hx : 0 ≤ x) (hk : (n : ℝ)*x ≤ k) :
    (1+2*C^2*x)^n ≤ Real.exp (2*C^2*k) := by
  have h : 1+2*C^2*x ≤ Real.exp (2*C^2*x) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  apply (pow_le_pow_left₀ (by positivity) h n).trans
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ 2*C^2 by positivity)]

/-- Iterate (15) of the smooth transport note through any given horizon.
Neither input bound needs to be assumed beyond that horizon. -/
theorem coupled {C x d k : ℝ} {n : ℕ} {m z : ℕ → ℝ}
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hd : 0 ≤ d) (hk : (n : ℝ)*x ≤ k)
    (h0 : m 0 = 0) (h1 : z 0 = 0) (hz : ∀ j ≤ n, 0 ≤ z j)
    (hm : ∀ j < n, m (j+1) ≤ m j+C*x*z j+d)
    (hn : ∀ j < n, z (j+1) ≤ z j/2+C*m j+d) :
    m n ≤ (n : ℝ)*((1+2*C*x)*d)*Real.exp (2*C^2*k) := by
  let v := fun i => energy C x (m i) (z i)
  have eq : v 0 = 0 := by simp [v,energy,h0,h1]
  have it : ∀ j < n, v (j+1) ≤ (1+2*C^2*x)*v j+(1+2*C*x)*d :=
    fun j hj => step hC hx (hz j hj.le) (hm j hj) (hn j hj)
  have ha : 1 ≤ 1+2*C^2*x := by
    linarith [show 0 ≤ 2*C^2*x by positivity]
  have h : m n ≤ v n := by
    simpa [v,energy] using
      (le_add_of_nonneg_right (show 0 ≤ 2*C*x*z n from
        mul_nonneg (by positivity) (hz n le_rfl)) (a := m n))
  exact (h.trans (affine ha (by positivity) eq it)).trans
    (mul_le_mul_of_nonneg_left (cost hx hk) (by positivity))

theorem stable {C M d : ℝ} {n : ℕ} {m z : ℕ → ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hd : 0 ≤ d) (h0 : z 0 = 0)
    (hm : ∀ j < n, m j ≤ M)
    (hz : ∀ j < n, z (j+1) ≤ z j/2+C*m j+d) :
    z n ≤ 2*(C*M+d) := by
  induction n with
  | zero => rw [h0]; positivity
  | succ n ih =>
    have p := ih (fun j hj => hm j (by omega)) (fun j hj => hz j (by omega))
    linarith [hz n (by omega),mul_le_mul_of_nonneg_left (hm n (by omega)) hC]

/-- The nonlinear term is dominated by the source beyond a fixed threshold.
u is the fourth root of the bootstrap bound. -/
theorem small_source {u B D s : ℝ} (hu : 0 ≤ u) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : u^4 ≤ D*B*s) (h' : D*B^2*u ≤ 1) : B*u^5 ≤ s := by
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ B*u by positivity),
            mul_le_mul_of_nonneg_right h' hs]

/-- Geometric summation of winding tails. The index t represents
the exponential of minus the terminal period times a fixed rate. -/
def winding : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => t + 16*winding n (t^2)

theorem winding_bound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (hs : 32*t ≤ 1) :
    winding n t ≤ 2*t := by
  induction n generalizing t with
  | zero => simp [winding, ht]
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right hs ht
    have h' := ih (t := t^2) (sq_nonneg _) (by nlinarith)
    rw [winding]
    nlinarith

/-- The number of available sites can be exponential in the initial B. -/
theorem volume {B c ε M : ℝ} (hB : 0 ≤ B) (hε : ε ≤ c/4)
    (hM : M ≤ Real.exp (ε*B)) :
    M * Real.exp (-c*B/2) ≤ Real.exp (-c*B/4) := by
  apply (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right hε hB]

/-- Exact cancellation of all per-site log factors, with signed errors. -/
theorem pressure {x y a b K v e f : ℝ} (hv : 0 ≤ v)
    (hx : |x - K - a| ≤ e) (hy : |y - v*K - b| ≤ f) :
    |(v*x-y)-(v*a-b)| ≤ v*e+f := by
  rw [show v*x-y-(v*a-b) = v*(x-K-a) - (y-v*K-b) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hv]
  exact add_le_add (mul_le_mul_of_nonneg_left hx hv) hy

end UnifiedTheory.Audit.WilsonSmoothFlow
