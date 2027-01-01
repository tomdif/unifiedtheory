import Mathlib

namespace UnmeasuredLorentzSeam

/-- Lie algebra of the excess boost E = K - βL. The Levi-Civita component
and the factor i of a Hermitian realization have been absorbed into z,w. -/
theorem excess_bracket {g : Type*} [LieRing g] [LieAlgebra ℝ g]
    (a b c d z w : g) (β : ℝ)
    (hKK : ⁅a,b⁆ = -z) (hLL : ⁅c,d⁆ = z)
    (hKL : ⁅a,d⁆ = w) (hLK : ⁅c,b⁆ = w) :
    ⁅a-β • c,b-β • d⁆ = (-(1+β^2)) • z - (2*β) • (w-β • z) := by
  simp only [lie_sub, sub_lie, lie_smul, smul_lie, hKK, hKL, hLK, hLL,
    smul_sub, smul_smul]
  module

/-- A coherent sign reversal cancels the part of a loop generator leaving the code. -/
theorem reflected_loop_generator {A : Type*} [Ring A] (p h : A) (hp : p*p=p) :
    (h + (2*p-1)*h*(2*p-1))*p = 2*p*h*p := by
  have hr : (2*p-1)*p = p := by
    rw [sub_mul, mul_assoc, hp, one_mul]
    noncomm_ring
  calc
    _ = h*p + ((2*p-1)*h)*((2*p-1)*p) := by noncomm_ring
    _ = _ := by rw [hr]; noncomm_ring

/-- The crossed invariant of L+iK=(1+iβ)(l+ik) extracts the four-dimensional wedge. -/
theorem crossed_bivector (β x y : ℝ) :
    (1-β^2)*(2*β*x+(1-β^2)*y) - 2*β*((1-β^2)*x-2*β*y) =
    (1+β^2)^2*y := by ring

/-- A real invariant bilinear pairing vanishing on purely spatial pairs has
only one coefficient left, including at β=0 and β=±1. -/
theorem unique_crossed_pairing (β u v : ℝ) (h : (1-β^2)*u+2*β*v=0) :
    ∃! t : ℝ, u=(-2*β)*t ∧ v=(1-β^2)*t := by
  have hp : 0 < (1+β^2)^2 := by positivity
  refine ⟨((1-β^2)*v-2*β*u)/(1+β^2)^2, ⟨?_,?_⟩, ?_⟩
  · field_simp [hp.ne']
    linear_combination (1-β^2)*h
  · field_simp [hp.ne']
    linear_combination (2*β)*h
  · rintro t ⟨hu,hv⟩
    rw [eq_div_iff hp.ne', hu, hv]
    ring

/-- Errors for successive, possibly noncommuting, isometric transports on a
moving reference state. The sum gives the necessary scale for this estimate. -/
theorem history_distance_bound {H : Type*} [PseudoMetricSpace H]
    (u v : ℕ → H) (step : ℕ → H → H) (hi : ∀ k, Isometry (step k))
    (hu : ∀ k, u (k+1) = step k (u k)) (n : ℕ) :
    dist (u n) (v n) ≤ dist (u 0) (v 0) +
      ∑ k ∈ Finset.range n, dist (step k (v k)) (v (k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hu n, Finset.sum_range_succ]
    calc
      _ ≤ dist (step n (u n)) (step n (v n)) + dist (step n (v n)) (v (n+1)) :=
        dist_triangle _ _ _
      _ ≤ _ := by rw [(hi n).dist_eq]; linarith

/-- The expectation of interchange on a product x ⊗ y factors into
the two one-port overlaps, in any finite orthonormal basis. -/
theorem product_interchange_overlap {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    (∑ i, ∑ j, star (x i * y j) * (y i * x j)) =
      (∑ i, star (x i) * y i) * (∑ j, star (y j) * x j) := by
  simp only [Finset.sum_mul, Finset.mul_sum, star_mul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The amplitude for a coherent interchange followed by the reverse boost. -/
theorem interchange_return (c s q : ℂ) (h : c^2+s^2=1) :
    (c-Complex.I*s)*(c+Complex.I*s*q) =
      1-(s^2+Complex.I*s*c)*(1-q) := by
  calc
    _ = (c^2+s^2)-(s^2+Complex.I*s*c)*(1-q) := by
      linear_combination -(s^2*q)*Complex.I_sq
    _ = _ := by rw [h]

/-- Signed defect between one angular step and two steps on the same pair. -/
theorem half_angle_interchange_defect (x : ℝ) :
    (Real.cos x - 1) - 2 * (Real.cos (x/2) - 1) =
      2 * Real.cos (x/2) * (Real.cos (x/2) - 1) := by
  conv_lhs => arg 1; arg 1; rw [show x = 2*(x/2) by ring, Real.cos_two_mul]
  ring

/-- A spectral projection with a small geometric overlap forces a visibility cost. -/
theorem overlap_visibility_cost (a r eta visibility window miss : ℝ)
    (ha : 0 ≤ a) (hover : a ≤ window + miss) (hwindow : window ≤ a/2)
    (hcost : (r*eta)^2 * miss^2 ≤ 2*(1-visibility)) :
    visibility ≤ 1 - a^2*r^2*eta^2/8 := by
  have hm : a/2 ≤ miss := by linarith
  have hs : (a/2)^2 ≤ miss^2 := by gcongr
  have ht := mul_le_mul_of_nonneg_left hs (sq_nonneg (r*eta))
  linarith only [ht, hcost]

/-- Exact subdivision and an error of order t² imply zero error at finite t.
The hypotheses are the subdivided bound at one fixed finite angle. -/
theorem subdivision_rigidity (err budget : ℝ) (he : 0 ≤ err)
    (h : ∀ n : ℕ, 0 < n → (n : ℝ) * err ≤ budget) : err = 0 := by
  by_contra hne
  have hp : 0 < err := lt_of_le_of_ne he (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (budget / err))
  have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hnb : budget / err < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  exact (not_lt_of_ge (h n (by exact_mod_cast hn0))) ((div_lt_iff₀ hp).mp hnb)

/-- An exactly composable isometric flow with o(|t|) displacement on v fixes v
at every finite time. For a signed phase, take A(t) = exp(-ibt) T(t). -/
theorem calibrated_flow_fixes_state {H : Type*} [MetricSpace H] (A : ℝ → H → H) (v : H)
    (hi : ∀ s, Isometry (A s)) (hid : A 0 v = v)
    (hadd : ∀ s t x, A (s+t) x = A s (A t x))
    (hcal : ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
      ∀ s : ℝ, |s| ≤ d → dist (A s v) v ≤ e*|s|) (t : ℝ) : A t v = v := by
  have steps (s : ℝ) (n : ℕ) :
      dist (A ((n : ℝ)*s) v) v ≤ (n : ℝ)*dist (A s v) v := by
    induction n with
    | zero => simp [hid]
    | succ n ih =>
      have hs : ((n+1 : ℕ) : ℝ)*s = s+(n : ℝ)*s := by push_cast; ring
      calc
        _ = dist (A s (A ((n : ℝ)*s) v)) v := by rw [hs, hadd]
        _ ≤ dist (A s (A ((n : ℝ)*s) v)) (A s v) + dist (A s v) v := dist_triangle _ _ _
        _ ≤ (n : ℝ)*dist (A s v) v + dist (A s v) v := by rw [(hi s).dist_eq]; linarith
        _ = _ := by push_cast; ring
  by_contra hne
  have hp := dist_pos.mpr hne
  let e := dist (A t v) v / (1+|t|)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨d,hd,hs⟩ := hcal e he
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (|t|/d))
  have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hnd : |t|/d < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hsmall : |t/(n : ℝ)| ≤ d := by
    rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    linarith [(div_lt_iff₀ hd).mp hnd]
  have hr : (n : ℝ)*(t/n) = t := by field_simp
  have hb := steps (t/n) n
  rw [hr] at hb
  have hc := mul_le_mul_of_nonneg_left (hs _ hsmall) hn0.le
  have hcancel : (n : ℝ)*(e*|t/(n : ℝ)|) = e*|t| := by
    rw [abs_div, abs_of_pos hn0]; field_simp
  rw [hcancel] at hc
  have heq : e*(1+|t|) = dist (A t v) v := by dsimp [e]; field_simp
  nlinarith

#print axioms calibrated_flow_fixes_state
#print axioms subdivision_rigidity
#print axioms overlap_visibility_cost
#print axioms half_angle_interchange_defect
#print axioms product_interchange_overlap
#print axioms interchange_return
#print axioms history_distance_bound
#print axioms excess_bracket
#print axioms reflected_loop_generator
#print axioms crossed_bivector
#print axioms unique_crossed_pairing
end UnmeasuredLorentzSeam
