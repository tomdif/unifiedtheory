import Mathlib

/-! Linear algebra at a spatial seam. Three real coordinates per
crossing link enter two real spatial plaquette traces per site. -/

namespace UnifiedTheory.Clay.YangMills.WilsonSeamTraceRank

/-- Dimension of the invisible spatial tangents, for every differential. -/
theorem spatial_trace_nullity (n : ℕ)
    (J : (Fin (3*n) → ℝ) →ₗ[ℝ] (Fin (2*n) → ℝ)) :
    n ≤ Module.finrank ℝ (LinearMap.ker J) := by
  have heq := J.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_le (LinearMap.range J)
  simp only [Module.finrank_pi, Fintype.card_fin] at heq hle
  omega

/-- With k interior cuts and V spatial sites a pinned bridge has
3V(3k+1) free real coordinates after fixing the temporal forest and
3V(2k+1) variable plaquette traces. -/
theorem pinned_bridge_trace_nullity (k V : ℕ)
    (J : (Fin (3*V*(3*k+1)) → ℝ) →ₗ[ℝ] (Fin (3*V*(2*k+1)) → ℝ)) :
    3*V*k ≤ Module.finrank ℝ (LinearMap.ker J) := by
  have heq := J.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_le (LinearMap.range J)
  simp only [Module.finrank_pi, Fintype.card_fin] at heq hle
  have h : 3*V*(3*k+1) = 3*V*(2*k+1) + 3*V*k := by ring
  omega

/-- At the explicit spacetime configuration, two temporal rows pin
the i and j components. The remaining spatial row pins k even with
its coupling to the neighboring i component. -/
theorem temporal_rows_pin_spatial_seam {ι : Type*} (neighbor : ι → ι)
    (s t : ℝ) (hs : s ≠ 0) (i j k : ι → ℝ)
    (hi : ∀ x, s * i x = 0) (hj : ∀ x, s * j x = 0)
    (hk : ∀ x, -s * k x + t * i (neighbor x) = 0) :
    (∀ x, i x = 0) ∧ (∀ x, j x = 0) ∧ ∀ x, k x = 0 := by
  have h₁ (x : ι) : i x = 0 := (mul_eq_zero.mp (hi x)).resolve_left hs
  refine ⟨h₁, fun x => (mul_eq_zero.mp (hj x)).resolve_left hs, ?_⟩
  intro x
  have h := hk x
  rw [h₁ (neighbor x), mul_zero, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hs)

end UnifiedTheory.Clay.YangMills.WilsonSeamTraceRank
