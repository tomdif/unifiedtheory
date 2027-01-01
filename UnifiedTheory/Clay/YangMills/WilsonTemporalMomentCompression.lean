import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! Exact transfer moments under compression to the span of the first
iterates of a source. The symmetric map `P` may be taken to be the
orthogonal projection onto that span. -/

namespace UnifiedTheory.Clay.YangMills.WilsonTemporalMomentCompression

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem even_moment (T : Module.End ℝ V) (hs : T.IsSymmetric)
    (v : V) (k : ℕ) :
    inner ℝ v ((T ^ (k + k)) v) = inner ℝ ((T ^ k) v) ((T ^ k) v) := by
  rw [pow_add, Module.End.mul_apply, ← hs.pow k v ((T ^ k) v)]

private theorem odd_moment (T : Module.End ℝ V) (hs : T.IsSymmetric)
    (v : V) (k : ℕ) :
    inner ℝ v ((T ^ (k + (k + 1))) v) =
      inner ℝ ((T ^ k) v) (T ((T ^ k) v)) := by
  rw [pow_add, Module.End.mul_apply, ← hs.pow k v ((T ^ (k + 1)) v),
    pow_succ', Module.End.mul_apply]

/-- The compression reproduces all diagonal moments through order
`2 * d + 1`. The odd moments require just one more application of the
original transfer inside the quadratic form. -/
theorem compression_moments (T P : Module.End ℝ V)
    (hs : T.IsSymmetric) (hp : P.IsSymmetric) (v : V) (d : ℕ)
    (hfix : ∀ k ≤ d, P ((T ^ k) v) = (T ^ k) v) (k : ℕ) (hk : k ≤ d) :
    let J := P * T * P
    inner ℝ v ((J ^ (k + k)) v) = inner ℝ v ((T ^ (k + k)) v) ∧
    inner ℝ v ((J ^ (k + (k + 1))) v) = inner ℝ v ((T ^ (k + (k + 1))) v) := by
  let J := P * T * P
  have hJ : J.IsSymmetric := by
    intro x y
    change inner ℝ (P (T (P x))) y = inner ℝ x (P (T (P y)))
    rw [hp, hs, hp]
  have heq : ∀ i ≤ d, (J ^ i) v = (T ^ i) v := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        ih (by omega)]
      change P (T (P ((T ^ i) v))) = T ((T ^ i) v)
      rw [hfix i (by omega)]
      simpa [pow_succ', Module.End.mul_apply] using hfix (i + 1) hi
  change inner ℝ v ((J ^ (k + k)) v) = _ ∧ inner ℝ v ((J ^ (k + (k + 1))) v) = _
  constructor
  · rw [even_moment J hJ, even_moment T hs, heq k hk]
  · rw [odd_moment J hJ, odd_moment T hs, heq k hk]
    change inner ℝ ((T ^ k) v) (P (T (P ((T ^ k) v)))) = _
    rw [← hp, hfix k hk]

end UnifiedTheory.Clay.YangMills.WilsonTemporalMomentCompression
