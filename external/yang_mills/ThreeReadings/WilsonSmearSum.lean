import WilsonBoxApprox
import WilsonAtomicSum

/-!
Exact quadrature for a smeared Wilson word. The site sums belong to a
single field observable. Products and concatenations factor within that
observable, so every factor still uses the same link configuration.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open YM YM.Lattice YM.Extraction
open scoped BigOperators

variable {G : YM.Gauge} (C : Family G) (N p : ℕ) {n m : ℕ}

def smearObservable (v : Fin n → C.book.Token) (t : Test n)
    (U : YM.Wilson.Config G (C.side N p)) : ℂ :=
  (C.S.a N : ℂ)^(4*n) * ∑ r : Fin n → Site (C.side N p),
    t (Order.cells C N p r) * ∏ i, C.seen (v i) (r i) U

theorem finiteSmear_moment (v : Fin n → C.book.Token) (t : Test n) (k : ℕ) :
    finiteSmear C N p v t k =
      approxMoment G (C.beta N p) (smearObservable C N p v t) k := by
  unfold finiteSmear finiteNumeric
  simp_rw [approxMoment_sum]
  simp only [smearObservable, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
  ring

theorem finiteSmear_sum (v : Fin n → C.book.Token) (t : Test n) (k : ℕ) :
    finiteSmear C N p v t k =
      (∑ x : Edge (Site (C.side N p)) → Letter G k,
        ((fieldWeight G k x * YM.Wilson.bare (C.beta N p) (fieldValue G k x) : ℝ) : ℂ) *
          smearObservable C N p v t (fieldValue G k x)) /
        (approxPartition G (C.side N p) (C.beta N p) k : ℂ) := by
  rw [finiteSmear_moment, approxMoment_sum, div_eq_inv_mul]

/-- The lattice four-volume is included once for each insertion. -/
def letterSmear (v : C.book.Token) (w : Site (C.side N p) → ℂ)
    (U : YM.Wilson.Config G (C.side N p)) : ℂ :=
  (C.S.a N : ℂ)^4 * ∑ y, w y * C.seen v y U

def wordSmear (v : Fin n → C.book.Token) (w : Fin n → Site (C.side N p) → ℂ)
    (U : YM.Wilson.Config G (C.side N p)) : ℂ :=
  ∏ i, letterSmear C N p (v i) (w i) U

/-- The hypothesis is needed only on the sampled cell tuples. -/
theorem smearObservable_product (v : Fin n → C.book.Token) (t : Test n)
    (w : Fin n → Site (C.side N p) → ℂ)
    (ht : ∀ r, t (Order.cells C N p r) = ∏ i, w i (r i))
    (U : YM.Wilson.Config G (C.side N p)) :
    smearObservable C N p v t U = wordSmear C N p v w U := by
  unfold smearObservable wordSmear letterSmear
  rw [Finset.prod_mul_distrib, Fin.prod_const, ← pow_mul,
    Fintype.prod_sum (fun (i : Fin n) (y : Site (C.side N p)) => w i y * C.seen (v i) y U)]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ht, Finset.prod_mul_distrib]

theorem finiteSmear_product_sum (v : Fin n → C.book.Token) (t : Test n)
    (w : Fin n → Site (C.side N p) → ℂ)
    (ht : ∀ r, t (Order.cells C N p r) = ∏ i, w i (r i)) (k : ℕ) :
    finiteSmear C N p v t k =
      (∑ x : Edge (Site (C.side N p)) → Letter G k,
        ((fieldWeight G k x * YM.Wilson.bare (C.beta N p) (fieldValue G k x) : ℝ) : ℂ) *
          ∏ i, letterSmear C N p (v i) (w i) (fieldValue G k x)) /
        (approxPartition G (C.side N p) (C.beta N p) k : ℂ) := by
  rw [finiteSmear_sum]
  simp_rw [smearObservable_product C N p v t w ht, wordSmear]

theorem wordSmear_empty (v : Fin 0 → C.book.Token) (w : Fin 0 → Site (C.side N p) → ℂ)
    (U : YM.Wilson.Config G (C.side N p)) :
    wordSmear C N p v w U = 1 := by
  simp only [wordSmear, Fin.prod_univ_zero]

theorem wordSmear_perm (v : Fin n → C.book.Token) (w : Fin n → Site (C.side N p) → ℂ)
    (σ : Equiv.Perm (Fin n)) (U : YM.Wilson.Config G (C.side N p)) :
    wordSmear C N p (v ∘ σ) (w ∘ σ) U = wordSmear C N p v w U :=
  Equiv.prod_comp σ (fun i => letterSmear C N p (v i) (w i) U)

theorem wordSmear_append (v : Fin n → C.book.Token) (v' : Fin m → C.book.Token)
    (w : Fin n → Site (C.side N p) → ℂ) (w' : Fin m → Site (C.side N p) → ℂ)
    (U : YM.Wilson.Config G (C.side N p)) :
    wordSmear C N p (Fin.append v v') (Fin.append w w') U =
      wordSmear C N p v w U * wordSmear C N p v' w' U := by
  simp only [wordSmear, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- Group all letters attached to the same label, retaining empty fibers. -/
theorem wordSmear_regroup {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : Fin n → C.book.Token) (w : Fin n → Site (C.side N p) → ℂ)
    (label : Fin n → ι) (U : YM.Wilson.Config G (C.side N p)) :
    wordSmear C N p v w U =
      ∏ j, ∏ i : {i // label i = j}, letterSmear C N p (v i.val) (w i.val) U :=
  (Fintype.prod_fiberwise label (fun i => letterSmear C N p (v i) (w i) U)).symm

/-- Product windows supplied on physical space are evaluated at the actual
right-closed cell representatives. -/
theorem smearObservable_physical_product (v : Fin n → C.book.Token) (t : Test n)
    (w : Fin n → E4 → ℂ)
    (ht : ∀ r, t (Order.cells C N p r) = ∏ i, w i (Order.cells C N p r i))
    (U : YM.Wilson.Config G (C.side N p)) :
    smearObservable C N p v t U =
      ∏ i, ((C.S.a N : ℂ)^4 * ∑ y, w i (C.S.place y) * C.seen (v i) y U) :=
  smearObservable_product C N p v t (fun i y => w i (C.S.place y)) ht U

theorem smearObservable_empty (v : Fin 0 → C.book.Token) (t : Test 0)
    (U : YM.Wilson.Config G (C.side N p)) :
    smearObservable C N p v t U = t (Order.cells C N p Fin.elim0) := by
  rw [smearObservable, Fintype.sum_subsingleton _ Fin.elim0, Fin.prod_univ_zero]
  simp

/-- An empty insertion keeps the value of its test on the empty tuple. -/
theorem finiteSmear_empty (v : Fin 0 → C.book.Token) (t : Test 0) (k : ℕ) :
    finiteSmear C N p v t k = t (Order.cells C N p Fin.elim0) := by
  rw [finiteSmear_sum]
  simp_rw [smearObservable_empty]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← approxPartition_sum,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (approxPartition_pos G k _ _).ne')]

/-- The test can correlate the letters provided it is reindexed with them. -/
theorem smearObservable_perm (v : Fin n → C.book.Token) (t t' : Test n)
    (σ : Equiv.Perm (Fin n))
    (ht : ∀ r, t' (Order.cells C N p (r ∘ σ)) = t (Order.cells C N p r))
    (U : YM.Wilson.Config G (C.side N p)) :
    smearObservable C N p (v ∘ σ) t' U = smearObservable C N p v t U := by
  unfold smearObservable
  congr 1
  let e := σ.symm.arrowCongr (Equiv.refl (Site (C.side N p)))
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun r _ => ?_
  change t' (Order.cells C N p (r ∘ σ)) * (∏ i, C.seen (v (σ i)) (r (σ i)) U) = _
  rw [ht, Equiv.prod_comp σ (fun i => C.seen (v i) (r i) U)]

theorem finiteSmear_perm (v : Fin n → C.book.Token) (t t' : Test n)
    (σ : Equiv.Perm (Fin n))
    (ht : ∀ r, t' (Order.cells C N p (r ∘ σ)) = t (Order.cells C N p r)) (k : ℕ) :
    finiteSmear C N p (v ∘ σ) t' k = finiteSmear C N p v t k := by
  rw [finiteSmear_moment, finiteSmear_moment,
    funext (smearObservable_perm C N p v t t' σ ht)]

/-- Two blocks can have arbitrary internal test dependence. -/
theorem smearObservable_append (v : Fin n → C.book.Token) (v' : Fin m → C.book.Token)
    (t : Test n) (t' : Test m) (s : Test (n+m))
    (ht : ∀ r r', s (Order.cells C N p (Fin.append r r')) =
      t (Order.cells C N p r) * t' (Order.cells C N p r'))
    (U : YM.Wilson.Config G (C.side N p)) :
    smearObservable C N p (Fin.append v v') s U =
      smearObservable C N p v t U * smearObservable C N p v' t' U := by
  unfold smearObservable
  rw [Nat.mul_add, pow_add, ← Equiv.sum_comp (Fin.appendEquiv (α := Site (C.side N p)) n m),
    Fintype.sum_prod_type]
  symm
  rw [mul_mul_mul_comm]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [show s (Order.cells C N p ((Fin.appendEquiv n m) (r, r'))) = _ from ht r r']
  simp only [Fin.appendEquiv_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  exact mul_mul_mul_comm _ _ _ _

theorem finiteSmear_append (v : Fin n → C.book.Token) (v' : Fin m → C.book.Token)
    (t : Test n) (t' : Test m) (s : Test (n+m))
    (ht : ∀ r r', s (Order.cells C N p (Fin.append r r')) =
      t (Order.cells C N p r) * t' (Order.cells C N p r')) (k : ℕ) :
    finiteSmear C N p (Fin.append v v') s k =
      approxMoment G (C.beta N p)
        (fun U => smearObservable C N p v t U * smearObservable C N p v' t' U) k := by
  rw [finiteSmear_moment, funext (smearObservable_append C N p v v' t t' s ht)]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
