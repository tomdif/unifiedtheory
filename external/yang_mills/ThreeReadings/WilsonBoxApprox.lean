import WilsonBoxGap
import WilsonQuadrature

/-!
The same finite inversion-symmetric link measure approximates every
ordinary cube and every fixed Wilson test, with the actual lattice beta.
Only continuity of the cylinder is used at each fixed regulator.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction MeasureTheory Filter WilsonPhaseTransfer
open scoped Topology

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order)

def finiteCube (R : Side) (N p k : ℕ) :=
  Real.log (approxPartition G (2*R*C.S.denominator N) (C.beta N p) k)

def finiteDifference (R : Side) (N p k : ℕ) :=
  16 * finiteCube C R N p k - finiteCube C (2*R) N p k

theorem cube_limit (R : Side) (N p : ℕ) :
    Tendsto (finiteCube C R N p) atTop (𝓝 (logCube C R N p)) :=
  (partition_limit G (2*R*C.S.denominator N) (C.beta N p)).log (YM.Wilson.partition_pos _).ne'

theorem difference_limit (R : Side) (N p : ℕ) :
    Tendsto (finiteDifference C R N p) atTop (𝓝 (difference C R N p)) :=
  ((cube_limit C R N p).const_mul 16).sub (cube_limit C (2*R) N p)

variable {n : ℕ}

def finiteNumeric (N p : ℕ) (v : Fin n → C.book.Token)
    (r : Fin n → Site (C.side N p)) (k : ℕ) :=
  approxMoment G (n := C.side N p) (C.beta N p)
    (fun U => ∏ i, C.seen (v i) (r i) U) k

theorem numeric_limit (N p : ℕ) (v : Fin n → C.book.Token) (r : Fin n → Site (C.side N p)) :
    Tendsto (finiteNumeric C N p v r) atTop (𝓝 (C.numeric N p v r)) :=
  moment_limit G (n := C.side N p) (C.beta N p)
    (continuous_finsetProd _ fun i _ => C.continuousO N p (v i).1 (v i).2 (r i))

def finiteSmear (N p : ℕ) (v : Fin n → C.book.Token) (t : Test n) (k : ℕ) :=
  (C.S.a N : ℂ)^(4*n) * ∑ r : Fin n → Site (C.side N p),
    t (Order.cells C N p r) * finiteNumeric C N p v r k

theorem smear_limit (N p : ℕ) (v : Fin n → C.book.Token) (t : Test n) :
    Tendsto (finiteSmear C N p v t) atTop (𝓝 (Order.smears C N p v t)) := by
  unfold finiteSmear Order.smears
  exact (tendsto_finsetSum _ fun r _ => (numeric_limit C N p v r).const_mul _).const_mul _

end UnifiedTheory.Clay.YangMills.WilsonBox
end
