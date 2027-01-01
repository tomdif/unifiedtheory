/-
Checks the complete jet algebra for DG(V)z + D_V div_V z = L_V z.
These are algebraic ingredients, not a formal PDE or interval-verifier proof.
-/
import UnifiedTheory.LayerA.NonabelianWilsonObservable

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.LayerA.YangMillsLinearCorrection

open NonabelianYangMillsLocal

section Ring
variable {R : Type*} [Ring R]

def curvature (a b ay bx : R) : R := bx - ay + comm a b

def variation (a b u v uy vx : R) : R := vx - uy + comm u b + comm a v

def divergence (a b u v ux vy : R) : R := ux + comm a u + vy + comm b v

def laplaceJet (a b ax b_y u ux uy uxx uyy : R) : R :=
  uxx + comm ax u + comm a ux + comm a ux + comm a (comm a u) +
  uyy + comm b_y u + comm b uy + comm b uy + comm b (comm b u)

theorem linearization_one
    (a b ax ay bx b_y u v ux uy vx vy uxx uyy vxy : R) :
    -comm v (curvature a b ay bx) -
      (vxy - uyy + comm uy b + comm u b_y + comm ay v + comm a vy +
        comm b (variation a b u v uy vx)) +
      (uxx + comm ax u + comm a ux + vxy + comm bx v + comm b vx +
        comm a (divergence a b u v ux vy)) =
      laplaceJet a b ax b_y u ux uy uxx uyy -
        comm v (curvature a b ay bx) - comm v (curvature a b ay bx) := by
  dsimp [curvature, variation, divergence, laplaceJet, NonabelianYangMillsLocal.comm]
  noncomm_ring

theorem linearization_two
    (a b ax ay bx b_y u v ux uy vx vy vxx vyy uxy : R) :
    comm u (curvature a b ay bx) +
      (vxx - uxy + comm ux b + comm u bx + comm ax v + comm a vx +
        comm a (variation a b u v uy vx)) +
      (uxy + comm ay u + comm a uy + vyy + comm b_y v + comm b vy +
        comm b (divergence a b u v ux vy)) =
      laplaceJet a b ax b_y v vx vy vxx vyy +
        comm u (curvature a b ay bx) + comm u (curvature a b ay bx) := by
  dsimp [curvature, variation, divergence, laplaceJet, NonabelianYangMillsLocal.comm]
  noncomm_ring

end Ring
end UnifiedTheory.LayerA.YangMillsLinearCorrection
