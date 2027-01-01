/-
Full nonlinear spatial-jet identities for repeated relative-gauge correction.
The time-component terms are retained explicitly. These algebraic identities do
not formalize the parabolic existence theorem or the numerical verifier.
-/
import UnifiedTheory.LayerA.YangMillsLinearCorrection

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.LayerA.YangMillsIteratedCorrection

open NonabelianYangMillsLocal YangMillsLinearCorrection

section Ring
variable {R : Type*} [Ring R]

def heatOne (a b ay bx b_y ayy bxy : R) : R :=
  -(bxy - ayy + comm ay b + comm a b_y) - comm b (curvature a b ay bx)

def heatTwo (a b ax ay bx axy bxx : R) : R :=
  bxx - axy + comm ax b + comm a bx + comm a (curvature a b ay bx)

def divergenceX (a b ax bx u v ux vx uxx vxy : R) : R :=
  uxx + comm ax u + comm a ux + vxy + comm bx v + comm b vx

def divergenceY (a b ay b_y u v uy vy uxy vyy : R) : R :=
  uxy + comm ay u + comm a uy + vyy + comm b_y v + comm b vy

def quadraticOne (a b u v ux uy vx : R) : R :=
  comm u (ux + comm a u) +
  comm v (uy + comm b u) + comm v (uy + comm b u) - comm v (vx + comm a v)

def quadraticTwo (a b u v uy vx vy : R) : R :=
  comm u (vx + comm a v) + comm u (vx + comm a v) - comm u (uy + comm b u) +
  comm v (vy + comm b v)

theorem nonlinear_recenter_one
    (a b ax ay bx b_y ayy bxy u v ux uy vx vy uxx uyy vxy psi psix : R) :
    heatOne (a+u) (b+v) (ay+uy) (bx+vx) (b_y+vy) (ayy+uyy) (bxy+vxy) +
      psix + divergenceX a b ax bx u v ux vx uxx vxy +
      comm (a+u) (psi + divergence a b u v ux vy) =
    heatOne a b ay bx b_y ayy bxy + psix + comm a psi +
      laplaceJet a b ax b_y u ux uy uxx uyy -
      comm v (curvature a b ay bx) - comm v (curvature a b ay bx) +
      comm u psi + quadraticOne a b u v ux uy vx + comm v (comm v u) := by
  dsimp [heatOne, divergenceX, divergence, laplaceJet, curvature, quadraticOne,
    NonabelianYangMillsLocal.comm]
  noncomm_ring

theorem nonlinear_recenter_two
    (a b ax ay bx b_y axy bxx u v ux uy vx vy uxy vxx vyy psi psiy : R) :
    heatTwo (a+u) (b+v) (ax+ux) (ay+uy) (bx+vx) (axy+uxy) (bxx+vxx) +
      psiy + divergenceY a b ay b_y u v uy vy uxy vyy +
      comm (b+v) (psi + divergence a b u v ux vy) =
    heatTwo a b ax ay bx axy bxx + psiy + comm b psi +
      laplaceJet a b ax b_y v vx vy vxx vyy +
      comm u (curvature a b ay bx) + comm u (curvature a b ay bx) +
      comm v psi + quadraticTwo a b u v uy vx vy + comm u (comm u v) := by
  dsimp [heatTwo, divergenceY, divergence, laplaceJet, curvature, quadraticTwo,
    NonabelianYangMillsLocal.comm]
  noncomm_ring

end Ring
end UnifiedTheory.LayerA.YangMillsIteratedCorrection
