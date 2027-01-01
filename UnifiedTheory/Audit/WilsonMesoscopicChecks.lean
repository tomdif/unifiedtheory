/-
  Local curl, frame gluing and limiting form algebra for the adjoint scalar.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonMesoscopicChecks
open Finset
open scoped RealInnerProductSpace


theorem closed_curl (a b c x y z : ℝ) :
    a*(b*z-c*y)-b*(a*z-c*x)+c*(a*y-b*x)=0 := by ring

theorem rotation_from_chord (t u : ℝ) (h : t^2+u=1) :
    8*u ≤ 16*(1-t) := by nlinarith [sq_nonneg (1-t)]

theorem projected_path (a h k : ℝ) : a-(k-h)=h+a-k := by ring

theorem zero_sum_subtract (p q u v c : ℝ) :
    (p-q)*(u-c)+(q-p)*(v-c)=(p-q)*u+(q-p)*v := by ring

theorem overlap_difference (p q a c r v : ℝ) :
    p*a*v-r*q*c*v = p*(a-r*c)*v + r*(p-q)*c*v := by ring

theorem scaled_derivative (s a r b f g : ℝ) (h : r^2=1) :
    s*(a*f-b*g)=a*(s*(f-r*g))+(s*(a-r*b))*(r*g) := by
  have hh := congrArg (fun z : ℝ => s*b*g*z) h
  dsimp at hh
  linarith

theorem recovery_product (a r b f g s : ℝ) :
    s*(a*f-r*b*g)=a*(s*(f-g))+s*(a-r*b)*g := by ring

theorem split_affine (a δ τ E N P : ℝ)
    (h : a*((1-δ)*N-δ*E) ≤ E-P+(2*τ+τ^2)*E) :
    a*(1-δ)*N+P ≤ (1+2*τ+τ^2+a*δ)*E := by linarith

theorem orthogonal_remainder (x p : ℝ) (h : x*p=p^2) :
    (x-p)^2=x^2-p^2 := by nlinarith

theorem trace_squeeze (a t u e c : ℝ) (h : t+u ≤ 3*a+e)
    (h' : 3*a-c ≤ t) : u ≤ c+e := by linarith

theorem complement_bound (t v x y z c a s : ℝ)
    (h : v+x+y+z=t) (ht : t ≤ 3*a+c)
    (hx : a*(1-s)-c ≤ x) (hy : a-c ≤ y) (hz : a-c ≤ z) :
    v ≤ a*s+4*c := by linarith

theorem frame_defect (x a : ℝ) :
    x^2-(a*x)^2=(1-a^2)*x^2 := by ring

theorem mean_block (a b c : ℝ) :
    (a-b)^2 ≤ 2*((a-c)^2+(b-c)^2) := by nlinarith [sq_nonneg (a+b-2*c)]

theorem energy_combine (t m p n d a : ℝ)
    (hp : p ≤ t-m) (hd : d ≤ p) (hm : a*n ≤ m) :
    d+a*n ≤ t := by linarith

theorem count_squeeze (u t v y e : ℝ) (h : u ≤ t) (k : t ≤ v)
    (hu : y-e ≤ u) (hv : v ≤ y+e) : |t-y| ≤ e :=
  abs_le.mpr ⟨by linarith, by linarith⟩

end UnifiedTheory.Audit.WilsonMesoscopicChecks
