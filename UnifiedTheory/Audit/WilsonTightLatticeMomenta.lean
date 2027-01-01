import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Integer geometry and frequency-loop checks from WILSON_TIGHT_LATTICE_MOMENTA.
Periods are in ticks. Fractions are cleared before the identities. The Wilson
trace comparisons, compactness, moment approximation and limits are on paper.
-/
namespace UnifiedTheory.Audit.WilsonTightLatticeMomenta

theorem new_columns_same_diagonal (x t a b m l : ℤ)
    (h : m*(t+a)=l*x) (hs : m*a=l*b) :
    m*(t-a) + l*b = m*t ∧ m*a-l*x = -(m*t) ∧
    -(l*(x-b)) = -(m*t) := by
  constructor
  · linarith
  constructor <;> linarith

theorem crossing_area (x t a b m l : ℤ)
    (h : m*(t+a)=l*x) (hs : m*a=l*b) :
    m*(x*t-(t-a)*(x-b))=2*m*t*b := by
  have ha := congrArg (fun z : ℤ => z*b) h
  have hb := congrArg (fun z : ℤ => z*x) hs
  dsimp at ha hb
  linarith

theorem closing_height (x t a A B m l : ℤ)
    (h : m*(t+a)=l*x) (hs : A*l+B*m=1) :
    m*(A*(t+a)+B*x)=x := by
  have ha := congrArg (fun z : ℤ => z*A) h
  have hb := congrArg (fun z : ℤ => z*x) hs
  dsimp at ha hb
  linarith

theorem closing_change (a b m l A B : ℤ)
    (h : m*a=l*b) (hs : A*l+B*m=1) :
    l*(A*a+B*b)=a := by
  have ha := congrArg (fun z : ℤ => z*B) h
  have hb := congrArg (fun z : ℤ => z*a) hs
  dsimp at ha hb
  linarith

theorem crossed_width (x l b : ℤ) : l*x-2*(l*b) = l*(x-2*b) := by ring

theorem return_width (x l b : ℤ) :
    l*(x-2*b) - 2*(l*b) = l*(x-4*b) := by ring

theorem inner_clock (x b : ℤ) : (x-b) - ((x-2*b)-b) = 2*b := by ring

theorem outer_clock (x l b : ℤ) :
    (l*x-2*(l*b))-l*b - l*(x-4*b) = l*b := by ring

theorem repeated_return (x l b k : ℤ) : x-(l*k)*(4*b)=x-4*k*(l*b) := by ring

theorem middle_divisor (n b m i j : ℤ)
    (h : n=2*b*((m+1)^2*i+m*(m+1)+m^2*j)) :
    n-2*i*(m+1)*b=2*m*(b*((m+1)*i+(m+1)+m*j)) := by
  rw [h]
  ring

theorem closed_loop (n b m i j : ℤ)
    (h : n=2*b*((m+1)^2*i+m*(m+1)+m^2*j)) :
    (m+1)*(n-2*i*(m+1)*b)-m*(2*(m+1)*b+2*j*m*b)=m*n := by
  rw [h]
  ring

theorem four_changes (n a c L M R : ℤ) :
    n+4*M*(a+c)-4*M*a+4*R*(a+L)-4*R*a=n+4*(M*c+R*L) := by ring

theorem two_remainders (n a B L M R : ℤ) :
    n+4*M*(a+L*B)-4*M*a+4*R*(a+L)-4*R*a=n+4*L*(M*B+R) := by ring

theorem doubled_shift (n v : ℤ) : 2*n-2*(2*v)=2*(n-2*v) := by ring

theorem small_residue (p k j q : ℤ) (hq : 0 < q)
    (hlo : -q < p-2*k) (hhi : p-2*k < q)
    (h : p-2*k=q*j) : p=2*k := by
  by_cases hz : j=0
  · rw [hz] at h
    linarith
  have hn : j ≤ -1 ∨ 1 ≤ j := by omega
  rcases hn with hn | hn
  · have hh := mul_le_mul_of_nonneg_left hn (le_of_lt hq)
    linarith
  · have hh := mul_le_mul_of_nonneg_left hn (le_of_lt hq)
    linarith

theorem odd_alias (p k k' m : ℤ) (h : p=2*k') :
    2*k ≠ p+(2*m+1) ∧ 2*k ≠ p-(2*m+1) := by omega

end UnifiedTheory.Audit.WilsonTightLatticeMomenta
