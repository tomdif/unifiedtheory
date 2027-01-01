/-
Exact finite arithmetic for the winding gap proof. The variational principle,
tail comparison and the interpretation of the Sturm test are in the companion note.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace UnifiedTheory.Audit.WindingHamiltonianGap

/-- Electric coefficient after dividing the arm energy by g²/2. -/
def electric (w k : ℝ) := (w-k)^2 + 3*k^2 + 5*w^2

theorem inward (w k : ℝ) (hk : 1 ≤ k) (hw : w ≤ 1) :
    2 ≤ electric w k - electric w (k-1) := by
  unfold electric
  linarith

theorem reflect (w k : ℝ) : electric w (-k) = electric (-w) k := by
  unfold electric
  ring

theorem neutral_inward (k : ℝ) (hk : 1 ≤ k) :
    4 ≤ electric 0 k - electric 0 (k-1) := by
  unfold electric
  linarith

/-- Label l = twice the spin. The radial SU(2) kinetic factor is g²/2. -/
theorem radial_inward (l : ℝ) (hl : 1 ≤ l) :
    3 ≤ l*(l+2) - (l-1)*((l-1)+2) := by
  linarith

theorem delete_bond (b x y : ℝ) (hb : 0 ≤ b) :
    b*x^2 + b*y^2 - 2*b*x*y = b*(x-y)^2 ∧ 0 ≤ b*(x-y)^2 := by
  exact ⟨by ring, by positivity⟩

/-- Sum over both half-lines after deleting the central site. -/
theorem two_halves (e d p q ep eq p' q' : ℝ)
    (hp : e * p ≤ p') (hq : e * q ≤ q')
    (h1 : p' + d * p ≤ ep) (h2 : q' + d * q ≤ eq) :
    (e+d)*(p+q) ≤ ep+eq := by
  linarith

/-- A single vertex has two incident derivative contributions inside one square. -/
theorem vertex_energy (g n x y : ℝ) (hg : 0 ≤ g)
    (h : 3 / 4 * n ≤ (x + y) ^ 2) : 3*g/16*n ≤ g/2*(x^2+y^2) := by
  have hx : 3/16*n ≤ (x^2+y^2)/2 := by nlinarith [sq_nonneg (x-y)]
  linarith [mul_le_mul_of_nonneg_left hx hg]

/- Scale the matrix by 2·6889·10000·10^13. The square of the off-diagonal
   is positive. Require every leading minor nonzero at all eight thresholds. -/
def unit : ℤ := 10^13

def hop : ℤ := 10000^2 * unit

def diagonal (w k : ℤ) (free : Bool) (trial : ℤ) : ℤ :=
  6889^2*((w-k)^2 + 3*k^2 + 5*w^2)*unit +
    (if free && (k == -8 || k == 8) then hop else 2*hop) -
    2*6889*10000*trial

def minors (w : ℤ) (free : Bool) (t k prev cur : ℤ) (count : ℕ) : ℕ → Bool
  | 0 => count == 0
  | n+1 =>
    let d := diagonal w k free t * cur - hop^2 * prev
    if d == 0 then false
    else if (d < 0) = (cur < 0) then minors w free t (k+1) cur d count n
    else if count == 0 then false
    else minors w free t (k+1) cur d (count-1) n

def check (w : ℤ) (index : ℕ) (lo hi : ℤ) : Bool :=
  lo < hi && minors w true lo (-8) 0 1 index 17 &&
    minors w false hi (-8) 0 1 (index+1) 17

set_option maxRecDepth 8000 in
theorem neutral_ground : check 0 0 8844556066396 8844556066397 = true := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem neutral_first : check 0 1 27042976136362 27042976136363 = true := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem loaded_ground : check 1 0 28834835407720 28834835407721 = true := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem loaded_first : check 1 1 44199941158959 44199941158960 = true := by
  decide +kernel

theorem order_checks :
    27042976136362 - 8844556066397 = (18198420069965 : ℤ) ∧
    27042976136363 - 8844556066396 = (18198420069967 : ℤ) ∧
    44199941158959 - 28834835407721 = (15365105751238 : ℤ) ∧
    44199941158960 - 28834835407720 = (15365105751240 : ℤ) ∧
    28834835407720 - 8844556066397 = (19990279341323 : ℤ) ∧
    28834835407721 - 8844556066396 = (19990279341325 : ℤ) ∧
    8*10000*18198420069967 < 23*6889*unit ∧
    2*10000*44199941158960 < 3*6889*9^2*unit := by
  decide +kernel

end UnifiedTheory.Audit.WindingHamiltonianGap
