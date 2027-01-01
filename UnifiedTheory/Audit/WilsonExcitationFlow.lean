/-
Finite core for WILSON_EXCITATION_FLOW.md. The analytic parts of the
transfer construction are separate. All scalar comparisons use kernel
reduction or ordered-field arithmetic.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonExcitationFlow

/-- Combining the four conditional Haar estimates. -/
theorem gate {a b c d v h : ℝ}
    (h1 : 4*a ≤ 25/16*h-v) (h2 : 4*b ≤ 25/16*h-v)
    (h3 : 4*c ≤ 25/16*h-v) (h4 : 4*d ≤ 25/16*h-v) :
    v+a+b+c+d ≤ 25/16*h := by linarith

theorem weighted_root {n x b : ℝ} (hb : 0 ≤ b) (h : 4 ≤ n) (hx : 0 ≤ x) :
    4*(x*b) ≤ n*(x*b) :=
  mul_le_mul_of_nonneg_right h (mul_nonneg hx hb)

/-- The inward derivative at a boundary link. -/
theorem inward {H B D G V : ℝ} (hH : 4*B ≤ H)
    (h1 : 4*D ≤ G) (h2 : V + 3*D*B ≤ G*B) :
    4*(V+(H-B)*D) ≤ G*H := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr h1), h2]

theorem strict_inward {H B D G V a : ℝ} (hH : 4*B ≤ H) (hB : 0 < B)
    (h1 : 4*D ≤ G) (h2 : V + 3*D*B ≤ G*B) (ha : G < a) :
    -a*H+4*(V+(H-B)*D) < 0 := by
  have hh : 0 < H := by linarith
  linarith only [inward hH h1 h2,mul_lt_mul_of_pos_right ha hh]

theorem power_four {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hu : x ≤ 1) (hn : 4 ≤ n) :
    x^n ≤ x^4 := pow_le_pow_of_le_one hx hu hn

theorem pair_reciprocal {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x+y ≤ a+b) : 4/(a+b) ≤ 1/x + 1/y := by
  have hab : 0 < a+b := by linarith
  rw [one_div, one_div, inv_add_inv (ne_of_gt hx) (ne_of_gt hy)]
  rw [div_le_div_iff₀ hab (mul_pos hx hy)]
  nlinarith only [sq_nonneg (x-y),mul_le_mul_of_nonneg_left h (add_pos hx hy).le]

theorem ordered_charge {j w s r : ℝ} (hj : 0 < j) (hw : 0 ≤ w)
    (h : s ≤ j*r) : w*s/j ≤ w*r := by
  rw [div_le_iff₀ hj]
  exact (mul_le_mul_of_nonneg_left h hw).trans (le_of_eq (by ring))

theorem gap_window {d : ℝ} : 0 < 6-160*d/3 ↔ d < 9/80 := by constructor <;> intro h <;> linarith

def ratioBound (r : ℝ) :=
  (1-r^2/8)/((1-r^2/12)*(1-r^2/4))

theorem bessel_room :
    (284:ℝ)/100 * ratioBound (24/1000) * 1070 < 4*760 ∧
    (590:ℝ)/1000 * ratioBound (590/1000) < 4 := by norm_num [ratioBound]

theorem bessel_comparison :
    4*((610:ℝ)/1000-590/1000) - (590/1000)*(610/1000)^2/6
      - (610/1000)*(590/1000)^2/5 = 28259/30000000 := by norm_num

theorem mapped_room :
    let r : ℝ := 23995/10^6
    r+r^2/(2*(100-r^2)) < 24/1000 := by norm_num

/-- x is a lower bound on pi times the mapped radius divided by 4h.
The comparison avoids floating logarithms. -/
theorem strip_gain :
    let a : ℕ := 3*31415^2*23995
    let b : ℕ := 22*10000^2*10^6
    2840^100*(3*a*b)^139 > 24^100*(3*b^2+a^2)^139 := by decide

def up (a b : ℕ) : ℕ := (a+b-1)/b

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def subtotal (x y : Row) : Row :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e⟩

def max4 (a b c d : ℕ) := max (max a b) (max c d)

def higher (x : Row) : ℕ := max4 x.b (up x.c 2) (up x.d 3) (up x.e 4)

def stepRow (B j : ℕ) (x : Row) : Row :=
  ⟨up (4*B*higher x) (1000*j),
   up (3*B*max x.c (max (up x.d 2) (up x.e 3))) (1000*j),
   up (2*B*max x.d (up x.e 2)) (1000*j),
   up (B*x.e) (1000*j),0⟩

def gateCost (B : ℕ) (f : Row) : ℕ :=
  let x := stepRow B 1 f
  let y := stepRow B 2 x
  let z := stepRow B 3 y
  let t := stepRow B 4 z
  let u := subtotal (subtotal f x) (subtotal y (subtotal z t))
  let D := higher u + up (B*max4 u.b u.c u.d u.e) 1000
  max (4*D) (up (1000*u.a) B+3*D)

/-- F_k and G are expressed in millionths, u and B in thousandths. -/
abbrev entry (l h B a b c d e g : ℕ) : Prop :=
  let z := 1000+B
  0 < l ∧ l ≤ h ∧ 0 < B ∧
  10^12*h^8 ≤ 4*1000^8*a^2 ∧
  10^12*h^6*(l^2+z^2) ≤ 4*1000^6*l^2*b^2 ∧
  10^12*h^4*(l^2+z^2)^2 ≤ 4*1000^4*l^4*c^2 ∧
  10^12*h^2*(l^2+z^2)^3 ≤ 4*1000^2*l^6*d^2 ∧
  10^12*25*(60*l^8+120*l^6*z^2+120*l^4*z^4+60*l^2*z^6+12*z^8)
      ≤ 960*l^8*e^2 ∧ gateCost B ⟨a,b,c,d,e⟩ ≤ g

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
theorem knot_0 : entry 760 760 85 166811 382573 877413 2012304 6287600 15732744 := by decide
theorem knot_1 : entry 791 791 85 195739 420059 901453 1934536 5729626 14851102 := by decide
theorem knot_2 : entry 822 822 85 228275 459876 926455 1866412 5257006 14198789 := by decide
theorem knot_3 : entry 853 853 85 264708 502108 952417 1806582 4853655 13744055 := by decide
theorem knot_4 : entry 884 884 85 305337 546836 979341 1753926 4507018 13462886 := by decide
theorem knot_5 : entry 915 915 85 350473 594143 1007225 1707508 4207195 13337269 := by decide
theorem knot_6 : entry 946 946 85 400438 644113 1036071 1666544 3946314 13468246 := by decide
theorem knot_7 : entry 977 977 85 455563 696832 1065877 1630372 3718054 13880161 := by decide
theorem knot_8 : entry 1008 1008 85 516194 752384 1096645 1598427 3517301 14412948 := by decide
theorem knot_9 : entry 1039 1039 85 582683 810854 1128373 1570229 3339888 15082990 := by decide
theorem knot_10 : entry 1070 1070 85 655399 872330 1161063 1545365 3182392 16266065 := by decide
theorem local_entry : entry 921 923 92 362892 609826 1024789 1722119 4206330 13320688 := by decide

theorem local_slope : 3*(13320688:ℕ) < 40*10^6 := by decide

abbrev lengthBound (l h g k t : ℕ) : Prop :=
  l < h ∧ 0 < g ∧ 0 < k ∧ t*(h+l)*(g+k) ≤ 4*(h-l)*10^14

theorem certified_lengths :
    lengthBound 760 791 15732744 14851102 261407 ∧
    lengthBound 791 822 14851102 14198789 264632 ∧
    lengthBound 822 853 14198789 13744055 264933 ∧
    lengthBound 853 884 13744055 13462886 262386 ∧
    lengthBound 884 915 13462886 13337269 257189 ∧
    lengthBound 915 946 13337269 13468246 248571 ∧
    lengthBound 946 977 13468246 13880161 235781 ∧
    lengthBound 977 1008 13880161 14412948 220790 ∧
    lengthBound 1008 1039 14412948 15082990 205372 ∧
    lengthBound 1039 1070 15082990 16266065 187551 ∧
    261407+264632+264933+262386+257189+248571+235781+220790+205372+187551 > (24:ℕ)*10^5 := by decide

end UnifiedTheory.Audit.WilsonExcitationFlow
