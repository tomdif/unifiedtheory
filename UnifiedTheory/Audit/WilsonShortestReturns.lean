/-
Scalar lemmas for WILSON_SHORTEST_RETURNS. The graph counts and
the transfer-integral estimates are independent inputs.
-/
import UnifiedTheory.Audit.WilsonBranchProducts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonShortestReturns

theorem shortest_interval (a n : ℕ) (h : 2*a ≤ n) (hn : n ≤ 22) :
    a ≤ 11 := by omega

theorem visits (m n : ℕ) (h : 4*m ≤ n) (hn : n ≤ 22) :
    m ≤ 5 := by omega

theorem multiplicity (k n : ℕ) (h : 2*k ≤ n) (hn : n ≤ 22) :
    k < 16 := by omega

theorem shortest_count (x y s e j : ℝ) (hs : 0 < s) (he : 0 < e)
    (h : x = 2*s*e*y) :
    108*j*x/(s*e)=216*j*y := by
  rw [h]
  field_simp
  ring

theorem recover (unit count mass total : ℕ)
    (hc : count < unit)
    (h : total ≤ mass * unit) (h' : mass * unit ≤ total + count) :
    total ≤ mass * unit ∧ (∀ k : ℕ, total ≤ k * unit → mass ≤ k) := by
  refine ⟨h, ?_⟩
  intro k hk
  by_contra! hlt
  have H := Nat.mul_le_mul_right unit (Nat.succ_le_of_lt hlt)
  rw [Nat.succ_mul] at H
  omega

theorem fifth_factor (x w a : ℝ) (hx : 0 ≤ x) (hw : 0.112 < w)
    (ha : a ≤ x*1.02/(12*w)) : a ≤ x*(4/5) := by
  apply ha.trans
  rw [div_le_iff₀ (by linarith : (0:ℝ)<12*w)]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hw.le)]

theorem recouple (x p z : ℝ) (h : z=x/2+p) : 2*x-z=3*x/2-p := by linarith

theorem hinge_identity (a v x r : ℝ) (h : 0 < 4*a-3*v) :
    a*x^2+4*a*v/(3*(4*a-3*v))*r^2-(v/3)*(3*x/2-r)^2 =
      ((4*a-3*v)*x+2*v*r)^2/(4*(4*a-3*v)) := by
  generalize hD : 4*a-3*v = D at h ⊢
  field_simp [ne_of_gt h]
  rw [← hD]
  ring

theorem hinge (a v x r : ℝ) (h : 0 < 4*a-3*v) :
    (v/3)*(3*x/2-r)^2 ≤ a*x^2+4*a*v/(3*(4*a-3*v))*r^2 := by
  rw [← sub_nonneg, hinge_identity _ _ _ _ h]
  exact div_nonneg (sq_nonneg _) (by linarith)

theorem multiply (a v x r w : ℝ) (h : 0 < 4*a-3*v) (hw : 0 ≤ w) :
    w*((v/3)*(3*x/2-r)^2) ≤ w*(a*x^2+4*a*v/(3*(4*a-3*v))*r^2) :=
  mul_le_mul_of_nonneg_left (hinge a v x r h) hw

theorem bounded_pair (a v r : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v) (h : 0 < 4*a-3*v)
    (hr : r^2 ≤ 4) :
    4*a*v/(3*(4*a-3*v))*r^2 ≤ 16*a*v/(3*(4*a-3*v)) := by
  refine (mul_le_mul_of_nonneg_left hr (show 0 ≤ 4*a*v/(3*(4*a-3*v)) by positivity)).trans_eq ?_
  ring

theorem fixed_twenty : 896359965 < (2:ℕ)^40 := by decide

theorem support_total :
    577943213400 + 668887206264 + 117262202472 + 253379664 = 1364346001800 := by decide

theorem product_neutral :
    7574467428+1261995930+1871744256+13716919+2306632+13105563+27396413 <
      10765000000 := by decide

theorem product_winding :
    518404186+78322236+220712828+13716919+2306632+13105563+64721971 <
      912000000 := by decide

theorem slope :
    (0.00231:ℝ)+0.000959+0.001384+0.000912=0.005565 ∧
    2*((0.003045:ℝ)/3+0.005565)+0.000454+0.016/1.67219 < 0.12718 := by norm_num

theorem conversion : (0.00876:ℝ)*1.67219 < 0.01465 := by norm_num

theorem price :
    let m : ℝ := 0.12718
    let x : ℝ := 0.003045/3
    0.000579*0.191773+0.005800*0.034859+(m-0.005800)*0.007890+
    0.002005*0.04667+(m-0.002005)*0.005960+
    0.010376*0.012044+(m-0.010376)*0.002065+
    m*(0.00146+0.003352+0.007614+0.020708+0.007968+0.010765+(0.01465+0.000876)/1.67219)+
    3*x^2+2*x*0.005565+0.005565^2 < 0.01030 := by norm_num

end UnifiedTheory.Audit.WilsonShortestReturns

