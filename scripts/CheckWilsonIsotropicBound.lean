/-
Recheck via python3 -B scripts/wilson_isotropic_bound.py --lean.
RectThermal comes from the sibling Wilson proof. The premise is the
normalized fourth moment. The small-box certificate is in Python.
-/
import RectThermal

set_option maxHeartbeats 16000000

namespace WilsonRect
open Real
noncomputable section

theorem finite805 {A : ℕ → Profile} (G : Growth A) (h0 : (A 5).u 4 ≤ 1844/1000000) :
    (A 100).u 50 ≤ 1/1600 ∧ 81 * (A 100).u 50 ≤ (777/1000)^50 := by
  have h1 : (A 8).u 5 ≤ (18213/50000)^5 := by
    apply G.advance (t:=4) (l:=5) (p:=24629/100000) (q:=14831/50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h0 <;> norm_num
  have h2 : (A 10).u 6 ≤ (42769/100000)^6 := by
    apply G.advance (t:=5) (l:=8) (p:=9593/25000) (q:=40477/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h1 <;> norm_num
  have h3 : (A 12).u 8 ≤ (9503/20000)^8 := by
    apply G.advance (t:=6) (l:=10) (p:=22133/50000) (q:=9169/20000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h2 <;> norm_num
  have h4 : (A 15).u 10 ≤ (52569/100000)^10 := by
    apply G.advance (t:=8) (l:=12) (p:=3069/6250) (q:=1587/3125)
      (by decide) (by decide) (by decide) (by decide) (by decide) h3 <;> norm_num
  have h5 : (A 18).u 12 ≤ (56099/100000)^12 := by
    apply G.advance (t:=10) (l:=15) (p:=537/1000) (q:=439/800)
      (by decide) (by decide) (by decide) (by decide) (by decide) h4 <;> norm_num
  have h6 : (A 22).u 15 ≤ (29691/50000)^15 := by
    apply G.advance (t:=12) (l:=18) (p:=28579/50000) (q:=58251/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h5 <;> norm_num
  have h7 : (A 26).u 18 ≤ (30833/50000)^18 := by
    apply G.advance (t:=15) (l:=22) (p:=30063/50000) (q:=60887/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h6 <;> norm_num
  have h8 : (A 30).u 21 ≤ (31667/50000)^21 := by
    apply G.advance (t:=18) (l:=26) (p:=62213/100000) (q:=62769/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h7 <;> norm_num
  have h9 : (A 34).u 24 ≤ (32299/50000)^24 := by
    apply G.advance (t:=21) (l:=30) (p:=51/80) (q:=64171/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h8 <;> norm_num
  have h10 : (A 38).u 28 ≤ (13117/20000)^28 := by
    apply G.advance (t:=24) (l:=34) (p:=16231/25000) (q:=65253/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h9 <;> norm_num
  have h11 : (A 43).u 32 ≤ (16637/25000)^32 := by
    apply G.advance (t:=28) (l:=38) (p:=65903/100000) (q:=4139/6250)
      (by decide) (by decide) (by decide) (by decide) (by decide) h10 <;> norm_num
  have h12 : (A 48).u 36 ≤ (33649/50000)^36 := by
    apply G.advance (t:=32) (l:=43) (p:=16699/25000) (q:=33523/50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h11 <;> norm_num
  have h13 : (A 53).u 40 ≤ (33949/50000)^40 := by
    apply G.advance (t:=36) (l:=48) (p:=67497/100000) (q:=67697/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h12 <;> norm_num
  have h14 : (A 58).u 45 ≤ (68387/100000)^45 := by
    apply G.advance (t:=40) (l:=53) (p:=3403/5000) (q:=68223/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h13 <;> norm_num
  have h15 : (A 64).u 49 ≤ (34433/50000)^49 := by
    apply G.advance (t:=45) (l:=58) (p:=34273/50000) (q:=34353/50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h14 <;> norm_num
  have h16 : (A 100).u 50 ≤ (8849/12500)^50 := by
    apply G.advance (t:=49) (l:=64) (p:=69501/100000) (q:=70143/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h15 <;> norm_num

  constructor
  · exact h16.trans (by norm_num)
  · exact (mul_le_mul_of_nonneg_left h16 (by norm_num : (0:ℝ) ≤ 81)).trans (by norm_num)

theorem all805 (F : Periodic)
    (h : (∑' i, (F.S 5 5 5).vals i^4) ≤ 1844/1000000)
    {x y z : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) (hz : 5 ≤ z) (i : ℕ) :
    (F.S x y z).vals i ≤ exp (-(1/4)) := by
  have r : (777/1000 : ℝ) ≤ exp (-(1/4)) := by
    have h1 : (1023/1024:ℝ) ≤ exp (-(1/1024)) := by
      linarith [Real.add_one_le_exp (-(1/1024))]
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1023/1024) h1 256
    rw [← exp_nat_mul, show (↑(256:ℕ):ℝ) * (-(1/1024)) = -(1/4) by norm_num] at h2
    exact le_trans (by norm_num) h2
  apply ((F.S x y z).order i).trans
  refine le_trans (F.family.uniform (t := 50) (by decide) (by norm_num) ?_ hx hy hz) r
  intro a b c ha hb hc
  apply finite805 (F.family.clipped a b c)
  simpa only [Rectangles.cut,min_eq_right ha,min_eq_right hb,min_eq_right hc] using h

theorem thermal805 (F : Periodic)
    (h : (∑' i, (F.S 5 5 5).vals i^4) ≤ 1844/1000000)
    {x y z m : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) (hz : 5 ≤ z) (hm : 50 ≤ m)
    (hxm : x ≤ 2*m) (hym : y ≤ 2*m) (hzm : z ≤ 2*m) :
    9 * (∑' i, (F.S x y z).vals i^m) ≤ (777/1000:ℝ)^m := by
  refine F.family.thermal (t := 50) (by decide) (by norm_num) ?_ hx hy hz hm hxm hym hzm
  intro a b c ha hb hc
  apply finite805 (F.family.clipped a b c)
  simpa only [Rectangles.cut,min_eq_right ha,min_eq_right hb,min_eq_right hc] using h

#print axioms finite805
#print axioms all805
#print axioms thermal805

end
end WilsonRect
