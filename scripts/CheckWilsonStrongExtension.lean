/-
Recheck via python3 -B scripts/wilson_strong_extension.py --lean.
RectThermal comes from the sibling Wilson proof. The premise is the
normalized fourth moment. The small-box certificate is in Python.
-/
import RectThermal

set_option maxHeartbeats 16000000

namespace WilsonRect
open Real
noncomputable section

theorem finite810 {A : ℕ → Profile} (G : Growth A) (h0 : (A 5).u 4 ≤ 1635/1000000) :
    (A 160).u 80 ≤ 1/1600 ∧ 81 * (A 160).u 80 ≤ (716/1000)^80 := by
  have h1 : (A 8).u 5 ≤ (17517/50000)^5 := by
    apply G.advance (t:=4) (l:=5) (p:=5963/25000) (q:=3581/12500)
      (by decide) (by decide) (by decide) (by decide) (by decide) h0 <;> norm_num
  have h2 : (A 10).u 6 ≤ (20501/50000)^6 := by
    apply G.advance (t:=5) (l:=8) (p:=18437/50000) (q:=4857/12500)
      (by decide) (by decide) (by decide) (by decide) (by decide) h1 <;> norm_num
  have h3 : (A 12).u 8 ≤ (45447/100000)^8 := by
    apply G.advance (t:=6) (l:=10) (p:=4241/10000) (q:=43889/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h2 <;> norm_num
  have h4 : (A 15).u 10 ≤ (3133/6250)^10 := by
    apply G.advance (t:=8) (l:=12) (p:=46927/100000) (q:=12121/25000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h3 <;> norm_num
  have h5 : (A 18).u 12 ≤ (53371/100000)^12 := by
    apply G.advance (t:=10) (l:=15) (p:=12793/25000) (q:=13063/25000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h4 <;> norm_num
  have h6 : (A 22).u 15 ≤ (56393/100000)^15 := by
    apply G.advance (t:=12) (l:=18) (p:=1087/2000) (q:=55357/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h5 <;> norm_num
  have h7 : (A 26).u 18 ≤ (14621/25000)^18 := by
    apply G.advance (t:=15) (l:=22) (p:=57077/100000) (q:=28887/50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h6 <;> norm_num
  have h8 : (A 30).u 21 ≤ (30003/50000)^21 := by
    apply G.advance (t:=18) (l:=26) (p:=11797/20000) (q:=14873/25000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h7 <;> norm_num
  have h9 : (A 34).u 24 ≤ (61159/100000)^24 := by
    apply G.advance (t:=21) (l:=30) (p:=60387/100000) (q:=60771/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h8 <;> norm_num
  have h10 : (A 38).u 28 ≤ (31031/50000)^28 := by
    apply G.advance (t:=24) (l:=34) (p:=30729/50000) (q:=61759/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h9 <;> norm_num
  have h11 : (A 43).u 32 ≤ (31469/50000)^32 := by
    apply G.advance (t:=28) (l:=38) (p:=3897/6250) (q:=15661/25000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h10 <;> norm_num
  have h12 : (A 48).u 36 ≤ (31811/50000)^36 := by
    apply G.advance (t:=32) (l:=43) (p:=12633/20000) (q:=63393/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h11 <;> norm_num
  have h13 : (A 53).u 40 ≤ (6417/10000)^40 := by
    apply G.advance (t:=36) (l:=48) (p:=15951/25000) (q:=63987/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h12 <;> norm_num
  have h14 : (A 58).u 45 ≤ (64619/100000)^45 := by
    apply G.advance (t:=40) (l:=53) (p:=64319/100000) (q:=64469/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h13 <;> norm_num
  have h15 : (A 64).u 49 ≤ (32529/50000)^49 := by
    apply G.advance (t:=45) (l:=58) (p:=12953/20000) (q:=64911/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h14 <;> norm_num
  have h16 : (A 70).u 55 ≤ (65423/100000)^55 := by
    apply G.advance (t:=49) (l:=64) (p:=65179/100000) (q:=65301/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h15 <;> norm_num
  have h17 : (A 77).u 61 ≤ (65771/100000)^61 := by
    apply G.advance (t:=55) (l:=70) (p:=65539/100000) (q:=13131/20000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h16 <;> norm_num
  have h18 : (A 84).u 67 ≤ (33029/50000)^67 := by
    apply G.advance (t:=61) (l:=77) (p:=32933/50000) (q:=32981/50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h17 <;> norm_num
  have h19 : (A 91).u 73 ≤ (33149/50000)^73 := by
    apply G.advance (t:=67) (l:=84) (p:=33069/50000) (q:=33109/50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h18 <;> norm_num
  have h20 : (A 98).u 79 ≤ (33251/50000)^79 := by
    apply G.advance (t:=73) (l:=91) (p:=33183/50000) (q:=33217/50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h19 <;> norm_num
  have h21 : (A 160).u 80 ≤ (33877/50000)^80 := by
    apply G.advance (t:=79) (l:=98) (p:=66917/100000) (q:=33667/50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h20 <;> norm_num

  constructor
  · exact h21.trans (by norm_num)
  · exact (mul_le_mul_of_nonneg_left h21 (by norm_num : (0:ℝ) ≤ 81)).trans (by norm_num)

theorem all810 (F : Periodic)
    (h : (∑' i, (F.S 5 5 5).vals i^4) ≤ 1635/1000000)
    {x y z : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) (hz : 5 ≤ z) (i : ℕ) :
    (F.S x y z).vals i ≤ exp (-(1/3)) := by
  have r : (716/1000 : ℝ) ≤ exp (-(1/3)) := by
    have h1 : (299/300:ℝ) ≤ exp (-(1/300)) := by
      linarith [Real.add_one_le_exp (-(1/300))]
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 299/300) h1 100
    rw [← exp_nat_mul, show (↑(100:ℕ):ℝ) * (-(1/300)) = -(1/3) by norm_num] at h2
    exact le_trans (by norm_num) h2
  apply ((F.S x y z).order i).trans
  refine le_trans (F.family.uniform (t := 80) (by decide) (by norm_num) ?_ hx hy hz) r
  intro a b c ha hb hc
  apply finite810 (F.family.clipped a b c)
  simpa only [Rectangles.cut,min_eq_right ha,min_eq_right hb,min_eq_right hc] using h

theorem thermal810 (F : Periodic)
    (h : (∑' i, (F.S 5 5 5).vals i^4) ≤ 1635/1000000)
    {x y z m : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) (hz : 5 ≤ z) (hm : 80 ≤ m)
    (hxm : x ≤ 2*m) (hym : y ≤ 2*m) (hzm : z ≤ 2*m) :
    9 * (∑' i, (F.S x y z).vals i^m) ≤ (716/1000:ℝ)^m := by
  refine F.family.thermal (t := 80) (by decide) (by norm_num) ?_ hx hy hz hm hxm hym hzm
  intro a b c ha hb hc
  apply finite810 (F.family.clipped a b c)
  simpa only [Rectangles.cut,min_eq_right ha,min_eq_right hb,min_eq_right hc] using h

#print axioms finite810
#print axioms all810
#print axioms thermal810

end
end WilsonRect
