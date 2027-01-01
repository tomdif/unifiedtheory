/-
Auto-generated and checked by verify_b0815_certified.py --lean.
Certifies infinite-volume 4D periodic SU(2) lattice mass gap through b = 0.815
from the FLINT-certified fourth-moment bound on 5^3 via sibling RectThermal.lean.
-/
import RectThermal

set_option maxHeartbeats 32000000

namespace WilsonRect
open Real
noncomputable section

theorem finite815 {A : ℕ → Profile} (G : Growth A) (h0 : (A 5).u 4 ≤ 2416/1000000) :
    (A 198).u 99 ≤ 1/1600 ∧ 81 * (A 198).u 99 ≤ (888/1000)^99 := by
  have h1 : (A 8).u 5 ≤ (797/2000)^5 := by
    apply G.advance (t:=4) (l:=5) (p:=1059/4000) (q:=32103/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h0 <;> norm_num
  have h2 : (A 10).u 6 ≤ (23619/50000)^6 := by
    apply G.advance (t:=5) (l:=8) (p:=10521/25000) (q:=44531/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h1 <;> norm_num
  have h3 : (A 12).u 8 ≤ (52887/100000)^8 := by
    apply G.advance (t:=6) (l:=10) (p:=9799/20000) (q:=50871/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h2 <;> norm_num
  have h4 : (A 16).u 10 ≤ (7593/12500)^10 := by
    apply G.advance (t:=8) (l:=12) (p:=55277/100000) (q:=28939/50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h3 <;> norm_num
  have h5 : (A 20).u 13 ≤ (65859/100000)^13 := by
    apply G.advance (t:=10) (l:=16) (p:=12471/20000) (q:=12811/20000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h4 <;> norm_num
  have h6 : (A 25).u 16 ≤ (14027/20000)^16 := by
    apply G.advance (t:=13) (l:=20) (p:=4201/6250) (q:=34319/50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h5 <;> norm_num
  have h7 : (A 30).u 20 ≤ (18263/25000)^20 := by
    apply G.advance (t:=16) (l:=25) (p:=2843/4000) (q:=36023/50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h6 <;> norm_num
  have h8 : (A 37).u 25 ≤ (37911/50000)^25 := by
    apply G.advance (t:=20) (l:=30) (p:=36973/50000) (q:=18717/25000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h7 <;> norm_num
  have h9 : (A 45).u 31 ≤ (15583/20000)^31 := by
    apply G.advance (t:=25) (l:=37) (p:=76503/100000) (q:=193/250)
      (by decide) (by decide) (by decide) (by decide) (by decide) h8 <;> norm_num
  have h10 : (A 54).u 37 ≤ (79501/100000)^37 := by
    apply G.advance (t:=31) (l:=45) (p:=39217/50000) (q:=39481/50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h9 <;> norm_num
  have h11 : (A 62).u 43 ≤ (80503/100000)^43 := by
    apply G.advance (t:=37) (l:=54) (p:=79831/100000) (q:=16033/20000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h10 <;> norm_num
  have h12 : (A 70).u 49 ≤ (40631/50000)^49 := by
    apply G.advance (t:=43) (l:=62) (p:=40377/50000) (q:=81007/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h11 <;> norm_num
  have h13 : (A 79).u 55 ≤ (40959/50000)^55 := by
    apply G.advance (t:=49) (l:=70) (p:=81479/100000) (q:=40849/50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h12 <;> norm_num
  have h14 : (A 86).u 60 ≤ (10291/12500)^60 := by
    apply G.advance (t:=55) (l:=79) (p:=41027/50000) (q:=82191/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h13 <;> norm_num
  have h15 : (A 93).u 65 ≤ (5167/6250)^65 := by
    apply G.advance (t:=60) (l:=86) (p:=41221/50000) (q:=82557/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h14 <;> norm_num
  have h16 : (A 101).u 80 ≤ (83003/100000)^80 := by
    apply G.advance (t:=65) (l:=93) (p:=41391/50000) (q:=20723/25000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h15 <;> norm_num
  have h17 : (A 118).u 94 ≤ (16709/20000)^94 := by
    apply G.advance (t:=80) (l:=101) (p:=41591/50000) (q:=83363/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h16 <;> norm_num
  have h18 : (A 133).u 96 ≤ (83897/100000)^96 := by
    apply G.advance (t:=94) (l:=118) (p:=41831/50000) (q:=83779/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h17 <;> norm_num
  have h19 : (A 150).u 97 ≤ (42109/50000)^97 := by
    apply G.advance (t:=96) (l:=133) (p:=21001/25000) (q:=84111/100000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h18 <;> norm_num
  have h20 : (A 174).u 98 ≤ (2644/3125)^98 := by
    apply G.advance (t:=97) (l:=150) (p:=21087/25000) (q:=42239/50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) h19 <;> norm_num
  have h21 : (A 198).u 99 ≤ (5309/6250)^99 := by
    apply G.advance (t:=98) (l:=174) (p:=1059/1250) (q:=2651/3125)
      (by decide) (by decide) (by decide) (by decide) (by decide) h20 <;> norm_num
  constructor
  · exact h21.trans (by norm_num)
  · exact (mul_le_mul_of_nonneg_left h21 (by norm_num : (0:ℝ) ≤ 81)).trans (by norm_num)

theorem all815 (F : Periodic)
    (h : (∑' i, (F.S 5 5 5).vals i^4) ≤ 2416/1000000)
    {x y z : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) (hz : 5 ≤ z) (i : ℕ) :
    (F.S x y z).vals i ≤ exp (-(118/1000)) := by
  have r : (888/1000 : ℝ) ≤ exp (-(118/1000)) := by
    have h1 : (199882/200000:ℝ) ≤ exp (-(118/200000)) := by
      linarith [Real.add_one_le_exp (-(118/200000))]
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 199882/200000) h1 200
    rw [← exp_nat_mul, show (↑(200:ℕ):ℝ) * (-(118/200000)) = -(118/1000) by norm_num] at h2
    exact le_trans (by norm_num) h2
  apply ((F.S x y z).order i).trans
  refine le_trans (F.family.uniform (t := 99) (by decide) (by norm_num) ?_ hx hy hz) r
  intro a b c ha hb hc
  apply finite815 (F.family.clipped a b c)
  simpa only [Rectangles.cut,min_eq_right ha,min_eq_right hb,min_eq_right hc] using h

theorem thermal815 (F : Periodic)
    (h : (∑' i, (F.S 5 5 5).vals i^4) ≤ 2416/1000000)
    {x y z m : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) (hz : 5 ≤ z) (hm : 99 ≤ m)
    (hxm : x ≤ 2*m) (hym : y ≤ 2*m) (hzm : z ≤ 2*m) :
    9 * (∑' i, (F.S x y z).vals i^m) ≤ (888/1000:ℝ)^m := by
  refine F.family.thermal (t := 99) (by decide) (by norm_num) ?_ hx hy hz hm hxm hym hzm
  intro a b c ha hb hc
  apply finite815 (F.family.clipped a b c)
  simpa only [Rectangles.cut,min_eq_right ha,min_eq_right hb,min_eq_right hc] using h

#print axioms finite815
#print axioms all815
#print axioms thermal815

end
end WilsonRect
