/-
Finite parts of WILSON_STAR_CAPS.md. The integer totals of the C++ search
are inputs. No claim of formalizing that search or the physical application.
-/
import UnifiedTheory.Audit.WilsonFrontier

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonStarCaps

open WilsonFrontier Real

def label (h p : ℕ) : ℕ := if h = 0 then 0 else 2*h - 1 + p
def code (u h p : ℕ) : ℕ := u^2 + label h p

theorem label_price {u h p : ℕ} (hh : h ≤ u) (hp : p ≤ 1) : label h p ≤ 2*u := by
  unfold label
  split <;> omega

theorem block {u h p : ℕ} (hh : h ≤ u) (hp : p ≤ 1) :
    u^2 ≤ code u h p ∧ code u h p < (u+1)^2 := by
  have hl := label_price hh hp
  unfold code
  rw [show (u+1)^2 = u^2 + 2*u + 1 by ring]
  omega

theorem direction_order {u h p v i j : ℕ} (hh : h ≤ u) (hp : p ≤ 1) (hu : u < v) :
    code u h p < code v i j := by
  have hb := (block hh hp).2
  have hx : (u+1)^2 ≤ v^2 := Nat.pow_le_pow_left hu _
  unfold code at *
  omega

theorem fits {u h p : ℕ} (hu : u ≤ 5) (hh : h ≤ u) (hp : p ≤ 1) :
    code u h p < 36 := by
  simpa [code, label] using
      (direction_order (v := 6) (i := 0) (j := 0) hh hp (by omega))

theorem injective {u h p v i j : ℕ} (hh : h ≤ u) (hp : p ≤ 1)
    (hi : i ≤ v) (hj : j ≤ 1) (h0 : h = 0 → p = u % 2)
    (i0 : i = 0 → j = v % 2) (hc : code u h p = code v i j) :
    u = v ∧ h = i ∧ p = j := by
  have huv : u = v := by
    rcases lt_trichotomy u v with e|e|e
    · exact (ne_of_lt (direction_order hh hp e) hc).elim
    · exact e
    · exact (ne_of_lt (direction_order hi hj e) hc.symm).elim
  subst v
  simp only [code, Nat.add_left_cancel_iff, label] at hc
  split_ifs at hc <;> omega

theorem cache_space :
    7*6+7*6/2 = (63:ℕ) ∧ 36 < (2:ℕ)^6 := by norm_num

theorem ceiling_ratio {L V S : ℕ} (h : V < L) (hs : 0 < S) :
    V*S ≤ ((V*S+L-1)/L)*L ∧ (V*S+L-1)/L ≤ S := by
  have hl : 0 < L := by omega
  constructor
  · exact ceiling_product hl
  · rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul hl]
    have hm := Nat.mul_lt_mul_of_pos_right h hs
    rw [Nat.add_mul, one_mul, Nat.mul_comm S L]
    omega

theorem lower_denominator {v l p r : ℝ} (hv : v ≤ r*l) (hl : l ≤ p)
    (hr : 0 ≤ r) : v ≤ r*p :=
  hv.trans (mul_le_mul_of_nonneg_left hl hr)

theorem disjoint_products {ι : Type*} (s : Finset ι) (v r p : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hr : ∀ i ∈ s, v i ≤ r i * p i) :
    ∏ i ∈ s, v i ≤ (∏ i ∈ s, r i) * ∏ i ∈ s, p i := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod hv hr

theorem grouped_common {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {r : ℝ}
    (hf : ∀ i ∈ s, f i ≤ r*g i) :
    ∑ i ∈ s, f i ≤ r * ∑ i ∈ s, g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hf

theorem period : 2*24+4 = (52:ℕ) := by norm_num

theorem ordinary_caps : 964849953235 * 1000 < (966:ℕ) * 10^12 ∧
    997636843536 * 1000 < (998:ℕ) * 10^12 := by norm_num

theorem single_caps : 958123782002 < (10:ℕ)^12 ∧ 987912408066 < (10:ℕ)^12 := by norm_num

theorem joint_caps : 932753489237 < (10:ℕ)^12 ∧ 933397377825 < (10:ℕ)^12 := by norm_num

def gapRate (N : ℕ) : ℝ := 8 * log (((103:ℝ)/100)/(1+mass N))

theorem heat_tilt : mass 878183078897860 ≤ (24374476851:ℝ)/10^12 ∧
    (24374476851:ℝ)/10^12 < 3/100 := by norm_num [mass]

theorem wilson_tilt : mass 970249501326834 ≤ (26929833401:ℝ)/10^12 ∧
    (26929833401:ℝ)/10^12 < 3/100 := by norm_num [mass]

theorem heat_rate : (43813139413:ℝ)/10^12 ≤ gapRate 878183078897860 := by
  let x : ℝ := 1266755197944119/462604006421216969
  have h : 103/100/(1 + mass 878183078897860) = (1+x)/(1-x) := by
    norm_num [mass,x]
  unfold gapRate
  rw [h]
  exact le_trans (by norm_num [x]) (log_floor (x:=x) (by norm_num [x]) (by norm_num [x]))

theorem wilson_rate : (23881564300:ℝ)/10^12 ≤ gapRate 970249501326834 := by
  let x : ℝ := 1382680115526063/926358843122796113
  have h : 103/100/(1 + mass 970249501326834) = (1+x)/(1-x) := by
    norm_num [mass,x]
  unfold gapRate
  rw [h]
  exact le_trans (by norm_num [x]) (log_floor (x:=x) (by norm_num [x]) (by norm_num [x]))

end UnifiedTheory.Audit.WilsonStarCaps
