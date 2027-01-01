import UnifiedTheory.Clay.YangMills.WilsonThermalOSGap
import UnifiedTheory.Clay.YangMills.WilsonCubePressureDoubling

/-!
Finite mixed-box partition identities and a small pressure change at one
scale imply the trace test used by WilsonThermalOSGap. No upper bound on an
individual eigenvalue or on the trace at large physical size is assumed.
-/
set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonThermalCubeGap
noncomputable section
open MeasureTheory Filter ContinuumControl PeriodicLattice4 OSPositiveTimeKernel
open WilsonThermalOSGap WilsonCubePressureDoubling
open scoped NNReal Topology

/-- Log inverse purity. This ratio cancels any scalar transfer normalization. -/
def loss (a : Slice) (k : ℕ) : ℝ := Real.log (a.part k ^ 2 / a.part (2*k))

theorem part_ge (a : Slice) (k : ℕ) : 1 ≤ a.part k := by
  rw [a.part_eq]
  exact le_add_of_nonneg_right (a.tail_nonneg k)

theorem part_pos (a : Slice) (k : ℕ) : 0 < a.part k := zero_lt_one.trans_le (part_ge a k)

theorem part_double (a : Slice) (k : ℕ) : a.part (2*k) ≤ a.part k := by
  refine Finset.sum_le_sum fun i hi => ?_
  exact pow_le_pow_of_le_one (a.pos i hi).le (a.le_one i hi) (by omega)

theorem part_double_binary (a : Slice) (k : ℕ) :
    a.part (2*k) ≤ 1 + (a.part k - 1) ^ 2 := by
  rw [a.part_eq, a.part_eq k, add_sub_cancel_left, sq]
  refine add_le_add le_rfl ?_
  unfold Slice.tail
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Nat.mul_comm 2 k, pow_mul, sq]
  have h : ∀ j ∈ a.s.erase 0, 0 ≤ a.l j ^ k := fun j hj =>
    pow_nonneg (a.pos j (Finset.mem_of_mem_erase hj)).le _
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum h hi) (h i hi)

theorem loss_nonneg (a : Slice) (k : ℕ) : 0 ≤ loss a k := by
  apply Real.log_nonneg
  rw [one_le_div (part_pos a _)]
  exact (part_double a k).trans (by nlinarith [part_ge a k])


/-- A short trace, its square-clock trace and its fourth-clock trace.
These may be infinite sums. All are in the same Perron units. -/
structure Triple where
  z : ℝ
  y : ℝ
  x : ℝ
  hz : 1 ≤ z
  hy : 1 ≤ y
  hx : 1 ≤ x
  hzy : y ≤ z
  hyx : x ≤ y
  binary : y ≤ 1 + (z-1)^2

def shortLoss (b : Triple) : ℝ := Real.log (b.z ^ 2 / b.y)
def longLoss (b : Triple) : ℝ := Real.log (b.y ^ 2 / b.x)

theorem short_nonneg (b : Triple) : 0 ≤ shortLoss b := by
  apply Real.log_nonneg
  rw [one_le_div (zero_lt_one.trans_le b.hy)]
  exact b.hzy.trans (by nlinarith [b.hz])

theorem long_nonneg (b : Triple) : 0 ≤ longLoss b := by
  apply Real.log_nonneg
  rw [one_le_div (zero_lt_one.trans_le b.hx)]
  exact b.hyx.trans (by nlinarith [b.hy])

def listTriple (a : Slice) (k : ℕ) : Triple where
  z := a.part k
  y := a.part (2*k)
  x := a.part (2*(2*k))
  hz := part_ge _ _
  hy := part_ge _ _
  hx := part_ge _ _
  hzy := part_double _ _
  hyx := part_double _ _
  binary := part_double_binary _ _

/-- The vacuum has been removed from b. Its contribution 1 is restored
explicitly at each clock. No uniform bound on the state count is used. -/
def summableTriple {ι : Type*} (b : ι → ℝ) (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1)
    (hs : Summable b) : Triple := by
  have h2 (i : ι) : b i ^ 2 ≤ b i := by nlinarith [h0 i, h1 i]
  have hs2 : Summable (fun i => b i ^ 2) :=
    Summable.of_nonneg_of_le (fun i => sq_nonneg _) h2 hs
  have h4 (i : ι) : b i ^ 4 ≤ b i ^ 2 :=
    pow_le_pow_of_le_one (h0 i) (h1 i) (by decide)
  have hs4 : Summable (fun i => b i ^ 4) :=
    Summable.of_nonneg_of_le (fun i => pow_nonneg (h0 i) _) h4 hs2
  refine { z := 1 + ∑' i, b i
           y := 1 + ∑' i, b i ^ 2
           x := 1 + ∑' i, b i ^ 4
           hz := le_add_of_nonneg_right (tsum_nonneg h0)
           hy := le_add_of_nonneg_right (tsum_nonneg fun i => sq_nonneg _)
           hx := le_add_of_nonneg_right (tsum_nonneg fun i => pow_nonneg (h0 i) _)
           hzy := add_le_add le_rfl (hs2.tsum_le_tsum h2 hs)
           hyx := add_le_add le_rfl (hs4.tsum_le_tsum h4 hs2)
           binary := ?_ }
  rw [add_sub_cancel_left, sq, ← tsum_mul_left]
  refine add_le_add le_rfl (hs2.tsum_le_tsum (fun i => ?_) (hs.mul_left _))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hs.le_tsum i (fun j _ => h0 j)) (h0 i)

/-- All hypotheses about the ground probability in the cube recursion follow
from three positive power sums, including summable spectra. -/
theorem two_clocks (a : Triple) :
    let p := (a.z)⁻¹
    1 - shortLoss a ≤ p ∧ p ≤ 1 ∧ 2*p*(1-p) ≤ shortLoss a ∧
      longLoss a ≤ 2 * Real.log (1 + ((1-p)/p)^2) := by
  have h := zero_lt_one.trans_le a.hz
  have h' := zero_lt_one.trans_le a.hy
  have hh : 1 - a.y / a.z ^ 2 ≤ shortLoss a := by
    simpa only [shortLoss, inv_div] using
      Real.one_sub_inv_le_log_of_pos (div_pos (pow_pos h 2) h')
  refine ⟨?_, inv_le_one_of_one_le₀ a.hz, ?_, ?_⟩
  · have he : a.y / a.z ^ 2 ≤ (a.z)⁻¹ := by
      rw [div_le_iff₀ (by positivity), sq, ← mul_assoc, inv_mul_cancel₀ h.ne', one_mul]
      exact a.hzy
    linarith
  · refine le_trans ?_ hh
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    convert a.binary using 1
    field_simp
    ring
  · have he : (1 - (a.z)⁻¹) / (a.z)⁻¹ = a.z - 1 := by
      field_simp
    rw [he, longLoss, Real.log_div (by positivity) (zero_lt_one.trans_le a.hx).ne', Real.log_pow,
      Nat.cast_ofNat]
    exact (sub_le_self _ (Real.log_nonneg a.hx)).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log h' (a.binary)) (by norm_num))

/-- An edge of the dyadic recursion. P i is the log partition with i long
sides divided by 2^i. The four lists may be completely different. The half
clock pressure is compared to the common smaller cube. -/
structure Mixed (w next : ℝ) where
  small : ℝ
  P : ℕ → ℝ
  half : ℕ → ℝ
  boxes : ℕ → Triple
  start : small - P 0 = 16*w
  finish : P 0 - P 4 = next
  monotone : ∀ i < 4, half i ≤ small
  short : ∀ i < 4, shortLoss (boxes i) = 2^i * (half i - P i)
  long : ∀ i < 4, longLoss (boxes i) = 2 * 2^i * (P i - P (i+1))

theorem step {w next : ℝ} (M : Mixed w next) (hw : 0 ≤ w) (hs : w ≤ 1/1500) :
    next ≤ 1339*w^2 := by
  rw [← M.finish, ← one_mul (M.P 0 - M.P 4)]
  apply doubling_of_transfer_pressures 1 M.small w M.P M.half
    (fun i => (M.boxes i).z⁻¹) zero_lt_one hw hs
  · simpa only [one_mul] using M.start
  · intro i hi
    refine ⟨M.monotone i hi, sub_nonneg.mp ?_⟩
    have h := long_nonneg (M.boxes i)
    rw [M.long i hi] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  · intro i hi
    have h := two_clocks (M.boxes i)
    rw [M.short i hi, M.long i hi] at h
    simpa only [mul_one, one_mul] using h

/-- No extension to larger spatial boxes is required beyond the tested one. -/
structure Chain (J : ℕ) where
  v : ℕ → ℝ
  nonneg : ∀ i ≤ J, 0 ≤ v i
  initial : v 0 ≤ 1/1500
  edges : ∀ i < J, Mixed (v i) (v (i+1))

theorem terminal_bound {J : ℕ} (C : Chain J) :
    1339 * C.v J ≤ (1339/1500 : ℝ) ^ (2 ^ J) := by
  let v := fun i => if i ≤ J then C.v i else 0
  have h₀ : ∀ i, 0 ≤ v i := by
    intro i
    simp only [v]
    split
    · exact C.nonneg i (by assumption)
    · exact le_rfl
  have hstart : v 0 ≤ 1/1500 := by simpa [v] using C.initial
  have hstep : ∀ i, v i ≤ 1/1500 → v (i+1) ≤ 1339 * v i ^ 2 := by
    intro i h
    by_cases hi : i < J
    · simp only [v, if_pos hi.le, if_pos (show i + 1 ≤ J by omega)] at h ⊢
      exact step (C.edges i hi) (C.nonneg i hi.le) h
    · rw [show v (i+1) = 0 by simp [v, show ¬ i+1 ≤ J by omega]]
      positivity
  have h := (iterate_doubling v h₀ hstart hstep J).2
  rw [show v J = C.v J by simp [v]] at h
  exact h.trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) (h₀ 0)) (by linarith) _)

/-- R bounds the physical length of the small cube. -/
def mass (R : ℝ) : ℝ := -Real.log (1339/1500) / R

theorem mass_pos {R : ℝ} (hR : 0 < R) : 0 < mass R :=
  div_pos (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) hR

theorem physical_rate {R : ℝ} (hR : 0 < R) {k J : ℕ}
    (hk : 2 * (k : ℝ) ≤ R * ((2 ^ J : ℕ) : ℝ)) :
    (1339/1500 : ℝ) ^ (2 ^ J) ≤ Real.exp (-2 * mass R) ^ k := by
  have h := mul_le_mul_of_nonneg_left hk (mass_pos hR).le
  have he : mass R * R = -Real.log (1339/1500) := div_mul_cancel₀ _ hR.ne'
  rw [← mul_assoc (mass R) R, he] at h
  rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  linarith

theorem part_test (a : Slice) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (he : loss a k ≤ x/2) : a.part k ^ 2 ≤ (1+x) * a.part (2*k) := by
  have hlog : x/2 ≤ Real.log (1+x) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1+x by positivity)
    refine le_trans ?_ h
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  rw [← div_le_iff₀ (part_pos a _)]
  exact (Real.log_le_log_iff (div_pos (pow_pos (part_pos a k) _) (part_pos a _))
    (by positivity)).mp (he.trans hlog)

/-- Only the pressure change at the smallest pair has a numerical smallness
condition. L j is the log of the partition on the cube with side 2^j N.
The terminal rectangle has three full sides and a halved time side. -/
structure Cubes (a : Slice) (R : ℝ) where
  J : ℕ
  k : ℕ
  pos : 0 < k
  fits : k ≤ 2*a.r
  scale : 2 * (k : ℝ) ≤ R * ((2 ^ J : ℕ) : ℝ)
  L : ℕ → ℝ
  initial : L 0 - L 1 / 16 ≤ 1/1500
  edges : ∀ j < J, Mixed (L j - L (j+1) / 16) (L (j+1) - L (j+2) / 16)
  rectangle : ℝ
  directions : 2*rectangle ≤ 16*L J
  terminal : loss a k ≤ 2*rectangle - L (J+1)

theorem mixed_nonneg {w next : ℝ} (M : Mixed w next) : 0 ≤ w := by
  have h := short_nonneg (M.boxes 0)
  rw [M.short 0 (by decide), pow_zero, one_mul] at h
  linarith [M.monotone 0 (by decide), M.start]

theorem trace_of_cubes {a : Slice} {R : ℝ} (hR : 0 < R) (C : Cubes a R) :
    a.part C.k ^ 2 ≤ (1 + Real.exp (-2*mass R) ^ C.k) * a.part (2*C.k) := by
  have hend : loss a C.k ≤ 16*(C.L C.J - C.L (C.J+1)/16) := by
    linarith [C.directions, C.terminal]
  let H : Chain C.J := {
    v := fun j => C.L j - C.L (j+1)/16
    nonneg := by
      intro j hj
      rcases hj.eq_or_lt with rfl | h
      · linarith [loss_nonneg a C.k]
      · exact mixed_nonneg (C.edges j h)
    initial := C.initial
    edges := C.edges }
  have hv := terminal_bound H
  change 1339 * (C.L C.J - C.L (C.J+1)/16) ≤ _ at hv
  have hb := hv.trans (physical_rate hR C.scale)
  have hq : Real.exp (-2 * mass R) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [mass_pos hR])
  apply part_test a C.k (by positivity) (pow_le_one₀ (Real.exp_pos _).le hq)
  linarith [loss_nonneg a C.k]

/-- Arguments of Z are dyadic exponents. For a fixed transverse geometry the
same bulk term and relative spectrum describe the three consecutive clocks.
The bulk term cancels from both differences. -/
structure Grid where
  Z : ℕ → ℕ → ℕ → ℕ → ℝ
  rotate : ∀ x y z t, Z x y z t = Z y z t x
  traces : ℕ → ℕ → ℕ → ℕ → Triple
  factor : ∀ x y z t, ∃ b : ℝ,
    Z x y z t = b + Real.log (traces x y z t).z ∧
    Z x y z (t+1) = 2*b + Real.log (traces x y z t).y ∧
    Z x y z (t+2) = 4*b + Real.log (traces x y z t).x

theorem grid_losses (G : Grid) (x y z t : ℕ) :
    shortLoss (G.traces x y z t) = 2 * G.Z x y z t - G.Z x y z (t+1) ∧
    longLoss (G.traces x y z t) = 2 * G.Z x y z (t+1) - G.Z x y z (t+2) := by
  obtain ⟨b,h₁,h₂,h₃⟩ := G.factor x y z t
  let a := G.traces x y z t
  have hz := zero_lt_one.trans_le a.hz
  have hy := zero_lt_one.trans_le a.hy
  have hx := zero_lt_one.trans_le a.hx
  rw [h₁,h₂,h₃,shortLoss,longLoss,Real.log_div (pow_pos hz 2).ne' hy.ne',
    Real.log_div (pow_pos hy 2).ne' hx.ne', Real.log_pow, Real.log_pow,
    Nat.cast_ofNat]
  constructor <;> ring

theorem grid_direction (G : Grid) (x y z t : ℕ) :
    G.Z x y z (t+1) ≤ 2 * G.Z x y z t :=
  sub_nonneg.mp ((grid_losses G x y z t).1 ▸ short_nonneg (G.traces x y z t))

theorem grid_first (G : Grid) (x y z t : ℕ) :
    G.Z (x+1) y z t ≤ 2 * G.Z x y z t := by
  rw [G.rotate (x+1), G.rotate x y z t]
  exact grid_direction G y z t x

theorem grid_second (G : Grid) (x y z t : ℕ) :
    G.Z x (y+1) z t ≤ 2 * G.Z x y z t := by
  rw [G.rotate x (y+1), G.rotate x y z t]
  exact grid_first G y z t x

theorem grid_third (G : Grid) (x y z t : ℕ) :
    G.Z x y (z+1) t ≤ 2 * G.Z x y z t := by
  rw [G.rotate x y (z+1), G.rotate x y z t]
  exact grid_second G y z t x

def level (G : Grid) (j : ℕ) : ℝ := G.Z j j j j

def side (j i c : ℕ) : ℕ := if c ≤ i then j+2 else j+1

def rect (G : Grid) (j i t : ℕ) : ℝ :=
  G.Z (side j i 3) (side j i 2) (side j i 1) t

def pressure (G : Grid) (j i : ℕ) : ℝ :=
  if i = 4 then level G (j+2) / 16 else rect G j i (j+1) / 2^i

theorem grid_handoff (G : Grid) (j i : ℕ) (hi : i < 4) :
    rect G j i (j+2) = 2 * 2^i * pressure G j (i+1) := by
  have r₀ := G.rotate (j+1) (j+1) (j+1) (j+2)
  have r₁ := G.rotate (j+1) (j+1) (j+2) (j+2)
  have r₂ := G.rotate (j+1) (j+2) (j+2) (j+2)
  interval_cases i <;> norm_num [pressure, rect, side, level] <;> linarith

theorem grid_half (G : Grid) (j i : ℕ) (hi : i < 4) :
    2 * rect G j i j / 2^i ≤ 16 * level G j := by
  have h0 : G.Z (j+1) (j+1) (j+1) j ≤ 8 * level G j := by
    unfold level
    linarith [grid_first G j j j j, grid_second G (j+1) j j j,
      grid_third G (j+1) (j+1) j j]
  have h1 := grid_third G (j+1) (j+1) (j+1) j
  have h2 := grid_second G (j+1) (j+1) (j+2) j
  have h3 := grid_first G (j+1) (j+2) (j+2) j
  interval_cases i <;> norm_num [rect, side] <;> linarith

def gridEdge (G : Grid) (j : ℕ) :
    Mixed (level G j - level G (j+1) / 16)
      (level G (j+1) - level G (j+2) / 16) where
  small := 16 * level G j
  P := pressure G j
  half := fun i => 2 * rect G j i j / 2^i
  boxes := fun i => G.traces (side j i 3) (side j i 2) (side j i 1) j
  start := by norm_num [pressure, rect, side, level]; ring
  finish := by norm_num [pressure, rect, side, level]
  monotone := grid_half G j
  short := by
    intro i hi
    rw [(grid_losses G _ _ _ _).1]
    change 2 * rect G j i j - rect G j i (j+1) = _
    rw [pressure, if_neg (by omega : i ≠ 4)]
    field_simp
  long := by
    intro i hi
    rw [(grid_losses G _ _ _ _).2]
    change 2 * rect G j i (j+1) - rect G j i (j+2) = _
    have hi' : pressure G j i = rect G j i (j+1) / 2^i := by
      rw [pressure, if_neg (by omega : i ≠ 4)]
    rw [grid_handoff G j i hi, mul_sub, hi']
    field_simp

/-- A cube certificate from a single partition function and an upper
bound for the retained section's inverse purity. The three other directional comparisons and all
intermediate pressure bounds follow from the same function. -/
def gridCubes (G : Grid) (a : Slice) (R : ℝ) (J k : ℕ)
    (hk : 0 < k) (hfit : k ≤ 2*a.r) (hscale : 2*(k : ℝ) ≤ R*((2 ^ J : ℕ) : ℝ))
    (hseed : level G 0 - level G 1 / 16 ≤ 1/1500)
    (hfinal : loss a k ≤ 2 * G.Z (J+1) (J+1) (J+1) J - level G (J+1)) :
    Cubes a R where
  J := J
  k := k
  pos := hk
  fits := hfit
  scale := hscale
  L := level G
  initial := hseed
  edges := fun j _ => gridEdge G j
  rectangle := G.Z (J+1) (J+1) (J+1) J
  directions := by simpa [rect, side] using grid_half G J 0 (by decide)
  terminal := hfinal

theorem grid_trace_test (G : Grid) (a : Slice) {R : ℝ} (hR : 0 < R) (J k : ℕ)
    (hk : 0 < k) (hfit : k ≤ 2*a.r) (hscale : 2*(k : ℝ) ≤ R*((2 ^ J : ℕ) : ℝ))
    (hseed : level G 0 - level G 1 / 16 ≤ 1/1500)
    (hfinal : loss a k ≤ 2 * G.Z (J+1) (J+1) (J+1) J - level G (J+1)) :
    a.part k ^ 2 ≤ (1 + Real.exp (-2*mass R) ^ k) * a.part (2*k) :=
  trace_of_cubes hR (gridCubes G a R J k hk hfit hscale hseed hfinal)

/-- A leading finite spectral section has no larger log inverse purity than
the full trace. The omitted positive k-th powers may have any summable tail.
Sorting is needed only across the boundary of the section. -/
theorem truncation_loss {ι : Type*} (a : Slice) (k : ℕ) (b : ι → ℝ)
    (hb : ∀ j, 0 ≤ b j) (hs : Summable b)
    (hcut : ∀ j i, i ∈ a.s → b j ≤ a.l i ^ k) :
    loss a k ≤ Real.log ((a.part k + ∑' j, b j)^2 /
      (a.part (2*k) + ∑' j, b j ^ 2)) := by
  have hb1 (j : ι) : b j ≤ 1 := by simpa only [a.top, one_pow] using hcut j 0 a.vac
  have hs2 : Summable (fun j => b j ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _)
      (fun j => by nlinarith [hb j,hb1 j]) hs
  have order (j : ι) : b j * a.part k ≤ a.part (2*k) := by
    unfold Slice.part
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Nat.mul_comm 2 k, pow_mul, sq]
    exact mul_le_mul_of_nonneg_right (hcut j i hi) (pow_nonneg (a.pos i hi).le k)
  have ht : (∑' j, b j ^ 2) * a.part k ≤ (∑' j, b j) * a.part (2*k) := by
    rw [← tsum_mul_right, ← tsum_mul_right]
    refine (hs2.mul_right _).tsum_le_tsum (fun j => ?_) (hs.mul_right _)
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (order j) (hb j)
  have hA := part_pos a k
  have hB := part_pos a (2*k)
  have hs0 : 0 ≤ ∑' j, b j := tsum_nonneg hb
  have ht0 : 0 ≤ ∑' j, b j ^ 2 := tsum_nonneg fun j => sq_nonneg _
  apply Real.log_le_log (div_pos (pow_pos hA _) hB)
  apply (div_le_div_iff₀ hB (add_pos_of_pos_of_nonneg hB ht0)).mpr
  have hx := mul_le_mul_of_nonneg_right ht hA.le
  have hy := mul_nonneg (mul_nonneg hs0 hB.le) (add_nonneg hA.le hs0)
  nlinarith only [hx, hy]

/-- Data linking a finite leading section to one periodic partition function.
The omitted sequence consists of the k-th powers, with the Perron state
already included in the section. The only smallness test is on levels 0,1. -/
structure Box (a : Slice) (R : ℝ) where
  G : Grid
  J : ℕ
  k : ℕ
  pos : 0 < k
  fits : k ≤ 2*a.r
  scale : 2 * (k : ℝ) ≤ R * ((2 ^ J : ℕ) : ℝ)
  initial : level G 0 - level G 1 / 16 ≤ 1/1500
  tail : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ tail j
  finite : Summable tail
  sorted : ∀ j i, i ∈ a.s → tail j ≤ a.l i ^ k
  terminal : Real.log ((a.part k + ∑' j, tail j)^2 /
      (a.part (2*k) + ∑' j, tail j ^ 2)) =
    2 * G.Z (J+1) (J+1) (J+1) J - level G (J+1)

theorem box_trace_test {a : Slice} {R : ℝ} (hR : 0 < R) (C : Box a R) :
    a.part C.k ^ 2 ≤ (1 + Real.exp (-2*mass R) ^ C.k) * a.part (2*C.k) :=
  grid_trace_test C.G a hR C.J C.k C.pos C.fits C.scale C.initial
    ((truncation_loss a C.k C.tail C.nonneg C.finite C.sorted).trans C.terminal.le)

open scoped ComplexConjugate

/-- The diagonal of the squared insertion pair is the row budget at zero. -/
def gram (a : Slice) (i h : ℕ) : ℂ :=
  ∑ k ∈ a.s, a.u i k * conj (a.u h k)

def repeated (a : Slice) (s : ℕ) : ℝ :=
  ∑ i ∈ a.s, a.weight i * ∑ h ∈ a.s, a.ratio i h ^ s * ‖gram a i h‖ ^ 2

theorem gram_diag (a : Slice) (i : ℕ) : gram a i i = (a.row i 0 : ℂ) := by
  simp only [gram, Complex.mul_conj, Complex.normSq_eq_norm_sq, Slice.row, pow_zero,
    mul_one, Complex.ofReal_sum]

theorem moment_le_repeated (a : Slice) (s : ℕ) : a.moment ≤ repeated a s := by
  have hn (i : ℕ) (hi : i ∈ a.s) (h : ℕ) (hh : h ∈ a.s) :
      0 ≤ a.ratio i h ^ s * ‖gram a i h‖ ^ 2 :=
    mul_nonneg (pow_nonneg (div_nonneg (a.pos h hh).le (a.pos i hi).le) s) (sq_nonneg _)
  unfold repeated
  rw [← Finset.add_sum_erase a.s _ a.vac]
  refine le_trans ?_ (le_add_of_nonneg_left
    (mul_nonneg (a.weight_nonneg 0) (Finset.sum_nonneg (hn 0 a.vac))))
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (a.weight_nonneg _)
  have hi' := Finset.mem_of_mem_erase hi
  have h := Finset.single_le_sum (hn i hi') hi'
  rw [show a.ratio i i = 1 from div_self (a.pos i hi').ne', one_pow, one_mul,
    gram_diag, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (a.row_nonneg i hi' 0)] at h
  exact h

open OSFactorizedCollapse

/-- The same list of transfer power sums serves all labels. The marks and
the spacing between repeated pairs may depend on the label. -/
structure Data (S : ℕ → Hierarchy) (plane : Plane) (R : ℝ) where
  a : Label → ℕ → Slice
  clock : ∀ i j, (a i j).r = (a vacuumLabel j).r
  parts : ∀ i j, (a i j).part = (a vacuumLabel j).part
  grows : Tendsto (fun j => (a vacuumLabel j).r) atTop atTop
  matches_at : ∀ i n, n ≤ 2 → Tendsto
    (fun j => (a i j).corr n - cutoff (S j) plane i n) atTop (𝓝 0)
  four : ∀ i, ∃ B : ℝ, ∀ᶠ j in atTop, ∃ s, repeated (a i j) s ≤ B
  cubes : ∀ᶠ j in atTop, Nonempty (Box (a vacuumLabel j) R)

variable {S : ℕ → Hierarchy} {plane : Plane} {R : ℝ}

theorem cutoff_bound (p : ∀ d, Seminorm ℂ (CorrelationTest d))
    (hb : ∀ j d f, ‖(S j).correlation d f‖ ≤ p d f) (plane : Plane) (i : Label) (t : ℝ≥0) :
    ∃ K : ℝ, ∀ j, cutoff (S j) plane i t ≤ K := by
  let y := shift (t+t) i
  refine ⟨p (i.1 + y.1) (WilsonReflectedTensor.reflectedTensor i.1 y.1 0 plane
    i.2.1 y.2.1), fun j => ?_⟩
  exact (sub_le_self _ (sq_nonneg _)).trans
    ((Complex.re_le_norm (kernel (S j) plane (i,y))).trans (hb j _ _))

def dataTest (hR : 0 < R) (p : ∀ d, Seminorm ℂ (CorrelationTest d))
    (hb : ∀ j d f, ‖(S j).correlation d f‖ ≤ p d f) (A : Data S plane R) (i : Label) :
    Test S plane (Real.exp (-2*mass R)) i where
  a := A.a i
  grows := by simp_rw [A.clock i]; exact A.grows
  first := by simpa only [Nat.cast_zero] using A.matches_at i 0 (by decide)
  second := by simpa only [Nat.cast_one] using A.matches_at i 1 (by decide)
  good := by
    obtain ⟨B,hB⟩ := A.four i
    obtain ⟨K,hK⟩ := cutoff_bound p hb plane i (2 : ℕ)
    have h2 := (A.matches_at i 2 (by decide)).eventually (gt_mem_nhds zero_lt_one)
    refine ⟨B,K+1,?_⟩
    filter_upwards [A.cubes, hB, h2] with j hj h4 h
    obtain ⟨C⟩ := hj
    obtain ⟨s,hs⟩ := h4
    refine ⟨(moment_le_repeated _ s).trans hs, ?_, C.k, C.pos, ?_, ?_⟩
    · change (A.a i j).corr 2 - cutoff (S j) plane i (2 : ℕ) < 1 at h
      linarith [hK j]
    · rw [A.clock i j]
      exact C.fits
    · rw [A.parts i j]
      exact box_trace_test hR C

theorem signal (A : Data S plane R) (i : Label) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ j in atTop, δ ≤ cutoff (S j) plane i 0) :
    ∀ᶠ j in atTop, δ/2 ≤ (A.a i j).corr 0 := by
  have he := (A.matches_at i 0 (by decide)).eventually
    (lt_mem_nhds (show -(δ/2) < 0 by linarith))
  filter_upwards [h, he] with j hj h'
  change -(δ/2) < (A.a i j).corr 0 - cutoff (S j) plane i (0 : ℕ) at h'
  rw [Nat.cast_zero] at h'
  linarith

open OSScalarDynamics UltrafilterHierarchyCompactness LocalFields CellSpacetimeTranslation SchwartzTranslations

/-- The finite cube and marked correlation criterion on a refining Wilson family.
No quantitative decay condition on a continuum state appears in the inputs. -/
theorem gap_from_small_cube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (period : ℕ → ℕ) [∀ k, NeZero (period k)] (a : ℕ → ℝ) (plane : Plane)
    (ψ : ℕ → G → ℂ) (χ : G → ℂ) (hcχ : Continuous χ)
    (B : ℕ → ℝ≥0) (hB : ∀ k g, ‖ψ k g‖ ≤ B k) (beta offset : ℕ → ℝ)
    (ha : ∀ k, 0 < a k) (ha0 : Tendsto a atTop (𝓝 0))
    (hlarge : Tendsto (fun k => (period k : ℝ) * a k) atTop atTop)
    (hcψ : ∀ k, Continuous (ψ k)) (hψ : ∀ k, RegulatedGauge.ClassFunction G (ψ k))
    (hinvψ : ∀ k g, (ψ k g⁻¹).re = (ψ k g).re)
    (hχ : RegulatedGauge.ClassFunction G χ) (hinvχ : ∀ g, (χ g⁻¹).re = (χ g).re)
    (p : ∀ d, Seminorm ℂ (CorrelationTest d)) (hp : ∀ d, Continuous (p d))
    (hb : ∀ k d f, ‖(RenormalizedOSWitness.sequence G period a plane ψ χ hcχ B hB
      beta offset k).correlation d f‖ ≤ p d f)
    (R : ℝ) (hR : 0 < R)
    (A : Data (RenormalizedOSWitness.sequence G period a plane ψ χ hcχ B hB
      beta offset) plane R)
    (survives : ∃ i, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ ≤ cutoff
      (RenormalizedOSWitness.sequence G period a plane ψ χ hcχ B hB beta offset j) plane i 0) :
    ∃ W : Hierarchy,
      WeakAlong (regulatorUltrafilter : Filter ℕ)
        (RenormalizedOSWitness.sequence G period a plane ψ χ hcχ B hB beta offset) W ∧
      (∀ d f, ‖W.correlation d f‖ ≤ p d f) ∧
      (∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x) ∧
      (∀ (d : ℕ) (v : Spacetime) (f : CorrelationTest d),
        W.correlation d (translationCLM (displacement d v) f) = W.correlation d f) ∧
      ∃ (hpos : Positive W plane) (hfull : FullPositiveTimeReflection.Positive W plane)
        (D : Evolution W plane hpos),
        SpectralGap.SpectralRequirements
          (FullSchwartzHamiltonian.hamiltonian W plane hpos hfull D)
          (RenormalizedFullOSLimit.fullVacuum W plane hfull) (mass R) := by
  refine exists_wilson_limit_with_gap G period a plane ψ χ hcχ B hB beta offset
    ha ha0 hlarge hcψ hψ hinvψ hχ hinvχ p hp hb (mass_pos hR) (dataTest hR p hb A) ?_
  obtain ⟨i,δ,hd,hi⟩ := survives
  exact ⟨i,δ/2,half_pos hd,signal A i hd hi⟩

end
end UnifiedTheory.Clay.YangMills.WilsonThermalCubeGap
