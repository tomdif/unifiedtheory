import RoutePlaquetteControl
import YM.Wilson.Symmetry
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/- A direct weak-coupling plaquette moment estimate for the actual upstream
Wilson law. The Haar neighborhood depends on the fixed gauge group, not the
torus volume. This controls absolute loop errors, not normalized correlations. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalWilsonPlaquetteMoments
open YM YM.Lattice YM.Wilson MeasureTheory Set Filter
open scoped Topology

variable (G : Gauge)

def chordBall (r : ℝ) : Set G.El := {u | G.chord u < r}

theorem chordBall_open (r : ℝ) : IsOpen (chordBall G r) :=
  isOpen_lt G.continuous_chord continuous_const

def ballMass (r : ℝ) : ℝ := G.probHaar.real (chordBall G r)

theorem ballMass_pos (r : ℝ) (hr : 0 < r) : 0 < ballMass G r := by
  have ho := chordBall_open G r
  have hn : (chordBall G r).Nonempty := ⟨1, by simpa [chordBall] using hr⟩
  have hp := ho.measure_pos G.probHaar hn
  exact ENNReal.toReal_pos hp.ne' (by finiteness)

theorem ballMass_le_one (r : ℝ) : ballMass G r ≤ 1 := by
  have hh := measureReal_mono (μ := G.probHaar) (subset_univ (chordBall G r))
  simpa only [ballMass, probReal_univ] using hh

omit G in
def volume (n : Side) : ℝ := Fintype.card (Site n)

omit G in
theorem volume_pos (n : Side) : 0 < volume n := by
  dsimp only [volume]
  exact_mod_cast (Fintype.card_pos (α := Site n))

omit G in
theorem edge_card (n : Side) : Fintype.card (Edge (Site n)) = 4*Fintype.card (Site n) := by
  simp only [Edge, Fintype.card_prod, Axis, Fintype.card_fin]
  omega

omit G in
theorem face_card (n : Side) : Fintype.card (Face (Per n)) = 6*Fintype.card (Site n) := by
  have hp : Fintype.card PlaqAxes = 6 := by decide
  simp only [Face, Site, Fintype.card_prod, hp]
  omega

def tube (n : Side) (r : ℝ) : Set (Config G n) := Set.pi Set.univ (fun _ => chordBall G r)

theorem tube_measurable (n : Side) (r : ℝ) : MeasurableSet (tube G n r) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => (chordBall_open G r).measurableSet)

theorem tube_mass (n : Side) (r : ℝ) :
    (prior G n).real (tube G n r) = ballMass G r^(4*Fintype.card (Site n)) := by
  unfold Measure.real prior tube ballMass
  rw [Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, edge_card, ENNReal.toReal_pow, Measure.real]

theorem travel_chord_le_length {R : Type*} [AddCommGroup R] [One R]
    (U : Links R G.El) (r : ℝ) (hU : ∀ e, G.chord (U e) ≤ r) (x : Four R) (w : Walk) :
    G.chord (travel U x w) ≤ (w.length : ℝ)*r := by
  induction w generalizing x with
  | nil => simp [travel]
  | cons d w ih =>
    have hd : G.chord (d.read U x) ≤ r := by
      unfold Step.read
      split
      · simpa only [G.chord_inv] using hU (d.used x)
      · exact hU (d.used x)
    have hh := G.chord_triangle (d.read U x) (travel U (x+d.vec) w)
    have ht := ih (x+d.vec)
    simp only [travel, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem tube_energy (n : Side) (r : ℝ) (hr : 0 ≤ r) (U : Config G n) (hU : U ∈ tube G n r) :
    energy U ≤ 48*r^2*volume n := by
  have hlink (e : Edge (Site n)) : G.chord (U e) ≤ r := (hU e (mem_univ e)).le
  have hp (p : Face (Per n)) : G.price (faceValue U p) ≤ 8*r^2 := by
    have hh := travel_chord_le_length G U r hlink p.1 (square p.2.val.1 p.2.val.2)
    change G.chord (faceValue U p) ≤ 4*r at hh
    have hsq := (sq_le_sq₀ (G.chord_nonneg _) (by positivity : 0 ≤ 4*r)).mpr hh
    nlinarith [G.chord_price (faceValue U p)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hp p)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, face_card, Nat.cast_mul,
    Nat.cast_ofNat] at hh
  dsimp only [energy, volume]
  nlinarith

theorem tube_partition_lower (n : Side) (β r : ℝ) (hβ : 0 ≤ β) (hr : 0 ≤ r) :
    ballMass G r^(4*Fintype.card (Site n))*Real.exp (-β*(48*r^2*volume n)) ≤
      partition G n β := by
  calc
    _ = ∫ U in tube G n r, Real.exp (-β*(48*r^2*volume n)) ∂prior G n := by
      rw [setIntegral_const, smul_eq_mul, tube_mass]
    _ ≤ ∫ U in tube G n r, bare β U ∂prior G n := by
      apply setIntegral_mono_on (integrable_const _) (bare_integrable β).integrableOn
        (tube_measurable G n r)
      intro U hU
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (tube_energy G n r hr U hU) (neg_nonpos.mpr hβ)
    _ ≤ _ := setIntegral_le_integral (bare_integrable β)
      (Eventually.of_forall (fun U => (bare_pos β U).le))

theorem real_integral_formula (n : Side) (β : ℝ) (F : Config G n → ℝ)
    (_hF : Integrable F (law G n β)) :
    (∫ U, F U ∂law G n β) = (partition G n β)⁻¹*(∫ U, bare β U*F U ∂prior G n) := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul (weight_meas β)]
  · simp only [weight]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    rw [ENNReal.toReal_ofReal (div_pos (bare_pos _ U) (partition_pos _)).le, smul_eq_mul,
      div_eq_mul_inv]
    ring
  exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem reciprocal_partition (n : Side) (β : ℝ) :
    (∫ U : Config G n, Real.exp (β*energy U) ∂law G n β) = (partition G n β)⁻¹ := by
  rw [real_integral_formula G n β _ (YM.Wilson.continuous_integrable β (by fun_prop))]
  simp only [bare, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
    integral_const, probReal_univ, one_smul, mul_one]

theorem expected_action_le (n : Side) (β : ℝ) :
    β*(∫ U, energy U ∂law G n β) ≤ -Real.log (partition G n β) := by
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall (fun _ : Config G n => mem_univ _))
    (YM.Wilson.continuous_integrable β (show Continuous (fun U : Config G n => β*energy U) by fun_prop))
    (YM.Wilson.continuous_integrable β
      (show Continuous (fun U : Config G n => Real.exp (β*energy U)) by fun_prop))
  rw [reciprocal_partition G n β] at hj
  have hh := Real.log_le_log (Real.exp_pos _) hj
  simpa only [Real.log_exp, Real.log_inv, integral_const_mul] using hh

theorem expected_action_bound (n : Side) (β r : ℝ) (hβ : 0 ≤ β) (hr : 0 < r) :
    β*(∫ U, energy U ∂law G n β) ≤ volume n*(48*β*r^2-4*Real.log (ballMass G r)) := by
  have hq := ballMass_pos G r hr
  have hz := tube_partition_lower G n β r hβ hr.le
  have hl := Real.log_le_log (mul_pos (pow_pos hq _) (Real.exp_pos _)) hz
  rw [Real.log_mul (pow_ne_zero _ hq.ne') (Real.exp_ne_zero _), Real.log_pow, Real.log_exp] at hl
  have he := expected_action_le G n β
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hl
  dsimp only [volume] at hl ⊢
  nlinarith

theorem read_translate (n : Side) (t : Site n) (U : Config G n) (x : Site n) (d : Step) :
    d.read (translate t U) x = d.read U (x+t) := by
  rcases d with ⟨i,h|h⟩ <;> simp [Step.read, Step.used, translate, sub_add_eq_add_sub]

theorem travel_translate (n : Side) (t : Site n) (U : Config G n) (x : Site n) (w : Walk) :
    travel (translate t U) x w = travel U (x+t) w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [travel, read_translate, ih]
    rw [show x+a.vec+t = x+t+a.vec by abel]

theorem face_translate (n : Side) (t : Site n) (U : Config G n) (x : Site n) (q : PlaqAxes) :
    faceValue (translate t U) (x,q) = faceValue U (x+t,q) :=
  travel_translate G n t U x (square q.val.1 q.val.2)

theorem integral_translate (n : Side) (β : ℝ) (t : Site n) (F : Config G n → ℝ)
    (hF : Continuous F) : (∫ U, F (translate t U) ∂law G n β) = ∫ U, F U ∂law G n β := by
  have hp := law_translate (G := G) β t
  have hi := integral_map (μ := law G n β) (φ := translate t) (f := F) hp.aemeasurable
    (by rw [hp.map_eq]; exact hF.measurable.aestronglyMeasurable)
  rw [hp.map_eq] at hi
  exact hi.symm

theorem face_mean_translation (n : Side) (β : ℝ) (x y : Site n) (q : PlaqAxes) :
    (∫ U, G.price (faceValue U (x,q)) ∂law G n β) =
      ∫ U, G.price (faceValue U (y,q)) ∂law G n β := by
  have hh := integral_translate G n β (y-x) (fun U => G.price (faceValue U (x,q)))
    (by unfold faceValue; fun_prop)
  simpa only [face_translate, show x+(y-x) = y by abel] using hh.symm

theorem face_mean_le_total (n : Side) (β : ℝ) (p : Face (Per n)) :
    volume n*(∫ U, G.price (faceValue U p) ∂law G n β) ≤ ∫ U, energy U ∂law G n β := by
  have hp (U : Config G n) : (∑ x : Site n, G.price (faceValue U (x,p.2))) ≤ energy U := by
    rw [energy, Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro x _
    exact Finset.single_le_sum (fun q _ => (G.price_range (faceValue U (x,q))).1) (Finset.mem_univ p.2)
  have hi (x : Site n) : Integrable (fun U : Config G n => G.price (faceValue U (x,p.2)))
      (law G n β) := YM.Wilson.continuous_integrable β (by unfold faceValue; fun_prop)
  have hh := integral_mono (integrable_finsetSum _ (fun x _ => hi x))
    (YM.Wilson.continuous_integrable β energy_cont) hp
  rw [integral_finsetSum _ (fun x _ => hi x)] at hh
  simp_rw [face_mean_translation G n β _ p.1 p.2] at hh
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, volume, Prod.mk.eta] using hh

def plaquetteEnvelope (β r : ℝ) : ℝ := 96*r^2 - 8*Real.log (ballMass G r)/β

/-- A proved actual-model estimate, uniform in the torus period and plaquette.
The only free scale r is a positive Haar-neighborhood radius. -/
theorem plaquette_moment_bound (n : Side) (β r : ℝ) (hβ : 0 < β) (hr : 0 < r)
    (p : Face (Per n)) :
    (∫ U, G.chord (faceValue U p)^2 ∂law G n β) ≤ plaquetteEnvelope G β r := by
  have he := expected_action_bound G n β r hβ.le hr
  have hp := mul_le_mul_of_nonneg_left (face_mean_le_total G n β p) hβ.le
  have hh : volume n*(β*(∫ U, G.price (faceValue U p) ∂law G n β)) ≤
      volume n*(48*β*r^2-4*Real.log (ballMass G r)) := by nlinarith
  have hc := (mul_le_mul_iff_right₀ (volume_pos n)).mp hh
  simp_rw [G.chord_price]
  rw [integral_const_mul]
  have hd : 2*(∫ U, G.price (faceValue U p) ∂law G n β) ≤
      (96*β*r^2-8*Real.log (ballMass G r))/β :=
    (le_div_iff₀ hβ).mpr (by nlinarith)
  apply hd.trans_eq
  unfold plaquetteEnvelope
  field_simp

theorem ballMass_log_nonpos (r : ℝ) (hr : 0 < r) : Real.log (ballMass G r) ≤ 0 :=
  Real.log_nonpos (ballMass_pos G r hr).le (ballMass_le_one G r)

theorem plaquetteEnvelope_nonneg (β r : ℝ) (hβ : 0 < β) (hr : 0 < r) :
    0 ≤ plaquetteEnvelope G β r := by
  have hh := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 8) (ballMass_log_nonpos G r hr)) hβ.le
  unfold plaquetteEnvelope
  nlinarith [sq_nonneg r]

/-- The radius is chosen once for a requested accuracy, before the coupling
or lattice volume. No quantitative Haar-ball volume asymptotic is assumed. -/
theorem plaquetteEnvelope_uniform_small (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, B ≤ β →
      plaquetteEnvelope G β r < ε := by
  let r := Real.sqrt (ε/384)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r^2 = ε/384 := Real.sq_sqrt (by positivity)
  let c := -8*Real.log (ballMass G r)
  have hc : 0 ≤ c := mul_nonneg_of_nonpos_of_nonpos (by norm_num) (ballMass_log_nonpos G r hr)
  let B := 1+c/(ε/4)
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨r, hr, B, hB, ?_⟩
  intro β hβ
  have hβ0 : 0 < β := hB.trans_le hβ
  have hf : c/(ε/4) ≤ β := by dsimp only [B] at hβ; linarith
  have hm := (div_le_iff₀ (by positivity : 0 < ε/4)).mp hf
  have hd : c/β ≤ ε/4 := (div_le_iff₀ hβ0).mpr (by nlinarith)
  have he : plaquetteEnvelope G β r = 96*r^2+c/β := by
    unfold plaquetteEnvelope c
    ring
  rw [he, hr2]
  linarith

theorem scaledEnvelope_uniform_small (K : ℝ) (hK : 0 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, B ≤ β →
      K*plaquetteEnvelope G β r < ε := by
  have hk : 0 < K+1 := by linarith
  obtain ⟨r,hr,B,hB,hsmall⟩ := plaquetteEnvelope_uniform_small G (ε/(K+1)) (div_pos hε hk)
  refine ⟨r,hr,B,hB,fun β hβ => ?_⟩
  have hh := mul_le_mul_of_nonneg_left (hsmall β hβ).le hK
  have hb : K*(ε/(K+1)) < ε := by
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hk).mpr (by nlinarith)
  exact hh.trans_lt hb

/-- Uniform over every fine torus and every plaquette. -/
theorem plaquette_moment_uniform_small (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, B ≤ β → ∀ (n : Side) (p : Face (Per n)),
      (∫ U, G.chord (faceValue U p)^2 ∂law G n β) < ε := by
  obtain ⟨r,hr,B,hB,hsmall⟩ := plaquetteEnvelope_uniform_small G ε hε
  exact ⟨B,hB,fun β hβ n p =>
    (plaquette_moment_bound G n β r (hB.trans_le hβ) hr p).trans_lt (hsmall β hβ)⟩

open YM.RG YM.RG.Patch ExternalFrameAlignment ExternalFrameTransportControl
open ExternalRoutePlaquetteControl

theorem closed_loop_moment_bound (n : Side) (β r : ℝ) (hβ : 0 < β) (hr : 0 < r)
    (b : Site n) (x : Cover) (w : Walk) (hc : stop x w = x) :
    (∫ U, G.chord (travel (expandAt b U) x w)^2 ∂law G n β) ≤
      (w.length : ℝ)^4*plaquetteEnvelope G β r :=
  wilson_closed_loop_moment G n β b x w hc _ (plaquetteEnvelope_nonneg G β r hβ hr)
    (plaquette_moment_bound G n β r hβ hr)

theorem closed_loop_moment_uniform_small (x : Cover) (w : Walk) (hc : stop x w = x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, B ≤ β → ∀ (n : Side) (b : Site n),
      (∫ U, G.chord (travel (expandAt b U) x w)^2 ∂law G n β) < ε := by
  obtain ⟨r,hr,B,hB,hsmall⟩ := scaledEnvelope_uniform_small G ((w.length : ℝ)^4) (by positivity) ε hε
  exact ⟨B,hB,fun β hβ n b =>
    (closed_loop_moment_bound G n β r (hB.trans_le hβ) hr b x w hc).trans_lt (hsmall β hβ)⟩

theorem route_energy_moment_bound (P : Patch) (n : Side) (β r : ℝ) (hβ : 0 < β) (hr : 0 < r)
    (b : Site n) (l : Lattice.Order) :
    (∫ U, routeEnergy G P (expandAt b U) l ∂law G n β) ≤ routeGeometry P l*plaquetteEnvelope G β r :=
  wilson_route_energy_moment G P n β b l _ (plaquetteEnvelope_nonneg G β r hβ hr)
    (plaquette_moment_bound G n β r hβ hr)

theorem route_energy_moment_uniform_small (P : Patch) (l : Lattice.Order) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, B ≤ β → ∀ (n : Side) (b : Site n),
      (∫ U, routeEnergy G P (expandAt b U) l ∂law G n β) < ε := by
  obtain ⟨r,hr,B,hB,hsmall⟩ := scaledEnvelope_uniform_small G (routeGeometry P l)
    (routeGeometry_nonneg P l) ε hε
  exact ⟨B,hB,fun β hβ n b =>
    (route_energy_moment_bound G P n β r (hB.trans_le hβ) hr b l).trans_lt (hsmall β hβ)⟩

theorem frame_tail_bound (P : Patch) (n : Side) (β r : ℝ) (hβ : 0 < β) (hr : 0 < r)
    (b : Site n) (C : KernelChoices) (l : Lattice.Order) (s : ℝ) (hs : 0 < s) :
    (law G n β).real {U | ∃ t : P.FrameTag, ∃ x : P.Points, s ≤ distance G
      (P.frame C (expandAt b U) t x) (P.axial (expandAt b U) (P.center,l) x)} ≤
        (100/s^2)*routeGeometry P l*plaquetteEnvelope G β r :=
  wilson_frame_tail_of_plaquettes G P n β b C l s hs _ (plaquetteEnvelope_nonneg G β r hβ hr)
    (plaquette_moment_bound G n β r hβ hr)

/-- For each fixed patch and positive error tolerance, the outer probability
of any bad tag or point vanishes uniformly in fine volume and kernel choices.
The threshold may depend on the patch. No growing-patch claim is made. -/
theorem frame_tail_uniform_small (P : Patch) (l : Lattice.Order) (s : ℝ) (hs : 0 < s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, B ≤ β → ∀ (n : Side) (b : Site n) (C : KernelChoices),
      (law G n β).real {U | ∃ t : P.FrameTag, ∃ x : P.Points, s ≤ distance G
        (P.frame C (expandAt b U) t x) (P.axial (expandAt b U) (P.center,l) x)} < ε := by
  have hK : 0 ≤ (100/s^2)*routeGeometry P l := mul_nonneg (by positivity) (routeGeometry_nonneg P l)
  obtain ⟨r,hr,B,hB,hsmall⟩ := scaledEnvelope_uniform_small G ((100/s^2)*routeGeometry P l) hK ε hε
  exact ⟨B,hB,fun β hβ n b C =>
    (frame_tail_bound G P n β r (hB.trans_le hβ) hr b C l s hs).trans_lt (hsmall β hβ)⟩

end UnifiedTheory.Clay.YangMills.ExternalWilsonPlaquetteMoments
