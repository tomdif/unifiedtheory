import WilsonConnectorMoments

/- Exact coarse-plaquette geometry. Repeated torus edges are retained; the
reference rectangle closes on the cover even when it crosses a torus seam. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalCoarsePlaquetteGeometry
open YM YM.Lattice YM.Wilson YM.RG YM.RG.Patch
open ExternalFrameAlignment ExternalPredictorAlignment ExternalRoutePlaquetteControl ExternalWilsonConnectorMoments

theorem face_product {R K : Type*} [AddCommGroup R] [One R] [Group K]
    (U : Links R K) (p : Face R) :
    faceValue U p = U (p.1,p.2.val.1)*U (p.1+step p.2.val.1,p.2.val.2)*
      (U (p.1+step p.2.val.2,p.2.val.1))⁻¹*(U (p.1,p.2.val.2))⁻¹ := by
  simp [faceValue, square, travel, Step.read, Step.used, Step.vec, posDir, negDir,
    sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_assoc]

variable (G : Gauge)

theorem distance_mul_squared (a b c d : G.El) :
    distance G (a*b) (c*d)^2 ≤ 2*distance G a c^2+2*distance G b d^2 := by
  have hh := distance_sq_triangle G (a*b) (c*b) (c*d)
  rw [distance_right, distance_left] at hh
  exact hh

def faceError {R : Type*} [AddCommGroup R] [One R] (U V : Links R G.El) (p : Face R) : ℝ :=
  distance G (U (p.1,p.2.val.1)) (V (p.1,p.2.val.1))^2 +
  distance G (U (p.1+step p.2.val.1,p.2.val.2)) (V (p.1+step p.2.val.1,p.2.val.2))^2 +
  distance G (U (p.1+step p.2.val.2,p.2.val.1)) (V (p.1+step p.2.val.2,p.2.val.1))^2 +
  distance G (U (p.1,p.2.val.2)) (V (p.1,p.2.val.2))^2

theorem face_distance_squared {R : Type*} [AddCommGroup R] [One R]
    (U V : Links R G.El) (p : Face R) : distance G (faceValue U p) (faceValue V p)^2 ≤ 4*faceError G U V p := by
  let a := (p.1,p.2.val.1)
  let b := (p.1+step p.2.val.1,p.2.val.2)
  let c := (p.1+step p.2.val.2,p.2.val.1)
  let d := (p.1,p.2.val.2)
  have h1 := distance_mul_squared G (U a*U b) ((U c)⁻¹*(U d)⁻¹) (V a*V b) ((V c)⁻¹*(V d)⁻¹)
  have h2 := distance_mul_squared G (U a) (U b) (V a) (V b)
  have h3 := distance_mul_squared G (U c)⁻¹ (U d)⁻¹ (V c)⁻¹ (V d)⁻¹
  rw [distance_inverse, distance_inverse] at h3
  have hh : distance G ((U a*U b)*((U c)⁻¹*(U d)⁻¹)) ((V a*V b)*((V c)⁻¹*(V d)⁻¹))^2 ≤
      4*(distance G (U a) (V a)^2+distance G (U b) (V b)^2+
        distance G (U c) (V c)^2+distance G (U d) (V d)^2) := by linarith
  simpa only [face_product, faceError, a, b, c, d, mul_assoc] using hh

theorem chord_face_control {R : Type*} [AddCommGroup R] [One R]
    (U V : Links R G.El) (p : Face R) :
    G.chord (faceValue U p)^2 ≤ 2*G.chord (faceValue V p)^2+8*faceError G U V p := by
  have ht := distance_sq_triangle G (faceValue U p) (faceValue V p) 1
  have hi (v : G.El) : distance G v 1 = G.chord v := by simp [distance]
  rw [hi,hi] at ht
  have hh := face_distance_squared G U V p
  linarith

omit G in
def rectangleWalk (P : Patch) (q : PlaqAxes) : Walk :=
  blockWalk P q.val.1 ++ blockWalk P q.val.2 ++ reverse (blockWalk P q.val.1) ++ reverse (blockWalk P q.val.2)

omit G in
theorem rectangle_closed (P : Patch) (q : PlaqAxes) : stop (0 : Cover) (rectangleWalk P q) = 0 := by
  let a := blockWalk P q.val.1
  let b := blockWalk P q.val.2
  let da := blockDisplacement P q.val.1
  let db := blockDisplacement P q.val.2
  have ha : stop (0 : Cover) a = da := by simpa only [zero_add] using blockWalk_stop P q.val.1 0
  have hb : stop (0 : Cover) b = db := by simpa only [zero_add] using blockWalk_stop P q.val.2 0
  have hab : stop da b = da+db := blockWalk_stop P q.val.2 da
  have har : stop (da+db) (reverse a) = db := by rw [stop_shift, ← ha, reverse_stop, zero_add]
  have hbr : stop db (reverse b) = 0 := by rw [← hb, reverse_stop]
  change stop (0 : Cover) (a++b++reverse a++reverse b) = 0
  rw [stop_append,stop_append,stop_append,ha,hab,har,hbr]

omit G in
theorem rectangle_length (P : Patch) (q : PlaqAxes) : (rectangleWalk P q).length = 4*P.L.val := by
  simp only [rectangleWalk, List.length_append, reverse, List.length_map, List.length_reverse,
    blockWalk, List.length_replicate]
  omega

variable {c f : Side} (S : StepData c f)

theorem center_face_value (U : Config G f) (p : Face (Per c)) :
    faceValue (centerTransport G S U) p =
      travel (expandAt (S.ratio.embed p.1) U) 0 (rectangleWalk S.patch p.2) := by
  let V := expandAt (S.ratio.embed p.1) U
  let a := blockWalk S.patch p.2.val.1
  let b := blockWalk S.patch p.2.val.2
  let da := blockDisplacement S.patch p.2.val.1
  let db := blockDisplacement S.patch p.2.val.2
  have ha : stop (0 : Cover) a = da := by simpa only [zero_add] using blockWalk_stop S.patch p.2.val.1 0
  have hb : stop (0 : Cover) b = db := by simpa only [zero_add] using blockWalk_stop S.patch p.2.val.2 0
  have hab : stop da b = da+db := blockWalk_stop S.patch p.2.val.2 da
  have has : stop (da+db) (reverse a) = db := by rw [stop_shift, ← ha, reverse_stop, zero_add]
  have har : travel V (da+db) (reverse a) = (travel V db a)⁻¹ := by
    have hh := travel_reverse a V db
    rw [blockWalk_stop, add_comm db da] at hh
    exact hh
  have hbr : travel V db (reverse b) = (travel V 0 b)⁻¹ := by
    simpa only [hb] using travel_reverse b V 0
  have hloop : travel V 0 (rectangleWalk S.patch p.2) =
      ((travel V 0 a*travel V da b)*(travel V db a)⁻¹)*(travel V 0 b)⁻¹ := by
    change travel V 0 (a++b++reverse a++reverse b) = _
    simp only [travel_append,stop_append,ha,hab,has,har,hbr]
  rw [hloop, face_product]
  unfold centerTransport
  rw [travel_neighbor G S U (p.1,p.2.val.1) S.patch.center.val b,
    travel_neighbor G S U (p.1,p.2.val.2) S.patch.center.val a]
  simp only [Patch.center, zero_add, V, a, b, da, db]

end UnifiedTheory.Clay.YangMills.ExternalCoarsePlaquetteGeometry
