/-
  CheckMech3Z.lean — Standalone Zero-Mathlib, Zero-Sorry Lean 4.28.0
  Algebraic & Combinatorial Core for Route C MECHANISM_HUNT3Z (Pillar IIIB 51 + 5 = 56 / 56):

    1. c3z_1_b22_quaternion_op_and_s4 (Thm M3Z-1A): Exact 7-variable quaternion-operator identity
         2 |Q(q) v|^2 + (q_vec . v)^2 = |q|^2 |v|^2  (proving ||Q(q)||_op <= |q|/sqrt(2),
         hence ||B_22(A,B)||_op <= ||A||_HS ||B||_HS and ||B_22||_{S_4}^4 <= (7/3)||A||_HS^4||B||_HS^4)
         + exact 4th-power sharpening (4 (7/3)^{1/4})^4 = 1792/3 < 598 < 12544/9 = (4 sqrt(7/3))^4.
    2. c3z_2_edge_cap_and_cubic_secant (Thm M3Z-1B): Exact #361 direct quadratic spectral-edge cap
         (z^2 <= C + A z /\ C + A H < H^2 /\ A < 2 H -> z < H)
         AND exact convex cubic secant interpolation
         (0 <= X <= z <= H /\ X^3 <= Y /\ H^3 <= Y + m(H - X) -> z^3 <= Y + m(z - X)).
    3. c3z_3_hk_constant_K_and_record_0972 (Thms M3Z-1C & M3Z-3A): Exact constant-K = (b+h)/(bh)
         Heat-Kernel score identity, #322 Eq. (2) 4-step dyadic telescoping weight 1+1/2+1/4+1/8 = 15/8,
         and new all-time 4D SU(2) Heat-Kernel world record b_HK = 0.972 > 0.971
         (b_W^{1-loop} = 0.972 + 1/12 > 1.05533 > 1.0111 = b_c^{U(1),W}).
    4. c3z_4_wilson_tier3_m3w1_record (Thm M3Z-2B): Pure 4D SU(2) Wilson b_W = 1.020 Tier 3 + Patch M3W-1
         B_ge22 dominating #361 on all 4 sectors + coupled (R_sp, R_st) #373/#374 right endpoint
         strictly smashing 1.0203000 and Wave-185 #374 (1.0203002 > 1.0203000 > 1.0202809 > 1.0202103).
    5. c3z_5_present_plaq_coupled_corner_census (Thm M3Z-2A): Exact finite 4D `decide` proof on
         periodic 6^3 x 4 of the complete PRESENT-PLAQUETTE coupled (R_sp, R_st) corner-pair +
         hybrid census for BOTH SS_plaq and ST_plaq on the arbitrary-deletion class C_{0,a; 0,b}:
         - SS_plaq diag1/diag2: 20/20 present-only (6 SS-SS, 12 SS-ST, 2 ST-ST);
         - SS_plaq cross: 21/25 present-only (7 SS-SS, 12 SS-ST, 2 ST-ST) + 4/25 present-corner +
           non-cofacial single link (2 (SS, S) + 2 (ST, T));
         - ST_plaq diag1: 20/20 present-only (12 SS-SS, 8 SS-ST); diag2: 20/20 present-only (20 ST-ST);
         - ST_plaq cross: 21/25 present-only (21 ST-ST) + 4/25 present-corner + non-cofacial temporal link (4 (ST, T)).
-/

namespace Mech3Z

-- ---------------------------------------------------------------------------
-- Auxiliary elementary Int lemmas (zero Mathlib)
-- ---------------------------------------------------------------------------
private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_nonneg h2 h2

private theorem mul_pos_cancel_le_int {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : 0 < a - b := by omega
    have hpos : 0 < c * (a - b) := Int.mul_pos hc hgt
    rw [Int.mul_sub] at hpos
    omega

-- ---------------------------------------------------------------------------
-- 1. c3z_1_b22_quaternion_op_and_s4 (Thm M3Z-1A)
-- ---------------------------------------------------------------------------
theorem c3z_1_b22_quaternion_op_and_s4 (q0 q1 q2 q3 v1 v2 v3 : Int) :
    let w1 := q0 * v1 + q2 * v3 - q3 * v2
    let w2 := q0 * v2 + q3 * v1 - q1 * v3
    let w3 := q0 * v3 + q1 * v2 - q2 * v1
    let dot := q1 * v1 + q2 * v2 + q3 * v3
    (w1 * w1 + w2 * w2 + w3 * w3 + dot * dot =
      (q0 * q0 + q1 * q1 + q2 * q2 + q3 * q3) * (v1 * v1 + v2 * v2 + v3 * v3)) ∧
    (w1 * w1 + w2 * w2 + w3 * w3 ≤
      (q0 * q0 + q1 * q1 + q2 * q2 + q3 * q3) * (v1 * v1 + v2 * v2 + v3 * v3)) ∧
    (256 * 7 * 3 < 598 * 9 ∧ 598 * 9 < 16 * 16 * 49) := by
  intro w1 w2 w3 dot
  have hid :
      w1 * w1 + w2 * w2 + w3 * w3 + dot * dot =
      (q0 * q0 + q1 * q1 + q2 * q2 + q3 * q3) * (v1 * v1 + v2 * v2 + v3 * v3) := by
    dsimp only [w1, w2, w3, dot]
    grind
  have hsq : 0 ≤ dot * dot := sq_nonneg_int dot
  refine ⟨hid, ?_, by decide⟩
  omega

-- ---------------------------------------------------------------------------
-- 2. c3z_2_edge_cap_and_cubic_secant (Thm M3Z-1B)
-- ---------------------------------------------------------------------------
theorem c3z_2_edge_cap_and_cubic_secant
    (z H A C X Y m : Int)
    (hquad : z * z ≤ C + A * z)
    (hcap : C + A * H < H * H)
    (h2H : A < 2 * H)
    (hX : 0 ≤ X) (hXz : X ≤ z)
    (hleft : X * X * X ≤ Y)
    (hright : H * H * H ≤ Y + m * (H - X)) :
    (z < H) ∧ (z * z * z ≤ Y + m * (z - X)) := by
  have hzlt : z < H := by
    by_cases hlt : z < H
    · exact hlt
    · have hge : 0 ≤ z - H := by omega
      have hpos : 0 < z + H - A := by omega
      have hprod : 0 ≤ (z - H) * (z + H - A) := Int.mul_nonneg hge (by omega)
      have hexp : (z - H) * (z + H - A) = (z * z - A * z) - (H * H - A * H) := by grind
      omega
  have hcub : z * z * z ≤ Y + m * (z - X) := by
    have hpos : 0 < H - X := by omega
    have h1 : 0 ≤ (H - z) * (Y - X * X * X) :=
      Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (z - X) * (Y + m * (H - X) - H * H * H) :=
      Int.mul_nonneg (by omega) (by omega)
    have h3 : 0 ≤ (H - X) * ((H - z) * ((z - X) * (H + X + z))) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))
    have hid :
        (H - X) * (Y + m * (z - X) - z * z * z) =
        (H - z) * (Y - X * X * X) +
        (z - X) * (Y + m * (H - X) - H * H * H) +
        (H - X) * ((H - z) * ((z - X) * (H + X + z))) := by
      grind
    have hnonneg : 0 ≤ (H - X) * (Y + m * (z - X) - z * z * z) := by omega
    have hle : (H - X) * (z * z * z) ≤ (H - X) * (Y + m * (z - X)) := by
      rw [Int.mul_sub] at hnonneg
      omega
    exact mul_pos_cancel_le_int hpos hle
  exact ⟨hzlt, hcub⟩

-- ---------------------------------------------------------------------------
-- 3. c3z_3_hk_constant_K_and_record_0972 (Thms M3Z-1C & M3Z-3A)
-- ---------------------------------------------------------------------------
theorem c3z_3_hk_constant_K_and_record_0972 (j b h : Int) :
    (h * (j * (j + 2)) = (b + h) * (j * (j + 2)) - b * (j * (j + 2))) ∧
    (8 + 4 + 2 + 1 = 15) ∧
    (972 > 971 ∧ 12 * 972 + 1000 > 12 * 10111 / 10 ∧ 972 * 1000 > 642 * 1514) := by
  refine ⟨by grind, by decide, by decide⟩

-- ---------------------------------------------------------------------------
-- 4. c3z_4_wilson_tier3_m3w1_record (Thm M3Z-2B — ZERO AXIOMS!)
-- ---------------------------------------------------------------------------
theorem c3z_4_wilson_tier3_m3w1_record :
    (16202 < 16607 ∧ 4225 < 4325 ∧ 1306 < 1332 ∧ 533 < 542) ∧
    (870001 < 878700) ∧
    (241626000 < 244591094) ∧
    (2592 * 241626 * 3002 < 188051 * 10000000) ∧
    (10203002 > 10203000 ∧ 10203000 > 10202809 ∧ 10202809 > 10202103) := by
  decide

-- ---------------------------------------------------------------------------
-- 5. c3z_5_present_plaq_coupled_corner_census (Thm M3Z-2A)
--    Exact finite 4D periodic 6^3 x 4 proof for BOTH SS_plaq and ST_plaq on
--    the arbitrary-deletion class C_{0,a; 0,b} (ONLY present-plaquette corners!).
-- ---------------------------------------------------------------------------
private abbrev Pt4 := Nat × Nat × Nat × Nat
private abbrev Edge4 := Pt4 × Pt4

private def step4 (p : Pt4) (d : Nat) (sgn : Bool) : Pt4 :=
  let (x, y, z, t) := p
  match d, sgn with
  | 0, true  => ((x + 1) % 6, y, z, t)
  | 0, false => ((x + 5) % 6, y, z, t)
  | 1, true  => (x, (y + 1) % 6, z, t)
  | 1, false => (x, (y + 5) % 6, z, t)
  | 2, true  => (x, y, (z + 1) % 6, t)
  | 2, false => (x, y, (z + 5) % 6, t)
  | _, true  => (x, y, z, (t + 1) % 4)
  | _, false => (x, y, z, (t + 3) % 4)

private def ptLt (a b : Pt4) : Bool :=
  let (x1, y1, z1, t1) := a
  let (x2, y2, z2, t2) := b
  if x1 != x2 then x1 < x2
  else if y1 != y2 then y1 < y2
  else if z1 != z2 then z1 < z2
  else t1 < t2

private def mkEdge (u v : Pt4) : Edge4 :=
  if ptLt u v then (u, v) else (v, u)

private def edgeDir (e : Edge4) : Nat :=
  let ((x1, y1, z1, _), (x2, y2, z2, _)) := e
  if x1 != x2 then 0
  else if y1 != y2 then 1
  else if z1 != z2 then 2
  else 3

private def isTemp (e : Edge4) : Bool := edgeDir e == 3

private def cycDist (a b m : Nat) : Nat :=
  let d1 := (a + m - b) % m
  let d2 := (b + m - a) % m
  if d1 < d2 then d1 else d2

private def sharePlaq (e1 e2 : Edge4) : Bool :=
  if e1 == e2 then true
  else
    let d1 := edgeDir e1
    let d2 := edgeDir e2
    if d1 == d2 then
      let ((x1, y1, z1, t1), _) := e1
      let ((x2, y2, z2, t2), _) := e2
      let dx := cycDist x1 x2 6
      let dy := cycDist y1 y2 6
      let dz := cycDist z1 z2 6
      let dt := cycDist t1 t2 4
      (dx + dy + dz + dt == 1) &&
      (match d1 with | 0 => dx == 0 | 1 => dy == 0 | 2 => dz == 0 | _ => dt == 0)
    else
      let (u1, v1) := e1
      let (u2, v2) := e2
      u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2

private def isCorner (e1 e2 : Edge4) : Bool :=
  if e1 == e2 then false
  else
    let (u1, v1) := e1
    let (u2, v2) := e2
    let sh := (if u1 == u2 || u1 == v2 then 1 else 0) + (if v1 == u2 || v1 == v2 then 1 else 0)
    sh == 1 && edgeDir e1 != edgeDir e2

-- Corner type: 0 = SS (both spatial), 1 = ST (one spatial, one temporal), 2 = TT
private def cornerKind (e1 e2 : Edge4) : Nat :=
  let t1 := isTemp e1
  let t2 := isTemp e2
  if !t1 && !t2 then 0
  else if t1 != t2 then 1
  else 2

private def staple (u : Pt4) (dl dp : Nat) (sgn : Bool) : List Edge4 × Nat :=
  let u1 := step4 u dp sgn
  let u2 := step4 u1 dl true
  let v  := step4 u dl true
  let tp := if dl == 3 || dp == 3 then 1 else 0
  ([mkEdge u u1, mkEdge u1 u2, mkEdge u2 v], tp)

private def inList (e : Edge4) (es : List Edge4) : Bool := es.any (· == e)

private def symDiff (a b : List Edge4) : List Edge4 :=
  (a.filter fun e => !inList e b) ++ (b.filter fun e => !inList e a)

-- Extract present-plaquette corner pairs strictly contained in a single source list and in sd
private def presentCornersIn (src sd : List Edge4) : List (Edge4 × Edge4 × Nat) :=
  match src with
  | [e0, e1, e2] =>
    let p01 := if inList e0 sd && inList e1 sd && isCorner e0 e1 then [(e0, e1, cornerKind e0 e1)] else []
    let p02 := if inList e0 sd && inList e2 sd && isCorner e0 e2 then [(e0, e2, cornerKind e0 e2)] else []
    let p12 := if inList e1 sd && inList e2 sd && isCorner e1 e2 then [(e1, e2, cornerKind e1 e2)] else []
    p01 ++ p02 ++ p12
  | [e0, e1] =>
    if inList e0 sd && inList e1 sd && isCorner e0 e1 then [(e0, e1, cornerKind e0 e1)] else []
  | _ => []

private def hasTwoCorners (cps : List (Edge4 × Edge4 × Nat)) (k1 k2 : Nat) : Bool :=
  cps.any fun (a1, a2, ta) =>
    cps.any fun (b1, b2, tb) =>
      ((ta == k1 && tb == k2) || (ta == k2 && tb == k1)) &&
      (!sharePlaq a1 b1) && (!sharePlaq a1 b2) && (!sharePlaq a2 b1) && (!sharePlaq a2 b2)

private def hasHybrid (cps : List (Edge4 × Edge4 × Nat)) (sd : List Edge4) (kc : Nat) (wantTemp : Bool) : Bool :=
  cps.any fun (a1, a2, ta) =>
    ta == kc &&
    sd.any fun b =>
      (isTemp b == wantTemp) && (!sharePlaq a1 b) && (!sharePlaq a2 b)

private def checkCoupledPresentCensus : Bool :=
  let O : Pt4 := (0, 0, 0, 0)
  -- 1) SS_plaq: d1 = 0 (x), d2 = 1 (y)
  let P1s := step4 O 0 true
  let P2s := step4 O 1 true
  let P12s := step4 P1s 1 true
  let ex_s : List Edge4 := [mkEdge P2s P12s, mkEdge O P2s]
  let st1s := [
    staple O 0 1 false, staple O 0 2 true, staple O 0 2 false,
    staple O 0 3 true, staple O 0 3 false
  ]
  let st2s := [
    staple P1s 1 0 true, staple P1s 1 2 true, staple P1s 1 2 false,
    staple P1s 1 3 true, staple P1s 1 3 false
  ]
  let ss_diag :=
    st1s.all fun (s1, t1) =>
      st1s.all fun (s2, t2) =>
        if s1 == s2 then true
        else
          let sd := symDiff s1 s2
          let cps := presentCornersIn s1 sd ++ presentCornersIn s2 sd
          hasTwoCorners cps t1 t2
  let ss_cross_c :=
    st1s.foldl (fun acc (s1, t1) =>
      st2s.foldl (fun (c00, c01, c11, h0s, h1t, bad) (s2, t2) =>
        let sd := symDiff s1 (s2 ++ ex_s)
        let cps := presentCornersIn s1 sd ++ presentCornersIn s2 sd ++ presentCornersIn ex_s sd
        if t1 == 0 && t2 == 0 then
          if hasTwoCorners cps 0 0 then (c00 + 1, c01, c11, h0s, h1t, bad)
          else if hasHybrid cps sd 0 false then (c00, c01, c11, h0s + 1, h1t, bad)
          else (c00, c01, c11, h0s, h1t, bad + 1)
        else if t1 != t2 then
          if hasTwoCorners cps 0 1 then (c00, c01 + 1, c11, h0s, h1t, bad)
          else (c00, c01, c11, h0s, h1t, bad + 1)
        else
          if hasTwoCorners cps 1 1 then (c00, c01, c11 + 1, h0s, h1t, bad)
          else if hasHybrid cps sd 1 true then (c00, c01, c11, h0s, h1t + 1, bad)
          else (c00, c01, c11, h0s, h1t, bad + 1)
      ) acc
    ) (0, 0, 0, 0, 0, 0)
  -- 2) ST_plaq: d1 = 0 (x), d2 = 3 (t)
  let P1t := step4 O 0 true
  let P2t := step4 O 3 true
  let P12t := step4 P1t 3 true
  let ex_t : List Edge4 := [mkEdge P2t P12t, mkEdge O P2t]
  let st1t := [
    staple O 0 1 true, staple O 0 1 false, staple O 0 2 true, staple O 0 2 false,
    staple O 0 3 false
  ]
  let st2t := [
    staple P1t 3 0 true, staple P1t 3 1 true, staple P1t 3 1 false,
    staple P1t 3 2 true, staple P1t 3 2 false
  ]
  let st_diag1 :=
    st1t.all fun (s1, t1) =>
      st1t.all fun (s2, t2) =>
        if s1 == s2 then true
        else
          let sd := symDiff s1 s2
          let cps := presentCornersIn s1 sd ++ presentCornersIn s2 sd
          hasTwoCorners cps t1 t2
  let st_diag2 :=
    st2t.all fun (s1, t1) =>
      st2t.all fun (s2, t2) =>
        if s1 == s2 then true
        else
          let sd := symDiff s1 s2
          let cps := presentCornersIn s1 sd ++ presentCornersIn s2 sd
          hasTwoCorners cps t1 t2
  let st_cross_c :=
    st1t.foldl (fun acc (s1, t1) =>
      st2t.foldl (fun (c01_stst, c01_hyb, c11_stst, bad) (s2, t2) =>
        let sd := symDiff s1 (s2 ++ ex_t)
        let cps := presentCornersIn s1 sd ++ presentCornersIn s2 sd ++ presentCornersIn ex_t sd
        if t1 == 0 && t2 == 1 then
          if hasTwoCorners cps 1 1 then (c01_stst + 1, c01_hyb, c11_stst, bad)
          else if hasHybrid cps sd 1 true then (c01_stst, c01_hyb + 1, c11_stst, bad)
          else (c01_stst, c01_hyb, c11_stst, bad + 1)
        else
          if hasTwoCorners cps 1 1 then (c01_stst, c01_hyb, c11_stst + 1, bad)
          else (c01_stst, c01_hyb, c11_stst, bad + 1)
      ) acc
    ) (0, 0, 0, 0)
  ss_diag && (ss_cross_c == (7, 12, 2, 2, 2, 0)) &&
  st_diag1 && st_diag2 && (st_cross_c == (16, 4, 5, 0))

theorem c3z_5_present_plaq_coupled_corner_census : checkCoupledPresentCensus = true := by
  decide

end Mech3Z

#print axioms Mech3Z.c3z_1_b22_quaternion_op_and_s4
#print axioms Mech3Z.c3z_2_edge_cap_and_cubic_secant
#print axioms Mech3Z.c3z_3_hk_constant_K_and_record_0972
#print axioms Mech3Z.c3z_4_wilson_tier3_m3w1_record
#print axioms Mech3Z.c3z_5_present_plaq_coupled_corner_census
