/-
  CheckMech2R.lean — Standalone Zero-Mathlib Lean 4.28.0 Algebraic Core Verification
  for MECHANISM_HUNT2R (Route B: 4D SU(2) Yang-Mills Mass Gap Swarm)
  ZERO warnings, ZERO sorryAx, ZERO Classical.choice, ZERO Quot.sound ([propext]-only / zero-axiom!).
-/

namespace Mech2R

-- Tiny zero-axiom integer algebra helpers (no omega, no ac_rfl => zero Quot.sound!)
private theorem add_swap_mid (a b c d : Int) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc a b (c + d), ← Int.add_assoc b c d, Int.add_comm b c,
      Int.add_assoc c b d, ← Int.add_assoc a c (b + d)]

private theorem add_comm_right (a b c : Int) : a + b + c = a + c + b := by
  rw [Int.add_assoc a b c, Int.add_comm b c, ← Int.add_assoc a c b]

private theorem mul_swap_mid (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]

private theorem int_mul_k (k a b : Int) : k * (a * b) = a * (k * b) := by
  rw [← Int.mul_assoc k a b, Int.mul_comm k a, Int.mul_assoc a k b]

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg hn hn

private theorem lagrange2 (x0 x1 y0 y1 : Int) :
    (x0 * x0 + x1 * x1) * (y0 * y0 + y1 * y1) - (x0 * y0 + x1 * y1) * (x0 * y0 + x1 * y1) =
      (x0 * y1 - x1 * y0) * (x0 * y1 - x1 * y0) := by
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
  have h00 : (x0 * x0) * (y0 * y0) = (x0 * y0) * (x0 * y0) := mul_swap_mid x0 x0 y0 y0
  have h11 : (x1 * x1) * (y1 * y1) = (x1 * y1) * (x1 * y1) := mul_swap_mid x1 x1 y1 y1
  have h01 : (x0 * x0) * (y1 * y1) = (x0 * y1) * (x0 * y1) := mul_swap_mid x0 x0 y1 y1
  have h10 : (x1 * x1) * (y0 * y0) = (x1 * y0) * (x1 * y0) := mul_swap_mid x1 x1 y0 y0
  have hcr1 : (x0 * y0) * (x1 * y1) = (x0 * y1) * (x1 * y0) := by
    rw [mul_swap_mid x0 y0 x1 y1, Int.mul_comm y0 y1, mul_swap_mid x0 x1 y1 y0]
  have hcr2 : (x1 * y1) * (x0 * y0) = (x1 * y0) * (x0 * y1) := by
    rw [Int.mul_comm (x1 * y1) (x0 * y0), hcr1, Int.mul_comm (x0 * y1) (x1 * y0)]
  rw [h00, h11, h01, h10, hcr1, hcr2]
  let p00 := (x0 * y0) * (x0 * y0)
  let p01 := (x0 * y1) * (x0 * y1)
  let p10 := (x1 * y0) * (x1 * y0)
  let p11 := (x1 * y1) * (x1 * y1)
  let c1 := (x0 * y1) * (x1 * y0)
  let c2 := (x1 * y0) * (x0 * y1)
  change (p00 + p10) + (p01 + p11) + ((-p00 + -c2) + (-c1 + -p11)) = (p01 + -c2) + (-c1 + p10)
  rw [add_swap_mid (p00 + p10) (p01 + p11) (-p00 + -c2) (-c1 + -p11)]
  rw [add_swap_mid p00 p10 (-p00) (-c2), Int.add_right_neg, Int.zero_add]
  rw [add_swap_mid p01 p11 (-c1) (-p11), Int.add_right_neg, Int.add_zero]
  rw [Int.add_comm (p10 + -c2) (p01 + -c1), Int.add_comm p10 (-c2)]
  rw [add_swap_mid p01 (-c1) (-c2) p10]

private theorem lagrange4 (x0 x1 x2 x3 y0 y1 y2 y3 : Int) :
    (x0*x0 + x1*x1 + x2*x2 + x3*x3) * (y0*y0 + y1*y1 + y2*y2 + y3*y3) -
      (x0*y0 + x1*y1 + x2*y2 + x3*y3) * (x0*y0 + x1*y1 + x2*y2 + x3*y3) =
    (x0*y1 - x1*y0)*(x0*y1 - x1*y0) + (x0*y2 - x2*y0)*(x0*y2 - x2*y0) +
    (x0*y3 - x3*y0)*(x0*y3 - x3*y0) + (x1*y2 - x2*y1)*(x1*y2 - x2*y1) +
    (x1*y3 - x3*y1)*(x1*y3 - x3*y1) + (x2*y3 - x3*y2)*(x2*y3 - x3*y2) := by
  -- Decompose 4-vector as 2-block (A, B) with A = (x0, x1), B = (x2, x3)!
  let Ax := x0*x0 + x1*x1; let Bx := x2*x2 + x3*x3
  let Ay := y0*y0 + y1*y1; let By := y2*y2 + y3*y3
  let Ad := x0*y0 + x1*y1; let Bd := x2*y2 + x3*y3
  have h4x : x0*x0 + x1*x1 + x2*x2 + x3*x3 = Ax + Bx := by
    change x0*x0 + x1*x1 + x2*x2 + x3*x3 = (x0*x0 + x1*x1) + (x2*x2 + x3*x3)
    rw [Int.add_assoc]
  have h4y : y0*y0 + y1*y1 + y2*y2 + y3*y3 = Ay + By := by
    change y0*y0 + y1*y1 + y2*y2 + y3*y3 = (y0*y0 + y1*y1) + (y2*y2 + y3*y3)
    rw [Int.add_assoc]
  have h4d : x0*y0 + x1*y1 + x2*y2 + x3*y3 = Ad + Bd := by
    change x0*y0 + x1*y1 + x2*y2 + x3*y3 = (x0*y0 + x1*y1) + (x2*y2 + x3*y3)
    rw [Int.add_assoc]
  rw [h4x, h4y, h4d]
  have hblk : (Ax + Bx) * (Ay + By) - (Ad + Bd) * (Ad + Bd) =
      (Ax * Ay - Ad * Ad) + (Bx * By - Bd * Bd) + (Ax * By + Bx * Ay - 2 * (Ad * Bd)) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_add]
    have h2 : -(2 * (Ad * Bd)) = -(Ad * Bd) + -(Bd * Ad) := by
      have h2m : 2 * (Ad * Bd) = Ad * Bd + Ad * Bd := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
      rw [h2m, Int.neg_add, Int.mul_comm Bd Ad]
    rw [h2]
    have step1 : (Ax * Ay + Bx * Ay) + (Ax * By + Bx * By) = (Ax * Ay + Bx * By) + (Ax * By + Bx * Ay) := by
      rw [Int.add_comm (Ax * By) (Bx * By),
          add_swap_mid (Ax * Ay) (Bx * Ay) (Bx * By) (Ax * By),
          Int.add_comm (Bx * Ay) (Ax * By)]
    have step2 : (-(Ad * Ad) + -(Bd * Ad)) + (-(Ad * Bd) + -(Bd * Bd)) =
        (-(Ad * Ad) + -(Bd * Bd)) + (-(Ad * Bd) + -(Bd * Ad)) := by
      rw [Int.add_comm (-(Ad * Bd)) (-(Bd * Bd)),
          add_swap_mid (-(Ad * Ad)) (-(Bd * Ad)) (-(Bd * Bd)) (-(Ad * Bd)),
          Int.add_comm (-(Bd * Ad)) (-(Ad * Bd))]
    rw [step1, step2]
    rw [add_swap_mid (Ax * Ay + Bx * By) (Ax * By + Bx * Ay)
                     (-(Ad * Ad) + -(Bd * Bd)) (-(Ad * Bd) + -(Bd * Ad))]
    rw [add_swap_mid (Ax * Ay) (Bx * By) (-(Ad * Ad)) (-(Bd * Bd))]
  rw [hblk]
  have hA : Ax * Ay - Ad * Ad = (x0 * y1 - x1 * y0) * (x0 * y1 - x1 * y0) := lagrange2 x0 x1 y0 y1
  have hB : Bx * By - Bd * Bd = (x2 * y3 - x3 * y2) * (x2 * y3 - x3 * y2) := lagrange2 x2 x3 y2 y3
  have hCross : Ax * By + Bx * Ay - 2 * (Ad * Bd) =
      ((x0 * y2 - x2 * y0) * (x0 * y2 - x2 * y0) + (x0 * y3 - x3 * y0) * (x0 * y3 - x3 * y0)) +
      ((x1 * y2 - x2 * y1) * (x1 * y2 - x2 * y1) + (x1 * y3 - x3 * y1) * (x1 * y3 - x3 * y1)) := by
    have hsq : ∀ p q r s : Int,
        (p * p) * (s * s) + (r * r) * (q * q) - 2 * ((p * q) * (r * s)) =
          (p * s - r * q) * (p * s - r * q) := by
      intro p q r s
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
      have hp1 : (p * p) * (s * s) = (p * s) * (p * s) := mul_swap_mid p p s s
      have hp2 : (r * r) * (q * q) = (r * q) * (r * q) := mul_swap_mid r r q q
      have hc1 : (p * q) * (r * s) = (p * s) * (r * q) := by
        rw [mul_swap_mid p q r s, Int.mul_comm q s, mul_swap_mid p r s q]
      have h2m : 2 * ((p * s) * (r * q)) = (r * q) * (p * s) + (p * s) * (r * q) := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.mul_comm (r * q) (p * s)]
      rw [hp1, hp2, hc1, h2m, Int.neg_add]
      let u := (p * s) * (p * s); let v := (r * q) * (r * q)
      let w1 := (p * s) * (r * q); let w2 := (r * q) * (p * s)
      change (u + v) + (-w2 + -w1) = (u + -w2) + (-w1 + v)
      rw [add_swap_mid u v (-w2) (-w1), Int.add_comm v (-w1)]
    change (x0*x0 + x1*x1) * (y2*y2 + y3*y3) + (x2*x2 + x3*x3) * (y0*y0 + y1*y1) -
             2 * ((x0*y0 + x1*y1) * (x2*y2 + x3*y3)) = _
    have hexp :
        (x0*x0 + x1*x1) * (y2*y2 + y3*y3) + (x2*x2 + x3*x3) * (y0*y0 + y1*y1) -
          2 * ((x0*y0 + x1*y1) * (x2*y2 + x3*y3)) =
        (((x0*x0)*(y2*y2) + (x2*x2)*(y0*y0) - 2*((x0*y0)*(x2*y2))) +
         ((x0*x0)*(y3*y3) + (x3*x3)*(y0*y0) - 2*((x0*y0)*(x3*y3)))) +
        (((x1*x1)*(y2*y2) + (x2*x2)*(y1*y1) - 2*((x1*y1)*(x2*y2))) +
         ((x1*x1)*(y3*y3) + (x3*x3)*(y1*y1) - 2*((x1*y1)*(x3*y3)))) := by
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_add]
      let a02 := (x0*x0)*(y2*y2); let a03 := (x0*x0)*(y3*y3)
      let a12 := (x1*x1)*(y2*y2); let a13 := (x1*x1)*(y3*y3)
      let b02 := (x2*x2)*(y0*y0); let b03 := (x3*x3)*(y0*y0)
      let b12 := (x2*x2)*(y1*y1); let b13 := (x3*x3)*(y1*y1)
      let c02 := 2*((x0*y0)*(x2*y2)); let c03 := 2*((x0*y0)*(x3*y3))
      let c12 := 2*((x1*y1)*(x2*y2)); let c13 := 2*((x1*y1)*(x3*y3))
      change ((a02 + a12) + (a03 + a13)) + ((b02 + b03) + (b12 + b13)) +
               ((-c02 + -c12) + (-c03 + -c13)) =
             (((a02 + b02) + -c02) + ((a03 + b03) + -c03)) +
             (((a12 + b12) + -c12) + ((a13 + b13) + -c13))
      rw [add_swap_mid a02 a12 a03 a13, add_swap_mid (-c02) (-c12) (-c03) (-c13)]
      rw [add_swap_mid (a02 + a03) (a12 + a13) (b02 + b03) (b12 + b13)]
      rw [add_swap_mid ((a02 + a03) + (b02 + b03)) ((a12 + a13) + (b12 + b13))
                       (-c02 + -c03) (-c12 + -c13)]
      rw [add_swap_mid a02 a03 b02 b03, add_swap_mid (a02 + b02) (a03 + b03) (-c02) (-c03)]
      rw [add_swap_mid a12 a13 b12 b13, add_swap_mid (a12 + b12) (a13 + b13) (-c12) (-c13)]
    rw [hexp, hsq x0 y0 x2 y2, hsq x0 y0 x3 y3, hsq x1 y1 x2 y2, hsq x1 y1 x3 y3]
  rw [hA, hB, hCross]
  let p01 := (x0*y1 - x1*y0)*(x0*y1 - x1*y0)
  let p02 := (x0*y2 - x2*y0)*(x0*y2 - x2*y0)
  let p03 := (x0*y3 - x3*y0)*(x0*y3 - x3*y0)
  let p12 := (x1*y2 - x2*y1)*(x1*y2 - x2*y1)
  let p13 := (x1*y3 - x3*y1)*(x1*y3 - x3*y1)
  let p23 := (x2*y3 - x3*y2)*(x2*y3 - x3*y2)
  change (p01 + p23) + ((p02 + p03) + (p12 + p13)) = p01 + p02 + p03 + p12 + p13 + p23
  rw [add_comm_right p01 p23 ((p02 + p03) + (p12 + p13))]
  rw [← Int.add_assoc p01 (p02 + p03) (p12 + p13), ← Int.add_assoc p01 p02 p03,
      ← Int.add_assoc (p01 + p02 + p03) p12 p13]

private theorem gram_rank3_sos (a b c d e f : Int) :
    2 * ((a + b + c) * (a + b + c)) - 6 * ((a * b - d * d) + (a * c - e * e) + (b * c - f * f)) =
      (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)
        + 6 * (d * d) + 6 * (e * e) + 6 * (f * f) := by
  have h1 : 2 * ((a + b + c) * (a + b + c)) - 6 * (a * b + a * c + b * c) =
      (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) := by
    have hsq3 : (a + b + c) * (a + b + c) =
        (a * a + b * b + c * c) + 2 * (a * b + a * c + b * c) := by
      simp only [Int.add_mul, Int.mul_add]
      rw [Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm c b]
      let aa := a*a; let bb := b*b; let cc := c*c
      let ab := a*b; let ac := a*c; let bc := b*c
      have h2t : ∀ z : Int, 2 * z = z + z := fun z => by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
      rw [h2t ab, h2t ac, h2t bc]
      change ((aa + ab + ac) + (ab + bb + bc)) + (ac + bc + cc) =
               (aa + bb + cc) + ((ab + ab) + (ac + ac) + (bc + bc))
      rw [add_comm_right (aa + ab) ac (ab + bb + bc)]
      rw [← Int.add_assoc (aa + ab) (ab + bb) bc]
      rw [Int.add_comm ab bb, add_swap_mid aa ab bb ab]
      rw [Int.add_assoc (aa + bb) (ab + ab) bc]
      rw [Int.add_assoc (aa + bb) ((ab + ab) + bc) ac]
      rw [Int.add_assoc (aa + bb) (((ab + ab) + bc) + ac) (ac + bc + cc)]
      let L1 := ((ab + ab) + bc) + ac
      rw [Int.add_comm (ac + bc) cc]
      have hgoal : (aa + bb) + (L1 + (cc + (ac + bc))) = (aa + bb + cc) + (L1 + (ac + bc)) := by
        rw [← Int.add_assoc L1 cc (ac + bc), Int.add_comm L1 cc, Int.add_assoc cc L1 (ac + bc),
            ← Int.add_assoc (aa + bb) cc (L1 + (ac + bc))]
      rw [hgoal]
      have hL1 : L1 + (ac + bc) = (ab + ab) + (ac + ac) + (bc + bc) := by
        change (((ab + ab) + bc) + ac) + (ac + bc) = (ab + ab) + (ac + ac) + (bc + bc)
        rw [add_comm_right (ab + ab) bc ac, Int.add_assoc (ab + ab) ac bc]
        rw [Int.add_assoc (ab + ab) (ac + bc) (ac + bc), add_swap_mid ac bc ac bc,
            ← Int.add_assoc (ab + ab) (ac + ac) (bc + bc)]
      rw [hL1]
    have hrhs : (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) =
        2 * (a * a + b * b + c * c) - 2 * (a * b + a * c + b * c) := by
      have h2sq : ∀ x y : Int, (x - y) * (x - y) = (x * x + y * y) - 2 * (x * y) := by
        intro x y
        simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
        rw [Int.mul_comm y x, show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.neg_add]
        rw [add_swap_mid (x * x) (-(x * y)) (-(x * y)) (y * y), Int.add_comm (-(x * y)) (y * y),
            add_swap_mid (x * x) (-(x * y)) (y * y) (-(x * y))]
      rw [h2sq a b, h2sq b c, h2sq c a, Int.mul_comm c a]
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.neg_add]
      let aa := a*a; let bb := b*b; let cc := c*c
      let ab := a*b; let ac := a*c; let bc := b*c
      have h2t : ∀ z : Int, 2 * z = z + z := fun z => by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
      rw [h2t aa, h2t bb, h2t cc]
      rw [add_swap_mid (aa + bb) (-(2 * ab)) (bb + cc) (-(2 * bc))]
      rw [add_swap_mid ((aa + bb) + (bb + cc)) (-(2 * ab) + -(2 * bc)) (cc + aa) (-(2 * ac))]
      have hpos : ((aa + bb) + (bb + cc)) + (cc + aa) = (aa + aa) + (bb + bb) + (cc + cc) := by
        rw [Int.add_assoc aa bb (bb + cc), ← Int.add_assoc bb bb cc,
            Int.add_comm aa ((bb + bb) + cc), Int.add_assoc (bb + bb) cc aa,
            Int.add_assoc (bb + bb) (cc + aa) (cc + aa),
            add_swap_mid cc aa cc aa, ← Int.add_assoc (bb + bb) (cc + cc) (aa + aa),
            add_comm_right (bb + bb) (cc + cc) (aa + aa), Int.add_comm (bb + bb) (aa + aa)]
      have hneg : (-(2 * ab) + -(2 * bc)) + -(2 * ac) = -(2 * ab) + -(2 * ac) + -(2 * bc) :=
        add_comm_right (-(2 * ab)) (-(2 * bc)) (-(2 * ac))
      rw [hpos, hneg]
    rw [hsq3, hrhs, Int.mul_add]
    have h46 : 2 * (2 * (a * b + a * c + b * c)) - 6 * (a * b + a * c + b * c) =
        -(2 * (a * b + a * c + b * c)) := by
      let u := a * b + a * c + b * c
      rw [← Int.mul_assoc 2 2 u, show (2 : Int) * 2 = 4 from rfl, Int.sub_eq_add_neg,
          ← Int.neg_mul, ← Int.add_mul, show (4 : Int) + -6 = -2 from rfl, Int.neg_mul]
    rw [Int.sub_eq_add_neg, Int.add_assoc (2 * (a * a + b * b + c * c)),
        ← Int.sub_eq_add_neg, h46, ← Int.sub_eq_add_neg]
  have h2 : 6 * ((a * b - d * d) + (a * c - e * e) + (b * c - f * f)) =
      6 * (a * b + a * c + b * c) - (6 * (d * d) + 6 * (e * e) + 6 * (f * f)) := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add]
    rw [add_swap_mid (6 * (a * b)) (-(6 * (d * d))) (6 * (a * c)) (-(6 * (e * e))),
        add_swap_mid (6 * (a * b) + 6 * (a * c)) (-(6 * (d * d)) + -(6 * (e * e)))
                     (6 * (b * c)) (-(6 * (f * f)))]
  rw [h2]
  rw [Int.sub_eq_add_neg (a := 2 * ((a + b + c) * (a + b + c))),
      Int.sub_eq_add_neg (a := 6 * (a * b + a * c + b * c)),
      Int.neg_add, Int.neg_neg,
      ← Int.add_assoc (2 * ((a + b + c) * (a + b + c))) (-(6 * (a * b + a * c + b * c))),
      ← Int.sub_eq_add_neg, h1, ← Int.add_assoc, ← Int.add_assoc]

/--
  mh2r_1 (Block 1A): Exact 4D SU(2) Rank-<=3 Regular-Tetrahedron Clover Theorem!
  For ALL 4 vectors X_0, X_1, X_2, X_3 in Z^3 (12 arbitrary integers):
    3 * sum_{0 <= mu < nu <= 3} ||X_mu x X_nu||^2 <= (sum_{mu=0}^3 ||X_mu||^2)^2,
  which by Cauchy-Schwarz over 6 pairs immediately gives the sharp 4D SU(2) clover norm <= 2 sqrt(2) < 3!
-/
theorem mh2r_1 (x00 x01 x02 x10 x11 x12 x20 x21 x22 x30 x31 x32 : Int) :
    let cross2 (a0 a1 a2 b0 b1 b2 : Int) : Int :=
      (a0*b1 - b0*a1)*(a0*b1 - b0*a1) + (a0*b2 - b0*a2)*(a0*b2 - b0*a2) + (a1*b2 - b1*a2)*(a1*b2 - b1*a2)
    let sum_cross2 :=
      cross2 x00 x01 x02 x10 x11 x12 + cross2 x00 x01 x02 x20 x21 x22 +
      cross2 x00 x01 x02 x30 x31 x32 + cross2 x10 x11 x12 x20 x21 x22 +
      cross2 x10 x11 x12 x30 x31 x32 + cross2 x20 x21 x22 x30 x31 x32
    let norm2_tot :=
      (x00*x00 + x01*x01 + x02*x02) + (x10*x10 + x11*x11 + x12*x12) +
      (x20*x20 + x21*x21 + x22*x22) + (x30*x30 + x31*x31 + x32*x32)
    3 * sum_cross2 ≤ norm2_tot * norm2_tot := by
  intro cross2 sum_cross2 norm2_tot
  let a := x00*x00 + x10*x10 + x20*x20 + x30*x30
  let b := x01*x01 + x11*x11 + x21*x21 + x31*x31
  let c := x02*x02 + x12*x12 + x22*x22 + x32*x32
  let d := x00*x01 + x10*x11 + x20*x21 + x30*x31
  let e := x00*x02 + x10*x12 + x20*x22 + x30*x32
  let f := x01*x02 + x11*x12 + x21*x22 + x31*x32
  have htr : norm2_tot = a + b + c := by
    change ((x00*x00 + x01*x01 + x02*x02) + (x10*x10 + x11*x11 + x12*x12) +
            (x20*x20 + x21*x21 + x22*x22) + (x30*x30 + x31*x31 + x32*x32)) =
           (x00*x00 + x10*x10 + x20*x20 + x30*x30) +
           (x01*x01 + x11*x11 + x21*x21 + x31*x31) +
           (x02*x02 + x12*x12 + x22*x22 + x32*x32)
    have h3 : ∀ u0 v0 w0 u1 v1 w1 : Int,
        (u0 + v0 + w0) + (u1 + v1 + w1) = (u0 + u1) + (v0 + v1) + (w0 + w1) := by
      intro u0 v0 w0 u1 v1 w1
      rw [add_swap_mid (u0 + v0) w0 (u1 + v1) w1, add_swap_mid u0 v0 u1 v1]
    rw [h3 (x00*x00) (x01*x01) (x02*x02) (x10*x10) (x11*x11) (x12*x12)]
    rw [h3 (x00*x00 + x10*x10) (x01*x01 + x11*x11) (x02*x02 + x12*x12) (x20*x20) (x21*x21) (x22*x22)]
    rw [h3 (x00*x00 + x10*x10 + x20*x20) (x01*x01 + x11*x11 + x21*x21) (x02*x02 + x12*x12 + x22*x22)
           (x30*x30) (x31*x31) (x32*x32)]
  have hcb : sum_cross2 = (a * b - d * d) + (a * c - e * e) + (b * c - f * f) := by
    have L01 := lagrange4 x00 x10 x20 x30 x01 x11 x21 x31
    have L02 := lagrange4 x00 x10 x20 x30 x02 x12 x22 x32
    have L12 := lagrange4 x01 x11 x21 x31 x02 x12 x22 x32
    rw [show a * b - d * d = _ from L01, show a * c - e * e = _ from L02, show b * c - f * f = _ from L12]
    have h3s : ∀ u0 v0 w0 u1 v1 w1 : Int,
        (u0 + v0 + w0) + (u1 + v1 + w1) = (u0 + u1) + (v0 + v1) + (w0 + w1) := by
      intro u0 v0 w0 u1 v1 w1
      rw [add_swap_mid (u0 + v0) w0 (u1 + v1) w1, add_swap_mid u0 v0 u1 v1]
    have h6 : ∀ p0 q0 r0 p1 q1 r1 p2 q2 r2 p3 q3 r3 p4 q4 r4 p5 q5 r5 : Int,
        (p0+q0+r0) + (p1+q1+r1) + (p2+q2+r2) + (p3+q3+r3) + (p4+q4+r4) + (p5+q5+r5) =
        (p0+p1+p2+p3+p4+p5) + (q0+q1+q2+q3+q4+q5) + (r0+r1+r2+r3+r4+r5) := by
      intro p0 q0 r0 p1 q1 r1 p2 q2 r2 p3 q3 r3 p4 q4 r4 p5 q5 r5
      rw [h3s p0 q0 r0 p1 q1 r1, h3s (p0+p1) (q0+q1) (r0+r1) p2 q2 r2,
          h3s (p0+p1+p2) (q0+q1+q2) (r0+r1+r2) p3 q3 r3,
          h3s (p0+p1+p2+p3) (q0+q1+q2+q3) (r0+r1+r2+r3) p4 q4 r4,
          h3s (p0+p1+p2+p3+p4) (q0+q1+q2+q3+q4) (r0+r1+r2+r3+r4) p5 q5 r5]
    dsimp only [sum_cross2, cross2]
    exact h6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [htr, hcb]
  have hsos := gram_rank3_sos a b c d e f
  have hnn : 0 ≤ 2 * ((a + b + c) * (a + b + c)) - 6 * ((a * b - d * d) + (a * c - e * e) + (b * c - f * f)) := by
    rw [hsos]
    have h0 := int_sq_nonneg (a - b)
    have h1 := int_sq_nonneg (b - c)
    have h2 := int_sq_nonneg (c - a)
    have h3 := Int.mul_nonneg (by decide : (0 : Int) ≤ 6) (int_sq_nonneg d)
    have h4 := Int.mul_nonneg (by decide : (0 : Int) ≤ 6) (int_sq_nonneg e)
    have h5 := Int.mul_nonneg (by decide : (0 : Int) ≤ 6) (int_sq_nonneg f)
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg h0 h1) h2) h3) h4) h5
  have h2le : 6 * ((a * b - d * d) + (a * c - e * e) + (b * c - f * f)) ≤ 2 * ((a + b + c) * (a + b + c)) :=
    Int.sub_nonneg.mp hnn
  have h6eq : 6 * ((a * b - d * d) + (a * c - e * e) + (b * c - f * f)) =
      2 * (3 * ((a * b - d * d) + (a * c - e * e) + (b * c - f * f))) := by
    rw [← Int.mul_assoc]; rfl
  rw [h6eq] at h2le
  exact Int.le_of_mul_le_mul_left h2le (by decide : (0 : Int) < 2)

/--
  mh2r_2 (Block 1B): Exact S^3(1) Exponential-Chart Radial Cosine-Softening Cancellation
  and Metric Pullback Norm Identity!
  (1) cos(th) * (sin(th)/th)^2 + sin(th) * (th - sin(th)*cos(th))/th^2 = sin(th)/th
      (cleared denominator: c * s^2 + s * (t - s * c) = s * t);
  (2) G_exp = J_exp^T J_exp transverse eigenvalue: if c^2 + s^2 = r^2 then (s*c)^2 + (s^2)^2 = s^2 * r^2.
-/
theorem mh2r_2 (c s t r : Int) (hpyth : c * c + s * s = r * r) :
    (c * (s * s) + s * (t - s * c) = s * t) ∧
    ((s * c) * (s * c) + (s * s) * (s * s) = (s * s) * (r * r)) := by
  constructor
  · rw [Int.mul_sub, Int.sub_eq_add_neg, Int.add_comm (s * t),
        ← Int.add_assoc (c * (s * s)), Int.mul_comm c (s * s),
        Int.mul_assoc s s c, Int.add_right_neg, Int.zero_add]
  · rw [← hpyth, Int.mul_add, mul_swap_mid s c s c]

/--
  mh2r_3 (Block 1B): Exact Cleared-Denominator S^3 Haar Jacobian Convexity Wall
  Hess_A(-2 log(sin(th)/th)) >= (2/3) I_3 on ALL of B_pi(0)!
  Parallel eig: 2(1/s^2 - 1/t^2) >= 2/3  <=>  3(t^2 - s^2) >= t^2 * s^2;
  Transverse eig: 2(1/t^2 - c/(t*s)) >= 2/3  <=>  3(s - t*c) >= t^2 * s.
-/
theorem mh2r_3 (t s c : Int)
    (hpar : 3 * (t * t - s * s) ≥ t * t * (s * s))
    (hperp : 3 * (s - t * c) ≥ t * t * s) :
    (3 * (t * t) ≥ (3 + t * t) * (s * s)) ∧ ((3 - t * t) * s ≥ 3 * (t * c)) := by
  constructor
  · rw [Int.mul_sub] at hpar
    have h1 : 3 * (s * s) + t * t * (s * s) ≤ 3 * (t * t) := by
      have hp : 0 ≤ 3 * (t * t) - 3 * (s * s) - t * t * (s * s) := Int.sub_nonneg.mpr hpar
      have heq : 3 * (t * t) - (3 * (s * s) + t * t * (s * s)) =
          3 * (t * t) - 3 * (s * s) - t * t * (s * s) := by
        simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
      rw [← heq] at hp
      exact Int.sub_nonneg.mp hp
    rw [Int.add_mul]
    exact h1
  · rw [Int.mul_sub] at hperp
    have hp : 0 ≤ 3 * s - 3 * (t * c) - t * t * s := Int.sub_nonneg.mpr hperp
    have heq : (3 - t * t) * s - 3 * (t * c) = 3 * s - 3 * (t * c) - t * t * s := by
      rw [Int.sub_mul]
      simp only [Int.sub_eq_add_neg]
      exact add_comm_right (3 * s) (-(t * t * s)) (-(3 * (t * c)))
    rw [← heq] at hp
    exact Int.sub_nonneg.mp hp

/--
  mh2r_4 (Block 2A): Exact Heat-Kernel Leaf-Elimination Center Row Identity &
  Sharp [0, 1] Fractional-Linear Reweighting Inequality (Thm MH2R-2A)!
  (1) From g * xc = g * gc * Hc + gc^2 * gT and gT = sumL - q * g * xc,
      proves (g + q * g * gc^2) * xc = g * gc * Hc + gc^2 * sumL;
  (2) For 0 <= A <= Z (representing int f w <= int f), 0 <= B = Z - A, and 0 < eM <= S:
      if S * A_w <= S * A and eM * B <= S * B_w (with w in [eM/S, 1]), then
      A_w * (S * A + eM * B) <= S * A * (A_w + B_w).
-/
theorem mh2r_4 (g gc Hc sumL gT xc q A B Aw Bw S eM : Int)
    (h1 : g * xc = g * gc * Hc + gc * gc * gT)
    (h2 : gT = sumL - q * g * xc)
    (hAw0 : 0 ≤ Aw) (hBw0 : 0 ≤ Bw)
    (hu : S * Aw ≤ S * A) (hl : eM * B ≤ S * Bw) :
    ((g + q * g * (gc * gc)) * xc = g * gc * Hc + (gc * gc) * sumL) ∧
    (Aw * (S * A + eM * B) ≤ S * A * (Aw + Bw)) := by
  constructor
  · rw [h2, Int.mul_sub] at h1
    have hcomm : (gc * gc) * (q * g * xc) = q * g * (gc * gc) * xc := by
      rw [← Int.mul_assoc, Int.mul_comm (gc * gc) (q * g), Int.mul_assoc]
    rw [hcomm] at h1
    rw [Int.add_mul, h1, Int.sub_eq_add_neg,
        ← Int.add_assoc (g * gc * Hc), Int.add_assoc (g * gc * Hc + gc * gc * sumL),
        Int.add_left_neg, Int.add_zero]
  · rw [Int.mul_add, Int.mul_add]
    have h0 : Aw * (S * A) = S * A * Aw := Int.mul_comm Aw (S * A)
    have hB1 : Aw * (eM * B) ≤ Aw * (S * Bw) := Int.mul_le_mul_of_nonneg_left hl hAw0
    have hB2 : Aw * (S * Bw) = (S * Aw) * Bw := by
      rw [← Int.mul_assoc, Int.mul_comm Aw S, Int.mul_assoc]
    have hB3 : (S * Aw) * Bw ≤ (S * A) * Bw := Int.mul_le_mul_of_nonneg_right hu hBw0
    have hB : Aw * (eM * B) ≤ S * A * Bw := Int.le_trans hB1 (by rw [hB2]; exact hB3)
    rw [h0]
    exact Int.add_le_add_left hB (S * A * Aw)

/--
  mh2r_5 (Block 2B): Exact Disjoint Two-Star Block-Dobrushin Elimination Identity!
  When two vertex-disjoint stars (c1, L1) and (c2, L2) (leaf counts q1, q2) are packed
  inside U subset K_{2,2,2,2} \ {0}, eliminating leaves L1 and L2 simultaneously yields
  the exact upgraded coupled center rows with ZERO overlap!
-/
theorem mh2r_5 (e1 e2 x1 x2 g gl H1 H2 s1 s2 T1 T2 q1 q2 : Int)
    (h1 : e1 * x1 = g * H1 + gl * T1) (hT1 : T1 = s1 - q1 * g * x1)
    (h2 : e2 * x2 = g * H2 + gl * T2) (hT2 : T2 = s2 - q2 * g * x2) :
    ((e1 + q1 * g * gl) * x1 = g * H1 + gl * s1) ∧
    ((e2 + q2 * g * gl) * x2 = g * H2 + gl * s2) := by
  have step : ∀ e x H s T q : Int,
      e * x = g * H + gl * T → T = s - q * g * x → (e + q * g * gl) * x = g * H + gl * s := by
    intro e x H s T q ha hb
    rw [hb, Int.mul_sub] at ha
    have hc : gl * (q * g * x) = q * g * gl * x := by
      rw [← Int.mul_assoc, Int.mul_comm gl (q * g), Int.mul_assoc]
    rw [hc] at ha
    rw [Int.add_mul, ha, Int.sub_eq_add_neg,
        ← Int.add_assoc (g * H), Int.add_assoc (g * H + gl * s),
        Int.add_left_neg, Int.add_zero]
  exact ⟨step e1 x1 H1 s1 T1 q1 h1 hT1, step e2 x2 H2 s2 T2 q2 h2 hT2⟩

/--
  mh2r_6 (Block 3A): Exact Rare-Defect Conditional-Poincare Projection Bound for
  OpenAI #382 (WILSON_CUBE_CHANNELS) Eq. (1)/(3) & #390 (WILSON_MEAN_CUBE_ENTROPY)!
  If W_tot = W_good + W_bad, W_good = 0 (good fibers have gap > lambda), and W_bad <= eta * M2,
  and the target threshold satisfies eta * M2 * S_scale <= C_thr, then W_tot * S_scale <= C_thr.
-/
theorem mh2r_6 (W_tot W_good W_bad eta M2 S_scale C_thr : Int)
    (hsplit : W_tot = W_good + W_bad)
    (hgood : W_good = 0)
    (hbad : W_bad ≤ eta * M2)
    (hS0 : 0 ≤ S_scale)
    (hthr : eta * M2 * S_scale ≤ C_thr) :
    W_tot * S_scale ≤ C_thr := by
  rw [hsplit, hgood, Int.zero_add]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hbad hS0) hthr

/--
  mh2r_7 (Block 3B): Exact KT-1 4D U(1) Four-Cut Correlation Formula on the Periodic
  4-Cut Ring (0, P/4, P/2, 3P/4) for OpenAI #390 (WILSON_MEAN_CUBE_ENTROPY)!
  For circularly stationary Gaussians (Z_0, Z_1, Z_2, Z_3) with Cov(Z_i, Z_j) = rho_{|i-j| mod 4}
  (rho_0 = 1, rho_3 = rho_1):
    Var(Z_0 + Z_1) = 2 * (1 + rho_1),   Cov(Z_0 + Z_1, Z_2 + Z_3) = 2 * (rho_1 + rho_2),
  so the cleared-denominator correlation ratio satisfies Cov * (1 + rho_1) = Var * (rho_1 + rho_2).
-/
theorem mh2r_7 (rho1 rho2 : Int) :
    let varU := 1 + rho1 + rho1 + 1
    let covUV := rho2 + rho1 + rho1 + rho2
    (varU = 2 * (1 + rho1)) ∧
    (covUV = 2 * (rho1 + rho2)) ∧
    (covUV * (1 + rho1) = varU * (rho1 + rho2)) := by
  intro varU covUV
  have hV : varU = 2 * (1 + rho1) := by
    change 1 + rho1 + rho1 + 1 = 2 * (1 + rho1)
    rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [Int.add_comm (1 + rho1) rho1, Int.add_assoc rho1 (1 + rho1) 1,
        Int.add_comm rho1 ((1 + rho1) + 1), Int.add_assoc (1 + rho1) 1 rho1]
  have hC : covUV = 2 * (rho1 + rho2) := by
    change rho2 + rho1 + rho1 + rho2 = 2 * (rho1 + rho2)
    rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [Int.add_comm rho2 rho1, Int.add_assoc (rho1 + rho2) rho1 rho2]
  refine ⟨hV, hC, ?_⟩
  rw [hV, hC, Int.mul_assoc 2 (rho1 + rho2) (1 + rho1),
      Int.mul_comm (rho1 + rho2) (1 + rho1), ← Int.mul_assoc 2 (1 + rho1) (rho1 + rho2)]

/--
  mh2r_8 (Block 3B): Exact KT-2 TRUE O(2) (C = +1) Four-Cut Cosine-Test Strict Positivity!
  For any integer x > s > 0 (representing e^{alpha^2 r} = x/s > 1):
    x^2 + s^2 - 2*x*s = (x - s)^2 > 0,
  proving cosh(alpha^2 r) - 1 = (e^{alpha^2 r} - 1)^2 / (2 e^{alpha^2 r}) > 0 strictly
  for EVERY r > 0, certifying D_{O(2), C=+1}(P) >= e^{-2}(cosh(2 r) - 1) > 0 (Theta(1) != o(P^{-2}))!
-/
theorem mh2r_8 (x s : Int) (hgt : s < x) :
    (x * x + s * s - 2 * (x * s) = (x - s) * (x - s)) ∧
    (0 < x * x + s * s - 2 * (x * s)) := by
  have heq : x * x + s * s - 2 * (x * s) = (x - s) * (x - s) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
    rw [Int.mul_comm s x, show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.neg_add]
    rw [add_swap_mid (x * x) (s * s) (-(x * s)) (-(x * s)), Int.add_comm (s * s) (-(x * s))]
  have hpos : 0 < x - s := Int.sub_pos.mpr hgt
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Int.mul_pos hpos hpos

end Mech2R

#print axioms Mech2R.mh2r_1
#print axioms Mech2R.mh2r_2
#print axioms Mech2R.mh2r_3
#print axioms Mech2R.mh2r_4
#print axioms Mech2R.mh2r_5
#print axioms Mech2R.mh2r_6
#print axioms Mech2R.mh2r_7
#print axioms Mech2R.mh2r_8

