# A coarse field whose fiber gap closes with volume

25 December 2026 · Proof for review · [Cell checks](scripts/wilson_frustrated_cell.py) · [Simulation](scripts/wilson_frustrated_mc.py) · Follows [WILSON_LANGEVIN_TIME.md](WILSON_LANGEVIN_TIME.md)

## Result

Fine lattice: a 4D torus of side 2L, L a power of two, SU(2) links, weight exp(b Σ_p Re f_p), Re = Tr/2. Straight blocking: V(x,μ) = U(2x,μ) U(2x+μ,μ). Let ν_V be the fine measure conditioned on the coarse field V. Take

    V₁ = 1 ,  V₂ = (−1)^{x₁} ,  V₃ = 1 ,  V₄ = (−1)^{x₃} .

Its coarse plaquettes are −1 in the 12- and 34-planes and +1 in the other four.

**Theorem.** There are b₀ and K < ∞ such that for all b ≥ b₀ and all L,

    spectral gap of ν_V  ≤  K / L⁴ .

So at fixed large b there is **no fiber gap uniform in the volume over all coarse fields**. The logarithmic Sobolev constant fails too, since it is no larger. The test function is gauge invariant, so restricting to gauge-invariant functions does not help. For each fixed L the gap is continuous in V, so it is also small on an open set of V, not just at one field.

**Scope.** Hard straight blocking, and the soft pin exp(αb Σ Re V†U₁U₂) for α ≥ α₀ (§6). Smeared polar kernels such as Wave 28's `sym19` are not covered. Such V are atypical, so an argument that treats them as rare is not excluded. This proves nothing for or against the mass gap.

## 1. Energy of one cell

A cell is {0,1,2}⁴ in fine units, corners = coarse sites. Give a plaquette the weight 1/(number of cells containing it): a factor ½ for each normal coordinate in {0,2}, and 1 for each equal to 1. The total energy Σ(1 − Re f_p) is the sum of the cell energies E_c.

|g| ∈ [0,π] is the angle of g ∈ SU(2): Re g = cos|g|. It is the distance to 1 on S³, so |gh| ≤ |g| + |h|.

**(a) Averaging.** If α_i ∈ [0,π] and Σα_i ≥ D with D ≤ π, then Σ_{i≤k} cos α_i ≤ k cos(D/k), with equality only if all α_i = D/k. (Lower the α_i until Σα_i = D, then average pairs: cos x + cos y = 2cos((x+y)/2)cos((x−y)/2).)

**(b) Mixed coarse faces.** Take a coarse face in a 13, 14, 23 or 24 plane. Its holonomy is +1. Let h_L, h_R, h_B, h_T ∈ S³ be the transports from a corner through each edge midpoint to the face center. The four fine plaquettes have real parts h_L·h_B, h_B·h_R, h_R·h_T, h_T·h_L. With α = ∠(h_L,h_R) and β = ∠(h_B,h_T),

    Σ Re f = (h_L+h_R)·(h_B+h_T) ≤ 4 cos(α/2) cos(β/2) ,

with equality iff the two sums are parallel.

Let Θ(z) be the angle of the 2×2 loop in the 12-plane at z = (x₃,x₄) ∈ {0,1,2}², and Ψ(y) the same for the 34-plane at y = (x₁,x₂). Both equal π at the four corner layers. Write S_i for the four middle layers (one coordinate equal to 1) and C for the center.

* *12-plaquettes.* Θ(z) ≤ the sum of its four plaquette angles. By (a) they cost at least 4(1−cos(Θ/4)).
* *Tubes.* Moving the loop one fine step crosses four strips, so the strip angles sum to at least |ΔΘ|.
* *Mixed blocks used by one system only* (x₃ or x₄ = 1, or the reverse). By (a), each strip of angle α costs at least 2(1−cos(α/2)). The four strips, with weight ½, cost at least 4(1−cos((S_i−C)/8)).
* *The 16 mixed coarse faces* (weight ¼). By (b) they cost at least Σ₁₆(1−cos(α/2)cos(β/2)). In the 12-system they form 4 groups of 4 with Σα ≥ π−S_i; in the 34-system, 4 groups of 4 with Σβ ≥ π−S′_j. By AM–GM, and (a) with cos²(α/2) = (1+cos α)/2,

      Σ₁₆ cos(α/2)cos(β/2) ≤ ½Σcos²(α/2) + ½Σcos²(β/2)
                           ≤ 2Σ_i cos²((π−S_i)/8) + 2Σ_j cos²((π−S′_j)/8) .

The two systems therefore separate: **E_c ≥ Φ(S,C) + Φ(S′,C′)**, where

    Φ = 4(1−cos(π/4)) + 4(1−cos(C/4))
        + Σ_{i=1..4} [ 2(1−cos(S_i/4)) + (1−cos((π−S_i)/4)) + 4(1−cos((S_i−C)/8)) ] .

Φ is strictly convex on [0,π]⁵, so its minimizer is unique and symmetric: S_i = S = 0.867167, C = 0.433903, with 0 < C < S < π. (C > 0 and C < S follow from sin(C/4) = 2 sin((S−C)/8).)

**The bound is attained.** With a(z) = Θ(z)/8, a′(y) = Ψ(y)/8 and τ = ±1, take the abelian field along a unit vector N

    A₁ = a(z)(1−x₂) ,  A₂ = −a(z)(1−x₁) ,  A₃ = τa′(y)(1−x₄) ,  A₄ = −τa′(y)(1−x₃) .

Its coarse plaquettes are those of V, so a coarse gauge transformation makes its coarse links equal V. Hence min E_c = e := 2 min Φ = 4.070387095804.

## 2. The minimizers are exactly two gauge orbits

**Lemma.** Up to fine gauge transformations, the minimizers of E_c are the fields above, with N ∈ S² and τ = ±1.

*Proof.* Equality must hold everywhere in §1. Since V = ±1, the adjoint frames at all coarse corners are identified. Use the gauge freedom at coarse edge midpoints to make the first half of each coarse edge 1. Put D = π − S.

If |g₁⋯g_k| = Σ|g_i| ≤ π with every g_i ≠ 1, the partial products lie on one minimal geodesic, so g_i = exp(|g_i| n) with a common n. Consequences:

1. At a corner layer z the four 12-plaquettes are exp((π/4) n(z)).
2. Let l be a middle layer over an edge of the 34-square, and n(l) the direction of its 12-loop (well defined since S < π). Its four strips to either adjacent corner layer have direction n(l) and angle D/4, and its 12-plaquettes are exp((S/4) n(l)).
3. The same holds for the 34-system, with m(y) at corner layers and m(k) at middle layers k = 0,1,2,3 (the sides of the 12-square in cyclic order). The direction field of the 34-loops is covariantly constant along links between middle and center y-layers, for every z.

Fix a middle layer l and an adjacent corner layer z. Let t_k^∓ be the links from the two ends of side k to the center q_k of the mixed face over side k. Let g_k be the link from q_k to the cube center above the 12-face, G the link from the 12-face center at z to that cube center, and H_k the link from the midpoint of side k to the 12-face center at z. Coarse signs are absorbed.

* By 2 and equality in (b), t_k^± = exp(±(D/8) n(l)) c_k, where c_k is the common direction of the two sums.
* The 12-plaquettes at layer l give t⁻_{k+1} g_{k+1} g_k⁻¹ (t⁺_k)⁻¹ = exp((S/4) n(l)). With B_k = c_k g_k this says B_{k+1}B_k⁻¹ = exp((S/4 + D/4) n(l)) = exp((π/4) n(l)).
* The 34-system gives B_k = exp(ρ m(k)) H_k G with ρ independent of k. By 3, m(k) = Ad(H_k) m̄ with m̄ independent of k. So B_k = H_k exp(ρ m̄) G and B_{k+1}B_k⁻¹ = H_{k+1}H_k⁻¹ = exp((π/4) n(z)).

Hence n(l) = n(z). Going around the square, all n(z) and n(l) equal one N. By symmetry all m(y) and m(k) equal one M. Finally m(k+1) = Ad(H_{k+1}H_k⁻¹) m(k) is m(k) rotated by 90° about N. Since m(k) = M for all k, M = ±N =: τN.

Now every plaquette lies in the U(1) of N with a determined angle. Gauge fixing successively at the 2-, 3- and 4-cell centers determines all links. ∎

**Order parameter.** For the cell with lower corner o, let O_c = v₁₂·v₃₄, where v is the vector part of the plaquette f(o) in the positive directions. This is gauge invariant, |O_c| ≤ 1, and O_c = τ/2 on minimizers.

**Neighbors alternate.** Suppose two cells that share a 3-face in direction 1 or 2 are both minimizing. The 34-plaquettes of the shared face give M_c = M_{c′}. The mixed strips of the shared face are traversed in opposite senses as part of the two 12-tubes, and their angle D/4 is nonzero, so N_{c′} = −N_c. Hence τ_{c′} = −τ_c. Directions 3 and 4 are the same with the roles exchanged. So t_c := (−1)^{|c|} τ_c is constant across neighbors.

By compactness there is δ > 0 such that every cell with E_c < e + δ ("good") has a well-defined sign τ_c, O_c is within a prescribed small distance of τ_c/2, and adjacent good cells have equal t_c.

## 3. Bad cells are rare

V is ±1 and unchanged by reflection in every hyperplane x_μ = coarse integer. No plaquette and no constraint U₁U₂ = V crosses such a plane. Conditioned on the links in a pair of opposite planes, the two halves are independent mirror images, so ν_V is reflection positive for all these planes. The chessboard estimate gives, for any set A of cells,

    ν_V(all cells of A are bad) ≤ ρ^{|A|} ,   ρ = ν_V(all L⁴ cells are bad)^{1/L⁴} .

The numerator integral is at most exp(−b(e+δ)L⁴). For the partition function, reflect a minimizing cell to fill the torus and keep all links within 1/b of it. The energy is Lipschitz and a cell has 60 free links, so Z ≥ exp(−beL⁴) (c b⁻¹⁸⁰)^{L⁴}. Hence ρ ≤ c⁻¹ b¹⁸⁰ e^{−bδ} → 0 as b → ∞, uniformly in L.

## 4. Long-range order

Given cells c, c′, choose a box of side at most L/2 + 1 in the cell torus containing both. If no nearest-neighbor path of good cells joins them inside the box, some *-connected set of bad cells separates them there, possibly containing c or c′. By the isoperimetric inequality in the box, a separating set of size n lies within distance C n^{4/3} of c or c′, so there are at most C n⁶ κⁿ of them. The probability is at most Σ_{n≥1} C n⁶ (κρ)ⁿ =: η(b), which tends to 0 uniformly in L, c, c′. Otherwise t_c = t_{c′}, so for b ≥ b₀

    E[ (−1)^{|c|+|c′|} O_c O_{c′} ] ≥ 1/8   for all c, c′.

## 5. The gap

Let M = Σ_c (−1)^{|c|} O_c. The coarse translation by e₁, combined with the coarse gauge transformation (−1)^{x₂}, maps V to V and M to −M. So E M = 0 and Var M = E M² ≥ L⁸/8. M is a sum of L⁴ bounded local functions and each link enters boundedly many of them, so E|∇M|² ≤ K₁L⁴ with K₁ independent of b. The gap is at most 8K₁/L⁴. ∎

## 6. Soft pin

Replace the constraint by the weight exp(αb Σ Re V†U₁U₂). The pin term lies inside cells, so §3 is unchanged. The minimal cell energy is at most e. If a cell is within δ of its minimum, its pin terms are O(1/α) and its plaquette energy is below e + δ, so for α ≥ α₀ it is close to a minimizer of §2, by compactness. The rest is the same, with b₀ depending on α.

## 7. Checks

`wilson_frustrated_cell.py` (floating point, not used in the proof):

* 2 min Φ, the two explicit fields and an unconstrained numerical minimization agree at 4.070387095804.
* E ≥ ΣΦ held on 60 random and perturbed fields, with difference 6·10⁻¹² at the minimizer.
* The Hessian at a minimizer has exactly 722 zero modes = 720 fine gauge + 2 from N ∈ S². The next eigenvalue is 0.10.

`wilson_frustrated_mc.py` (heat bath, one short run per entry). m is the mean of (−1)^{|c|} O_c per cell:

| b | L = 4 | L = 6 | L = 8 |
|---|---|---|---|
| 2.2 | 0.000 | 0.000 | – |
| 2.4 | 0.083 | 0.083 | – |
| 2.6 | 0.123 | 0.127 | – |
| 3.0 | – | 0.179 | 0.180 |
| 4.0 | 0.251 | 0.259 | 0.258 |
| 6.0 | 0.334 | 0.337 | – |
| 8.0 | 0.374 | 0.376 | – |

These are the runs started from the ordered field. Runs from random fields chose either sign and reached the same |m| at L = 4 and 6, except at (L, b) = (4, 6) and (6, 2.4), where the average still included the approach to order. At L = 8 the random starts had not equilibrated.

Order appears between b = 2.2 and 2.4 in these runs. The proof gives no explicit b₀.

## 8. What this means for the recursion

[WILSON_LANGEVIN_TIME.md](WILSON_LANGEVIN_TIME.md) asked for a volume-uniform fiber gap for **every** coarse field, or a substitute. For straight blocking the first option is now excluded at large b. A block-by-block variance recursion must treat such V as large-field regions and use their small probability.

**Not settled.** The field with all six coarse plaquettes −1, which I first suggested, is harder: its numerical minimization finds several competing local minima, and I have no exact solution. My first guess at the mechanism, massless modes from the global SU(2), is not what is used here. The order proved is discrete.

**Standard inputs quoted without proof:** the chessboard estimate from reflection positivity, *-connectedness of minimal separating sets in a box, and the discrete isoperimetric inequality. Nothing here is formalized in Lean.
