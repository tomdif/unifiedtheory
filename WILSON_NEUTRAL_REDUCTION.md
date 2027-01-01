# A local reduction of neutral electric parities on the Wilson cubes

21 December 2026 · [Earlier single-link comparison](WILSON_FLUX_GAP.md) · [Finite checks](scripts/wilson_neutral_reduction.py) · [Data](data/wilson_neutral_reduction.json)

**Analytic result for review.** In the original homogeneous four-dimensional SU(2) Wilson transfer one can restrict the electric parity pattern at **every** time slice to an affine family with only $O(b^2 n^3 e^{-\eta b})$ free bits, for any fixed $0<\eta<5$. The full neutral record has $2n^3-2$ bits. After a common scalar normalization, every such block constructed below has the original ordered transfer eigenvalues up to $e^{-c b^2}$, including multiplicities. The construction uses local combinations of plaquette boundaries. It preserves the neutral gap test on the growing cubes, and supplies no lower bound on that gap.

The earlier [individual link bound](WILSON_FLUX_GAP.md#6-a-neutral-sector-test-on-growing-cubes) could fix only a vanishing fraction of the bits in this window. The companion project's `circle/PROGRAM.md` §§102.10–13 use parity checks on functions of magnetic plaquette prices. Here the constrained labels are the actual integer versus half-integer **electric** spins. The proof estimates an entire sum of operators before taking its norm.

## 1. Construction and scale

Use the conventions of [the twist estimate](WILSON_FLUX_GAP.md#2-uniform-estimates-with-the-original-wilson-weights). Write $P$ for the physical transfer normalized by its vacuum eigenvalue and restricted to the sector invariant under all three global center flips. The Wilson price is $b(1-\operatorname{Tr}U_p/2)$ on every face. Put $V=n^3$, take $8\mid n$, and assume $c_*\le (\log n)/b\le C_*$ for fixed $c_*=3\pi^2/11$ and finite $C_*>c_*$. The estimates hold for all sufficiently large $b$.

Write $d$ for the spatial coboundary modulo two. Sign flips $D_S$ of links act in this sector through $J=dS$. Closed cochains act trivially by gauge invariance and neutrality. The resulting group $G=\operatorname{im}d$ has dimension $D=3V-(V-1)-3=2V-2$ by the three winding classes. Electric records are the characters of $G$, equivalently boundaries of spatial plaquette chains. Indeed Gauss balance gives an even-degree link set and neutrality sets its winding class to zero. All records occur, as products of fundamental loop traces along a cycle decomposition exhibit.

1. Set $L=\lceil e^{\eta b/3}\rceil$, $t=\lceil b\rceil$. Partition each axis into intervals of $L$ to $2L$ sites, assigning each plaquette by its base point. There are $B\le V/L^3$ boxes of at most $K=24 L^3$ plaquettes. The relative side $L/n$ tends to zero.
2. In each box label the plaquettes by distinct $x_p\in\mathbb F_{2^m}$, $m=\lceil\log_2 K\rceil$. Impose on **flip boundaries** $J$ the equations
   $$
     \sum_{p\text{ in box}} J_p x_p^j=0,\qquad 0\le j<t ,
   $$
   taking the zeroth power to be one. The common kernel $C\subset G$ has codimension $h\le Btm$. In any box where an allowed $J$ is nonzero its support has at least $t+1$ faces. Otherwise the first as many rows as occupied faces give an invertible Vandermonde matrix.
3. Fix any character $\chi$ of $C$, put $M=|C|=2^{D-h}$ and form
   $$
     \Pi_\chi=M^{-1}\sum_{J\in C}\chi(J)D_{S(J)},\qquad dS(J)=J .
   $$
   The range retains exactly $2^h$ parity records. Concretely start with any one record extending $\chi$ and add boundaries of binary rows of the displayed equations, expanded in a field basis. Indeed a row $r$ pairs with $dS$ as $\langle\partial r,S\rangle$. The row span on $G$ is the annihilator of $C$. Hence all remaining variable labels can be generated within boxes, with one-link boundary margins. No locality claim is made for an arbitrary implementation of the projector.

The estimate is simultaneous over all $M$ choices,
$$
 \boxed{\quad \|M P^{1/2}\Pi_\chi P^{1/2}-P\|\le e^{-c b^2}.\quad}          \tag{1}
$$
This is an operator bound on the neutral space. The scalar $M$ compensates for the probability of a reading. No vacuum of a modified model enters the construction.

## 2. A spacetime estimate for the whole error

Write $E$ for the operator inside the norm in (1), so its Fourier expansion contains **only nonzero** $J\in C$. For an even integer $T\ge6$ expand $\operatorname{Tr}E^T$. To work with ordinary periodic Wilson integrals first choose a linear section $J\mapsto S(J)$ and form the same self-adjoint sum on the full gauge-invariant Hilbert space using its vacuum-normalized transfer $P_{\rm full}$. This sum preserves the neutral space. Its even trace power majorizes the neutral even trace power. All traces exist since the transfer at fixed volume is trace class.

By cyclicity each summand after taking absolute values is
$$
 \operatorname{Tr}\prod_{u=0}^{T-1}(D_{S_u} P_{\rm full}),\qquad
 J_u=d S_u\ne0 .
$$
The integrals have nonnegative weights. Use the kernel from $D_{S_u}X_u$ to $X_{u+1}$. The two spatial half prices on every marked face $p\in J_u$ multiply as weights to $e^{-b}$. All other spatial prices are ordinary. Temporal faces on the outgoing slab are signed on $S_u$, with temporal link Haar integrations unchanged.

Join two marked spatial faces at the same time if they share a primal edge or their dual edges share a vertex. At consecutive times join them if their spatial projections share a primal edge, including identical projections. Use periodic times. This graph has bounded degree independent of $n,T$. Each time slice of each component consists of closed dual trails because $dJ_u=0$. The sizes of components are therefore four or at least six. A size-four component lies at one time and is an elementary dual square. Let $m_4$ count its faces summed over all such components, and $m_0=\sum_u|J_u|$.

For each face of a size-four component at $u$, the height-two prism from $u-1$ to $u+1$ has ordinary spatial ends. The product of its side signs is
$(-1)^{J_{u-1}(p)+J_u(p)}=-1$.
This remains true when other flips on the two slabs are present. Hence the ten signed face angles sum to at least $\pi$. Use the [prism allocation and trigonometric bound](WILSON_FLUX_GAP.md#2-uniform-estimates-with-the-original-wilson-weights) with two weights $1/4$ on the shared temporal sides, two $1/2$ on spatial ends and six unit weights. The cost is at least $b/4$ per prism. Different components at equal or consecutive times cannot share charged temporal faces by construction, and each spatial end can be used at most twice.

Extracting this cost needs care because the remaining temporal prices can carry signs. Erase the marked spatial faces and all prism faces, retaining the signs of all other temporal prices. Pointwise domination by the unsigned density would be invalid. The following reflection argument bounds the signed integral directly.

Split every signed or deleted face price equally among its four incident four-cells. Reflect in opposite planes of lattice sites and apply Cauchy–Schwarz, retaining each boundary share on its side. Repeating over coordinates bounds a partition by the geometric product of its one-cell reflected repetitions, with exponent $1/(VT)$ per cell. For completeness, normalize each oriented cell type by its fully repeated partition to that power, recording orientation relative to the alternating reflection pattern. Among maximizing arrangements of the normalized types choose one minimizing the number of adjacent unlike pairs. Reflecting along a boundary with an unlike pair gives two maximizers with strictly smaller average count. Constant type arrangements have normalized partition one. Even periods guarantee the alternating orientations close.

A cell with no deletion and a consistent sign assignment has the original repeated partition. Indeed a flat sign assignment within a cell is a coboundary there and reflecting the link signs gauges it away on the torus. In the original signed configuration before erasure the only frustrated elementary three-cubes are the temporal prisms of height one over $p\in J_u$, since the signed temporal plaquettes have signs given by $S_u$. Their initial spatial faces have been erased. Thus every cell free of erasures has consistent signs. Every other repeated partition is at most one since signed prices remain nonnegative. The original partition is at least $(2+b)^{-C VT}$ by restricting all links to radius $(2+b)^{-1/2}$ Haar caps. At most $C m_0$ cells touch erased faces. The result, with $\ell=\log(2+b)$, is
$$
 \operatorname{Tr}\prod_u(D_{S_u}P_{\rm full})
 \le \operatorname{Tr}(P_{\rm full}^{T})
     \exp[-b(m_0+m_4/4)+C m_0\ell] .                                  \tag{2}
$$
This step avoids any assumption that arbitrary frustrated Wilson integrals are dominated term by term by the untwisted theory.

## 3. Summing the defects

Fix the set of active spacetime boxes, of cardinality $A$. There are at most $KA$ possible root faces. Every active box contributes at least $t+1$ marked faces. Choose $\xi>0$ with $4\xi<5-\eta$ and $\xi<1/4$. Reserve the factor $e^{-\xi b(t+1)A}$ in (2). The remaining weight of a connected size-four defect is at most $e^{-(5-4\xi)b+C\ell}$, and of a size-$j$ defect for $j\ge6$ at most $e^{-j(1-\xi)b+Cj\ell}$. There are at most $KA C_0^j$ such candidates by traversal of a spanning tree. Summing over collections with possible overlaps only increases the bound. Since $6(1-\xi)>5-4\xi$ and $K=O(e^{\eta b})$, the total relative weight for this set of boxes is at most
$$
 \exp[-\xi b(t+1)A+C KA e^{-(5-4\xi)b+C\ell}]
 \le e^{-\xi b^2 A/2}.
$$
There is no multiplicity from link choices because one representative was fixed for each $J$. At **every** time the active set of boxes is nonempty. Thus
$$
 \|E\|^T\le\operatorname{Tr}P_{\rm full}^T
       \big[(1+e^{-\xi b^2/2})^B-1\big]^T .
$$
Take $T$th roots at fixed spatial regulator and let even $T$ tend to infinity. The normalized trace root tends to one. Since $\log B=O(b)$, this proves (1).

## 4. Consequence at the requested energy scale

The nonzero eigenvalues of $M\Pi_\chi P\Pi_\chi$ are those of the operator on the left of (1) before subtracting $P$, by the Gram identity. Each ordered eigenvalue differs from the corresponding original eigenvalue by at most $e^{-cb^2}$ by min–max. In particular the top lies within that distance of one. Dividing by the new top changes each eigenvalue by at most the same error. Applying the 2-Lipschitz function $x\mapsto-\log\max(x,1/2)$ shows that the two first energies capped at $\log2$ differ by at most $4e^{-cb^2}$. The error after multiplication by $n$ still decays faster than every fixed exponential in $b$.

Consequently [test N21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/target.md) is unchanged if one tests **one** of these blocks, even with the character chosen separately on each cube. The cap itself makes $n\log2$ grow exponentially on the window. The result removes almost all electric parity variables. It leaves spin sizes and invariant couplings of spins at vertices uncontrolled. Summing over the blocks as independent sectors would create an artificial near-degeneracy, as in [the two-link example](WILSON_FLUX_GAP.md#4-artificial-splitting-and-the-physical-scale).

The operator estimate also compares **nonperiodic** choices of the reading. For $B_\chi=M P^{1/2}\Pi_\chi P^{1/2}$ and arbitrary $\chi_1,\ldots,\chi_k$, telescoping gives
$$
 \|B_{\chi_1}\cdots B_{\chi_k}-P^k\|
 \le (1+e^{-cb^2})^k-1 .
$$
Between the two half steps at the endpoints the product has exactly the original transfers interleaved with the prescribed projections. The error vanishes for $k\le e^{A b}$ with any fixed $A$. This addresses repeated restriction over the physical time scale, without identifying the individual projected states with unprojected states.

## 5. How many residual bits are necessary for (1)?

Let $v$ denote the positive unit vacuum. For the all-even record projector $\Pi_{\rm even}$ on the neutral space, we obtain
$$
 2^D\langle v,\Pi_{\rm even}v\rangle
 \ \ge\ (1+e^{-\alpha b})^{3V/4},
 \qquad \alpha=\frac{2107802}{363701}=5.795425\ldots .                       \tag{3}
$$
This sharpens the exponent six in the [earlier rare-record lower bound, §5](external/yang_mills/FullSpatialSliceElectricCenterParityAtPhysicalEnergy.txt).

Use the [single color from the thermal estimate](WILSON_THERMAL_BOUND.md#2-why-the-omitted-links-separate) with zero offset. Number the axes cyclically from zero and select the positive $i$-link based at $x$ when $x_{i+1}$ is even and $x_{i+2}$ is odd. In an $(i,i+1)$ face, the parity of $x_{i+2}$ decides which direction can qualify, and the other transverse condition selects exactly one of the parallel edges. Consequently the $3V/4$ selected links have disjoint four-face boundaries. They are linearly independent after applying $d$ and attain the maximum count possible with disjoint boundaries. For a subset $S$ of these links, compute $\langle v,D_S v\rangle$ as the large-period limit of $\operatorname{Tr}(D_S K^T)/\operatorname{Tr}(K^T)$ for the **raw** temporal-gauge transfer $K$. This is legitimate because its strictly positive kernel has a unique positive top eigenfunction, invariant under gauge and closed flips by uniqueness. In this integral temporal prices compare consecutive link variables directly. At time zero each selected link erases its four magnetic prices leaving the constant $4b$, and the outgoing temporal price has reversed sign.

For each selected spatial link left multiply its variables at times $-2,-1,0,1,2$ by unit quaternions of angles $\theta_2,\theta_1,\pi/2,-\theta_1,-\theta_2$ about one common uniformly random imaginary axis. Use a fresh axis per link. For fixed axes the change preserves Haar measure. Write $c_j=\cos\theta_j$, $s_j=\sin\theta_j$. Choose the unit pairs
$$
 (c_1,s_1)=(99/101,20/101),\qquad
 (c_2,s_2)=(3599/3601,120/3601).
$$
At times $\pm j$ the mean rotation is the scalar $c_j$. A spatial face meets at most one selected link. On a temporal face, cyclicity combines the two rotations by their angle difference. The reversed sign on the outgoing bond at zero changes $\cos(\pi/2+\theta_1)$ into $s_1$. Thus every inner, intermediate and outer temporal pair has mean trace multiplier $s_1$, $c_1c_2+s_1s_2$ and $c_2$ respectively. Each original normalized real trace is at most one, so the mean increase per selected link in units of $b$ is at most
$$
 \underbrace{4}_{\text{erased}}
 +\underbrace{8(2-c_1-c_2)}_{\text{spatial}}
 +\underbrace{2(1-s_1)}_{\text{inner}}
 +\underbrace{2(1-c_1c_2-s_1s_2)}_{\text{intermediate}}
 +\underbrace{2(1-c_2)}_{\text{outer}}
 =\alpha .
$$
For comparison, taking $\theta_2=0$ and $\tan\theta_1=1/5$ gives the three-slice cost $16-2\sqrt{26}$. The rational five-slice choice improves it without a claim of optimality. Jensen in the axes gives $\langle v,D_S v\rangle\ge e^{-\alpha b|S|}$. All other Fourier terms in the all-even probability are nonnegative by positivity of $v$, so summing these subsets proves (3).

Any parity subspace retaining $2^h$ records **including** all-even and satisfying (1) with error at most one must therefore have
$$
 h\ge\frac{3V}4\log_2(1+e^{-\alpha b})-1 .
$$
Test its normalized projection against the vacuum and keep only the all-even term. On the N21 cubes this lower bound diverges exponentially. Thus a comparison of the strength (1) for all readings cannot remove every parity bit. This is a limitation on relative operator comparison. It does not rule out a gap comparison after unrestricted renormalization or for one special coset avoiding the all-even record.

## Checks

Run `python3 -B scripts/wilson_neutral_reduction.py` to reproduce the [finite record](data/wilson_neutral_reduction.json). On an $8^3$ lattice the script checks 1,022 independent parity bits and 383 residual bits with two-site boxes and three field equations. It verifies that the 384 selected links partition all 1,536 faces into four-face supports, computes the five-slice cost using rational arithmetic, and checks the 729 nonempty words of a sixth trace power for a four-state kernel sample with two incident links and frozen surroundings. These small parameters exercise the construction outside its asymptotic regime. The analytic proof above uses the full continuous Wilson measure. The tests estimate no physical eigenvalues.

The [Lean file](UnifiedTheory/Audit/WilsonNeutralReduction.lean) verifies the exact sum over nonempty box sets at every time, the eigenvalue normalization error, both trial costs and the strict improvement. The [axiom audit](scripts/CheckWilsonNeutralReduction.lean) covers seven declarations. The trace-integral estimate, Vandermonde construction and variational arguments are analytic.

```sh
lake env lean UnifiedTheory/Audit/WilsonNeutralReduction.lean
lake build UnifiedTheory.Audit.WilsonNeutralReduction
lake env lean scripts/CheckWilsonNeutralReduction.lean
```
