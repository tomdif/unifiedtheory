# A Wilson area bound from paths that can return

29 December 2026 (New York) · Proof for review · [Sphere expansion](WILSON_RADIAL_WALK.md) · [Two-link bound](WILSON_PAIR_TILT.md) · [Walk recursion](WILSON_WALK_CAPACITY.md) · [Verifier](scripts/wilson_radial_walk_checks.py) · [Data](data/wilson_radial_walk_checks.json) · [Selected algebra](UnifiedTheory/Audit/WilsonRadialWalkBounds.lean)

## 1. Result and scope

Use four-dimensional pure $SU(2)$ Wilson weight $\exp(b\operatorname{Tr}(U_p)/2)$ with periodic boundary conditions. In every weak limit along tori with all four periods even and tending to infinity, coordinate rectangles of side lengths $R,S$ in lattice steps satisfy
$$
      0\le W_b(R,S)=\mathbb E\,\tfrac12\operatorname{Tr}U_{\partial(R\times S)}
             \le e^{-\sigma RS}.                                    \tag{1}
$$
Each column below applies throughout $0\le b\le B$.

| $B$ | 1.001 | 1.020 | 1.040 | 1.050 | 1.060 | 1.070 |
|---:|---:|---:|---:|---:|---:|---:|
| $\sigma$ | .295 | .250 | .195 | .165 | .120 | .060 |

For any fixed even spatial periods at least six, let $\Lambda$ be the ordinary Perron value and $\Lambda_{a,d}$ the transfer norm with static fundamental charges at distinct vertices $a,d$. For the largest shortest coordinate separation $r$ we obtain
$$
      -\log(\Lambda_{a,d}/\Lambda)
          \ge \tfrac12\log\big(\cosh(2\sigma r)/.848\big).            \tag{2}
$$
On this cylinder the half trace with the same spatial path at the two ends, separated by $S$ time steps, is between zero and $(.848/\cosh(2\sigma r))^{S/2}$.

This proof uses the local mean bounds cited in [the tilt estimate](WILSON_PAIR_TILT.md#3-paying-for-the-larger-fields). It is independent of the six-cube neutral trace estimates, the propagation of a transfer gap to larger volumes and any assumption of uniqueness in infinite volume. The estimates concern fundamental external charges at fixed lattice spacing. They do not bound the lowest nonvacuum energy in the neutral sector or construct a refining limit.

## 2. From one crossing to a product

Take a time torus with circumference $L\ge6$. Suppose that on $k$ time crossings at cyclic pairwise distances at least two a product of fundamental half traces has just the two occurrences described in [§1 of the path expansion](WILSON_RADIAL_WALK.md#1-a-path-expansion-on-a-time-crossing), at $a,d$. Its absolute expectation is bounded by
$$
            \left(\frac{.848}{\cosh(2\sigma r)}\right)^k.             \tag{3}
$$
Indeed stop each expansion at the first hit or after $m$ steps. At fixed $m$ this gives a finite sum of unnormalized integrals. The [joint path estimate](WILSON_RADIAL_WALK.md#5-the-bound-to-sum) bounds each term divided by the original partition by a product of path weights. Even if selected spatial links on neighboring crossings depend on the entire collection of paths, their final bound factors. The [two walk inequalities](WILSON_WALK_CAPACITY.md#1-statement) bound the sum by
$$
        \left(\frac{.848}{\cosh(2\sigma r)}+3(.99999)^m\right)^k.
$$
Now take $m\to\infty$ at fixed lattice. No infinite-volume limit is involved at this stage. At $b=0$ independence of Haar links gives the zero expectation on any such crossing.

For the product of two half traces winding once around time at $a,d$ take $k=L/2$ with $L$ even. On a rectangle with time extent $S<L-1$ take the crossings $1,3,5,\ldots$ through $S-2$ when the endcaps are at $0,S$. This gives $k=\lfloor(S-1)/2\rfloor$ for $S\ge1$. The excluded layers ensure that the two spatial endcaps do not enter any of the integrations on chosen crossings.

## 3. Charged transfer

For clarity the ordinary step is the positive operator $T=M K P M$ in [§3 of the expansion](WILSON_RADIAL_WALK.md#3-the-partition-ratio-for-diminished-temporal-faces), on the spatial gauge-invariant Hilbert space. On the charge pair space tensor the link operator with the identity on the two external indices, with one fundamental and one dual, and use the joint gauge projection. The resulting $T_{a,d}$ is also positive trace class. As in the [static trace identity](WILSON_STATIC_AREA_CONSEQUENCES.md#2-static-traces), contraction of the temporal gauge integrations gives
$$
    \mathbb E_L\big[\tau(P_a)\overline{\tau(P_d)}\big]
        =\frac{\operatorname{Tr}T_{a,d}^{\,L}}{4\operatorname{Tr}T^L},
$$
where $P_a,P_d$ are the time windings. Taking $L$-th roots in (3) and letting even $L$ grow proves (2), with zero numerator allowed. In the cylinder limit the ordinary propagation on the complementary arc selects its strictly positive normalized Perron vector. Multiplying this vector by the spatial holonomy from $a$ to $d$ is an isometry into the charged space with normalized Hilbert–Schmidt norm on the indices. The cylinder expectation is the quadratic form of $(T_{a,d}/\Lambda)^S$ on the resulting unit vector. This proves the asserted bounds.

## 4. Removing the two ends without an interchange of limits

At fixed spatial path let $J$ multiply an ordinary vector by its matrix holonomy, with the norm just described. On the finite torus
$$
 W_b(R,S)=
 \frac{\operatorname{Tr}(T^{L-S}J^*T_{a,d}^{\,S}J)}{\operatorname{Tr}T^L}.
$$
This follows by the same vertex integrations, now contracting the external indices at the two caps. Expand in eigenbases of the two positive operators. The weights are the squared absolute matrix entries of $J$ times nonnegative eigenvalue powers. Thus $W$ is nonnegative and log convex in $S$ by Hölder. At zero it is one since $J^*J=I$. The same statement in $R$ holds by reading the torus along the other axis. Zero eigenvalues cause no problem, using power zero equal to one.

For an integer $q\ge1$ and periods larger than twice both enlarged sides plus two, the two interpolations and (3) give
$$
 0\le W_b(R,S)
    \le W_b(qR,qS)^{1/q^2}
    \le \left(\frac{.848}{\cosh(2\sigma qR)}\right)^{\lfloor(qS-1)/2\rfloor/q^2}.
$$
Here the shortest separation is $qR$. First take the given periodic limit at fixed $q$, then let $q$ tend to infinity. Since $\log\cosh x\ge x-\log2$ for positive $x$, the last expression yields (1). This step has no thermal remainder or requirement that different side lengths grow comparably.

## 5. Verification and remaining issue

Run `python3 -B scripts/wilson_radial_walk_checks.py` from this directory with NumPy and python-flint. The script checks the integral polynomials using integers and rationals, replays the local geometry and mean inequalities, and checks the six walk recursions with directed rounding. The [Lean file](UnifiedTheory/Audit/WilsonRadialWalkBounds.lean) covers selected scalar deductions. The path expansion, analytic estimates and operator arguments are written proofs for review.

A neutral insertion on a spatial slice need not put any fundamental occurrence on a remote time crossing. The starting hypothesis of (3) is then absent. Even a positive linear cost for every distant pair of external fundamental charges does not supply that hypothesis for a connected correlation of local neutral observables.

