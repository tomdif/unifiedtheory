# Which smooth spacetimes can our clocks describe?

18 December 2026 · UnifiedTheory research note · Follow-up to [the Airy clock audit](AIRY_CLOCK_ATTACK.md)

**The most useful test is a pair of histories with the same initial and final space.** One history admits a smooth sequence of regular spatial slices. The other forces at least four critical points of any Morse time function. This difference persists with the topology and both boundary collars held fixed. It gives the causal-order model a precise question to answer before one assigns any microscopic particle interpretation to the four-sphere results.

There is an independent test for our gravity simulations. On the topology already used in 3+1 dimensions, one smoothing admits a round spatial product. Another has a minimum cost in squared negative scalar curvature that no rescaling removes. An ordinary discretized product can fake a large cost in a diffusion estimate. Sections 4 and 5 give the numerical checks.

## 1 · Which results enter

The [verified existence result](https://math.mit.edu/~drew/exotic4sphere/) and the [scope of OpenAI's Lean development](https://github.com/openai/math/blob/main/lean/docs/381.md) should be distinguished from the stronger geometric statements used below. Take the following December 4 preprint results as hypotheses. Letters in this note refer to different manifolds.

| Symbol | Input | What it supplies |
|---|---|---|
| $E$ | [Exact Yamabe invariant, Thm 1.1 and (1.1)](https://raw.githubusercontent.com/openai/math/main/preprints/The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026/paper.pdf#page=1) | A homotopy four-sphere with $Y(E)=-8\sqrt2\,\pi$. |
| $Z$ | [Khovanov homology, Thm 1.1](https://raw.githubusercontent.com/openai/math/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf#page=2) | After any homotopy-sphere sum, indices 1 and 3 are compulsory in every handle decomposition. The compact puncture cannot embed smoothly in standard $S^4$. |
| $K$ | [Knotted two-sphere, Thms 1.1–1.2](https://raw.githubusercontent.com/openai/math/main/preprints/A-smoothly-knotted-two-sphere-with-infinite-cyclic-knot-group-December-4-2026/paper.pdf#page=1) | The **surgery manifold** called $Y$ in the paper is homeomorphic to $S^3\times S^1$ and lies outside every product-plus-sphere construction. Its universal cover is an exotic $S^3\times\mathbb R$. |

Write $M=S^3\times S^1$ with its usual smoothing and $M_X=M\#X$. A connected sum removes a coordinate ball from each manifold and identifies their boundary spheres. A topological four-sphere summand leaves the topological manifold unchanged. In particular, $M$, $M_E$, $M_Z$ and $K$ have the same homology, fundamental group and Euler characteristic. Claims about one smoothing need their own justification for any other.

### Why the current simulation misses infinitely many smoothings

[The Monte Carlo engine](cdt_mc/cdt.cpp) declares a foliation by periodic slices, starts from staircase prisms on the boundary of a simplex in `initMinimal`, and uses bulk and suspended Pachner moves. A legal move replaces a piecewise-linear ball by another with the same boundary. Such moves preserve the piecewise-linear type. In dimension four the compatible smoothing is unique up to diffeomorphism. See [Small Triangulations of 4-Manifolds, §2](https://link.springer.com/article/10.1007/s00454-026-00818-w).

Two details make this an especially restrictive choice.

1. **The sum remembers the sphere.** Given a diffeomorphism $M_X\to M_{X'}$, the image of a generator circle represents a generator. Up to reversal it is freely homotopic to the product core. In dimension four a homotopy of the two circles can be perturbed relative to its ends to run through embeddings. Isotopy extension aligns the cores. Surgery on either framing of the product core recovers $X$ on one side and $X'$ on the other, since the possible framing twist extends over the complementary $S^1\times D^3$. Thus $X$ and $X'$ are diffeomorphic as unoriented manifolds. This is the argument of [Proposition 3.3 in the knot paper](https://raw.githubusercontent.com/openai/math/main/preprints/A-smoothly-knotted-two-sphere-with-infinite-cyclic-knot-group-December-4-2026/paper.pdf#page=12). Combined with [the connected-sum theorem](https://raw.githubusercontent.com/openai/math/main/preprints/The-connected-sum-monoid-of-smooth-homotopy-four-spheres-December-4-2026/paper.pdf#page=2), it gives infinitely many distinct smoothings of the simulation topology.
2. **Even allowing arbitrary sphere insertions misses $K$.** A practical model that allows a choice of exotic filling in a ball still has an incomplete set of histories. The knot example also tests how different regions are attached around the periodic direction.

From the usual seed no sequence of legal moves can reach these other finite triangulation types. More Monte Carlo time and different couplings cannot change that conclusion. This says nothing about ergodicity within one type, nonmanifold moves or which singular limits can be obtained from a scaling sequence. A path integral deliberately restricted to foliated histories may implement exactly the intended physics.

## 2 · A clock test with identical boundaries

Compare $C_0=S^3\times[0,1]$ with $C_Z=C_0\#Z$, using a ball in the interior. The ends have the same chosen product collars. The topological manifolds are homeomorphic relative to the ends. Cap with standard four-balls to get $S^4$ and $Z$, respectively.

Use a Morse clock that equals the collar parameter near each end. On the caps it extends with one minimum and one maximum. [The Morse and handle correspondence](https://www.math.ksu.edu/~sadykov/Lecture%20Notes/4-manifolds.pdf#page=16) and the index obstruction for $Z$ force the **interior** counts $c_1,c_3\ge 1$. The relative Euler characteristic is zero, so

$$
c_0+c_2+c_4=c_1+c_3,\qquad
\sum_{i=0}^4 c_i=2(c_1+c_3)\ge4.
$$

If new components never appear or disappear at extrema, at least two index-2 critical points are required. Attainment of four is open in this argument. Critical points can share a critical value. These counts concern smooth functions, with no implication that a physical clock stops four times.

Even permitting a different nonsingular periodic clock with $S^3$ fibers cannot recover an exotic smoothing of $M$. A [proper submersion is a bundle](https://ncatlab.org/nlab/show/submersion), and orientation-preserving diffeomorphisms of $S^3$ are [isotopic to the identity](https://pi.math.cornell.edu/~hatcher/Papers/SmaleConjecture.pdf#page=1). Its mapping torus would be the standard product.

**Lorentzian consequence.** The compact periodic simulation and a globally hyperbolic spacetime are different settings. Unwrap the time direction first. The exotic universal cover of $K$ cannot admit a globally hyperbolic Lorentz metric by [Chernov and Nemirovski](https://arxiv.org/abs/1201.6070).

There is also a local obstruction for the compact puncture $B=Z\setminus\mathrm{int}(D^4)$. Suppose it embedded smoothly into a globally hyperbolic four-dimensional spacetime. By [smooth splitting](https://arxiv.org/abs/gr-qc/0306108) the target is $\Sigma^3\times\mathbb R$. Since $B$ is contractible the embedding lifts to $\widetilde\Sigma^3\times\mathbb R$. Its spatial projection lies in the interior of a compact connected three-dimensional submanifold $N$ of the simply connected cover. By [Flapan, Howards, Lawrence and Mellor, Prop. 2](https://msp.org/agt/2006/6-3/agt-v6-n3-p01-s.pdf#page=8) and the three-dimensional Poincaré theorem, $N$ embeds topologically in $S^3$. Its interior maps to an open set by invariance of domain. [Uniqueness of smooth structure in three dimensions](https://msp.org/gtm/2015/19-1/gtm-v19-n1-p08-p.pdf#page=11) gives a diffeomorphism of the interior to that open set. We obtain a smooth embedding of $B$ in $S^3\times\mathbb R\subset S^4$, contradicting the puncture theorem. Thus even inserting this particular compact region is incompatible with global hyperbolicity.

**Where our causal law enters.** [The causal-order clock](CAUSAL_ORDER_CLOCK_BRIDGE.md) provides consistency under reordering independent updates. That is a local test. Its continuum interpretation needs a separate decision about which global histories have nonzero weight. In a globally hyperbolic sector we should be able to explain the exclusion just derived. In a larger sum over histories we need a rule for composing through a change of slice topology. The first decisive comparison is the amplitude assigned to $C_Z$ versus $C_0$ with matching boundary data.

## 3 · A gravity bound on the actual periodic topology

Put $a=8\sqrt2\,\pi$. By [Petean's zero-dimensional surgery theorem](https://arxiv.org/pdf/math/9808053#page=4), adding an orientable one-handle to a closed four-manifold of nonpositive Yamabe invariant preserves its invariant. Therefore

$$
Y(M_E)=Y(E)=-a,\qquad Y(M)>0.
$$

The second sign follows from the round spatial product. For every Riemannian metric $g$ on $M_E$, the conformal Yamabe constant satisfies $-\|R_-\|_2\le Y([g])\le -a$, where $R_-=\max(-R,0)$. Equality at the upper endpoint would realize the negative invariant. A maximizing negative Yamabe class yields an Einstein metric [as discussed by Petean](https://arxiv.org/pdf/math/9808053#page=2). This is impossible here. In the **full tensor norm**, [four-dimensional Gauss–Bonnet](https://www.math.stonybrook.edu/~claude/luminy.pdf#page=93) gives

$$
0=32\pi^2\chi=\int\big(|W|^2-2|\mathrm{Ric}_0|^2+R^2/6\big)\,dV.
$$

Here $\mathrm{Ric}_0=\mathrm{Ric}-Rg/4$. The reference uses the curvature-operator norm for Weyl, one quarter of the squared full tensor norm. An Einstein metric would have $R=0$ by this identity. We get two strict bounds for **every** metric on $M_E$.

$$
\int R_-^2\,dV>128\pi^2,\qquad
\int|\mathrm{Ric}_0|^2\,dV>\frac{32\pi^2}{3}.
$$

The first infimum equals $128\pi^2$, by unit-volume Yamabe metrics approaching the supremum of conformal constants. Sharpness of the second estimate has not been shown here. On ordinary $M$, taking the product with a shrinking circle gives zero negative curvature cost and makes the integrated traceless Ricci cost tend to zero. These dimensionless four-dimensional integrals are invariant under overall changes of scale. On $M_E$ even optimizing a cosmological constant cannot erase the traceless residual in a Euclidean vacuum Einstein fit.

**The same family can test both clocks and curvature.** Fix a choice of polynomial monopole degree $\nu$ from [Theorem 4.1 and Corollary 4.2](https://raw.githubusercontent.com/openai/math/main/preprints/Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres-December-4-2026/paper.pdf#page=9). For all but finitely many positive integers $u$, $P=E\#(\#^u Z)$ satisfies $\nu(P)\ne0$, by polynomiality and $\nu(E)\ne0$. By the [connected-sum result](https://raw.githubusercontent.com/openai/math/main/preprints/The-connected-sum-monoid-of-smooth-homotopy-four-spheres-December-4-2026/paper.pdf#page=2) its powers $mP$ are distinct even without orientations. For all but finitely many positive $m$, $\nu(mP)\ne0$ since the polynomial is nonzero at 1. Then $Y(mP)\le -a$. Each has a $Z$ summand. The clock obstruction applies to the corresponding slab and the strict bounds above apply on $M_{mP}$ by surgery and Gauss–Bonnet. The exact Yamabe value for the mixed family is left undetermined. No curvature bound for $K$ follows by this argument.

### What Ricci flow would have to do

A concrete consequence for the original Poincaré question is that normalized Ricci flow cannot smooth $M_E$ indefinitely with bounded scalar curvature. Here is a quantitative version. Take volume one, mean scalar curvature $r$, minimum $b$, and $H_T=\max_{M_E\times[0,T]}R$. For a smooth volume-normalized flow on this interval, [the scalar evolution and minimum principle](https://arxiv.org/pdf/math/0609254#page=8) give, almost everywhere,

$$
b<-a,\quad b'\ge(-b)(r-b)/2,\qquad
r'=2\int|\mathrm{Ric}_0|^2\,dV-\tfrac12\operatorname{Var}(R).
$$

The last identity uses $\partial_t dV=(r-R)dV$. Hence $\int_0^T(r-b)\,dt\le2\log(|b(0)|/a)$. Since $b$ is nondecreasing, $\operatorname{Var}(R)\le(H_T-b(0))(r-b)$. Integrating the equation for $r$ using the residual bound yields

$$
H_T\ \ge\ b(0)+\frac{a^2T}{6[1+\log(|b(0)|/a)]}.
$$

Thus an immortal smooth solution would have unbounded running maximum. This argument permits finite-time breakdown and does not force a finite-time singularity. Flow time is a mathematical smoothing parameter. No prediction about cosmological time or the sign of the observed cosmological constant is implied.

## 4 · A test using only the scalar spectrum

For the nonnegative scalar Laplacian of a closed smooth Riemannian four-manifold, write $T(t)=\mathrm{Tr}\,e^{-t\Delta}=A/t^2+B/t+C+O(t)$. The [heat coefficients, equations 4.26–4.28](https://arxiv.org/pdf/hep-th/0306138#page=40) give $A=V/(16\pi^2)$, $B=\int R\,dV/(96\pi^2)$ and

$$
360(16\pi^2) C=\int(5R^2-2|\mathrm{Ric}|^2+2|\mathrm{Rm}|^2)\,dV
=\int(5R^2+3|W|^2)\,dV\qquad(\chi=0).
$$

The second equality uses Gauss–Bonnet after integration. Define a dimensionless quantity for this test,

$$
Q=9\left(C-\frac{\max(B,0)^2}{2A}\right)
=\frac{\int R^2\,dV-\max(\int R\,dV,0)^2/V}{128\pi^2}
+\frac{3\int|W|^2\,dV}{640\pi^2}.
$$

Cauchy–Schwarz bounds the subtracted scalar term by $\int R_+^2\,dV$. Therefore $Q\ge \int R_-^2\,dV/(128\pi^2)>1$ on $M_E$ and the indicated mixed examples. In particular $C>1/9$. A true continuum $Q\le1$ excludes these smoothings. A large value **cannot identify an exotic smoothing**. For instance, take a metric on $S^3$ of nonconstant scalar curvature and form its product with a circle. The positive scalar-variance contribution to $Q$ scales linearly with circumference. The round spatial product of any circumference has $Q=0$. Consequently no metric on these exotic examples has the same scalar spectrum as that product.

### Negative control and a failure mode

The [calibration code](scripts/smooth_sector_heat.py) uses the [round three-sphere spectrum](https://www-math.mit.edu/~dav/spheres.pdf) and replaces only a circle of circumference one by $N$ equally spaced sites. The trace is

$$
T_N(t)=\left[\sum_{j=1}^\infty j^2 e^{-t(j^2-1)}\right]
\left[\sum_{k=0}^{N-1}e^{-4N^2t\sin^2(\pi k/N)}\right].
$$

Fit $F=t^2 T$ by a quadratic through $t,2t,4t$. For the continuum product $(A,B,C)=(1/8,1/8,1/16)$. In the short-time window $N^2t\to\infty$ the circle contributes a relative $1/(16N^2t)$ bias from the large-argument expansion of $e^{-2N^2t}I_0(2N^2t)$ ([DLMF 10.35](https://dlmf.nist.gov/10.35) and [10.40](https://dlmf.nist.gov/10.40)). Winding corrections are negligible along the sequences used here. This adds $1/(128N^2t)$ to $F$ at leading order.

The quadratic estimate of $C$ equals $[T(t)-6T(2t)+8T(4t)]/3$. A term $H/t$ in $F$ contributes $H/(8t^3)$ to that estimate. At $t=cN^{-2/3}$ the spectral dimension tends to four but the raw estimate of $Q$ tends to $9/(1024c^3)$. This can be arbitrarily large. With $c=1/6$ the limit is $1.8984375$.

Use the overlapping triple at $2t,4t,8t$ and replace $C_t$ by $(8C_{2t}-C_t)/7$. Use weights $(2,-1)$ and $(4,-1)/3$ for $A,B$ respectively. This cancels the leading grid bias under this model. The correction can amplify other errors, especially when the largest time sees paths winding around the circle.

| Circle sites | Effective dimension | Raw $Q$ | Corrected $Q$ |
|---:|---:|---:|---:|
| 256 | 3.98841 | 1.96750 | 3.48099 |
| 1,024 | 3.99532 | 1.92278 | 0.00485 |
| 16,384 | 3.99926 | 1.90222 | 0.00073 |
| 262,144 | 3.99988 | 1.89903 | 0.000115 |

[Full output](data/smooth_sector_heat.json) includes the exact continuum circle at each time and a slower sequence $t=N^{-1/2}/6$ on which the raw estimate also tends to zero. The grid demonstrates a possible source of error. No such bias law has been established for the irregular CDT ensemble.

## 5 · What the three saved 3+1 geometries actually support

[The earlier instrument](cdt_mc/dual_spectral.py) draws 64 starting simplices near the central slice and takes a lazy discrete walk. Its [large-volume log](logs_cdt_dual_spectral_4d_big.txt) reports a dimension of 4.01 between 1,024 and 1,536. A whole-space heat coefficient requires a whole-space trace. I remeasured the same snapshots, pairing both starting regions under a single continuous-time generator $L=(I-\mathrm{Adj}/5)/2$. The central selection uses the original first-vertex time rule within two slices of the circular center. In both cases walks can visit the entire graph.

The [new script](scripts/smooth_sector_cdt.py) estimates $\mathrm{Tr}(e^{-sL})$ with 64 independent random sign vectors per configuration. Applying the central mask to the same vectors estimates the sum of return probabilities for that subset. For either trace the interval dimension is $-2\log(T(s_2)/T(s_1))/\log(s_2/s_1)$. Constant normalization cancels. These are paired measurements of different spatial averages on each fixed graph.

| Snapshot | Central starts / all simplices | Central dimension | Whole dimension | Paired difference |
|---|---:|---:|---:|---:|
| [3,600](data/smooth_sector_cdt_3600.json) | 105,581 / 364,688 | 4.085 ± 0.102 | 3.527 ± 0.057 | 0.557 ± 0.109 |
| [4,800](data/smooth_sector_cdt_4800.json) | 105,127 / 364,978 | 3.964 ± 0.096 | 3.460 ± 0.069 | 0.504 ± 0.100 |
| [6,000](data/smooth_sector_cdt_6000.json) | 100,430 / 364,226 | 3.897 ± 0.106 | 3.519 ± 0.064 | 0.378 ± 0.111 |

All entries refer to the same 1,024–1,536 interval. Errors are one estimated random-probe standard error using the delta method with paired covariance. The snapshots come from one chain. These errors do not cover ensemble variance, autocorrelation, choice of time window, equilibration or discretization. They do not estimate a continuum dimension. The [earlier discussion of finite spatial size](CDT_CAUSAL_ORDER_FINDINGS.md) remains relevant.

The sign changes in the whole-graph estimate of $C$ are much larger than its continuum reference value $1/9$.

| Initial diffusion time in the triple | Snapshot 3,600 | Snapshot 4,800 | Snapshot 6,000 |
|---:|---:|---:|---:|
| 256 | −10.586 ± 0.425 | −10.184 ± 0.495 | −10.738 ± 0.467 |
| 512 | −0.846 ± 0.240 | −1.095 ± 0.253 | −1.300 ± 0.262 |
| 1,024 | 1.149 ± 0.159 | 0.991 ± 0.165 | 0.939 ± 0.179 |

A negative continuum $C$ is impossible for the closed smooth $\chi=0$ setting above. The four-time correction moves the estimate at 512 to 1.26–1.44 and at 256 to 0.05–0.54. There is no stable window in these data for applying the continuum bound. A negative fitted coefficient is evidence against using that fit. It is not evidence against the geometric theorem.

The code uses the [Chebyshev expansion](https://dlmf.nist.gov/10.35#E2) through order 448. The absolute trace error from truncation alone is bounded by $4\times10^{-16}$ in exact arithmetic via the exponential moment of the difference of two independent Poisson variables with means $s/4$. Floating-point and sampling errors are separate. Each run compares the polynomial calculation on an eleven-cycle to its explicit Fourier spectrum. A [separate check](scripts/check_smooth_sector_cdt.py) on a saved 8,550-simplex graph uses SciPy’s `expm_multiply` for three probes at times 32, 64 and 128. The largest absolute difference across these nine quadratic forms was below $8\times10^{-11}$.

**Decision.** Retain the central result as a measurement of that starting region. Track it alongside the global trace and a profile by time slice. Before interpreting any curvature estimate, require convergence on known smooth products under refinement at fixed physical diffusion times, then shorten those times. Confirm that the discrete generator converges to the scalar Laplacian with the right measure. The constant term needs absolute trace errors $o(1)$, far more accuracy than observing a dimension near four. These runs contain no simulation of an exotic metric.

## 6 · What else to test in the quantum model

**Composition of histories.** The polynomial degree gives a quick obstruction to one proposed encoding. For a fixed extension $\nu$ the sequence $p(m)=\nu(\#^m E)$ is a nonconstant polynomial, since $p(0)=0$ and $p(1)\ne0$. A fixed matrix element $\langle u,T^m v\rangle$ of a contraction on a Hilbert space is bounded by $\|u\|\,\|v\|$. It cannot equal this degree at every $m$. A response measured by differentiating a family of amplitudes can grow polynomially, since $(-i\partial_\theta)^k e^{im\theta}|_{\theta=0}=m^k$. This illustrates the form of an observable to look for. The extension need not be unique, and neither a physical source nor its coefficients have been derived.

**Surface probes.** On $Z$, the Khovanov theorem distinguishes arbitrarily many oppositely oriented pairs of parallel copies of a torus even though their net homology vanishes. A model tracking just the total homology class or net flux would identify these examples. A concrete experiment would add paired surface insertions to boundary states and ask whether the resulting response matrix grows in rank as the cutoff increases. No fixed finite-dimensional linear encoding can preserve the whole independent family exactly. This statement concerns the mathematical surface module. Identifying it with a physical state space would require an additional argument.

**Priority.** Determine whether the continuum interpretation of the causal birth law enforces a regular global clock or allows the two-boundary example of §2. For a regulator that enforces smooth product slicing, the exotic history is excluded by construction. A physical selection principle would have to explain that exclusion from the dynamics or from an explicit axiom. For a model admitting it, the next calculation is a transition rule through the compulsory handles that preserves the boundary gluing law.

## Reproducing the checks

From the UnifiedTheory repository, with Python 3, NumPy, SciPy and the project's Lean environment, run

~~~sh
python3 scripts/smooth_sector_heat.py
python3 scripts/check_smooth_sector_cdt.py
for tag in 3600 4800 6000; do
    python3 scripts/smooth_sector_cdt.py "cdt_mc/runs/v4_big.cfg.$tag"
done
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/SmoothSectorHeat.olean UnifiedTheory/Audit/SmoothSectorHeat.lean
lake env lean scripts/CheckSmoothSectorHeat.lean
~~~

The [Lean file](UnifiedTheory/Audit/SmoothSectorHeat.lean) proves five conditional statements about the residual, the heat bound, the raw bias, its cancellation and the number of critical points. The [axiom check](scripts/CheckSmoothSectorHeat.lean) reports only standard Lean axioms. The geometric theorems, analytic limits, Ricci-flow estimate and interpretation of the causal model are outside this formalization. Snapshot names and SHA-256 digests are recorded in the result files.
