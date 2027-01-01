# Rough cells of an actually sampled Wilson stack

27 December 2026 · Proof for review · [Posterior model](WILSON_PINNED_ENERGY.md) · [Patched precision](WILSON_PATCHED_PRECISION.md) · [Averaged result](WILSON_AVERAGED_STACK.md)

## 1. Change of question

We now **sample** the output. Take the original Wilson probability with coefficient $b$ on a rectangular four-torus. Starting from that sample draw $J\ge1$ successive arrays of normalized 79-path observations, independently over each array given the previous one. Use [the pinned model](WILSON_PINNED_ENERGY.md#1-model-and-conclusion), $N=2^J$, and periods divisible by $N$. In particular every fine period is even. Use its simultaneous tree section, with all the levels assigned to final cells. Write $P$ for a polynomial in $N$, possibly enlarged at each of a fixed number of estimates. We require $b\ge P$. There is **no smallness condition on the final field $V$**.

Use the following primitive marks, assigned to final cells by floor projection of their origins. Put $\epsilon=1/100$.

* At level zero mark a positive elementary face if its chord is larger than $b^{-1/2+\epsilon}$.
* Mark a pin at any level if its classical price $p_h$ is larger than $b^{-1+2\epsilon}$.

For any list of $k$ distinct primitive tests, the probability that all are marked is bounded by
$$
                         \exp(-a b^{2\epsilon} k)                     \tag{1}
$$
for some absolute $a>0$ and all sufficiently large $b$. This counts actual events under the exact positive probability. In particular one does not first condition all nonmarked sites to be regular.

## 2. Reflection estimate at the Wilson end

First consider faces alone. Use fine unit four-cubes tiled by integer corners. Group the positive faces by their two directions and the parities of the other two coordinates of the base point, at most 24 types. For fixed type, in each unit cube take the face spanning the specified directions at the specified **absolute** parities in the other coordinates. Thus there is one test per cube, and reflection through any lattice site plane perpendicular to a coordinate sends the tests to the corresponding tests, since chord is invariant under reversal and cyclic permutation. A particular face may appear for up to four cubes. In a given list of distinct faces of the type one can assign each to the unit cube at its base, giving distinct cubes.

Let $p(S)$ be the probability of all these tests on a cube subset $S$, and let $n$ be the number of fine sites. Then
$$
                     p(S)\le p(\mathrm{all})^{|S|/n}.                \tag{2}
$$
Here is the reflection proof, including the even-period case. Two opposite parallel site planes split the cubes into equal halves. Condition on all links lying in the separating planes. Since each nearest plaquette lies on one side or in a plane, the halves are independent and their laws are reflected copies. Transverse links between planes on a period-two circle are the two distinct oriented links of the periodic lattice. The same conditioning works there. Cauchy gives $p(S)^2\le p(S_+)p(S_-)$ for the two copies obtained by reflecting each half onto the other.

If $p(\mathrm{all})=0$, the same reflections propagate a positive singleton probability to a positive full probability, a contradiction unless the test is null. Otherwise maximize $p(S)p(\mathrm{all})^{-|S|/n}$. If the maximum exceeds one, a nonempty maximizing set remains maximizing after either reflection since the cardinalities sum to $2|S|$. Any fully occupied interval along a coordinate can be doubled, up to filling that circle, by taking a reflecting half ending at the interval's end. If the interval already fills at least half the circle take a half contained in it. Apply this to a single occupied cube, then to the resulting rectangle in the next coordinate while retaining the filled coordinates. One reaches the full set, whose ratio is one. This proves (2), and the same propagation proves the null assertion.

On the full event at least $n/4$ distinct faces have Wilson price greater than $b^{-1+2\epsilon}/2$, so its unnormalized integral is at most $\exp(-n b^{2\epsilon}/8)$. The partition function is at least $\exp(-C n\log b)$ by taking all links in the chord ball of radius $1/\sqrt b$ about identity. Thus (2) gives (1) on the most numerous type, losing only an absolute factor in the exponent. This uses no information on the observation kernels.

## 3. Pin tests

At fixed parent the probability of the pin mark is bounded by
$$
         e^{-b^{2\epsilon}}/w(b\alpha)
                      \le C(1+b)^{3/2}e^{-b^{2\epsilon}}
$$
since $0\le r\le1$. This bound includes zero means. Conditional independence over the sites of one level permits multiplication. Integrate the marked levels from last to first, then apply §2. This proves (1). The tests are gauge invariant, so the same bound holds on the simultaneous section.

## 4. A local implication in free coordinates

Write $\bar U$ for the canonical lift of $V$ and use principal scaled logs
$$
                        X_e=\sqrt b\log(U_e\bar U_e^{-1})
$$
in the simultaneous section. Null cut loci can be assigned a measurable value. On any region free of primitive marks with an absolute-width collar,
$$
        |1-V_f|\le P b^{-1/2+\epsilon},\qquad
                       |X_e|\le P b^\epsilon                         \tag{3}
$$
on that region. Indeed (3) of [the local energy proof](WILSON_PINNED_ENERGY.md#2-reference-and-local-comparison) holds also with $a_l$ replaced by the link chord relative to the canonical lift of $V$. On an intercell link the lifted value is exactly the next coarser lifted link, and for an internal link it is one. The upward face recursion and downward link recursion therefore again start or end with trivial discrepancy. Only polynomially many factors in $N$ appear, and all incidences lie inside the indicated collar. The principal log is bounded by $\pi/2$ times the chord. No global choice of a smooth gauge for $V$ is involved.

A prescribed final cell owns at most $P$ primitive tests. Consequently for any $k$ distinct cells the probability that each owns at least one mark is at most $P^k e^{-a b^{2\epsilon} k}$. The analogous statement with a fixed enlarged neighborhood follows by packing disjoint neighborhoods. Later we will instead enlarge the geometric radius of each mark, preserving its owner for this count.

