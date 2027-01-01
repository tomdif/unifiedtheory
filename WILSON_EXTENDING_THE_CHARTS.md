# Growing Wilson charts by applying reflection positivity to angular differences

29 December 2026 · Proposed proof for review · [Overview](WILSON_REFLECTION_FLOW_WINDOW.md) · [Energy consequence](WILSON_LONGER_ENERGY_PREDICTION.md)

## 1. Statement and initial size

Consider a periodic Gibbs state on $\mathbb Z^4$ for isotropic $SU(2)$ Wilson at $b=B^2$ and set $g=B^{-1}$. We use translation invariance and the axial and diagonal mirror positivity in [the periodic mirror argument](WILSON_PERIODIC_MIRRORS.md#1-claim-and-scope). Fix $0<\sigma<1/4$. For each fixed $C$ and each cube with side
$$
                       2\le L\le C B^{2-2\sigma}=C b^{1-\sigma}
$$
we claim a rooted small open Coulomb chart with the following estimate, for every fixed $\varepsilon>0$:
$$
       \boxed{\displaystyle
        \|a\|_\infty+\|T^*a\|_\infty\le B^\varepsilon}               \tag{1}
$$
outside events of probability smaller than every inverse power of $B$. Here $a$ are the scaled link logs, $T=d^*\Delta_2^{-1}$ on that cube, and $a=d^*T^*a$. Larger exponents may always be proved by using smaller ones. The same estimates hold simultaneously on polynomially many specified cubes, by the union bound. All probability bounds are uniform over the states above.

Additionally for the [filters $M_t$](WILSON_SMOOTH_LINK_SHELLS.md#1-filters) at $r=2^t\le C B^{2-2\sigma}$ we claim
$$
              \|r^2(d M_t a)_f\|_p\le C_{p,\sigma,C}                \tag{2}
$$
for each fixed moment, when the measured face has margin at least a sufficiently large fixed multiple of $r$ in such a cube. The constants may depend on the chosen cutoff convention. We do not claim all the nonsmooth signed row estimates on this range.

Call (1) through side $C B^a$ for every fixed $C$ property $P(a)$. In $P(a)$, $a$ in the exponent is a number, distinct from the link array. For $P(0)$ we only need the single-face estimates. They follow from [the bulk exponential bound (3)](WILSON_BULK_COVARIANCE.md#2-moments-the-local-limit-and-a-uniform-lower-comparison). Even a bound $B^{O(1)}$ on the exponential moment of a fixed small multiple of $b(1-\operatorname{Re}U_f)$ suffices. For example the pressure difference at $b/2,b$ is $O(\log(2B))$ just by restricting all links to a ball of radius $1/B$ in the lower bound for the partition integral. Thus all plaquette chords of a bounded cube are at most $g B^\eta$ outside negligible events, for every fixed $\eta>0$. Gauge by ordered coordinate paths from the lower corner. Each link in this gauge has chord at most a bounded multiple of this number, by moving an appended step by elementary squares. On each bounded cube the rooted Coulomb equation at zero has invertible derivative onto the mean-zero divergence range, the grounded open Laplacian. Hence it has a small solution with log and primitive sizes bounded by a constant times the initial sup norm. Take $\eta<\varepsilon$. This proves $P(0)$.

## 2. A rough chart at a still larger size

Set
$$
       \xi=\sigma/100000,\qquad \omega=\sigma/1000 .
$$
Assume $P(a)$ for $0\le a<2-2\sigma$. We prove $P(a+\xi)$, and (2) for the corresponding radii. Put
$$
                   L_0=B^{a+\xi},\qquad H_*=B^{a+5\xi}.
$$
Thus $H_*\le B^{2-\sigma}$. Take a working cube of side $C_1 H_*$ where $C_1$ is large enough for all stencils of [the higher iteration](WILSON_WEAK_FLOW_ITERATION.md), comparisons and reflection displacements below. The needed constants are fixed since $\sigma$ is fixed.

In [the joining construction](WILSON_COARSE_FRAMES.md#4-consequence) take the local parameter $s_0=\max(8,\lfloor B^a\rfloor)$ and apply $P(a)$ to every required cube with exponent $\xi/4$. Then the unscaled local bound is $t=g B^{\xi/4}$ and the number of coarse vertices per axis is $M=O(B^{5\xi})$. In particular $M^2\ell^3 t=o(1)$ where $\ell=\log(2B)$. By (6) of the joining proof, outside negligible events the working cube has a rooted section with
$$
                    \|a_{\rm work}\|_\infty+
             \|T_{\rm work}^*a_{\rm work}\|_\infty\le B^{11\xi}.    \tag{3}
$$
This uses $10\xi+\xi/4<11\xi$ for the primitive and the smaller loss $5\xi+\xi/4$ for the log. The coarse construction proves existence on that event. The [small primitive uniqueness](WILSON_PRIMITIVE_GAUGE.md#2-uniqueness-without-diameter-times-the-link-norm) and [differential](WILSON_LARGE_FRAME_DERIVATIVE.md#3-raw-derivatives-on-the-large-chart) allow the working chart to be defined from the working cube alone and cut off smoothly at exponent $\omega$ with smaller nested cutoffs. Indeed $11\xi<\omega/2$. This supplies exactly the input (1) of the higher iteration, from the preceding size without any estimate yet at the target size.

## 3. The six orientations in the interior

Fix $1\le r=2^t\le C_2 L_0$ and a vertex $z$ in the required interior working region. Form the six-vector reading (3) of [the Gram argument](WILSON_COLOR_GRAM_REFLECTION.md#3-a-wilson-reading-with-the-required-symmetry) on its own cube centered around $z$. Use also all reflected centers specified there with displacements $O(r)$. These cubes have fixed large room for their own filters only. By [the restriction argument](WILSON_SMOOTH_CURL_COMPARISON.md#3-obtaining-all-smaller-charts-from-a-large-chart) applied to (3), their gauges exist with scaled log and primitive sizes at most $B^{12\xi}$ off negligible events. The local readings are always defined as functions of their own links by symmetry-preserving chart cutoffs, for example with threshold $B^{\omega/2}$. The estimates of their domain probabilities may use the joint event (3).

Use [the comparison (1)](WILSON_SMOOTH_CURL_COMPARISON.md#1-estimate) in each cube to replace its six-vector by the corresponding reading in the common working section up to a common rotation and an error $O_p(g B^{24\xi})$. Choose the same comparison base $z$ for the four incident faces of all six directions, which changes the rotation in the proof there by at most $C g B^{12\xi}/r$ and is covered by its gradient estimate. The error is bounded and tends to zero. Exceptional events are negligible in every fixed moment by the polynomial bounds. For the change of any one curl in the common frame over the indicated displacements apply [the oscillation bound (1)](WILSON_SMOOTHED_OSCILLATION.md#1-result). Its cost is uniformly bounded, because
$$
                     A(r/H_*)^3\le C B^{11\xi-12\xi}=C B^{-\xi}.
$$
Consequently for each Gram test $P$ the alignment distance $\delta_P$ has bounded moments. No measurable choices of the optimal alignments are needed, as the comparison rotations give upper bounds.

It follows from [the rank and positivity estimate (2)](WILSON_COLOR_GRAM_REFLECTION.md#2-an-oscillation-inequality) that the six-vector itself has bounded moments in every fixed order. Transfer back to the working frame and remove the four incident averages by applying the oscillation result once more to shifts of at most two steps. This proves (2) for the rough working section, uniformly over the stated interior locations. The point of using the separate local readings for the reflections is that a single reading in the common working section need not have support on one side of the mirror.

## 4. Return to a small primitive

For a prescribed target cube of side $L\le C L_0$ apply the preceding bounds on its required enlarged region at all dyadic lengths through the first power of two at least $L$. These sites and lengths are polynomially many. Every normalized curl is at most $E=B^\eta$ outside negligible events, for any fixed $\eta>0$, by the arbitrary fixed moments and a union bound. Apply [the deterministic recovery lemma](WILSON_RECOVERING_PRIMITIVES.md#1-statement) on the target cube with $A=B^{11\xi}$. Its output cost $C\ell^6(B^\eta+g B^{22\xi})$ is at most $B^\varepsilon$ by choosing $\eta<\min(\varepsilon/2,1/4)$ and then taking $B$ large. This gives $P(a+\xi)$. The smooth curl estimate (2) transfers to the target section by the same two-frame comparison on stencils sufficiently far from the walls. Use the smaller of the two available sup exponents when choosing the cutoff of the target. All such smaller positive fixed choices agree outside negligible events by uniqueness.

Induction over at most $\lceil(2-2\sigma)/\xi\rceil$ steps gives (1) and (2) at the claimed sizes. This is a finite proof for each $\sigma$. Taking $B$ large relative to the finite collection of constants and moment exponents is allowed. No uniformity in the number of steps as $\sigma$ decreases is claimed. The only inputs about the Gibbs law beyond the specification were the single-face bound and the stated reflection and translation properties. This route is independent of the path transfer estimates for the nonsmooth curvature tests.

