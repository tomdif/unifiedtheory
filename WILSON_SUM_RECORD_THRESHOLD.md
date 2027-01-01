# The sharp cycle threshold over arbitrary invariant input laws

29 December 2026 · Proof for review · [Critical likelihood](WILSON_CRITICAL_SUM_CYCLES.md) · [Equivalent covariance test](WILSON_CYCLE_OVERLAP_TEST.md) · [Actual Wilson measures](WILSON_WEIGHTED_RECORD_GRAPHS.md)

## 1. Positive retained variance at the threshold

In a graph of bounded degree and fixed lower girth $g$, replace all edges by paths of length $m\to\infty$. Use $N$ terminals, $t=2^{-gm}$, and let $M$ be the number of cycles of length $g$. Assume $Nt=O(1)$. Given any shared data preserving the two independent gauge actions, for every invariant real reading $B$ of the field pair,
$$
      \mathbb E[\operatorname{Var}(B\mid S,I)\mid I]
               \ \ge\ [\exp(-16Mt)-o(1)]\operatorname{Var}(B\mid I).  \tag{1}
$$
The error is uniform. Indeed the difference in each shortest-cycle entry of $\theta$ in [the critical calculation](WILSON_CRITICAL_SUM_CYCLES.md) is at most 8, hence the squared distance of the two mean vectors is at most $64Mt$. Substitute the affinity there into [the posterior identity (3)](WILSON_FRAME_DISCLOSURE.md#3-from-endpoint-laws-to-arbitrary-readings). This proves (1). Since $M=O(N)$ the lower multiplier stays positive. If $Mt\to0$ it tends to one.

For $B=|f(X)-f(Y)|/\sqrt2$ the right side is at least $[\exp(-16Mt)-o(1)]\operatorname{Var}(f\mid I)/3$ for independent copies. In particular one can work at $gm=\log_2 N+O(1)$ with arbitrary priors. The multiplier may be small. For disappearing disclosure one has [the covariance test](WILSON_CYCLE_OVERLAP_TEST.md).

## 2. A family that recovers the magnitude

Suppose there are $K$ vertex-disjoint cycles of length $g$ in the coarse graph. With bounded degree one can choose a fixed positive fraction of $M$ by a greedy choice. First consider a prior with two atoms modulo gauge, each of probability $1/2$. Given its sign $\sigma\in\{1,-1\}$, set one link on each of the $K$ fine cycles to $\sigma$ and all other links to identity. Apply independent Haar vertex rotations. Let $f$ be the half trace of the first of these cycles, so $f=\sigma$ and $\operatorname{Var} f=1$. For two independent draws the signs are $\sigma,\tau$. Let $d=gm$ be the fine length. For $d\ge2$ the observation
$$
            W_C=2^d\operatorname{Re}\prod_{i\in C} S_i
$$
on each of the selected cycles satisfies
$$
      \mathbb E[W_C\mid\sigma,\tau]=\sigma+\tau,\qquad
      \mathbb E[W_C^2\mid\sigma,\tau]\le 2^{d+1}.                    \tag{2}
$$
In expanding the product, a mixed choice of fields has a switch at a vertex and vanishes by integration over a single vertex sign. The pure terms give the claimed mean. For the second moment discard the last squared radius by bounding it by one. On the remaining path the links of both fields are independent Haar, with mean squared record radius $1/2$. Conditional on the two signs the selected cycle readings are mutually independent by disjointness.

Average (2) over the $K$ choices to obtain $\overline W$. Then $(2-|\overline W|)/\sqrt2$, clipped to $[0,\sqrt2]$, estimates $B=|\sigma-\tau|/\sqrt2$ with mean squared error at most $2^d/K$. Thus if $Kt\to\infty$ the expected conditional variance tends to zero even though $\operatorname{Var} B=1/2$ and $\operatorname{Var} f=1$. One may use just the selected records in this example, since more observations can only improve a prediction.

If $Kt$ stays bounded below by a positive number, the disclosed variance is bounded away from zero. For $K\ge2$ take two disjoint subfamilies of size at least $K/3$ and form their means $W_1,W_2$. Their product has conditional mean $(\sigma+\tau)^2$ and second moment at most $(4+6/(Kt))^2$. Its covariance with $B$ is $-\sqrt2$, obtained by considering equal and opposite signs. By projection and Cauchy–Schwarz the disclosed variance is at least $2/(4+6/(Kt))^2$. This also covers sequences without a bounded upper limit on $Nt$.

All these failures of uniformity persist for smooth positive gauge-invariant input densities. At each finite size multiply the starting link list by independent quaternions with smooth positive densities concentrating at identity, then average over vertex gauges. For fixed size these laws converge weakly to the two-orbit prior. The reading, clipped predictor and product of means are continuous bounded functions on that compact space, with a bound allowed to depend on the size. Choose concentration separately at each size to preserve the finitely many required expectation bounds up to additive error tending to zero.

## 3. What is sharp

When $K$ is comparable to $N$, the worst-case vanishing of the disclosed variance relative to $\operatorname{Var} f$ holds precisely for $N2^{-gm}\to0$. Bounded $N2^{-gm}$ suffices for a uniform positive retained fraction. If this quantity is unbounded the fraction can vanish along a subsequence. These statements apply to the cubic grids of [the graph estimate](WILSON_FRAME_DISCLOSURE.md#4-an-example-inside-the-spatial-lattice) with $g=4$, by taking a grid of disjoint elementary squares. They also apply with $g=2$ to the parallel lower and upper lattices after subdivision.

The negative examples are mixtures deliberately chosen to repeat a binary variable at separated loops. Their consistency with gauge invariance does not make them Wilson measures. The actual two-slice Wilson law has an improvement using the thermal plaquettes and conditional independence in small boxes, as developed in [the Wilson application](WILSON_WEIGHTED_RECORD_GRAPHS.md).
