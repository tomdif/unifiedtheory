# A slow exchange direction on typical Wilson data

29 December 2026 (New York) · Proof for review · [Cube calculation](WILSON_FLAT_CUBE_RECOVERY.md) · [Angular coordinates](WILSON_EXCHANGE_DIRECTIONS.md) · [Physical test](WILSON_EXCHANGE_STIFFNESS.md)

## 1. A bound in the opposite direction to the desired estimate

Consider an ordinary four-dimensional periodic $SU(2)$ Wilson lattice at coefficient $b$. Take spatial periods $L_x,L,L$ with $L_x,L\ge6$, all even, and time period at least six. Use two copies of a spatial cut, or the two adjacent cuts in common frames in [the bridge test](WILSON_BRIDGE_STIFFNESS.md), sampled independently conditional on the same pin data $I$. Pins are sampled from the actual periodic law. The chosen spatial cut is interior. Its law given $I$ is invariant under all its vertex gauges. In the two-cut version the gauge acts on the two spatial fields simultaneously in each copy. We can also take no pins. The proof needs only these symmetries, the ordinary Wilson marginal on the chosen cut after averaging $I$, and conditional independence between copies.

Condition on the link sums as in [the exchange calculation](WILSON_EXCHANGE_DIRECTIONS.md). In the two-cut version use sums on both cuts. Denote the conditional angular law by $\nu$. Write $\kappa_-(I,S)$ for the infimum of the unit-sphere Dirichlet energy divided by squared norm over smooth nonzero readings odd under $n\mapsto-n$. For some absolute $b_0,C,c>0$, for all $b\ge b_0$ and all sufficiently large $L$,
$$
       \boxed{\displaystyle
         \Pr\big\{\kappa_-(I,S)\le C L^{-2}e^{-cL}\big\}
                       \ge 1-Ce^{-cL}.}                            \tag{1}
$$
In fact with the same probability there is a smooth odd test bounded by one with variance at least $1-Ce^{-cL}$ and the indicated small energy. The constants are independent of the other periods. This disproves an unrestricted conditional odd Poincaré approach, including a version allowing rare exceptional data and vanishing additive errors. It does **not** imply a small Wilson transfer gap. The slow tests need not be differences of the same physical reading on the two copies.

## 2. Two samples with the same sums

Draw two independent direction configurations given $I,S$. In quaternion notation write the two resulting pairs as $(X,Y)$ and $(\widetilde X,\widetilde Y)$, with differences $D,\widetilde D$ in the half-difference convention. On the first cut take all $L^2$ elementary spatial cubes based at $(0,y,z)$. Call a cube good if all four configurations have plaquette errors at most $\delta$ there and the two lower bounds of [the stability test](WILSON_FLAT_CUBE_RECOVERY.md#2-stability-without-a-global-choice-of-frame) hold for $S,D$. Good nearest neighbors in the $y,z$ torus then have the same exchange sign.

We claim that one can choose the thresholds once so that, for any set $J$ of these cubes and all sufficiently large $b$,
$$
                 \Pr(J\text{ all bad})\le p^{|J|},
                             \qquad p=10^{-16}.                    \tag{2}
$$
This probability includes $I,S$ and the two samples. No independence of the samples after averaging $S$ is assumed.

First, for one ordinary Wilson field and any set of $d$ distinct plaquettes of one orientation, the probability that each has chord error greater than $\delta$ is at most
$$
                  a_b^d,\qquad
             a_b=\frac{\exp(b(1-\delta^2/2))}{z(b)}\longrightarrow0 .
$$
Use $|1-U_p|^2=2(1-\tau(U_p))$, delete those couplings, and apply [the temporal comparison](WILSON_RADIAL_WALK.md#3-the-partition-ratio-for-diminished-temporal-faces) reading along either axis of that orientation. The limit follows by restricting the sphere integral to a fixed positive cap with $\tau>1-\delta^2/4$. The estimate uses the ordinary marginal and therefore applies separately to each of the four fields.

Second, color the cube bases by the parities of $y,z$, and choose a class containing $d\ge |J|/4$ of the specified cubes. These cubes are vertex-disjoint. If all are bad, at least $d/2$ have a plaquette failure in the four configurations, or at least $d/2$ have both original fields flat up to $\delta$ and a failed singular-value or link-length test. In the first case some one of the $4\cdot6$ field and face choices fails on at least $d/48$ cubes. In the second case discard the other two fields and use [independent gauge rotations on disjoint cubes](WILSON_FLAT_CUBE_RECOVERY.md#3-uniformly-small-failure-probability-after-random-gauge-rotation). This is done **after** forgetting the second sample given the sums, so invariance of the original pair really does apply. The bound for a prescribed subset of $j$ original near-flat failures is $\xi^j$.

For $a_b,\xi<1$ the union bound gives
$$
       24\cdot2^d a_b^{d/48}+2^d\xi^{d/2}.
$$
Choose $\xi$ sufficiently small, then $\eta,\delta$ as in the cube argument, then $b_0$ large enough. For example require $48 a_b^{1/48}\le p^4/2$ and $2\sqrt\xi\le p^4/2$. The displayed sum is at most $p^{4d}$ for $d\ge1$, proving (2). These choices are deliberately very conservative.

## 3. Agreement over a positive fraction of the plane

Keep nearest-neighbor bonds on the $L$ by $L$ torus only between good cubes. With probability at least $1-Ce^{-cL}$ there is a component larger than $.9L^2$. Here are details giving exponential error even with the dependencies in (2).

If no such component exists, include isolated bad vertices as singleton components. A union of components has size between $.1L^2$ and $.9L^2$. Either use one component of this size or accumulate smaller ones up to the lower threshold. Every edge in its boundary has a bad endpoint. The dual of this boundary is even at each vertex by parity on each elementary square. Decompose it into edge-disjoint simple cycles.

Call a dual edge covered if its primal edge has a bad endpoint. For prescribed distinct dual edges of total size $r$, the probability all are covered is at most $(2p^{1/4})^r$. Choose endpoints in at most $2^r$ ways, then at least $r/4$ different vertices are required. There are at most $4L^2 3^r$ simple cycles of length $r$. Thus the probability of any covered cycle of length at least $L$ is exponentially small in $L$.

Each shorter simple cycle lifts to a simple closed polygon on the square lattice. Its interior occupies at most $r^2$ primal vertices and gives a subset with that cycle as its dual boundary. This follows by taking a bounding square of side less than $L$ in the lift and projecting back. The symmetric difference of these interiors has the given boundary, so equals the original union of components or its complement by connectivity of the torus. Hence the sum of the squared lengths of the covering cycles is at least $.1 L^2$.

Let $H$ be the largest sum of squared lengths over edge-disjoint families of covered simple cycles of lengths $r<L$. Expand $\exp(H/L)$ as a product of $1+(\exp(r^2/L)-1)$ on a maximizing family, and bound the expansion by the sum over all edge-disjoint families with their coverage indicators. After taking expectation and using the joint edge bound, drop the disjointness constraint on the resulting nonnegative numerical products. This gives
$$
 \begin{aligned}
 \log\mathbb E e^{H/L}
 &\le 4L^2\sum_{r<L}(6p^{1/4})^r(e^{r^2/L}-1)\\
 &\le 4L\sum_{r\ge1}r^2(18p^{1/4})^r < .01 L .
 \end{aligned}
$$
The second bound uses $r^2/L<r$ and $e<3$. Markov's inequality proves the claim.

## 4. A test with very small angular energy

Use one distinct $x$ edge $e(u)$ at the base of each of the $N=L^2$ cubes. For two draws given the sums define
$$
 R(D,\widetilde D)=\frac1N\sum_u
    \frac{D_{e(u)}\cdot\widetilde D_{e(u)}}
         {\max(\eta^2,\,1-|S_{e(u)}|^2)} .
$$
Each term before the average lies in $[-1,1]$. On the large component all terms have the same sign and magnitude greater than $.95$. Therefore $|R|\ge .9\cdot.95-.1>.75$ except with probability at most $Ce^{-cL}$. Conditional on the data and the first draw, each contributing unit-sphere gradient of $R$ in the second draw has length at most $1/N$. This holds even near zero difference length.

By Markov's inequality, on all but $C'e^{-cL/2}$ of the data the conditional two-draw probability of $|R|<.75$ is at most $C'e^{-cL/2}$. Fix one first draw with second-draw failure probability at most twice this. Take a smooth odd function $\chi$ equal to $1$ for $s\ge.75$, with $|\chi|\le1$ and $|\chi'|\le4$, and use $\chi(R)$ on the second sample. Its conditional mean is zero and its variance is at least one minus the failure probability. Its gradient cost is at most $16/N$ times that probability. This proves (1), after renaming constants.

If one wants tests depending measurably on the data, use a measurable frame for each tangent sphere and a countable dense set of reference directions in that frame. The second moment and energy of the smooth test are continuous in the reference. Choose the first reference passing the two bounds with a doubled tolerance, or zero if none passes. Thus even an integrated inequality on all bounded odd tests cannot yield a coercivity of order $b/L$ on these data. In contrast, for [the restricted angular test](WILSON_EXCHANGE_STIFFNESS.md) the formula at **all** pairs must arise by subtracting one and the same observable.

