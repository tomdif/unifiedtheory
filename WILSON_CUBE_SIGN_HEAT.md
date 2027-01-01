# A sign on one slice and a heat bath test with fixed additive error

30 December 2026 (New York) · Conditional argument for review · [Pressure estimates](WILSON_CUBE_MEAN.md) · [Heat propagation](WILSON_HEAT_PROPAGATION.md) · [Earlier heat test](WILSON_UNPINNED_HEAT_TEST.md) · [Checks](data/wilson_cube_mean.json)

## 1. A finite range of sizes

Assume the common-coefficient rectangular extraction, Fisher, transfer and field hypotheses of [the size average argument](WILSON_CUBE_MEAN.md#1-a-bounded-test-across-physical-sizes). Continue to write $x=\log P$ and $L=\log 2$. Use a finite list $x_0<\cdots<x_N$ of log sizes with steps at most $.001$. At each $P_i=e^{x_i}$ use $s/k\to P_i$ with $s$ divisible by 12. Fix
$$
 \begin{aligned}
 A&\ge \max\left(1,\sup_{x_0-L\le x\le x_0}H(x)\right),
       &0<\eta&\le .001/A,\\
 15(.81)^j A&<.43,\qquad j\in\mathbb N,
       & x_N-x_0&\ge j(L+.001).
 \end{aligned}                                                       \tag{1}
$$
For example $j=17,28,39,50$ work respectively for $A=1,10,100,1000$. The starting bound is an input. If $P_0/4$ is above the reference, one may use $A=\max(1,16Q(x_0-L)+Q(x_0))$. Indeed $H(x)\le Q(x)\le P_0^4[q(P_0/4)-q(P_0)]$ on the initial interval by pressure monotonicity.

On each cube choose an even integer $g$ with $g/s\to\eta$. Let $X_a$ be the complete spatial cut at tick $a$ and put
$$
 S_g=\sup_{f=\pm1}
     \operatorname{Cov}\big(f(X_0),f(X_g)\big).
$$
The same sign is used on the two cuts. Allow any measurable gauge-invariant sign at each cutoff. Here is a sufficient condition on the **ordinary Wilson laws**.
$$
 \boxed{\quad \liminf_{\rm mesh} S_g\le .0003
                              \quad(0\le i\le N).\quad}            \tag{2}
$$
The supremum is taken before the lower limit. Under the cited assumptions this implies selected mass at least $.10904903/P_N$. It takes one lag, a fixed fraction of the period, on each cube in the range. The corresponding region of physical lengths can be very large and $\eta$ can be very small. A bound at a longer lag has no automatic implication for (2). No estimate of (2) on the weak-coupling trajectory is claimed.

## 2. A linear cost for the short separation

At a fixed mesh write $z(t)$ for the trace in Perron units and $Y(t)=\log z(t)$. The following uses the [short-lag Gram vectors](WILSON_SHORT_CUT_SIGNS.md#1-a-positive-kernel-inequality) together with the [tensor-power argument for opposite cuts](WILSON_CUT_COSINES.md#2-the-gram-vectors-of-a-positive-square-root).
$$
 \boxed{\displaystyle 1-\frac1{z(s)}
       \le\frac{\pi}{2} S_g+
                  \frac gs [2Y(s/2)-Y(s)].}                        \tag{3}
$$
Here $0<g\le s/2$ and $s-g$ is even. Let $K_t$ be the positive transfer kernel at $t$ in Perron units, $d(a)=K_{s-g}(a,a)$ and $b(a)=K_s(a,a)$. Write $z=z(s)$. The unit vector $K_{(s-g)/2}(a,\cdot)/\sqrt{d(a)}$ has pairwise inner product
$$
     R(a,b')=\frac{K_{s-g}(a,b')}{\sqrt{d(a)d(b')}}\in(0,1].
$$
The joint law $\nu$ has density $K_g K_{s-g}/z$ and the product $\nu_0$ has density $b\otimes b/z^2$ in the cut reference. Operator contraction gives $\mathbb E_\nu R^{-1}\le z(s-g)/z$ and $\mathbb E_{\nu_0}R\le 1/z$, using $b\le d$ for the second estimate.

For each real bounded centered reading its covariance at lag $g$ is a sum of squares with weights $q_i^g q_j^{s-g}/z\ge0$ in a real spectral basis. Sum over coordinates of tensor powers of the unit vector to obtain $\int R^m\,d(\nu-\nu_0)\ge0$ for every integer $m\ge1$. The bounded Hilbert-valued readings justify this by finite projections and dominated convergence. A common Gaussian hyperplane sign has expected product $2\arcsin(R)/\pi$. The series for $\arcsin(R)-R$ has nonnegative coefficients and converges absolutely at 1, so
$$
    \frac{\pi}{2}S_g
      \ge \int R\,d(\nu-\nu_0)
      \ge \frac{z(s)}{z(s-g)}-\frac{1}{z(s)} .
$$
The kernels act on gauge orbits, so these signs are admissible. The last inequality uses Jensen for the reciprocal. Now $1-z(s)/z(s-g)\le Y(s-g)-Y(s)\le (2g/s)(Y(s/2)-Y(s))$ by convexity. This gives (3). Passing to the common extraction and using (2) of the size average argument gives
$$
                 e(x_i)\le .00048+\eta Q(x_i)                      \tag{4}
$$
under (2), since $\pi/2<1.6$.

## 3. Why the starting bound does not have to grow

Suppose the fractional shift input fails at every listed size, so $U_{P_i}(2P_i/3)\ge .03880$. Use [the two estimates (3)](WILSON_CUBE_MEAN.md#2-what-failure-costs-at-a-single-size). At a listed point let $M_i=\sup_{[x_i-L,x_i]}H$. If $M_i\le A$, then
$$
 Q_i\le15 M_i,\qquad
 e_i\le \min(.016,\ .00048+.001 Q_i),\qquad
 Q_i\ge .57-151 e_i\ge .57-151(.00048+.001 Q_i).
$$
It follows that $Q_i\ge .43$ and
$$
 H_i\le9.17e_i+Q_i/160+e_i Q_i\le .042 Q_i.
$$
Indeed $9.17(.00048/.43+.001)+1/160+.016<.042$. For $0\le t\le h_i$ the [differential estimate](WILSON_CUBE_MEAN.md#3-keeping-track-of-a-preceding-interval) therefore gives
$$
 H(x_i+t)\le1.012(H_i+.011 Q_i)
         \le 15\cdot1.012(.042+.011) M_i < .81 M_i.                \tag{5}
$$
Here $M_i>0$ follows from $Q_i\ge.43$. First use (5) in order over the cells to obtain $M_i\le A$ everywhere including $i=N$. Then $H\le.81A$ on $[x_0,x_N]$. For every point of $[x_0+L+.001,x_N]$ the cell containing it has its entire preceding interval of length $L$ in $[x_0,x_N]$. Apply (5) again to bound the entropy there by $(.81)^2 A$. Iteration gives $H\le(.81)^j A$ from $x_0+(j-1)(L+.001)$ through $x_N$. This covers $[x_N-L,x_N]$. Hence $Q_N\le15(.81)^j A<.43$, contradicting the bound at the last sample. A strict success at some size now gives the [stated physical rate](WILSON_CUBE_MEAN.md#5-selecting-a-bounded-size-and-returning-to-the-field).

## 4. A consequence for ordinary block updates with no pinned links

This version uses the fine cube measure directly. Choose dimension $d=1$ for full slabs or $d=4$ for cubes, with the time coordinate first. Take $q$ equally spaced centers per chosen direction, $R=3^d-1$, $y=\eta q\ge64$. At each center take the region of link starting sites within circular maximum distance $.77 P/q$ in the chosen directions, unrestricted in the others, using the actual period in physical units. Take $q$ fixed during refinement at each size. Write
$$
     \mathcal E_q(f)=\sum_{\rm regions\ C}
          \mathbb E\operatorname{Var}(f\mid\text{all links off }C).
$$
A sufficient **open** test at each size is that the mesh lower limit of the following supremum be at most $1/4000$.
$$
 \boxed{\displaystyle
      \sup_{\substack{f\ {\rm real}\\ |f|\le1}}
         \left\{\operatorname{Var}(f)
           -\frac{\eta^2 q^2}{5120 R}\mathcal E_q(f)\right\}.}       \tag{6}
$$
Each region updates at rate one. The bound allows a quadratic cost in the number of regions along one direction, with a coefficient set by the starting entropy and the chosen lag. For $q$ proportional to $P$ this is a cost proportional to $P^2$ at fixed physical width. The minimum $q$ and the range of tested sizes in (1) are important qualifications.

**Proof.** Use the [projection propagation estimate (2)](WILSON_HEAT_PROPAGATION.md#1-only-the-norms-of-the-observations-enter). Let $D_C$ be one minus conditional expectation given the exterior, $K=\sum_C D_C$ and $S_t=\exp(-tK)$. The projections for regions separated by more than the plaquette diameter commute by conditional independence. Just as in [the unpinned calculation](WILSON_UNPINNED_HEAT_TEST.md#2-heat-estimates), the noncommuting neighbors number at most $R$ per region and have circular time distance at most one in center units. The active sets of two single-cut signs have time distance at least $y/2$ eventually, using $gq/s\to y$ and the two radii $.77$. Take
$$
             \theta=48/y,\qquad t=y^2/(512 R),\qquad C_*=t/10 .
$$
Then $\theta\le1$, $A_\theta\le4R\theta^2$, and the error upon inserting $S_t$ in the centered covariance is at most $4\exp(-\theta y/2+2R\theta^2 t)=4e^{-15}$.

For the rest, the semigroup preserves the unit ball in supremum norm by its Poisson expansion. If the supremum in (6) is $\delta$, then $V(u)=\operatorname{Var}(S_{u/2} f)$ satisfies $V'=-\mathcal E_q(S_{u/2} f)\le-(V-\delta)/C_*$ for the uncentered sign as starting reading. Thus $V(t)\le e^{-10}+\delta$. Use Cauchy on the two evolved readings after centering. Along a subsequence attaining the lower limit of (6) the limiting upper bound on $S_g$ is at most
$$
                4e^{-15}+e^{-10}+1/4000 < .0003.
$$
This proves (2). No assertion here controls the value of the supremum in (6) for the physical Wilson law.

The same argument permits just a spectral test on centered single-cut signs. In (6) one may instead bound the supremum of their **squared** projection norms on rates in $(0,5120R/y^2)$ by $1/4000$ in the same limiting sense. Include the two tested positions. Positivity of the finite Wilson density and coverage imply that only constants lie in the null space. Above the cutoff the inserted semigroup costs at most $e^{-10}$, and the remaining inner product is bounded by the product of the two projection norms.
