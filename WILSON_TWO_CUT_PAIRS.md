# One geometry of two cut pairs with a fixed threshold

27 December 2026 (New York) · Conditional proof for review · [Constant bounds](WILSON_CONSTANT_CUBE_BOUND.md) · [Cut comparisons](WILSON_SHORT_CUT_SIGNS.md)

## 1. The test

Use [the common-coefficient extraction and field hypotheses](WILSON_CONSTANT_CUBE_BOUND.md#1-tests) on ordinary periodic Wilson cubes with $s/D\to P$, $16\mid s$. Take $g$ even and $g/D\to P^{99/100}$. We work at sufficiently large sides that $g\le s/4$. One may instead round a smaller positive separation, for instance $P^{1/2}$ physical units. Call the successive cut pairs
$$
              A=(X_0,X_{s/2-g}),\qquad
              B=(X_{s/2},X_{s-g}).
$$
These are two copies of the same length arc separated at both ends by gaps of $g$ ticks. For an event $E$ on a pair, symmetric under interchange of the records and invariant under separate spatial gauges, put
$$
             d(E)=\Pr\{A\in E,\ B\in E\}-\Pr\{A\in E\}^2 .
$$
A sufficient **open Wilson estimate** for a positive selected physical mass is
$$
 \boxed{\displaystyle
          \liminf_{\rm mesh}\sup_E d(E)
                             \le 2.5\cdot10^{-19}}                  \tag{1}
$$
at every sufficiently large fixed physical side $P$ on a dense set. Use the stated uniform version if the reconstruction needs it. The number in (1) is independent of $P$. The covariance may be much larger on the other sizes. In particular convergence of the statistic to zero on the tested sizes would suffice, **with no rate specified**. This is a sufficient criterion under the rectangular spectral and field hypotheses. We have no proof of (1) for the refining Wilson laws.

Indeed the [finite comparisons (2)](WILSON_SHORT_CUT_SIGNS.md#2-extracting-both-tests-from-one-pair-of-arcs) and the passage between events and real readings give
$$
            D_{s/4}\le4\sup_E d(E),\qquad S_g\le 8\sup_E d(E).
$$
Thus (1) implies both [constant tests](WILSON_CONSTANT_CUBE_BOUND.md#1-tests). The first, through entropy transport, bounds the log trace by a power smaller than the one lost in the short separation. The second prevents the vacuum fraction from disappearing. The resulting [purity bound at a fixed size](WILSON_CONSTANT_CUBE_BOUND.md#3-from-a-fixed-vacuum-fraction-to-a-nearly-pure-state) gives a strictly positive physical rate.

## 2. The power need not be fixed in advance

In (1) one may use $g/D\to P^{1-\xi}$ with any $0<\xi<1$, replacing the right side by
$$
             \tfrac14\min\{10^{-18},10^{-14}\xi^2\}.
$$
Indeed the exponent $.0048$ in [the small power estimate](WILSON_CONSTANT_CUBE_BOUND.md#2-a-small-power-suffices) becomes at most $4.8\cdot10^6\cdot10^{-7}\xi=.48\xi$. Thus $(g/s)Y_P(P/2)$ still vanishes and all other numerical comparisons are unchanged.

A second choice approaches a fixed fraction more slowly. Fix $\xi>0$ and take $g/D\to P/(\log P)^\xi$. It suffices to have, on a dense set,
$$
           \liminf_{\rm mesh}\sup_E d(E)\le
                         \frac{10^{-15}\xi^2}{(\log P)^2}
$$
for all sufficiently large $P$. To check this use the continuous quarter-covariance envelope $4\cdot10^{-15}\xi^2/\theta^2$ in the [finite Gronwall bound](WILSON_EXACT_CUBE_CRITERION.md#2-bounding-the-entropy-along-the-diagonal), with $\theta=\log P$. The sum of the interval square roots is at most $C+\sqrt{4\cdot10^{-15}}\,\xi\log\theta$. Consequently $H(P)=O((\log P)^{.31\xi})$. This again gives $(g/s)Y_P(P/2)\to0$, and the quarter-covariance envelope is eventually below $10^{-18}$.

These estimates allow weaker asymptotic accuracy in exchange for smaller distances between the two pairs. A covariance estimate at separation exactly $P/4$ need not bound the statistic at the closer separations above.
