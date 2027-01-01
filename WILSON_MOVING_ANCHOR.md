# Two prescribed geometries without averaging the remote cut

27 December 2026 (New York) · Conditional proof for review · [Two fractions](WILSON_TWO_PREDICTION_FRACTIONS.md) · [Stopping at one cut](WILSON_RESIDUAL_LOCALIZATION.md)

## 1. A single remote location

Use the same original Wilson cubes, cuts $X_i$ at time $i\ell$, transfer and field assumptions as in [the two-fraction proof](WILSON_TWO_PREDICTION_FRACTIONS.md#1-two-open-estimates). Let $W_i$ be the complete spatial cut **opposite $X_i$**, a half-period away. For the ordinary integrated prediction-error deficit $e$ defined there it suffices to have
$$
 \boxed{\begin{aligned}
  \overline{\lim}\ e(1-\rho^2;X_0,X_1,X_2,X_3)&=0,\\
  \overline{\lim}\ e(c;X_0,X_2,X_3,W_2)&=0,
 \end{aligned}\qquad
  0<\rho<1/2,\quad
        r^4<c<1,\quad r=\frac{1-\sqrt{1-4\rho^2}}{2\rho}.}        \tag{1}
$$
Then the selected positive mass is at least $(-\log r)/\ell$. For example when $\rho=2/5$ it suffices to retain **more than $1/16$** in the second test. Its test $A$ can depend on $X_0,X_2,W_2$. The additional observation is $X_3$. The first test retains $21/25$ for $A$ depending on $X_0,X_1,X_3$ when $X_2$ is added. Both have uniform additive errors tending to zero in ordered limits. No estimate of these two suprema for the Wilson family is asserted here.

One can replace the half-period by a prescribed number of ticks **backwards** from $X_i$, at most a half-period and tending to infinity in physical units. This permits a remote cut considerably closer than the opposite one. Shift that location with $i$. The proof needs only that the fixed grid in the proof below can be placed after the pin, in the closed negative half when removed to the left.

## 2. A monotone quantity

Repeat the construction of $h$ in [§2 of the two-fraction proof](WILSON_TWO_PREDICTION_FRACTIONS.md#2-a-martingale-for-the-remaining-part), now without attaching a cut in the complement. The update operator on $f$ is unchanged. For a fixed index $i$ and a remote cut $W$ define
$$
        R_i(W)=
         \big\|h-\mathbb E[h\mid X_{-k-1},\ldots,X_i,W]\big\|_2^2.
$$
Take $k$ to infinity slowly enough that it is also small compared with the physical distance to the prescribed pin. By the stopped estimate,
$$
                  R_i(W)^{1/2}\le C_\rho r^i+o(1)
                                 \qquad(i\ge1\text{ fixed}).       \tag{2}
$$
In comparing the two consecutive reveal steps about index $i$, use the **same** pin $W_i$ throughout. The first and second bounds in (1) are available by ordinary time translation. The projection calculation there now gives
$$
         R_i(W_i)\ \ge\
                c R_{i-2}(W_i)+(1-c)R_{i+1}(W_i)-o(1).             \tag{3}
$$
In fact the two gains called $x,y$ there are the limits of $R_{i-2}(W_i)-R_i(W_i)$ and $R_i(W_i)-R_{i+1}(W_i)$. The inequality $(1-c)y\ge cx$ is (3). Use further subsequences if needed to take these bounded scalar limits.

The remote cuts for different $i$ are not the same. With $W_i$ after the grid in cyclic order, $W_{i-2}$ comes **before** $W_i$ in the complementary arc after the right end of the grid. Given $W_{i-2}$ and the grid through $i-2$, the point $W_i$ is on the other arc from all still unknown grid sites. The same is true of the right end of the grid even when the unobserved set is large. Conditional independence and projection contraction therefore give the exact comparison
$$
                       R_{i-2}(W_i)\ge R_{i-2}(W_{i-2}).            \tag{4}
$$
The direction in (4) favors the earlier index in (3). For the later index it would be unfavorable.

Discard the nonnegative last term in (3) and apply (4). On a common subsequence put $R_i=\lim R_i(W_i)$. Equations (2)–(4) give
$$
             R_i\ge c R_{i-2}\quad(i\in\mathbb Z),\qquad
             R_i\le C_\rho^2 r^{2i}\quad(i\ge1).
$$
For any fixed $i$, $c^jR_i\le R_{i+2j}\le C_\rho^2r^{2i+4j}$ for large $j$. Therefore $R_i=0$. No continuity of the full law under a change in the remote cut's time was used.

With $i=-L$, $L\ge1$, the predictor of $h$ from the revealed past and $W_{-L}$ is supported on the closed negative half for reflection at $-L\ell$, including the opposite plane in the half-period choice. Thus [the reflected difference argument](WILSON_TWO_PREDICTION_FRACTIONS.md#4-removing-the-past-by-reflection) applies without any averaging of the location, proving the claim.

## 3. Taking one favorable location

A useful further weakening is to take **one favorable location per mesh** in a prescribed range. For example require just
$$
       \overline{\lim}\ \min_{s/4\le a\le s/2}
             e(c;X_0,X_2,X_3,\text{cut at }2\ell D-a)=0 ,
$$
where $a$ is an integer number of ticks. Choose a minimizing $a$ once on each mesh before considering the indices $i$. Translation gives all the translated tests with the same error. Inequality (4) continues to hold. This relaxation does not allow a different location for each test function. The version with the smaller fraction in [the averaged result](WILSON_TWO_PREDICTION_FRACTIONS.md) retains both terms of (3) with a common anchor instead.
