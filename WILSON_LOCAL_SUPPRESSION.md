# From ordinary plaquette covariances to suppression of the thermal entropy

[Local clock test](WILSON_LOCAL_CLOCK.md) · [Conditional Gemini endpoint](WILSON_SWARM_819.md) · [Exact finite checks](scripts/wilson_local_suppression.py) · [Sharper single-link estimate](WILSON_LINK_INFLUENCE.md)

A small covariance between the total plaquette scores of **two ordinary opposite steps** controls the thermal entropy as the bare coupling increases. All clocks are integers. This replaces the modified three-layer laws in the local clock test with a coupling integral over ordinary homogeneous Wilson measures. The proof uses an entropy cap and a random increasing sequence of clocks. It bounds a Rényi entropy, including the contribution from nearly degenerate levels. Section 6 allows a variational subtraction using local changes of the spatial links.

Section 5 bounds the low-coupling part, including an application of the conditional Route C result to elongated boxes. The required high-coupling integral on the refining trajectory is open.

The [three-clock calculation](WILSON_THREE_CLOCK_SCORE.md) uses the same reflected scores on bounded-aspect spatial boxes and directly bounds a second difference instead of the entropy.

## 1. Ordinary observables and a sufficient estimate

Use [the geometry and physical hypotheses of the local clock test](WILSON_LOCAL_CLOCK.md#1-three-time-periods), with $s=n/2$ even, spatial volume $V=mn^3$, $m=m_j$ and $j\log(2j)/m_j\to0$. The bare coefficient on the reference is $b$. Write $\beta$ for a variable common coefficient of **all** plaquettes. At step $i$ let $M_i$ be the sum of the real parts of the $3V$ temporal plaquettes from $i$ to $i+1$, plus half the corresponding spatial sum on each of the two cuts. Thus $|M_i|\le6V$. On the ordinary periodic torus of even clock $q\ge4$ let
$$
 C_q(\beta)=\operatorname{Cov}_{q,\beta}(M_0,M_{q/2}),\qquad
 W_q(\beta)=q^5 C_q(\beta)/V .
$$
In particular $C_q/V$ is a spatial sum of connected two-point functions of bounded local plaquette combinations. We will have $C_q\ge0$ without a sign claim on individual pairs.

Fix $0<a<1$ and let $q_0$ be the least even integer at least $as$, taking $s$ large enough for $q_0\ge4$. Use even $q\in[q_0,s]$ throughout. Define
$$
 I=\int_{\beta_0}^b\sqrt{\max_q W_q(\beta)}\,d\beta,\quad
 x_q=\frac{2q^3}{q+2},\quad X=\sum_q x_q,\quad
 I_{\rm av}=\int_{\beta_0}^b\sqrt{\frac1X\sum_q x_q W_q(\beta)}\,d\beta .
$$
Use $\beta_0=0$ unconditionally or an initial coupling $0\le\beta_0\le b$ as in §5. For the ordered upper limits $\mathcal U$ of the local clock test, either estimate
$$
 \boxed{\quad
 \limsup_j j\,\mathcal U(I^2)\le\frac{6(1-a^3)}{53},
 \qquad\text{or}\qquad
 \limsup_j j\,\mathcal U(I_{\rm av}^2)\le\frac{3(1-a^3)}{106}
 \quad}                                                        \tag{1}
$$
suffices for the field conclusion there, using its strict exponent improvement at equality. The second version allows exceptional clock lengths. In particular failure of separation under the physical hypotheses would force **both** integrated signals above these thresholds in upper limit.

## 2. The entropy gradient at one integer clock

Use the symmetric positive semidefinite Wilson transfer $K=K_\beta$ with half spatial weights and temporal connectors integrated, using $e^{\beta\operatorname{Re}U_f}$ per face. Let $Z_q=\operatorname{Tr}K^q$. Its derivative insertion $K'$ is exactly $M_i$ on that step. Set
$$
 H_q=\frac{(q+2)\log Z_q-q\log Z_{q+2}}2,\qquad
 d_q=\log\frac{Z_q Z_{q+4}}{Z_{q+2}^2}.
$$
$H_q$ is the Rényi entropy of order $1+2/q$ of the probabilities proportional to $\lambda_i^q$ for the transfer eigenvalues $\lambda_i$. It satisfies
$$
 H_q\ge0,\qquad H_q-H_{q+2}=\frac{q+2}{2}d_q\ge0 .
$$
With $z_q=Z_q/\|K\|^q$, a slightly earlier clock bounds the [one-step energy test](WILSON_LOCAL_CLOCK.md#6-a-one-step-energy-test-on-the-ordinary-transfer). Indeed
$$
 H_q=\log z_q+\tfrac q2(\log z_q-\log z_{q+2}).
$$
The first difference at step one is at least the average over two steps. To account for this, write $y_q=\log z_q$ and $l_q=y_q-y_{q+1}$. The nonnegative $l_q$ decrease, and $H_q-q l_q=y_q-q(l_q-l_{q+1})/2$ need not be positive. We will use instead $q l_q\le H_{q-2}\,q/(q-2)$ for $q>2$, from $l_q\le(l_{q-2}+l_{q-1})/2$. Thus below one may stop the clock argument at $s-2$, with no change of limiting constants.

Let $r=q/2-1$, $\mu=\operatorname{Tr}(K'K^{q-1})/Z_q$ and $Q=K'-\mu K$. Centering at the ordinary mean gives
$$
 C_q=\frac{\operatorname{Tr}(Q K^r Q K^r)}{Z_q}
     =\|K^{r/2}QK^{r/2}/\sqrt{Z_q}\|_{\rm HS}^2 .
$$
Only this Hilbert space calculation uses fractional powers. There is no fractional clock in the measurements. Differentiate the two logs in $H_q$. The absolute difference of their respective step means is the absolute Hilbert–Schmidt inner product of the last normalized operator with
$$
 R=\sqrt{Z_q}\,K^{q/2+2}/Z_{q+2}-K^{q/2}/\sqrt{Z_q}.
$$
The second term pairs to zero. Since $\|R\|_{\rm HS}^2=e^{d_q}-1$, Cauchy–Schwarz gives
$$
 |H'_q|^2\le \frac{q^2(q+2)^2}{4}\,C_q\,(e^{d_q}-1).           \tag{2}
$$
Compact Wilson integration justifies the differentiations even at zero coupling. The trace identity only uses products of Hilbert–Schmidt kernels and bounded operators. In particular it needs no differentiation of individual eigenvalues.

## 3. A finite clock inequality

In this section sum over even $q$ from $q_0$ through $s_*$, where $s_*=s$ or $s-2$, using the corresponding $X,I,I_{\rm av}$. Reducing the upper endpoint decreases $I$ and increases $I_{\rm av}^2$ by at most the ratio of old to new $X$.

For any cap $M>0$ put $F_q=\min(H_q,M)$ and $B=\exp(2M/(q_0+2))$. Whenever $H_q<M$ we have $d_q\le2M/(q+2)$ and $H_q-H_{q+2}=F_q-F_{q+2}$. On the saturated set $F'_q=0$ almost everywhere. Using $e^{d_q}-1\le B d_q$ on the active set, (2) implies almost everywhere
$$
 |F'_q|^2\le \frac{BV W_q}{x_q}(F_q-F_{q+2}).                  \tag{3}
$$
At the last clock we can replace $F_{s_*+2}$ by zero, increasing the right hand side. This inequality controls the cost of increasing the coupling by the entropy decrease available on moving to a longer clock.

**Averaging in the clock.** Multiply the square root of (3) by $x_q$ and sum. Cauchy–Schwarz and telescoping use $\sum_q(F_q-F_{q+2})\le M$, giving
$$
 F_{s_*}(b)\le H_{q_0}(\beta_0)
                    +\sqrt{BVM/X}\ I_{\rm av}.                   \tag{4}
$$
For a sharp use of the cap in this bound, if the final entropy is at least $M$ the left side is exactly $M$.

**Following increasing clocks.** Let a process in coupling time start at $q_0$ and jump from $q$ to $q+2$ at rate $u(\beta)/x_q$, killing it after $s_*$. Give the cemetery state value zero. Write $\pi_q$ for its living probabilities. For $u>0$ the forward equation and (3) give
$$
 \frac{d}{d\beta}\sum_q \pi_q F_q
 =\sum_q \pi_q\left(F'_q-\frac{u}{x_q}(F_q-F_{q+2})\right)
 \le\frac{BV\max_q W_q}{4u}.                                  \tag{5}
$$
This is completion of the square in $\sqrt{(F_q-F_{q+2})/x_q}$. For $0<\delta<1$ allocate total process time $\int u=(1-\delta)X$ proportionally to $\sqrt{\max_q W_q}$. Where this is zero the derivative in (3) vanishes too, so take zero speed and zero contribution there. If $I=0$, use (3) directly.

In process time the lifetime is a sum of independent exponentials of means $x_q$. Its mean is $X$ and variance $\sum_q x_q^2$. Thus the survival probability is at least $p_*=1-\sum_q x_q^2/(\delta^2 X^2)$ by Chebyshev. On survival $F_q(b)\ge F_{s_*}(b)$. Integration of (5) yields
$$
 \boxed{\quad p_*F_{s_*}(b)\le H_{q_0}(\beta_0)+
                   \frac{BV}{4(1-\delta)X} I^2.\quad}           \tag{6}
$$
The process is only a proof device. It does not change the sampling law at any clock.

## 4. Limiting constants

Take $s_*=s-2$. With $a$ fixed, $X\sim (1-a^3)s^3/3$, $V=8ms^3$, and $\sum x_q^2/X^2=O_a(1/s)$. Choose $\delta=s^{-1/4}$. For fixed $j$ and any fixed cap, $p_*\to1$ and $B\to1$. Suppose the initial entropy tends to zero under refinement at each fixed $j$. From (6), taking ordered upper limits and then sending $M\to\infty$,
$$
 \mathcal U H_{s-2}(b)\le\frac{6m}{1-a^3}\mathcal U(I^2).
$$
For (4), if $0<M<\mathcal U H_{s-2}(b)$, pass along large values with $F_{s-2}=M$ to obtain $M\le\sqrt{24m M\,\mathcal U(I_{\rm av}^2)/(1-a^3)}$. This gives the alternative bound $24m\,\mathcal U(I_{\rm av}^2)/(1-a^3)$, also valid when the left side is zero. These arguments require no uniform entropy bound at earlier clocks or intermediate couplings. Now $E_j=s\log(z_s/z_{s+1})\le s H_{s-2}/(s-2)$ by §2. Both tests (1) give the threshold $36/53$ in [the ordinary one-step criterion](WILSON_LOCAL_CLOCK.md#6-a-one-step-energy-test-on-the-ordinary-transfer).

## 5. Suppression on the initial coupling interval

At $\beta_0=0$, $K$ is the constant kernel and $H_q=0$ exactly. The contribution to both integrals from any fixed interval $0\le\beta\le\beta_*<1/18$ vanishes without further inputs. To see this, resample individual links conditionally. Changing one neighbor in the same plaquette changes the log density before normalization by a function of oscillation at most $4\beta$ per shared face. Interpolate the log density. The derivative of each event probability is a covariance bounded by $\beta$ per face by the two range bounds. Thus the matrix of single-link total-variation influences has row sums at most $r=18\beta_*<1$, counting three neighbors on each of six faces.

Condition on the links of the opposite step and compare two boundary values. Couple the remaining heat-bath updates at a common uniformly random link by maximal coupling, starting both marginals in equilibrium. The disagreement probabilities are bounded by $r^d$ after taking long-time upper limits, where $d$ is graph distance to the conditioned links in the shared-face graph. Indeed $r^d$ is a supersolution with value one at the boundary, since every neighbor has distance at least $d-1$. The maximum positive excess over this bound contracts by a factor at most $1-(1-r)/N$ per update with $N$ free links. A shared-face edge changes the time coordinate of link bases by at most one. The links used by $M_0$ thus have distance at least $q/2-1$. On any one plaquette of $M_0$, a discrepancy requires one of four links to differ. The conditional mean of $M_0$ therefore has oscillation at most $48V r^{q/2-1}$. Multiplication by the bound on $M_{q/2}$ gives $C_q\le288V^2 r^{q/2-1}$. This controls the initial contribution to the integrals starting at zero. To start at $\beta_*$ one can equivalently apply (6) to the interval $[0,\beta_*]$ at target $q_0$ with clocks beginning around $q_0/2$, obtaining vanishing initial entropy.

There is also a useful **conditional** starting point from [the replayed Gemini Route C comparison](WILSON_SWARM_819.md#1-conditional-result). Use only its hypothesis and conclusion that for $0\le\beta\le0.819$, $t\ge140$, and all spatial sides between $5$ and $2t$, $\log z_t\le e^{-ct}$ for $c=0.104$. Here is how to avoid the aspect restriction on the actual elongated box.

Write $p$ for log partition per four-volume at this fixed finite coupling and $p_\infty$ for its bulk limit. In doubling the cube of side $t$, change one side at a time. Each pressure drop is
$$
 \frac{\log z_t-\tfrac12\log z_{2t}}{t V'}\le e^{-ct}/t^4
$$
for the current spectators of volume $V'\ge t^3$. They each have side $t$ or $2t$. Summing over dyadic cubes gives $p(t,t,t,t)-p_\infty\le(64/15)e^{-ct}/t^4$. Directional pressure monotonicity follows by subtracting the vacuum exponent in the chosen direction and using that $\log z_t$ is nonnegative decreasing. The infinite-time pressure at fixed spectators is at least $p_\infty$. Thus for $140\le t\le n$ on the actual box,
$$
 \log z_t\le (64/15)V e^{-ct}/t^3 .                             \tag{7}
$$
This gives $H_{q_0}(0.819)\le(q_0+2)\log z_{q_0}/2\to0$ at fixed $j$.

In fact the ordinary covariance itself is suppressed throughout that conditional range. In the trace formula of §2 replace $\mu$ by $\langle 0|K'|0\rangle/\|K\|$ for a unit Perron vector, increasing the squared norm by a nonnegative square. In Perron units this new insertion has zero vacuum entry and operator norm at most $12V$, since the pointwise kernel satisfies $|K'|\le6V K$. Expand in the transfer eigenbasis. Every remaining pair has at least one excited index, the other power in Perron units is at most one, and each squared row or column sum is at most $(12V)^2$. Hence
$$
 0\le C_q\le 2(12V)^2(z_{q/2-1}-1).
$$
By (7), $I$ and $I_{\rm av}$ restricted to this interval vanish exponentially in $s$ up to polynomial factors for each fixed $j$. No continuation of the Route C estimate to larger coefficients is assumed.

## 6. A variational subtraction by local link changes

There is freedom to reduce the covariance in (1) using only ordinary unmodified plaquette measurements and their derivatives. On one spatial cut take a smooth real vector field $Y$ and its skew operator $A=Y\cdot\nabla+\operatorname{div}(Y)/2$ with respect to product Haar. At fixed temporal connectors let $m(x,y)$ denote the real step sum used in $M_i$. Add the following observable on each marked step with the same coefficients on the opposite step:
$$
 L_Y=\beta(Y_x\cdot\nabla_x+Y_y\cdot\nabla_y)m(x,y)
             +\tfrac12[\operatorname{div}Y(x)+\operatorname{div}Y(y)] .
$$
A local choice is $Y=\nabla S$ in the round product metric for the spatial sum $S$ of real plaquette parts on a cut. Each component uses incident plaquettes only and $\operatorname{div}Y=-12S$ since the coordinate functions of a unit quaternion have Laplacian eigenvalue $-3$ and each plaquette uses four different links.

The kernel inserted by $L_Y$ is $[A,K]$. This follows by differentiating the two ends of $e^{\beta m}$ under the connector integral, using integration by parts at the input end. It is symmetric. For every integer $t\ge2$, $\operatorname{Tr}([A,K]K^{t-1})=0$. Indeed in the cyclic integral the sum of these insertions over all $t$ steps is the sum of total divergences in the cut variables. Each term has the same integral by cyclic symmetry. Thus the mean difference paired with $R$ in (2) is unchanged if $M$ is replaced by $M+L_Y$, and the reflected covariance still bounds its square. No derivative of the chosen control with respect to coupling is taken.

For a single control let $D_q=\operatorname{Cov}(M_0,L_{Y,q/2})$ and $G_q=\operatorname{Cov}(L_{Y,0},L_{Y,q/2})$. The reflected covariance form is positive semidefinite by the same square as in §2. Optimizing over multiples of $Y$ replaces $C_q$ by
$$
                 0\le C_q-D_q^2/G_q\le C_q ,                     \tag{8}
$$
with zero subtraction when $G_q=0$. The improvement is strict whenever $D_q\ne0$. One may minimize over any fixed finite family, equivalently taking an infimum over rational linear combinations for measurability. All choices in (1) may use these smaller quantities pointwise in $q,\beta$ since (2) holds separately for every control. This eliminates components of the score corresponding to a change of variables. It makes no claim that the remaining part is small enough at weak coupling.

The [finite checks](scripts/wilson_local_suppression.py) test the entropy identity, the score inequality and cap, the clock weights and constants. In 90 of 105 exact two-state checks a skew change of basis strictly reduces the reflected covariance and saturates (2). These are algebraic controls on the commutator calculation. They do not bound the weak-coupling covariance. In particular local Gaussian limits or a small fraction of low-energy plaquette variance alone would need a rate strong enough to offset the factor $q^5$ and the coupling integration in (1).
