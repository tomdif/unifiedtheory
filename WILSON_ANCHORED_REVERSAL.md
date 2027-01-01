# A reversal anchored at one cut removes the thermal slope

27 December 2026 (New York) · Proof for review · [Two extra ticks](WILSON_BRIDGE_GRADIENT.md#2-the-two-reversals) · [Thermal tilt](WILSON_CLOCK_VARIANCE.md) · [Application](WILSON_CURVATURE_BARRIER.md)

## 1. Statement

On a fixed spatial box use the ordinary transfer, mesh assumptions and notation of [the clock calculation](WILSON_CLOCK_VARIANCE.md#1-thermal-notation-and-statement). At a physical time $t$ write $Y(t)$ for the limiting log trace in Perron units. Put
$$
      v(t)=t^2Y''(t),\qquad
      W(t)=Y(t/4)-Y(t)+\tfrac34 tY'(t)
              =\int_{t/4}^{t} (u-t/4)Y''(u)\,du .                  \tag{1}
$$
Both quantities annihilate constants and linear functions. Take $s$ fine ticks at time tending to $t$, with $16\mid s$, and choose any even $0\le u_s\le s/32$, $u_s/s\to r$. Use $\mu_l$ for the law of two cuts at lag $l$ of the ring of length $s$. My estimate is
$$
     \boxed{\displaystyle
      \limsup\|\mu_{s/4}-\mu_{s/4-u_s}\|_{\rm TV}
             \le r\{20\sqrt{W(t)}+\sqrt{v(t)}\}.}                 \tag{2}
$$
This uses no hypothesis about small covariances. It is uniform in the cut readings, which may change with the mesh. The reference trace bound at $t/128$ is required. We only take mesh limits at fixed physical geometry. The physical units can be rescaled, for example to measure $t$ in multiples of the spatial side.

The previous [lag estimate](WILSON_BRIDGE_GRADIENT.md) controls the speed by a square root of a **decrement**. Here the use of one anchor makes it possible to sum a symmetric collection of entropy costs. A separate one-period tilt estimate replaces the cost at the other end. In particular a very large almost affine piece of the free energy need not give a large speed.

## 2. One anchor and a shorter ring

Write $K_a$ for the kernel of $Q^a$ at this mesh, $z(a)=\operatorname{Tr} Q^a$, $Y_s(a)=\log z(a)$, and $p_\lambda=\lambda^s/z(s)$ for thermal probabilities on the positive eigenvalues with multiplicities. For a shorter period $s-2$ write $\mu_k^-$ for its two-cut law at lag $k$ on the same spatial lattice. If $k\le s/4$ and $|b|\le1$,
$$
    |\mu_k b-\mu_k^- b|\le
        \epsilon_s:=\frac{\operatorname{sd}_{p}(\lambda^{-2})}
                            {\mathbb E_p\lambda^{-2}},
                 \qquad s\epsilon_s\longrightarrow2\sqrt{v(t)}.   \tag{3}
$$
In fact one can insert the square root of the opposite covariance of the symmetrized $b$ on the right. To verify this, assume $b$ symmetric by the symmetry of both laws. Center it by $\mu_k b$ and form the kernel $A=(b-\mu_k b)K_k$ by pointwise multiplication. The change of expectation is
$$
    \frac{\sum_\lambda A_{\lambda\lambda}\lambda^{s-k}
                         (\lambda^{-2}-\mathbb E_p\lambda^{-2})}
                  {z(s)\mathbb E_p\lambda^{-2}} .
$$
The squared norm $\sum |A_{\lambda\lambda}|^2\lambda^{s-2k}/z(s)$ is bounded by the opposite covariance, at most one, by the [diagonal comparison](WILSON_LAG_VARIANCE.md#3-a-product-of-three-likelihood-comparisons). Cauchy–Schwarz gives (3). Though $\lambda^{-2}$ may be unbounded, its second moment uses only $z(s-4)$. For the limit use $X=-s\log\lambda$ and $s(e^{2X/s}-1)\to2X$. All fixed polynomial moments with a small exponential weight converge by the earlier trace bound and the common thermal series. This argument also gives $sY_s'(s)\to tY'(t)$ and $s[Y_s(s+4)-Y_s(s)]\to 4tY'(t)$.

Fix a lag $7s/32+2\le l\le s/4$. Use the even integers
$$
        i\in I=[5s/32,3s/16-2]\cap2\mathbb Z,\qquad
                     |I|\ge s/80
$$
for sufficiently large $s$. Let $a=l-i-2$, $b=s-l$ and $T=a+b=s-i-2$. For $|f|\le1$ put
$$
       V(x,y)=\frac{\int K_a(y,z)f(x,z)K_b(z,x)\,dz}{K_T(y,x)}.
$$
Use the joint law on the three cuts $x,y',y$ with density
$$
         \alpha_i=K_i(x,y')K_2(y',y)K_T(y,x)/z(s).
$$
Then $\mathbb E_{\alpha_i}V(x,y)=\mu_l f$, while $\mathbb E_{\alpha_i}V(x,y')=\mu_i V$. On the shorter ring $\mu_i^- V=\mu_{l-2}^- f$, including for non-symmetric $f$. By (3),
$$
  \left|(\mu_l-\mu_{l-2}) f-
              \mathbb E_{\alpha_i}\big[V(x,y)-V(x,y')\big]\right|
                                      \le 2\epsilon_s .            \tag{4}
$$
Only one endpoint is being moved. The two uses of (3) concern the extrapolation from the shorter ring.

## 3. The sum of the costs

Here we allow every even $s/8\le i\le s/2-2$ and still use $T=s-i-2$. The clockwise order is reversed in the last two cuts of the comparison law
$$
              \beta_i=K_{i+2}(x,y)K_2(y,y')K_{T+2}(y',x)/z(s+4).
$$
Put $F(k)=\mathbb E_{\mu_k}\log K_k$. By the [longer-ring calculation](WILSON_LONGER_RING.md), now using a step of two,
$$
   C_i=D_{\rm KL}(\alpha_i\Vert\beta_i)
      =F(i)-F(i+2)+F(T)-F(T+2)+Y_s(s+4)-Y_s(s)\ge0 .
$$
This identity uses the actual lag of each log kernel under $\alpha_i$. The two differences cover the first and second half of $[s/8,7s/8]$ exactly as $i$ ranges over the extended list. There are $3s/16$ terms. Using the [arc endpoint bound GBR1155](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_arc.md#1-a-decreasing-convex-function-of-arc-length) gives
$$
 \begin{aligned}
     \sum_{i\in I} C_i
      &\le F(s/8)-F(7s/8)+\tfrac{3s}{16}[Y_s(s+4)-Y_s(s)]\\
      &\le Y_s(s/4)-Y_s(s)+\tfrac{3s}{16}[Y_s(s+4)-Y_s(s)]
             \longrightarrow W(t).
 \end{aligned}                                                     \tag{5}
$$
It is important to keep the negative term in the second line.

Let $\alpha_i^*$ exchange $y,y'$ in $\alpha_i$. As in the corrected [root-distance argument](WILSON_BRIDGE_GRADIENT.md#2-the-two-reversals), $H(\alpha_i^*,\beta_i)\le C_B/s$ uniformly for $i\in I$, where $H$ denotes the $L^2$ distance of square roots and $B$ is a fixed upper bound on $Y_s(s/64)$. Increase the two long kernels by two ticks each, one tick at a time. After integrating out the third point, each squared distance uses the changing long kernel and the kernel at its complementary length. Both lengths are at least $s/8$ here. The same estimate holds after normalization. Thus
$$
 \left(\sum_{i\in I}H(\alpha_i,\alpha_i^*)^2\right)^{1/2}
       \le\left(\sum_{i\in I} C_i\right)^{1/2}
                                   +\sqrt{|I|}C_B/s.              \tag{6}
$$

## 4. The cost of observing a bounded function

Put $G_i=V(x,y)-V(x,y')$. Expose the original ring from $X_0=x$ in the forward direction, with final cut $x$ at $s$. The conditional expectation of $f(x,X_l)$ at step $i+2$ is $V(x,X_{i+2})$. At step $i$ it is the same formula with $a$ increased by two, evaluated at $X_i$. As in [the martingale estimate](WILSON_BRIDGE_GRADIENT.md#3-the-increments-telescope), orthogonality gives
$$
           \sum_{i\in I}\mathbb E_{\alpha_i} G_i^2
                                         \le1+C_B/s .              \tag{7}
$$
Indeed the increments $[i,i+2]$ have disjoint interiors. For the conditional mean error use the argument in §4 of that estimate with density $K_i(x,y')K_{v}(y',z)K_b(z,x)/z(s)$ at $v=a,a+1,a+2$. The original marginal is at $a+2$. The root norm difference from $a$ is $O_B(1/s)$ by the triangle inequality, so the cost per increment is $O_B(1/s^2)$. All three lengths are at least $s/32$.

Antisymmetry gives $|\mathbb E_{\alpha_i}G_i|\le H(\alpha_i,\alpha_i^*)\sqrt{\mathbb E_{\alpha_i}G_i^2}$. Average (4) over $I$ using (5)–(7) and Cauchy–Schwarz. Uniformly in $l,f$ we obtain
$$
       s|(\mu_l-\mu_{l-2})f|\le
                       80\sqrt{W(t)}+4\sqrt{v(t)}+o(1).
$$
Summing $u_s/2$ times and dividing by two for TV proves (2). If the last step does not have $l\ge7s/32+2$, shorten $u_s$ by at most two ticks and use the previous lag estimate (1) for the remaining ticks. In fact $u_s\le s/32$ already ensures the displayed range.

## 5. A consequence for local thermal variance

Take $D(t)$ as in [the clock estimate](WILSON_CLOCK_VARIANCE.md). Suppose $D(w)\le d\le10^{-12}$ on a dense subset of
$$
         |w/t-1|\le1/(4096\sqrt M),\qquad
            M=1+3\sup_{t/8\le x\le (1+1/4096)t}v(x).
$$
Then
$$
           \boxed{\displaystyle v(t)\le10^{13}d\, M.}             \tag{8}
$$
Indeed $W(w)\le(\log4)\sup v$ there by (1), and $v(w)\le\sup v$ on the same interval of the supremum. By (2), choosing even shifts of limiting fraction $1/(768\sqrt M)$ gives common mass strictly above $7/8$. [The balanced multipliers](WILSON_LAG_BALANCE.md#1-a-clipped-second-moment) and [thermal reweighting](WILSON_CLOCK_VARIANCE.md#2-a-family-of-clipped-moments) apply without changing the constants, since the fraction lies between $1/(1024\sqrt M)$ and $1/(512\sqrt M)$. Zero variance is allowed. One can replace $M$ by any larger number and require data only on the resulting shorter window. In particular this estimate does not require the mean energy or the log trace itself to be small.

No decay assumption on the individual transfer eigenvalues in spatial volume enters this calculation. The covariance hypothesis for (8) on the actual Wilson family is open.
