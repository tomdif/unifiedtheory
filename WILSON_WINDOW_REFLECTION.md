# What a short window must transmit if the full thermal trace has low purity

[Signed Wilson windows](WILSON_MK_WINDOW.md) · [Arc entropy](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_arc.md) · [Replay](scripts/wilson_window_reflection.py) · [Record](data/wilson_window_reflection.json)

## 1. A stronger test on the same two ordinary rings

Use [the original Wilson law and log odds](WILSON_MK_WINDOW.md#1-the-test) on time rings of length $T=mw$, where $m\ge4$ is even and $w$ is even. Put the symmetric transfer $K$ in Perron units. Write
$$
 z(t)=\operatorname{Tr}K^t,\quad Y=\log z(T),\quad
 D_0=2Y-\log z(2T),\qquad \Delta=1-e^{-D_0}.
$$
On two independent rings read $(x_i,y_i)$ at $0,w$. The statistic is
$$
 L_0=\log\frac{K^w(x_1,y_1)K^w(x_2,y_2)}
                   {K^w(x_1,y_2)K^w(x_2,y_1)} .
$$
Define
$$
 \alpha=\frac{m/2-1}{m-1},\qquad
 C_m=\inf_{0\le t<1}
          \frac{\log(1+(m-1)(1-t^\alpha))}{1-t^2}.
$$
Then
$$
 \boxed{\quad \mathbb E L_0\ \ge\ 2Y+2C_m\Delta
                     \ \ge\ D_0+2C_m(1-e^{-D_0}).\quad}              \tag{1}
$$
This uses time reflection, the Markov property conditional on a single cut, and an entropy budget for the complete ring. The law of the two observed cuts is unchanged.

At spatial side $81920$, $T=40960$ and $0\le b\le5/2$, the [level-six Wilson estimate](WILSON_MK_WINDOW.md#4-the-sixth-open-kernel-on-the-original-samples) gives $|\mathbb E L_6|<0.012$. The following are **sufficient upper bounds** on the six signed means combined. Each row separately implies $D_0<0.065013$ and hence the [target for the original integral](WILSON_MK_INTERVAL.md#4-a-missing-comparison-involving-ordinary-integrals).

| $w$ | $m$ | Lower bound on $C_m$ | Sufficient upper bound on $\sum_{j=0}^5\mathbb E(L_j-L_{j+1})$ |
|---:|---:|---:|---:|
| 64 | 640 | 6.1065 | **0.821** |
| 128 | 320 | 5.3908 | 0.731 |
| 256 | 160 | 4.6692 | 0.640 |
| 512 | 80 | 3.9388 | 0.548 |
| 1024 | 40 | 3.1947 | 0.455 |
| 2048 | 20 | 2.4281 | 0.358 |

For instance at $w=64$, if $D_0\ge0.065013$ then $\mathbb E L_0>0.8337568$. The first row would give $\mathbb E L_0<0.833$. The previous sufficient ceiling for the six terms was $0.600$. **An upper bound on those terms through $b=5/2$ remains open.** A separate test in §5 only requires the symmetrized relative entropy of the two observed cuts against their product to be at most $1/2$ at $w=64$. Section 6 exhibits a gauge-invariant comparison kernel on the same cut space for which all projected means vanish but the test fails. That kernel has spatially nonlocal interactions.

## 2. The entropy paid by a full circuit

All densities below use product Haar at each spatial cut, with the appropriate powers of that reference for multiple cuts. Write $\mu(x)=K^T(x,x)/z(T)$, $f=\sqrt\mu$, $P=K^w$. Let $p$ be the joint density of $X=X_0$ and $Y_1=X_w$ on a single ring, with $X_t$ denoting the cut at tick $t$. Introduce two other densities
$$
  q(x,y)=\mu(x)\mu(y),\qquad W(x,y)=f(x)P(x,y)f(y).
$$
Here $W$ is a subprobability density since $\|P\|_{\rm op}=1$. For a positive density $v$ of mass at most one use $D(u\Vert v)=\int u\log(u/v)$ for a probability $u$. This is nonnegative by Jensen. Set
$$
 I=D(p\Vert q),\quad U=D(p\Vert W),\quad A=\mathbb E_p\log(W/q)=I-U .
$$
The cancellation of all one-end terms in $L_0$ gives
$$
          \tfrac12\mathbb E L_0=A+D(q\Vert W).                       \tag{2}
$$

Use the $m$ cuts at multiples of $w$ on this ring. Their joint density is the cyclic product of the $P$ kernels divided by $z(T)$. Hence its divergence from the product of its $m$ marginals is $mA-Y$. Reveal those cuts in order. Each new cut has mutual information $I$ with the preceding one. Given that preceding cut, the only additional previously revealed cut needed for prediction is the first, by the two remaining arcs of the ring. At the $k$-th step, $2\le k\le m-1$, the additional information is
$$
 I(X_{kw};X_0\mid X_{(k-1)w})=I(Y_1;X_{(m+1-k)w}\mid X).
$$
The equality follows by translating the origin. Thus, putting $S=\sum_{j=2}^{m-1}I(Y_1;X_{jw}\mid X)$, we have
$$
       mA-Y=(m-1)I+S,\qquad A-Y=(m-1)U+S .                          \tag{3}
$$
The second identity accounts for the return to the first cut. It is also consistent with the conditional arc identity [GBR1153](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_arc.md#1-a-decreasing-convex-function-of-arc-length).

## 3. Reflection through the midpoint of the longer arc

Take $Z=X_{(T+w)/2}$ on the arc from $Y_1$ back to $X$. With $X$ fixed the remaining process along the forward direction is a Markov bridge. Therefore each summand of $S$ for $2\le j\le m/2$ is at least $I(Y_1;Z\mid X)$ by data processing.

Reflection interchanges $X$ and $Y_1$ while fixing $Z$. The law of $Z$ conditional on either cut being $x$ has the same density $r_x$. Put
$$
   H(x,y)=\int\sqrt{r_x(z)r_y(z)}\,dz\in(0,1] .
$$
Given $X=x,Y_1=y$ let the law of $Z$ have density $r_{xy}$. Then
$$
 \tfrac12[D(r_{xy}\Vert r_x)+D(r_{xy}\Vert r_y)]
   =D\!\left(r_{xy}\ \middle\Vert\ \frac{\sqrt{r_xr_y}}{H(x,y)}\right)
                  -\log H(x,y)\ \ge-\log H(x,y).
$$
The two divergences have equal expectation by reflection. Consequently
$$
            S\ge(m/2-1)\mathbb E_p[-\log H].                         \tag{4}
$$

In contrast, the **product** mean of $1-H^2$ detects the full thermal deficit. Let $a=(T-w)/2$, $b'=(T+w)/2$ and write
$$
       M(x,z)=\sqrt{K^a(x,z)K^{b'}(x,z)/z(T)}
             = f(x)\sqrt{r_x(z)}.
$$
This symmetric pointwise square root of the two-cut density satisfies
$$
      M^2(x,y)=f(x)H(x,y)f(y)\ \le\ K^T(x,y)/z(T)
$$
where $M^2$ denotes operator composition. Indeed apply Cauchy–Schwarz in $z$ to the square roots of $K^a(x,z)K^{b'}(z,y)$ and $K^{b'}(x,z)K^a(z,y)$. Both integrals without square roots equal $K^T(x,y)$. Taking squared Hilbert–Schmidt norms gives
$$
                 \mathbb E_q H^2\le z(2T)/z(T)^2=1-\Delta .           \tag{5}
$$

## 4. Paying for the crossed endpoints

By (3)–(4) and Jensen,
$$
 \begin{split}
   A-Y &\ge (m-1)D(p\Vert W H^\alpha)\\
       &\ge -(m-1)\log\int W H^\alpha
        \ge (m-1)\left(1-\int W H^\alpha\right).
 \end{split}
$$
Here the multiplication by $H^\alpha$ is pointwise. Take the positive test $B=1+(m-1)(1-H^\alpha)$. Since $\int W\le1$,
$$
       \log\int WB\le \int WB-1\le(m-1)\left(1-\int WH^\alpha\right)
                         \le A-Y .
$$
The entropy inequality $D(q\Vert W)\ge\mathbb E_q\log B-\log\int WB$ follows by comparing $q$ with the normalized $WB$. Hence (2) gives
$$
       \tfrac12\mathbb E L_0\ge Y+\mathbb E_q\log B
                 \ge Y+C_m\mathbb E_q(1-H^2)\ge Y+C_m\Delta .
$$
This proves (1) since $z(2T)\ge1$. The coefficient uses the variation of the posterior under the actual nearest pair $p$ and under $q$ simultaneously. All logarithms in the test refer to the original fine transfer.

## 5. A direct criterion without the projected kernels

For $m=640$, still using the original law at separation $w$, write
$$
           J=D(p\Vert q)+D(q\Vert p).
$$
We have
$$
 \boxed{\displaystyle J\ \ge\ \frac{D_0}{2}+
                 \frac{15}{2}\Delta-\frac{10}{m}\sqrt\Delta .}       \tag{6}
$$
Thus at the geometry of §1, $J\le1/2$ for $w=64$ would itself imply $D_0<0.065013$. The right side exceeds $0.50067$ at that threshold and is increasing above it. The reverse divergence in $J$ is essential to this argument. This is a criterion without blocked actions, and an upper bound on $J$ for the whole coefficient interval remains open.

To prove it define
$$
   Q(x,y)=\frac{p(x,y)}{W(x,y)}
         =\frac{K^{T-w}(x,y)}{z(T)f(x)f(y)},\qquad
   G(x,y)=\frac{K^T(x,y)}{z(T)f(x)f(y)}.
$$
The pointwise estimate of §3 gives $H\le G$. Also $G\le1$ by Cauchy–Schwarz using two factors $K^{T/2}$ and the definition of $f$. Importantly
$$
        \mathbb E_q(1-G^2)=\Delta,\qquad
        \|Q-G\|_{L^2(q)}\le 2\sqrt{\Delta}/m .                      \tag{7}
$$
For the second claim let $1=\lambda_0\ge\lambda_1\ge\cdots\ge0$ be the eigenvalues of $P$, and $p_i=\lambda_i^m/z(T)$. The squared error is the squared Hilbert–Schmidt norm of $(P^{m-1}-P^m)/z(T)$, hence
$$
 \sum_{i\ge1}p_i\,\frac{\lambda_i^{m-2}(1-\lambda_i)^2}{z(T)}
       \le\frac4{m^2}(1-p_0)\le\frac4{m^2}\Delta .
$$
Indeed the scalar maximum occurs at $1-2/m$ and $\sum p_i^2=1-\Delta\le p_0$.

By (2), $J=\tfrac12\mathbb E L_0+U-\mathbb E_q\log Q$. In the last line of §4 retain $\mathbb E_q\log B$ before applying the coefficient estimate. Since $H\le G$ and
$$
   \log Q\le \log\max(G,1/5)+5|Q-G|,
$$
this yields
$$
       J\ge Y+
       \mathbb E_q\log\frac{1+(m-1)(1-G^\alpha)}{\max(G,1/5)}
                            -\frac{10}{m}\sqrt\Delta .
$$
For $m=640$ the log in this expression is at least $7.5(1-G^2)$. For $0\le G\le0.9$ the replay checks intervals of length $0.001$, evaluating the decreasing log at the right end and $7.5(1-G^2)$ at the left. For $G\ge0.9$ use $1-G^\alpha\ge\alpha(1-G)$ and $1-G^2\le2(1-G)$. Concavity of $\log(1+(m-1)\alpha x)$ between $0$ and $0.1$ then gives the coefficient $5\log(1+(m-1)\alpha/10)>7.5$. This proves (6) by (7).

## 6. A limitation of temporal reflection and individual coarse projections

Here is a non-Wilson comparison on the **same** spatial $SU(2)$ Haar cut space. It retains time reflection positivity, strict pointwise positivity, separate gauge invariance at both ends, spatial translations and the cubic group. It also has independent projected cuts in time at every single spacing $2^j$, $1\le j\le6$. This shows why a bound just on the last projected kernel, even strengthened to those projected laws, cannot supply the estimate in §1 by these symmetries alone.

First take a positive two-state symmetric matrix $R$ with eigenvalues $1,e^{-h/T}$ and positive unit Perron vector $(\sqrt p,\sqrt{1-p})$, $0<p<1$. Use $h>0$, $u=e^{-h}$, $\lambda=e^{-h/m}$ and $\rho=p(1-p)$. In counting measure the entries of $R^t$ are
$$
 \begin{pmatrix}
    p+(1-p)e^{-ht/T} & \sqrt\rho(1-e^{-ht/T})\\
    \sqrt\rho(1-e^{-ht/T}) & 1-p+pe^{-ht/T}
 \end{pmatrix}.
$$
For the two-state ring the exact values are
$$
\begin{split}
 D_0&=2\log(1+u)-\log(1+u^2),\qquad \Delta=2u/(1+u)^2,\\
 \mathbb E L_0
   &=2\left[\frac{u}{(1+u)^2}
        +\rho\left(\frac{1-u}{1+u}\right)^2
        -\frac{\rho(1-\lambda)(1-u/\lambda)}{1+u}\right]
            \log\left(1+\frac{\lambda}{\rho(1-\lambda)^2}\right).
\end{split}                                                         \tag{8}
$$
The bracket is the product of the two marginal state probabilities minus the joint probability of the ordered pair $(+,-)$. The logarithm is taken on the ratio of the product of the two diagonal entries of $R^w$ to the square of its off-diagonal entry, by its determinant $\lambda$. Formula (2) gives (8). At $m=640$, $h=3.39$, $\rho=0.0023$, this gives
$$
                 D_0>0.06517,\qquad 1.110<\mathbb E L_0<1.112 .
$$

To put these states on a cut, let $F$ be the cumulative distribution function of the half trace of a Haar $SU(2)$ variable. It is continuous and strictly increasing on $[-1,1]$ by the Haar density $2\sqrt{1-t^2}/\pi$ there. For each straight periodic coordinate line $\ell$ in all three directions let $\tau_\ell$ be the half trace of the ordered holonomy around it. Set
$$
       R_*(x)=\sum_\ell F(\tau_\ell)\pmod1,\qquad
       s(x)=\operatorname{sgn}\cos(2\pi R_*(x)).
$$
The value on cosine zero is immaterial. The line products use disjoint links and are independent Haar under the reference. The summands are thus independent uniform variables on the circle. The cut reading is gauge invariant and invariant under cubic symmetries, since changing the starting point conjugates a product and reversing direction inverts it. For each fixed origin and $j\ge1$ in the range above, the projection $\pi_j$ uses only lines whose two transverse coordinates lie in the chosen residue classes. At least one complete line is unused. Its summand remains uniform and independent even when all links off this line are known. Thus $R_*$ is uniform and $s$ is balanced even conditionally on $\pi_j x$.

Use the one-step kernel $2 R_{s(x),s(y)}$ on Haar cuts. On the normalized indicators of the two signs its matrix is $R$ and it vanishes on their orthogonal complement. This is a positive semidefinite transfer with strictly positive kernel. On any ring, conditional on the sequence of signs, the cuts are independent samples of Haar given the respective signs. The projected cuts for any single such projection are consequently independent product Haar in time. In particular for **any** of the fixed projected open kernels of [the signed test](WILSON_MK_WINDOW.md#3-six-changes-of-open-kernel-with-fixed-sampling-law), $\mathbb E L_j=0$ for every $1\le j\le6$. This only uses the separate projection at that spacing. It does not assert independence given the collection of all offsets. At level zero use the actual comparison transfer for $L_0$. Its powers have factors of two which cancel from the ratio, so (8) holds exactly.

One can have a continuous kernel with the same strict inequalities. Set $s_c(x)=\tanh(c\cos(2\pi R_*(x)))$, $q_\pm(x)=(1\pm s_c(x))/2$ and use $2\sum_{i,j=\pm}q_i(x)R_{ij}q_j(y)$. The cosine is independent of the representative modulo one. This preserves operator positivity and the stated symmetries. The projected cuts remain exactly independent product Haar because each single projection is independent of $R_*$ under Haar, and the ring weight depends only on the sequence of $R_*$ values. At fixed geometry the kernels converge almost everywhere as $c\to\infty$ and stay between twice the smallest and twice the largest entry of $R$. The finite-time densities and log ratios therefore converge by dominated convergence. This comparison lacks the spatial locality and isotropic plaquette action of the original Wilson law.

The growth of (1) with $m$ is sharp at leading order for this class of transfers. Indeed $C_m\le\log m$ by $t=0$. For $t\le1-1/\log m$, use $1-t^\alpha\ge\alpha(1-t)$ to obtain a lower bound $\log(1+(m-1)\alpha/\log m)$. For $t>1-1/\log m$ also use $1-t^2\le2(1-t)$ and the decrease of $\log(1+ax)/x$ in $x>0$ for $a>0$. The lower bound there is at least the preceding one times $(\log m)/2$. Hence $C_m/\log m\to1$. Fix $h>0$ in (8) and take $\rho=1/\log m$ for sufficiently large even $m$. The bracket tends to $\Delta/2$ and the logarithm is $2\log m+o(\log m)$. Therefore
$$
                  \frac{\mathbb E L_0}{2\Delta\log m}\longrightarrow 1 .
$$

## 7. Scalar verification

For a proposed lower bound $c$ on $C_m$, put $x=t^\alpha$, $p_*=2/\alpha$. It suffices to check
$$
       F(x)=\log(m-(m-1)x)-c(1-x^{p_*})\ge0 \qquad(0\le x\le1).
$$
The derivative has the sign of $c p_* x^{p_*-1}(m-(m-1)x)-(m-1)$, which increases up to $(p_*-1)m/(p_*(m-1))$ and decreases thereafter. For each row this sign is negative at both endpoints and positive at the peak. Thus the minimum occurs at the first critical point or at $1$, where $F(1)=0$. The [script](scripts/wilson_window_reflection.py) bisects the increasing part 28 times with Arb and bounds both terms from below over the enclosing interval. It checks the sufficient ceilings and evaluates the two-state example directly, including the entropy identity with 638 conditional terms and both midpoint inequalities. Run `python3 -B scripts/wilson_window_reflection.py` or add `--bits 256` to reproduce the [record](data/wilson_window_reflection.json).

These checks do not evaluate the first six means on Wilson samples. Uniform control of those means would require additional information about the fine action. Even a proof at the fixed side and coefficient interval here would leave the growing-coupling and continuum questions open.
