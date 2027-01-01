# Spatial diffusion of one sum of Wilson shift readings

31 December 2026 · Proof for review · [Resampling and notation](WILSON_SHIFT_RELAXATION.md) · [Half-shift passage](WILSON_ONE_SHIFT.md#1-result-and-quantifiers) · [Checks](scripts/check_wilson_shift_spectral.py) · [Record](data/wilson_shift_spectral.json)

## 1. A test on the ordinary cube

Use the periodic four-dimensional $SU(2)$ Wilson law at its actual coefficient $\beta>0$, with all sectors, side $L=PD=2n\ge8$, and $D$ ticks per physical unit. As in [the ordinary resampling test](WILSON_SHIFT_RELAXATION.md#1-a-single-observable-and-the-physical-rate) use the transfer $Q$, the spatial shift $H$ by half a period, and
$$
 W_i=\frac{Q^i(X_i,X_0)-Q^i(X_i,H X_0)}
           {Q^i(X_i,X_0)+Q^i(X_i,H X_0)},\qquad
 v_i=\mathbb E_0 W_i^2,\qquad 1\le i\le n .
$$
Write $c_1=c_n=1/2$, $c_i=1$ otherwise, and put
$$
 F=\sum_{i=1}^n c_i W_i/\sqrt{v_i},
 \qquad F_-=\sum_{i=1}^n (-1)^i c_i W_i/\sqrt{v_i}.
$$
Use zero at a zero denominator. In the ordinary periodic law let $A_t=\nabla_t^*\nabla_t$ be the **positive**, unscaled generator varying only the spatial links of slice $t$, in the unit quaternion metric. Use the sum
$$
         A=\sum_{t=1}^{L-1} A_t,\qquad
         r=\frac{\langle F,A(A+4\beta)^{-1} F\rangle}{\|F\|_2^2}.
$$
The inner products and norms are ordinary unless marked otherwise. All temporal links and the anchor $X_0$ are frozen. The spectral calculus acts directly on the ordinary law, including the full kernel at zero. Use $r=0$ for $F=0$.

Under the [one-shift extraction and reconstruction hypotheses](WILSON_ONE_SHIFT.md#1-result-and-quantifiers), including the selected passage there, the physical mass satisfies
$$
 \boxed{\displaystyle m_{\rm phys}\ \ge\
             \limsup_P\limsup_D 2D\sqrt r .}                         \tag{1}
$$
Both limits use retained indices. For example, a fraction $\alpha>0$ of the **uncentered** spectral weight of $F$ on $D^2 A/\beta\ge\lambda>0$ on cofinal cubes suffices for mass $\sqrt{\alpha\lambda}$. More generally one may use the square root of the ordered upper limit of any fixed bounded truncation of the first spectral moment of $D^2 A/\beta$ on this vector, normalized by $\|F\|_2^2$. Indeed for fixed $K>0$ the multiplier of $4D^2r$ at scaled frequency $x$ is $x/(1+x/(4D^2))\ge\min(x,K)/(1+K/(4D^2))$.

One equivalent way to test escape from arbitrarily low scaled frequencies uses a stationary pair $U,U_h$ from the diffusion with semigroup $e^{-hA}$. This leaves the temporal array and anchor unchanged. For each fixed $t>0$,
$$
 m_{\rm phys}^2\ \ge\ \limsup_P\limsup_D
     \frac{\mathbb E_0 |F(U)-F(U_{tD^2/\beta})|^2}{2t\,\|F\|_2^2}.
$$
Indeed the multiplier is $(1-e^{-tx})/t\le\min(x,1/t)$. A fraction $\alpha$ at $x\ge\lambda$ gives at least $\alpha(1-e^{-t\lambda})/t$ in this test. Conversely a strictly positive cofinal lower bound on the quotient implies a positive fraction above some fixed $\lambda>0$ by bounding the multiplier by $\lambda$ below the threshold and $1/t$ above it. This last equivalence concerns the fixed-time test and a positive fraction. The bound in (1) can also detect small fractions at increasing frequencies.

If the mass vanishes, for every fixed $\lambda>0$ this spectral fraction must vanish in ordered upper limit. An estimate of **positive** weight remains open. The advantage over the [single-slice gradient criterion](WILSON_SHIFT_RELAXATION.md#9-an-alternative-that-uses-all-spatial-derivatives) is that one does not have to bound a second derivative of the slab score. The scale here is $\beta/D^2$ on a coherent sum over time. No short trace estimate or pressure hypothesis enters the finite argument. No unconditional mass gap is deduced.

## 2. A mixed derivative estimate

For real coefficients $\phi_t$ put $A_\phi=\sum_t\phi_t A_t$. At fixed lattice these compact conditional diffusions are defined by closing the forms on smooth functions. All identities below hold first on smooth functions. The resolvent used below preserves smoothness by elliptic regularity on the product of the moving link groups, with the remaining coordinates as smooth parameters. Equivalently one can work fiberwise at each fixed set of frozen links.

For distinct active times $t,u$ integration by parts gives
$$
 \langle A_t h,A_u h\rangle
  =\mathbb E_0\|\nabla_u\nabla_t h\|_{\rm HS}^2
     -\mathbb E_0\langle\nabla_t h,(\nabla_t\nabla_u \log p_0)\nabla_u h\rangle ,
$$
where $p_0$ is the density against product Haar. Indeed the frame derivatives on disjoint links commute and differentiating the drift gives the second term. The mixed log density derivative vanishes unless the times are neighbors. For neighbors, at fixed time links each temporal plaquette has half-trace $x_e\cdot O_e y_e$ for an orthogonal matrix $O_e$, with the two spatial links in matching slots. The full mixed derivative has operator norm at most $\beta$ by the tangent projections. In particular, writing $E_t=\|\nabla_t h\|_2^2$,
$$
 \begin{aligned}
 \|A_\phi h\|_2^2-\langle A_{\phi^2}h,Ah\rangle
 &=-\sum_{t<u}(\phi_t-\phi_u)^2\langle A_t h,A_u h\rangle\\
 &\le\beta\sum_{t=1}^{L-2}(\phi_t-\phi_{t+1})^2\sqrt{E_tE_{t+1}}.   \tag{2}
 \end{aligned}
$$
The action within a spatial slice can be arbitrary in this calculation. Taking $\phi_t=(-1)^t$ gives $\|A_\phi h\|_2^2\le\|Ah\|_2^2+4\beta\langle h,Ah\rangle$. Since only the $i$-th moving slice differentiates $W_i$,
$$
        \langle F,Ah\rangle=\langle F_-,A_\phi h\rangle .
$$
Choose $h=(A+4\beta)^{-1} F$. Cauchy–Schwarz and cancellation give
$$
      \boxed{\displaystyle
       \langle F,A(A+4\beta)^{-1} F\rangle\le \|F_-\|_2^2 .}           \tag{3}
$$
The frozen anchor is essential in this identity.

### Individual strips

There is a second application to the conditional redraw with spacing $d$ in [the ordinary mass test (15)](WILSON_SHIFT_RELAXATION.md#removing-the-constant-loss-in-the-physical-limit). For $d\le i\le n-d$ use
$$
 \theta_t=\tfrac\pi2\min(1,|t-i|/d),\qquad
 \phi_t=\cos\theta_t,\quad\psi_t=\sin\theta_t,\quad
 \lambda_d=2\beta(1-\cos(\pi/(2d))).
$$
Adding (2) for the two profiles gives $\|A_\phi h\|_2^2+\|A_\psi h\|_2^2\le\|Ah\|_2^2+\lambda_d\langle h,Ah\rangle$. Now $\langle W_i,Ah\rangle=\langle W_i,A_\phi h\rangle$, and $A_\phi h$ has conditional mean zero given everything except the spatial links at $|t-i|<d$. Subtract this exterior's prediction of $W_i$ before Cauchy–Schwarz with $h=(A+\lambda_d)^{-1}W_i$. Consequently for this redraw, or the whole strip including its interior time links,
$$
 q_i\ \ge\ \frac{\langle W_i,A(A+\lambda_d)^{-1}W_i\rangle}{v_i}.
                                                                    \tag{4}
$$
At $d=1$ one can reduce $\lambda_1$ to $\sqrt2\beta$. Indeed the sum of the only two neighboring products is at most $\sqrt{2E_i(E_{i-1}+E_{i+1})}$, with inactive energies taken as zero. At $d=D$ one has $\lambda_D\le\pi^2\beta/(4D^2)$. The single-sum estimate (1) will use (3), independently of (4).

## 3. The two norms under ordinary closing

Use the [auxiliary law of the two signs](WILSON_SHIFT_RELAXATION.md#2-an-auxiliary-random-closing), with expectation $\mathbb E$, sign variables $\sigma,\tau$, and
$$
 \rho=(1-\chi)/(1+\chi),\quad p=1+\rho,\quad R=-\log\rho,\quad
 \xi_i=\mathbb E W_i^2,\quad s_i=-\log\xi_i .
$$
Here $\chi$ is the ordinary half-shift partition ratio. Use $s_i$ only for $\rho>0$. If $\rho=0$, the odd part of the positive transfer has zero $L$-th trace and therefore vanishes, so $F=0$ and the deficit is already zero. Otherwise $0\le s_1\le\cdots\le s_n=R$. Set
$$
      g_i=W_i/\sqrt{\xi_i},\quad M_i=p v_i/\xi_i,\quad
      m_i=M_i^{-1/2},\quad \delta(s)=e^{-(R-s)/2}.
$$
Write $\|\cdot\|_{\rm aux}$ for the auxiliary norm. The reverse martingale identity $\mathbb E[W_i\mid\text{tail from }j]=W_j$ for $i\le j$ gives
$$
     \mathbb E g_i g_j=K(s_i,s_j),\qquad K(s,t)=e^{-|s-t|/2}.
$$
The [ordinary closing calculation (6)](WILSON_SHIFT_RELAXATION.md#3-returning-to-the-ordinary-periodic-cube) gives
$$
 \begin{aligned}
 p\mathbb E_0 W_i W_j&=\xi_j+\mathbb E W_i^2 W_j W_n
               && (i\le j),\\
    1-\min(1/8,\delta(s_j))
       &\le p\,\mathbb E_0 W_i W_j/\xi_j\le 1+\delta(s_j).
 \end{aligned}                                                      \tag{5}
$$
The additional $\delta(s_j)$ estimate is Cauchy–Schwarz and $|W_i|\le1$. The diagonal gives $7/8\le M_i\le2$, so the map $M\mapsto M^{-1/2}$ has derivative of magnitude below one in this range.

### The ordinary normalizations have bounded total variation

Put $b_i=\mathbb E W_i^3 W_n$. Then $M_i=1+b_i/\xi_i$. Write $\Delta_i=W_i-W_{i+1}$. Subtraction of the linear term in the difference of the cubes by the reverse martingale property gives
$$
 |b_i-b_{i+1}|=|\mathbb E W_n (W_i+2W_{i+1})\Delta_i^2|
                    \le 3\mathbb E |W_n|\Delta_i^2 .
$$
Since $\sum_{i<n}\mathbb E W_n^2\Delta_i^2\le\rho$ by weighted orthogonality and
$\sum_{i<n}\rho(\xi_i-\xi_{i+1})/\xi_i^2\le1$ by telescoping reciprocals, Cauchy–Schwarz gives $\sum_{i<n}|b_i-b_{i+1}|/\xi_i\le3$. The denominator change costs at most
$$
 \sum_{i<n}|b_{i+1}|(\xi_{i+1}^{-1}-\xi_i^{-1})
  \le \sum_{i<n}\delta(s_{i+1})(1-\xi_{i+1}/\xi_i)
  \le 2\sum_{i<n}(\delta(s_{i+1})-\delta(s_i))\le2.
$$
Consequently
$$
    \sum_{i<n}|m_i-m_{i+1}|\le5,\qquad |m_i-1|\le\delta(s_i).       \tag{6}
$$

### The alternating sum

For arbitrary real $a_i$,
$$
 \left\|\sum_{i<n}a_i(g_i-g_{i+1})\right\|_{\rm aux}^2
                    \le\sum_{i<n} a_i^2(s_{i+1}-s_i).              \tag{7}
$$
Indeed take the step function $a(s)=a_i$ on $[s_i,s_{i+1})$ and zero elsewhere. The exact square is $\int a^2-\tfrac14\iint a(s)a(t)K(s,t)\,ds\,dt$. This follows by integrating $\partial_s\partial_t K=\delta_{s=t}-K/4$ over each pair of intervals, or directly by differencing the four corner values. The double integral is nonnegative, since
$$
 K(s,t)=\int_{-\infty}^{\min(s,t)}e^{-(s-u)/2}e^{-(t-u)/2}\,du .
$$
Intervals of length zero have identical $g_i,g_{i+1}$ in auxiliary $L^2$.

Let $B=\sum_i(-1)^ic_i g_i$. By the endpoint weights this is $\tfrac12\sum_{i<n}(-1)^i(g_i-g_{i+1})$, so $\|B\|_{\rm aux}\le\sqrt R/2$. Returning to the ordinary measure,
$$
 p\mathbb E_0 B^2=\mathbb E[(1+\sigma W_n)B^2].
$$
Indeed agreement of signs restores the ordinary law up to common reversal, and the conditional mean of $\tau$ at the midpoint is $W_n$. For every $j$, the partial sums $\sum_{i\le j}(-1)^i c_i/\sqrt{\xi_i}$ have magnitude at most $1/\sqrt\rho$. Before the final term use nondecreasing magnitudes and the alternating signs. The last half term has the opposite sign to the preceding partial sum, or the latter vanishes. Expand $B$ into the $\Delta_j$ and terminal $W_n$, with these partial sums as coefficients. The expansion is orthogonal also under the weight $W_n^2$, whence
$$
     \mathbb E W_n^2 B^2\le \rho^{-1}\mathbb E W_n^2 W_1^2\le1.
$$
It follows that $\sqrt p\|B\|_2\le\sqrt R/2+1$.

For $h_i=m_i-1$ the remaining term $\sum_i(-1)^i c_i h_i g_i$ is the half alternating sum of $h_i g_i-h_{i+1}g_{i+1}$. The contribution from $h_i(g_i-g_{i+1})$ costs at most $1/2$ in auxiliary norm by (7) and $\sum h_i^2(s_{i+1}-s_i)\le\int_0^R\delta(s)^2 ds\le1$. The increment of $h_i$ costs at most $5/2$ by (6). Returning this term to ordinary norm times $\sqrt p$ costs a factor at most $\sqrt2$ by agreement. Since $W_i/\sqrt{v_i}=\sqrt p\,m_i g_i$,
$$
                   \|F_-\|_2\le\sqrt R/2+1+3\sqrt2 .               \tag{8}
$$

### The positive sum

Set $a(s)=(1-\min(1/8,\delta(s)))/\sqrt{1+\delta(s)}$. From (5) and the diagonal upper bounds,
$$
 \mathbb E_0\,\frac{W_i W_j}{\sqrt{v_i v_j}}\ \ge\
                 a(s_i)a(s_j)K(s_i,s_j).
$$
For $u=1/a$ one has
$$
 \left(\sum_i c_i\right)^2
 \le \left(\sum_{i,j}c_i c_j a(s_i)a(s_j)K(s_i,s_j)\right)
       \left[\frac{u(0)^2+u(R)^2}{2}
              +\int_0^R \left(u'(s)^2+\tfrac14 u(s)^2\right)ds\right].
$$
To see it, use the bracket as the squared norm of an absolutely continuous function on $[0,R]$ with square-integrable derivative. Its inner product against $K(\cdot,t)$ returns its value at $t$ by integration by parts, including at the two ends. Pair $u$ with $\sum c_i a(s_i) K(\cdot,s_i)$ and use Cauchy–Schwarz. The single-point case follows directly. Here $u\le2$, $u^2-1\le4\delta$, $|u'|\le(3/2)\delta$ almost everywhere by differentiation, and the integrals of $\delta,\delta^2$ are at most two and one. Thus
$$
                 \|F\|_2^2\ge\frac{(n-1)^2}{9+R/4}.                \tag{9}
$$

Combining (3), (8), (9) yields the finite inequality
$$
           2D\sqrt r\ \le\
   \frac{2D}{n-1}\,(\sqrt R/2+1+3\sqrt2)\sqrt{9+R/4}.                \tag{10}
$$
If a physical mass below a fixed $m>0$ survives, the [necessary shift profile](WILSON_ONE_SHIFT.md#1-result-and-quantifiers) gives $1-\chi>e^{-mP}$ eventually in the retained ordered limits. Thus $R<mP+\log2$, and the upper limit of (10) is at most $m$. This proves (1) by decreasing $m$. The proof also gives the same lower bound with $2D\|F_-\|_2/\|F\|_2$ in place of $2D\sqrt r$, by skipping (3).

## 4. An alternative with no kernel component

One can use a different family of tests and move **all** the spatial links. Write $A^{\rm all}=\sum_{t=0}^{L-1}A_t$. The identity (2) now includes the bond across the period. The kernel consists of functions of the temporal links alone, by connectivity and strict positivity on each conditional product of spatial links.

For $SU(2)$, every gauge-invariant reading odd under a time reflection has conditional mean zero given **all temporal links**. To see this, call the original temporal array $T$ and its reflection $T'$, with the link orientations reversed. At each spatial vertex the product around the time circle for $T'$ is conjugate to the inverse product for $T$. An $SU(2)$ element is conjugate to its inverse, by a quaternion rotation reversing the imaginary part. Choose a vertex gauge at time zero intertwining the two products. Recursing by $g_{t+1}=T_t^{-1} g_t T'_t$ gives a periodic gauge restoring each time link. At fixed $T$, reflection followed by this gauge is a measure-preserving map of the conditional spatial law. It negates the reading. This proves the assertion, also for almost-everywhere versions by conditional integration. No claim of this kind is made for the $F$ of §1.

Use the [odd event differences and two moving cuts](WILSON_RADIAL_OBSERVATION.md#7-testing-only-the-direction-of-time). Specifically put a gauge-invariant real reading $J=\mathbf1_E-\tau_1\mathbf1_E$ in a fixed physical box with times $[-w,0]$, odd under reflection about its center as there. For $0\le j\le M=kD$ use
$$
 f_j=\mathbb E_0[J\mid X_{-wD-j},X_j],\quad
 v'_j=\mathbb E_0 f_j^2,\qquad
 F'=\sum_{j=0}^M c'_j f_j/\sqrt{v'_j},
$$
where $c'_j$ gives half weight at the two ends and one otherwise. Take $P>w+2k+2$. Reflection swaps each pair of cuts, and conditional expectation preserves oddness and gauge invariance. Thus $F'$ is orthogonal to the kernel of $A^{\rm all}$. Write $r'$ for $r$ of §1 with $F',A^{\rm all}$ in place of $F,A$. In this section set $r'=1$ if $v'_M=0$, since in that case the desired prediction already vanishes.

For $v'_M>0$ put $R'=\log(v'_0/v'_M)$. The [Markov property of the pairs](WILSON_RADIAL_OBSERVATION.md#1-what-can-be-proved-on-the-original-measure) gives $\langle f_i,f_j\rangle=v'_j$ for $i\le j$. Hence the normalized Gram is exactly $K$ at $s_j=\log(v'_0/v'_j)$ in ordinary measure. In (2) give the two cuts at radius $j$ both the weight $(-1)^j$, and all other times weight one. The argument of (3) applies since each individual reading only uses its own cuts. For $L^2$ cut functions the same bound follows by approximating each by smooth functions of its two cuts in the joint cut marginal, since the operator in (3) is bounded. By (7) the alternating sum has squared norm at most $R'/4$. The positive sum has squared norm at least $M^2/(1+R'/4)$ by the kernel test of §3 with $u=1$. Thus
$$
          r'\le \frac{R'(R'+4)}{16 M^2},\qquad
          v'_M\le e^{2-4kD\sqrt{r'}} .                             \tag{11}
$$
The last conclusion uses $v'_0\le1$ and also holds for zero final variance.

Consequently under the [bounded-reading and selected passage of the radial argument](WILSON_RADIAL_OBSERVATION.md#5-from-the-decay-of-predictions-to-physical-energy) it suffices for mass at least $m>0$ to have, for every fixed box size,
$$
     \limsup_k\liminf_P\liminf_D
                  \inf_J 2D\sqrt{r'}\ \ge m.                      \tag{12}
$$
The infimum is over the odd events just specified, with the padding conventions of [§7 there](WILSON_RADIAL_OBSERVATION.md#7-testing-only-the-direction-of-time). Indeed the reflected spectral mass of the reading on a band $[a_0,a_1]\subset (0,m)$ is bounded by $e^{k a_1}\sqrt{v'_M}$ by the two-cut prediction and the reflected pairing at distance $k$. Use (11) with a strict intermediate rate and send $k$ to infinity along the successful integers. The event difference and parity reduction in that section extend the exclusion to all required bounded tests. The reconstruction hypotheses are separate.

For example a bound
$$
    \frac{\beta\,\langle F',(A^{\rm all})^{-1}F'\rangle}
                       {D^2\|F'\|_2^2}\le T
$$
on the nonzero tests with $v'_M>0$, uniformly in the ordering of (12), gives mass at least $1/\sqrt T$ for $0<T<\infty$. Indeed the inverse exists on the fiber-centered space at fixed lattice by compactness, comparison with Haar and positive density. Jensen applied to $y\mapsto(1+4\beta y)^{-1}$ gives $r'\ge(1+4TD^2)^{-1}$. This reduces a sufficient inverse estimate to a family of single vectors, without requiring a uniform lower spectral bound on every field function. The uniform inverse estimate itself is open.

## 5. Sharpness of the mixed derivative step

On a periodic even chain of real scalars give $x$ density proportional to
$$
 \exp\left[-\tfrac\beta2\sum_t\big((x_{t+1}-x_t)^2+\mu^2 x_t^2\big)\right],
                  \qquad \mu>0.
$$
Use all times and ordinary scalar derivatives. The mixed neighboring second derivative of the log density is exactly $\beta$. The two sums $B=L^{-1/2}\sum x_t$ and $B_-=L^{-1/2}\sum (-1)^t x_t$ are linear eigenfunctions of the full positive diffusion generator with eigenvalues $\beta\mu^2$ and $\beta(\mu^2+4)$. Their squared norms are the reciprocal eigenvalues, by diagonalizing the quadratic density. Therefore
$$
        \langle B,A^{\rm all}(A^{\rm all}+4\beta)^{-1} B\rangle
                  =\|B_-\|^2 .
$$
This saturates the periodic version of (3) on sums of local readings. The scaled spectral weight lies entirely at $D^2\mu^2$, which can go to zero. Thus the mixed derivative estimate itself cannot give positive weight in the required range without additional information on the spatial law or the readings. This is an example about that step alone and uses neither the Wilson action nor its shift scores.

## 6. Audit and checks

I checked [the single-link and full-gradient identities (17)–(22)](WILSON_SHIFT_RELAXATION.md#8-a-finite-lower-bound-from-the-wilson-plaquettes). The orbit calculation requires the time links to remain fixed. The factor $1/48$ uses three spatial directions, six colors and the conditional score bound $6\beta$. In (21) the commutator term contracts two copies of the same gradient with the antisymmetric frame structure constants and vanishes. The ordered second derivatives include their antisymmetric part. Four spatial faces with four moving links and two temporal faces with one moving link yield $18\beta$. In (22) the common terminal half-weight cancels before differentiation, and the $-2B$ comes from the product rule for the sum of the two reduced kernels times the quotient. I found no further assumption needed for these finite identities.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_shift_spectral.py
~~~

The checker uses finite positive transfers with a commuting involution, verifies the two ordinary norm comparisons and checks the mixed-derivative and spectral inequalities on Gaussian chains. It also tests the gauge restoration on noncommuting quaternion links. These checks do not measure the spectral weight on refining Wilson cubes.
