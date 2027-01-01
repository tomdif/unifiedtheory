# Information lost by five straight Wilson projections

22 December 2026 · [Two-ring test](WILSON_MK_WINDOW.md) · [Angular estimate](WILSON_WINDOW_GAUGE.md) · [Trace criterion](WILSON_ASPECT_SEED.md) · [Replay](scripts/wilson_window_information.py) · [Record](data/wilson_window_information.json) · [Lean](UnifiedTheory/Audit/WilsonWindowInformation.lean)

## 1. An upper bound at the last scale and a sufficient bound on all the losses

Use the four-dimensional periodic isotropic $SU(2)$ Wilson measure, all electric sectors, $0\le b\le 2.5$, spatial side $N=81920$, time period $T$ and $4\le w\le T/2$. Let $X,Y$ be the cuts at $0,w$ on **one** ordinary ring. Define $X_j,Y_j$ by straight spatial products of $2^j$ fine links at the same origin for $0\le j\le5$. Write $I_j=I(X_j;Y_j)$ in nats. All these variables use the original Wilson law. There is no coarser action in this calculation.

For every such $T,w$ the final projection obeys
$$
 \boxed{I_5 < 0.000000984.}                                                   \tag{1}
$$
For **every** square-integrable reading on that projected cut, even an indicator of a very rare set, the fraction of its variance predictable from the other cut is at most $0.0014028$. Section 3 gives a signed energy bound for the entire space of such readings.

Define five nonnegative numbers
$$
 R_j=I(X_j;Y_j\mid X_{j+1})+I(X_{j+1};Y_j\mid Y_{j+1})
     =I_j-I_{j+1},\qquad 0\le j<5 .                                          \tag{2}
$$
The equality follows by the chain rule twice, using nested straight products. Each row below gives **two separate sufficient tests** for a gap of $1/(25N)=1/2048000$ or more per tick on every spatial rectangle with sides at least $N$. The final column uses the bounded statistic defined in §5.

| Period $T$ | Separation $w$ | Sufficient upper bound on $\sum_{j<5}R_j$ | Sufficient upper bound on $\sum_{j<5} B_j$ |
|---:|---:|---:|---:|
| 40960 | 64 | 0.065000 | 0.021433 |
| 40960 | 20480 | 0.033070 | 0.010962 |
| 1024 | 64 | 0.686485 | 0.204534 |
| 128 | 64 | 0.687859 | 0.204899 |

**The columns are thresholds.** The actual five losses at $b=2.5$ are open. Changing $T$ changes the sampling law and both contributions to the observed correlation. The third row retains 960 ticks on the return arc. The last row uses opposite cuts. At fixed period the two end contributions in (2) require only ordinary conditional distributions. A bound on signed differences of blocked log kernels is a different test.

## 2. A contraction from an exterior-conditioned density bound

Here is a probability lemma for any channel from $H$ to $Z$ with positive densities $g_h$ relative to a common probability measure $\nu$. Suppose
$$
                 \int(g_h-1)^2\,d\nu\le\eta
$$
for every input in the support under consideration. For **any** input law and any square-integrable $f$,
$$
    \operatorname{Var}(\mathbb E[f(H)\mid Z])\le2\eta\operatorname{Var}(f(H)).
                                                                            \tag{3}
$$
There is no lower bound on the marginal density in this estimate.

First use two inputs with densities $p,q$ and probabilities $r,1-r$. For $0<r<1$ put $m=rp+(1-r)q$. The variance fraction for every nonconstant binary reading is the integral of $r(1-r)(p-q)^2/m$. For nonnegative $p,q$ with $m>0$ one has pointwise
$$
 \frac{r(1-r)(p-q)^2}{m}\le
 (r+1/2)(p-1)^2+(3/2-r)(q-1)^2.                                         \tag{4}
$$
Indeed set $a=r+1/2$, $b'=3/2-r$, $L=ap^2+b'q^2$, $z=r(1-r)(p-q)^2$. The difference
$$
 8m^2L-[2m(ap+b'q)+z]^2
$$
equals
$$
 (p-q)^2[r^3(4-r)p^2+(1-r)^3(3+r)q^2+2r(1-r)(2-r)(1+r)pq]\ge0.
$$
Since $8L\le(L+2)^2$, this proves (4). Integration gives $2\eta$.

For a general input law $\lambda$ take a real centered $f$. Pair a positive value $u=f(h)$ and a negative value $-v=f(k)$ with row probabilities $v/(u+v)$ and $u/(u+v)$. Mix these pairs with measure
$$
 \frac{u+v}{M}\,\lambda(dh)\lambda(dk),\qquad M=\int f_+\,d\lambda .
$$
Here $M>0$ unless $f$ vanishes almost surely. Include the original zero set as singletons. Integrating the first and second row probabilities recovers the original law, and the conditional mean given each pair is zero. Revealing the pair along with $Z$ can only increase the variance of the prediction. The binary bound now proves (3), also for complex readings by real and imaginary parts. By adjointness the same bound holds for predicting a function of $Z$ from $H$.

The coefficient also contracts relative entropy. For input laws $P,Q$ with finite divergence, let $P_t=(1-t)P+tQ$. The density of $P$ relative to $P_t$ at the output is the conditional mean of its input density under $P_t$. Apply (3) to that density for $0<t<1$ and integrate using
$$
 D(P\Vert Q)=\int_0^1 \chi^2(P\Vert P_t)\,\frac{dt}{t}.
$$
This identity follows by differentiating $D(P\Vert P_t)$ on the open interval or integrating the nonnegative scalar integrand. It gives $I(V;Z)\le 2\eta I(V;H)$ for every Markov chain $V\to H\to Z$ by averaging over the laws conditional on $V$.

## 3. Applying the bound to the actual spatial grid

In each of the two cuts reserve the [central and neighboring links](WILSON_WINDOW_GAUGE.md#3-local-integration-along-the-coarse-edges) of the length-32 paths. The reserved links are spatial, at the given time and its two adjacent times. A gap of four ticks on either arc already ensures that no plaquette uses a reserved link from each end. Let $H$ record everything else. Given $H$, the two sets of reserved variables are independent.

Apply independent Haar vertex rotations to the products on each of the two observed grids. This preserves their **joint marginal law** by the independent fine gauge symmetries at the two cuts. It is important to do this after forming the conditional kernels. The finer exterior observation can break gauge symmetry. Each resulting channel has the [squared density estimate](WILSON_WINDOW_GAUGE.md#4-gauge-projection-and-the-whole-cut) with $\eta=0.0007014$ against product Haar. The single-cut estimate there uses only the reserved neighborhood. Its four-dimensional incidence and the three-dimensional projected graph are unchanged for every period used here. The comparison does not require a blocked time step.

Jensen and the entropy chain rule give
$$
 I(X_5;H)\le\mathbb E D(g_H\Vert\nu)
             \le\log(1+\eta).
$$
In this display the observations are the randomized outputs. Apply (3) in its entropy form to $X_5\to H\to Y_5$ to get
$$
         I_5\le 2\eta\log(1+\eta) < 0.000000984.
$$
With just the first neighborhood reserved, the full cut $Y$ is contained in the exterior. Randomizing the first grid preserves its joint law with $Y$. The dual of (3) and conditional Jensen give the prediction bound of §1.

For centered $F(X_5)$ the covariance with its time translate by four ticks is bounded by $2\eta\,\operatorname{Var}F$, by conditional independence and the two dual bounds in the two-neighborhood construction. The [positive measure on signed energy differences](WILSON_SLAB_PERIODS.md) for this cut reading has mass $\operatorname{Var}F$ and Laplace transform at four equal to that covariance. Hence at any real $\theta$,
$$
    \boxed{\nu_F((-\infty,\theta])\le
                 0.0014028\, e^{4\theta}\operatorname{Var}F .}               \tag{5}
$$
The reading may depend on the entire projected grid. The bound includes transitions between excited states. The fraction is relative to the original cut variance, before any positive-time preparation. This does not bound the fraction of an arbitrary fine signal lying outside the grid algebra.

## 4. An identity for the two arcs of a ring

This step holds on any fixed spatial torus. Let $K$ be the positive symmetric transfer in Perron units and $z(t)=\operatorname{Tr}K^t$. For densities relative to cut Haar put
$$
 \begin{gathered}
 \mu(x)=K^T(x,x)/z(T),\quad f=\sqrt\mu,\quad q(x,y)=\mu(x)\mu(y),\\
 p(x,y)=K^w(x,y)K^{T-w}(x,y)/z(T),\qquad
 W(x,y)=f(x)K^w(x,y)f(y),\\
 p'(x,y)=K^{T-w}(x,y)^2/z(2T-2w),\qquad
 A=2\log z(T)-\log z(2T-2w).
 \end{gathered}
$$
The pair $(X,Y)$ has law $p$. The long arc repeated by reflection gives the probability density $p'$. The integral of $W$ is at most one by the operator norm. Thus $D(p\Vert W)=\int p\log(p/W)\ge0$. Direct cancellation gives
$$
 p'=q(p/W)^2 e^A,\qquad
 \boxed{ I_0=A+2D(p\Vert W)+D(p\Vert p'). }                                \tag{6}
$$
In particular the information bound uses just the ordinary joint density and its product of marginals. The identity does not require knowing the Perron eigenfunction.

There is a stronger lower bound on $I_0$ than $A$ that also allows an entirely bounded test. By Jensen and Hölder,
$$
 I_0\ge -3\log\int p^{2/3}q^{1/3}
   = A-3\log\int W^{2/3}(p')^{1/3}\ \ge A.                                \tag{7}
$$
This is the Rényi divergence of order $2/3$ against the product. One can also replace $q$ in (7) with any product of two probability densities by using their respective square roots in $W$.

**Using the trace.** Put $r=2-2w/T$, $U=z(T)-1$, $k=6.785/N$ and $u=e^{-kT}$. Since $1\le r<2$, $A\ge\log z(T)$. The sum of the $r$th powers of the excited weights is at most $U^r$. For $U\le1$ this gives
$$
 A\ge 2\log(1+U)-\log(1+U^r).
$$
The right side increases on $[0,1]$, since $rU^{r-1}(1+U)\le r(1+U^r)$. For $U\ge1$ use $A\ge\log2$. Hence
$$
 A< C(T,w):=2\log(1+e^{-kT})-\log(1+e^{-2k(T-w)})
 \quad\Longrightarrow\quad U<u.                                            \tag{8}
$$
For $T\le N/2$ this is the [aspect test](WILSON_ASPECT_SEED.md#1-a-sufficient-condition-at-any-bare-coefficient) on the **original** transfer. At $T=40960,w=64$, the replay gives $C>0.065001129$. The first information threshold plus (1) is less than $0.065000984$. Equations (6) and (8) prove the stated gap implication.

For the specific [purity deficit](WILSON_MK_WINDOW.md#1-the-test) $D_0=2\log z(T)-\log z(2T)$, convexity of $\log z$ in time gives $A\ge (1-2w/T)D_0+(2w/T)\log z(T)\ge(1-w/T)D_0$. Thus the slightly smaller bound $\sum_{j<5}R_j\le0.064910$ at $T=40960,w=64$ also implies $D_0<0.065013$. The table aims directly at the gap and does not use this extra rounding.

## 5. A nonnegative test with bounded likelihood scores

For the joint density $p_j$ of $(X_j,Y_j)$ and the product $q_j$ of its marginals let
$$
 L_j^*=1-\int p_j^{2/3}q_j^{1/3},\qquad B_j=L_j^*-L_{j+1}^* .
$$
These are deficits in affinity, distinct from the log ratios in the signed test. Each $B_j$ is nonnegative. Indeed disintegrate both laws over $(X_{j+1},Y_{j+1})$. Then $B_j$ is the integral of the conditional deficit at the finer scale against the subprobability measure $p_{j+1}^{2/3}q_{j+1}^{1/3}$. The integrand is between zero and one. Equivalently with $s_j=(p_j-q_j)/(p_j+q_j)$,
$$
 L_j^*=\mathbb E_{(p_j+q_j)/2}
   [1+s_j/3-(1+s_j)^{2/3}(1-s_j)^{1/3}].
$$
The bracket is between zero and $4/3$ by the arithmetic and geometric mean inequality. Computing the exact posterior $s_j$ is a separate problem. An estimate of it on finitely many observables alone gives no certified upper bound on the deficit.

Equation (7) and Jensen at the last scale give
$$
 1-e^{-A/3}\le L_0^*=\sum_{j<5}B_j+L_5^*,\qquad L_5^*\le I_5/3.
$$
The final column in §1 subtracts the bound in (1) divided by three from $1-e^{-C(T,w)/3}$ and rounds down. More generally the tests apply at any spacing and number of nested steps for which the end channel has the stated squared-density control, by replacing the last cost with $2\eta\log(1+\eta)$ in the information test and a third of that in the bounded test.

## 6. What is verified

For $m=T/w$ integral the [full-circuit identity](WILSON_WINDOW_REFLECTION.md#2-the-entropy-paid-by-a-full-circuit) gives $I_0\le m\mathbb E L_0/(2(m-1))$, where $L_0$ here is the original log ratio. Indeed $mA_{\rm circ}\ge(m-1)I_0+\log z(T)$ and $\mathbb E L_0/2\ge A_{\rm circ}$ with the notation of that proof. Thus the [thermal estimates](WILSON_WINDOW_THERMAL.md#1-results) give $\sum R_j\le I_0<0.013745$ through $b=0.81315$ at width 64 under the earlier operator hypotheses. With the additional saved Wave 11 inputs the bound is $0.004791$ through $0.82027$ at width 512. Those upper bounds pass (8). The corresponding 128 and 256 tick upper estimates from that table do not suffice for this conversion. The direct signed tests there still apply.

Run `python3 -B scripts/wilson_window_information.py` and repeat with `--bits 256`. The replay takes the previous gauge and thermal records as inputs, checks the interval endpoints and caps, tests (4) on 7,581 rational triples and verifies (6) and (7) on five finite rings. The matrix tests use uneven row profiles and both even and odd periods. The integer record uses $10^{12}$ units for information and deficits. The two explicitly named `1e7` fields use $10^7$. Matrix checks are diagnostics. The [Lean audit](scripts/CheckWilsonWindowInformation.lean) covers the binary inequality, finite entropy bound, logarithmic identity, telescope and final arithmetic. The disintegration and operator arguments are analytic.

Neither the endpoint estimate nor the chain rule controls the five fine losses at $b=2.5$. Even a bound on those losses at this fixed regulator would leave continuum construction, nontriviality, and scaling of the gap open.
