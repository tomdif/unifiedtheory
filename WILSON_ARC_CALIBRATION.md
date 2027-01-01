# A uniform correlation length on tuned Wilson four-cubes

25 December 2026 AST · Proof for review · [Reflected correlation test](WILSON_FILTER_CALIBRATION.md) · [Slow color probe](WILSON_SLOW_NEUTRAL.md) · [Open block tests](WILSON_BUFFER_GAP.md)

## 1. Result

Take any integers $D\to\infty$, $N/D\to\infty$ on ordinary periodic four-dimensional $SU(2)$ Wilson cubes of side $N$, with coefficient $b$ multiplying the real quaternion part per plaquette. For each sufficiently large pair $D,N$ we give a continuous one-parameter test on that exact cube and choose its first level crossing $b_*(N,D)$. It has the following properties.

1. There are absolute constants with
$$
     (\pi/24)2^{-1/D}\ \le\ b_*(N,D)\ \le C D^{28/15}.             \tag{1}
$$
2. On the whole interval $0\le b\le b_*(N,D)$, if $F,G$ are square-integrable observables of two time arcs with gaps of at least $s$ ticks on both sides, then
$$
      \boxed{\quad |\operatorname{Cov}(F,G)|
         \le 2^{-\lfloor s/D\rfloor}
            \sqrt{\operatorname{Var} F\,\operatorname{Var} G} .\quad}   \tag{2}
$$
The arcs can use all spatial links at their end cuts and everything between. All four axes can be used, at the **same coefficient**.
3. At $b_*$ there are centered variance-one functions of at most two cuts each whose covariance at gaps $D,D$ is **exactly $1/2$**. For the inner function, $1/4$ of the variance is predictable from outside the first collar of width $D$. The predictable fraction falls to at most $4^{-k}$ at width $kD$ when that collar fits.
4. For real positive-time slab readings of bounded variance and width $o(N)$ there is a corresponding lower bound $\log 2$ in units of $D$ ticks on the support of **every limiting centered reflected energy measure** at finite energies. We give a uniform finite bound in §5. There is no assumption on compactness of individual thermal spectra or on the size of the partition function in vacuum units.

This is a statement on coefficients selected by (3) below. Its conclusion on the spectral measures includes zero-energy contamination. It improves on the growth restriction and possible static term in [the filter test](WILSON_FILTER_CALIBRATION.md) for bounded-variance probes, using a different choice of coefficients. Its cost is a stronger input to check on an externally prescribed trajectory. The witnesses in part 3 can be extended over a whole spatial torus, can use widely separated cuts in one function and can have growing fourth moments. They need not give a local field in the limit. In particular this does **not** establish a nontrivial Yang–Mills scaling limit.

## 2. The test on a single cube

On the periodic time circle let $X_i$ collect all spatial links at time $i$. A closed arc $[i,j]$ consists of those cuts in the oriented interval and the temporal links joining them, including every site at a cut. At zero length it consists of just $X_i$. For two lists of variables $A,B$ put
$$
     \rho(A,B)=\sup_{f,g}\big|\mathbb E[f(A)g(B)]\big|
$$
over real centered variance-one functions. Equivalently this is the norm of conditional expectation from centered functions of one list to the other. For $1\le s\le N/2$ set
$$
 \begin{split}
 h_b(s)&=\max_{0\le l\le N-2s}
                \rho\big([0,l],[l+s,N-s]\big),\\
 b_*&=\inf\{b\ge0:h_b(D)\ge1/2\}.                                \tag{3}
 \end{split}
$$
An arc pair with larger gaps can be included in an admissible pair. Thus $h_b$ decreases weakly in $s$ and bounds correlations at unequal gaps by using the smaller gap.

Only the two cuts on each end of the two arcs need to be retained. Indeed conditional on the endpoint cuts, the interiors of the consecutive arcs are independent. This follows directly by factorizing the plaquettes with the spatial factors on an endpoint kept just once. Projecting each function to its two cuts preserves the covariance with the other and can only reduce its variance. This includes the repeated-cut case. One can allow all link readings in (3). Averaging over the vertex gauges of each of two disjoint arcs separately preserves their covariance and can only reduce their norms, so the maximum is the same using gauge-invariant functions.

At fixed $N$ the marginal densities on the two lists and their union are continuous and strictly positive relative to product Haar, with locally uniform lower bounds in $b$. In the representation on separate unweighted Haar spaces the centered conditional kernel is
$$
     \frac{p_{A,B}(u,v)}{\sqrt{p_A(u)p_B(v)}}-\sqrt{p_A(u)p_B(v)} .
$$
It is Hilbert–Schmidt, continuously so in $b$. Its norm is attained when nonzero and is strictly less than one. Otherwise an almost surely common nonconstant function would be common under equivalent product measure. Thus $h_b(D)$ is continuous. At $b=0$ it vanishes.

## 3. Exact iteration

For $s,t\ge1$ with $2(s+t)\le N$,
$$
                     h_b(s+t)\le h_b(s)\,h_b(t).                   \tag{4}
$$
Use the arcs $A=[0,l]$, $B=[l+s+t,N-s-t]$. The two intermediate cuts $Y=(X_{-s},X_{l+s})$ separate the arcs. For centered $F,G$ on $A,B$,
$$
                 \mathbb E FG=\mathbb E[\mathbb E(F\mid Y)
                                              \mathbb E(G\mid Y)] .
$$
The two conditional norms are at most $h_b(s)\|F\|_2$ and $h_b(t)\|G\|_2$. For the first comparison contain $Y$ in the arc from $l+s$ to $N-s$, for the second contain it in the complementary arc from $-s$ to $l+s$. This proves (4), including the case of a zero-length $A$ or $B$. In particular $h_b(D)\le1/2$ gives (2).

If $h_b(D)=1/2$, take a maximizing pair with the shorter arc first, of length $l\le N/2-D$. The conditional expectation of its normalized first function on the second arc has norm exactly $1/2$. For every $k$ with $2kD+l\le N$ the exterior $[l+kD,N-kD]$ gives norm at most $2^{-k}$. At the first step even the two boundary cuts suffice, which proves the prediction assertion.

## 4. The two sides of the crossing

For $r=24 b/\pi<1$ we have
$$
                             h_b(s)\le r^s.                        \tag{5}
$$
Here are details converting the single-link estimate into an $L^2$ bound with no area factor. From [the sphere comparison](WILSON_LINK_INFLUENCE.md#1-the-sharp-infinitesimal-single-link-coefficient), the change of the conditional at $i$ in total variation from varying $j$ is bounded by $C_{ij}=4b/(3\pi)$ per common face. Take $C_{ii}=0$. Each row has sum at most $r$ by the six faces with three other links each.

Fix the links in the second arc $B$. For $i$ in the remaining set $U$, $j\in B$, let
$$
            H_{ij}=\sum_{n\ge0}(C_{UU}^{\,n}C_{UB})_{ij}.
$$
For a bounded function $f$ on $A$, let $\omega_i f$ be the full oscillation under varying only $i$. Changing the fixed data at $j$ changes the conditional mean of $f$ by at most $\sum_{i\in A}H_{ij}\omega_i f$. Indeed start two systems in their respective conditional equilibria and resample a uniform link in $U$ in both with a maximal coupling. The vector of disagreement probabilities satisfies the upper recursion with linear part $I-(I-C_{UU})/|U|$ and constant column $C_{Uj}/|U|$. Iterate to the limiting bound, retaining the two marginal equilibria throughout. Telescoping changes of links in $A$ gives the assertion.

Treat $C$ as a substochastic walk with killing. Starting in $A$, the sum of $H_{ij}$ over $j\in B$ counts first entrances to $B$. At least $s$ steps are necessary because a face spans at most one tick. Equivalently the midpoints of two links on a face differ by at most one in the cyclic time distance. Hence the sum is at most $r^s$. The sum of the oscillations of the projected function is at most $r^s$ times its original sum. The reverse projection gives another $r^s$. A nonzero singular function at the norm can be taken continuous and bounded since the conditional kernels are continuous at fixed $N$. Its oscillation sum is positive since it is nonconstant. The two projections multiply the singular function by $\rho(A,B)^2$. This proves (5), giving the lower bound in (1). For example $b$ up to any fixed value less than $\pi/24$ is included eventually.

For the upper bound use the [finite color probe](WILSON_FILTER_CALIBRATION.md#3-reaching-a-level-in-the-actual-wilson-law). Its one-cut phase $f$ satisfies $\operatorname{Var} f\ge c$ from the constant predictor and $\mathbb E|f-\tau_1 f|^2\le A/R$ at $b=R^{28/15}$ for large dyadic $R$ with $N\ge100R$. By convexity of the sum of the two periodic autocorrelations,
$$
 \operatorname{Re}\mathbb E[\overline{(f-\mathbb E f)}\,
              \tau_D(f-\mathbb E f)]
                \ge \operatorname{Var} f - AD/(2R).
$$
Choose the least dyadic $R\ge MD$ for fixed $M>\max(1,2A/c)$. The right side is at least $3\operatorname{Var} f/4$. One of the two real components with positive variance attains correlation at least $3/4$. The two cuts are at least $D$ apart on both sides, hence $h_b(D)\ge3/4$. This supplies the other endpoint of (1) and verifies the first crossing. Every $b\le b_*$ then satisfies (2) by continuity.

## 5. Exclusion including static and backward terms

On a slab $[0,w]$ take real gauge-invariant $F$ of finite variance $v$. Let $\nu$ be its centered positive reflected measure as in [the transfer reading](WILSON_FILTER_CALIBRATION.md#2-the-calibration-and-the-class-of-measurements), with $E=-D\log(\lambda_j/\lambda_i)$ on transitions and time $s$ in ticks. These formulas extend from bounded functions by $L^2$ approximation. For example the reflected norm at gap zero is bounded by the ordinary norm squared, so the weighted matrix entries of the centered insertion are Cauchy in $\ell^2$. The same is true at each other gap by positivity and Cauchy–Schwarz, identifying the limits coordinate by coordinate. For $b=0$ all strictly separated centered pairings vanish.

Choose an integer $s$ with $1\le 2s\le N-2w$. The gaps between $\theta F$ and $\tau_s F$ are $s$ and $N-2w-s$. For every $u<\log 2$, positivity and (2) give
$$
 \boxed{\quad
      \nu\{E\le u\}
       \le e^{su/D}\int e^{-s E/D}\,d\nu
       \le 2v\, e^{-(\log 2-u)s/D}. \quad}                        \tag{6}
$$
This holds with $s$ as large as $\lfloor N/2-w\rfloor$. Even $v$ growing as $e^{o(N/D)}$ is admissible for exclusion at each fixed $u$ if $w=o(N)$. The bound also controls a fixed earlier time $t$ on the low part, by replacing $s$ in the exponential multiplier of the first inequality by $s-t$ for $0\le t<s$.

Thus any limiting centered spectral measure at finite energies along such a sequence is supported on $[\log 2,\infty)$. One can also work just with convergence of the reflected correlators. For bounded $v$, the limit at each positive time $z$ is at most $2(\sup v)e^{-z\log 2}$. A positive Laplace representation then has no weight below $\log 2$. If a field limit with such a representation has a total set of these centered vectors in the vacuum complement, its Hamiltonian has gap at least $\log 2$ there. This last statement assumes a reconstructed nontrivial theory.

## 6. An actual transfer gap on all larger spatial cubes

For this part use the same definition with time period $n$ and three spatial sides $2n$, taking $n$ even. Write $\widehat b_*(n,D)$ for this first crossing. Only the time axis is needed in (3). The two-sided bound (1) still holds since all periods exceed $100R$ eventually and the small-$b$ proof only used the graph. No relation between $\widehat b_*$ and the crossing on a four-cube is assumed.

Let $n/(D\log n)\to\infty$, for example $n=2D^2$. For any fixed $\kappa<(\log 2)/2$, eventually on **every** $0\le b\le\widehat b_*(n,D)$,
$$
 \boxed{\quad \gamma_L\ge\frac{\kappa}{D},\qquad
      z_L(t)-1\le e^{-\kappa t/D}
                 \qquad(L\ge 2n,\quad t\ge L/2).\quad}             \tag{7}
$$
Here $\gamma_L$ is the ordinary transfer gap in ticks on the spatial cube of side $L$, in all electric sectors, and $z_L$ is the trace divided by the Perron eigenvalue to the clock power. This conclusion uses just the one tuned rectangle along the coupling interval. A positive rate $\kappa$ is understood.

To see this, put $V=(2n)^3$, and let $M_i$ be the sum of the real temporal plaquettes on step $i$ and half of the real spatial plaquettes at each endpoint. There are $3V$ temporal and $3V$ spatial plaquettes per layer. By (2) with $s=n/2-1$,
$$
        0\le C_n(b)=\operatorname{Cov}(M_0,M_{n/2})
                      \le 36 V^2\, 2^{-\lfloor(n/2-1)/D\rfloor}.
$$
The opposite-step covariance is nonnegative by reflection. The [single-ring derivative estimate](WILSON_PURITY_RESPONSE.md#1-the-single-clock-inequality) gives
$$
 \begin{split}
  2\arccos\exp(-R/4)&\le n\int_0^b\sqrt{C_n(v)}\,dv\le A,\\
  R&=2\log Z(n;2n,2n,2n)-\log Z(2n;2n,2n,2n),\\
  A&=6 n V b\,2^{-\lfloor(n/2-1)/D\rfloor/2}.
 \end{split}
$$
The factor of $b$ is valid since we use the **first** crossing. For $A\le1$, $\cos(A/2)\ge1-A^2/8$ implies $R\le A^2$. Hence we may take
$$
       X=\lfloor(n/2-1)/D\rfloor\log 2 - 2\log(6nV\max(1,b)).
$$
As soon as $n\ge1000$ and $X\ge11$, $R\le e^{-X}\le h_2(X)$ in [the sparse-clock estimate](WILSON_SPARSE_PURITY.md#2-finite-cubes-including-odd-intermediate-sides). This gives (7) with $\kappa/D$ replaced by $(X-3.01)/n$. By (1), $D(X-3.01)/n$ tends uniformly to $(\log 2)/2$ under the size assumption. This proof uses the initial high-temperature value of the response angle, without any estimate of the same covariance on the doubled ring.

For the original four-cube $N$ even the same comparison with $V=N^3$ gives a bound on $R$ with clocks $N$ and $2N$ at fixed spatial side $N$. In particular $z_N(N)-1\le e^{A^2}-1$ for $A\le1$, since $\log z_N(N)\le R$. The spatial propagation in (7) specifically uses the shorter clock of the rectangular experiment.

## 7. Why the extremizer alone is insufficient

There is an elementary obstruction to inferring a bounded local signal solely from the last two statements of §1. Consider a separate two-state reversible chain with $N=8D^2$, $p=e^{-\sqrt D}$, $v=(\sqrt{1-p},\sqrt p)$, and symmetric transfer
$$
                   T=vv^*+\lambda(I-vv^*),\qquad 0\le\lambda<1 .
$$
Use its positive cyclic weights. The centered maximal correlation in (3) is continuous, zero at $\lambda=0$, and exceeds $1/2$ by $\lambda=(3/4)^{1/D}$ for large $D$. Indeed on the infinite stationary chain the indicator of state one has variance $p(1-p)$ and correlation $3/4$ at separation $D$. On the ring the uncentered two-point expectation differs by $O(\lambda^{N-D})$, by replacing the longer power by $vv^*$ and the normalizer by one. The mean differs by $O(\lambda^N)$. Those errors are $o(p)$ at the right endpoint. At the first crossing (2) holds, yet
$$
       \Pr\{\text{any site is one}\}\le N(p+(3/4)^{N/D})\to0 .
$$
Every uniformly bounded observable of the entire cycle has vanishing variance. There is no contradiction with a unit-variance maximizing function at the crossing. This example concerns the logical role of the correlation test in general, with a different law from Wilson theory. The Wilson estimate (7) and the large-$b$ probe used to force a crossing remain specific to the stated action and input arguments.

What is needed for physical use includes a check of the selected coefficient against the ultraviolet trajectory, local nontriviality and the continuum construction. Choosing $D$ and observing a correlation length comparable to $D$ in the maximal norm does not supply those properties.

## 8. Arithmetic and transfer controls

[The check program](scripts/wilson_arc_calibration.py) compares explicit joint endpoint kernels with the entire interval calculation in 80 cases and checks (4) in 1602 comparisons on small positive matrix models. It also checks 538 translated polynomial identities for [the reflected test](WILSON_FILTER_CALIBRATION.md#4-removing-spectral-intervals). The [record](data/wilson_arc_calibration.json) contains three illustrative rate budgets with $n=2D^2$ given the extra cap $b\le D^2$ and four checks of the rare chain. The cap eventually follows from (1), with no bound on when this happens. The examples do not estimate the actual Wilson crossing at any of those sizes.

[Twenty Lean deductions](UnifiedTheory/Audit/WilsonArcCalibration.lean) include the two projection costs, iteration, filter support logic, positive signal mass, the numerical form of the response and the final rate comparison. The [audit](scripts/CheckWilsonArcCalibration.lean) checks those statements only. The transfer representation, analytical estimates and existence arguments are separate.

