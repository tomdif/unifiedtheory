# Conditional relaxation of whole columns of the Wilson shift

31 December 2026 · Proof for review · [Moving scores](WILSON_SHIFT_FORCE.md) · [Rectangles](WILSON_SHIFT_RECTANGLES.md) · [Conditional links](WILSON_SHIFT_PAIR_FORCE.md) · [Checks](scripts/check_wilson_shift_stiffness.py) · [Record](data/wilson_shift_stiffness.json)

The [full-column update](WILSON_SHIFT_COLUMNS.md) extends the clean-subinterval argument to complete periodic trajectories, including time zero. It uses a different reading on pairs of cuts and avoids the cost of comparing conditional gradients inside an interval.

## 1. Two bounds and the remaining issue

On the ordinary all-sector isotropic four-dimensional periodic $SU(2)$ Wilson cube let the coefficient of each plaquette half-trace be $\beta>0$, the side $L=PD=2n\ge8$, and $M=3L^3$. Fix a set $I$ of spatial edges on the three-torus such that **no spatial plaquette contains two members**. The [four colors](WILSON_LOG_STRIP.md#1-what-can-be-discarded) each have $M/4$ edges. Form the exterior record $\mathcal C_I$ by keeping the anchor $X_0$, every time link, and every spatial link outside $I$ at all times. Hide the spatial edges of $I$ at times $1,\dots,L-1$.

For the ordinary signed moving-cut scores $W_j$ of [the rectangle tests](WILSON_SHIFT_FORCE.md#1-a-test-using-ordinary-fields), set
$$
 v_j=\mathbb E_0 W_j^2,\quad
 N=(n-1)M,\qquad
 \rho=\frac{1-\chi}{1+\chi},
$$
where $\chi$ is the half-translation partition ratio. Uniformly in the deterministic sweep orders and the set $I$,
$$
 \boxed{\displaystyle
 \frac1N\sum_{j<N}\frac{\mathbb E_0\operatorname{Var}_0(W_j\mid\mathcal C_I)}{v_j}
    \ \le\
     \frac{1+C e^{2\beta}(-\log\rho)/\sqrt{1+\beta}}{n-1}.}          \tag{1}
$$
Only a one-link angular calculation and the signed martingale are needed. There are no discarded exteriors in (1). In particular, assume the [one-shift passage](WILSON_ONE_SHIFT.md#1-result-and-quantifiers) with finite selected mass, including the possible case of zero mass. Then $\mathcal I=-\log(1-\chi)=O(P)$ eventually in the ordered limits, and $-\log\rho=\mathcal I+\log(1+\chi)$. When $\limsup_D\beta/\log D<1/2$ at each sufficiently large retained $P$, the relative loss on the left of (1) tends to zero. This holds also at $\beta=\tfrac12\log D+O_P(1)$, with a constant allowed to depend on the fixed $P$. For example at $\beta=(11/(3\pi^2)+o(1))\log D$ the upper bound at fixed such $P$ is $D^{-1+22/(3\pi^2)+o(1)}$. These are hypotheses on the trajectory.

The second result applies to arbitrary functions, including the gradient test of [the simultaneous cut, §6](WILSON_SHIFT_PAIR_FORCE.md#6-a-single-ordinary-rayleigh-quotient). Suppose $\beta\to\infty$, $\beta\ge c_0\log L$ for a fixed $c_0>0$, and $\log(2+\beta)=o(L)$. For every fixed $a>0$, outside a $\mathcal C_I$-measurable event of probability $\le L^{-a}$, the conditional law has
$$
 \boxed{\displaystyle
     \operatorname{Var}_0(f\mid\mathcal C_I)
      \ \le\ C_{a,c_0}\log(2+\beta)e^{4\beta}\,
             \mathbb E_0\!\left[\sum_{t=1}^{L-1}\sum_{e\in I}
                          |D_{t,e} f|^2\,\middle|\,\mathcal C_I\right] .} \tag{2}
$$
The derivatives use the unit quaternion metric. At every successful exterior (2) holds for all smooth functions of the moving links and by closure in the form domain. It gives a lower bound for the **conditional** diffusion spectrum much larger than $\beta/D^2$ when additionally $\limsup_D\beta/\log D<1/2$ at fixed $P$. The proof uses the clean segments from [the earlier strip estimate](WILSON_LOG_STRIP.md#3-forgetting-an-endpoint-in-a-clean-run). That result bounded stationary transfer pairings of cut functions with a finite observed strip. Here the domain is a conditional spatial generator on the periodic cube, the variables run through the entire time period except the anchor, and the reading need not be a cut function. The [wall extension](WILSON_WALL_STRIP.md#1-the-statement) concerns a different transfer estimate with fewer spatial links revealed.

These bounds limit a possible mechanism for the missing lower estimate. Even at positive finite mass the loss of the normalized scores on **one conditional redraw of a whole color through time** tends to zero. One cannot directly lower bound that fractional loss by a positive constant independent of the mesh. The small loss in (1) is compatible with many small, accumulating losses in the moving-cut sum. Section 5 bounds the effect of many successive updates on a specific integrated score, leaving the joint relaxation rate open. The physical infrared bound remains open.

## 2. An angular overlap bound

Write $\mu_v(dx)\propto e^{v\cdot x}dx$ on $S^3$, with Haar probability. For $|v|,|w|\le6\beta$, $|v-w|\le4\beta$, one has
$$
             \int\min(d\mu_v,d\mu_w)
                        \ge c(1+\beta)^{1/2}e^{-2\beta} .         \tag{3}
$$
The exponent and power are optimal for this class of tilts.

Indeed the minimum over the closed unit ball of the maximum of $|v|-v\cdot x$ and $|w|-w\cdot x$ is
$$
 J=\max_{0\le t\le1}
      \big(t|v|+(1-t)|w|-|tv+(1-t)w|\big)\le |v-w|/2 .
$$
The equality follows by minimax for a bilinear objective with affine terms on compact convex sets. The inequality follows by bounding each norm by the norm of the convex combination plus the distance to it, giving $2t(1-t)|v-w|$. There is a minimizing unit $x$ at which both tangent projections of the fields are collinear. If the maximizing combination is nonzero, $x$ must point along it by equality in linear optimization. If it is zero, the fields are collinear and one may complete a minimizing projection to a unit vector orthogonally to their span. In this case of zero combination at an endpoint, a vanishing field causes no difficulty.

It suffices to treat $\beta\ge1$ since the bound for smaller parameters follows by bounded densities. Equality $J=2\beta$ requires $|v-w|=4\beta$ and maximizing $t=1/2$. Both triangle bounds must be equalities, which forces $(v+w)/2=0$ because the two difference vectors are nonzero and opposite. Write $d=(v-w)/|v-w|$ when the fields are distinct. Near all equality cases we may use
$$
      v=a d+b,\qquad w=-c d+b,\qquad b\perp d,\qquad
      3\beta/2<a,c<5\beta/2,\qquad |b|<\beta/2 .
$$
On the compact complement of this neighborhood in the variables $(v/\beta,w/\beta)$ the continuous maximum gives $J\le(2-\eta)\beta$ for some absolute $\eta>0$. A spherical cap of chord radius $1/\beta$ at a minimizing unit vector has measure at least $c_1\beta^{-3}$, and both costs increase by at most 6 there. Since each normalizing integral is at most the maximum of its integrand, this region gives at least $c_2\beta^{-3}e^{-(2-\eta)\beta}$, enough for (3).

In the indicated neighborhood use the whole belt
$$
     |d\cdot x-(a-c)/(a+c)|\le 1/(8\beta),\qquad b\cdot x\ge |b|/2 .
$$
Its Haar measure is at least $c_3/\beta$. Indeed the first coordinate has density proportional to $\sqrt{1-z^2}$ on $[-1,1]$, the interval is inside $[-1/2,1/2]$, and a fixed fraction of the transverse two-sphere satisfies the second condition. Since $|v|-a\le |b|^2/(2a)\le |b|/2$ and likewise for $w$, the two costs here are at most $2ac/(a+c)+1\le (a+c)/2+1\le 2\beta+1$. The normalizing integral for $\mu_v$ is comparable to $e^{|v|}(1+|v|)^{-3/2}$ by the same one-coordinate density. Both densities on the belt are thus at least $c_4\beta^{3/2}e^{-2\beta}$, proving (3). For the opposite tilts $\pm2\beta e_1$ the overlap is the quotient of the integrals against Haar of $e^{-2\beta |x_1|}$ and $e^{2\beta x_1}$, of respective orders $(1+\beta)^{-1}$ and $e^{2\beta}(1+\beta)^{-3/2}$. In particular the cap cost cannot be improved just by the sizes of these fields.

## 3. Applying (3) to all the hidden links at a moving cut

Given $\mathcal C_I$, put each column in a common temporal frame. The time rotation is a known isometry at each site. The chain on one edge has density proportional to
$$
  \exp\!\left\{\beta\sum_{t=0}^{L-1}x_t\cdot x_{t+1}
                   +\beta\sum_{t=1}^{L-1} H_t\cdot x_t\right\},
      \qquad |H_t|\le4 .                                         \tag{4}
$$
The endpoints are fixed, with $x_L$ the transported copy of the anchor link. The four spatial staples in $H_t$ are exterior data. The chains of the different edges are independent given that data.

Select one active time $i_e\in[1,L-1]$ for each hidden edge. Let $X$ consist of those active variables and $Y$ of the remaining hidden variables. Within one chain the law of $X$ given $Y$ is $\mu_v$, $v=\beta(H_{i_e}+x_{i_e-1}+x_{i_e+1})$. Changing $Y$ changes the field by at most $4\beta$. Thus any two conditional laws in this direction have overlap at least $\epsilon=c(1+\beta)^{1/2}e^{-2\beta}$.

Here are the operator details. Given either end of any pair of random records, conditionally draw the other end, then return by conditional sampling. On $L^2$ of the first record this transition is a positive self-adjoint contraction, the product of an expectation operator and its adjoint. If any two rows of the first sampling kernel have common mass at least $\epsilon$, the transition contracts bounded-function oscillation by $1-\epsilon$. Its centered $L^2$ norm is at most $1-\epsilon$. Indeed iterate the oscillation estimate on each centered bounded test, bound the resulting $L^2$ norm by the oscillation, and apply the spectral theorem and density. The reversed product has the same centered operator norm. Conditional on $\mathcal C_I$ these products tensor over columns. On the orthogonal sum of tensor spaces with at least one centered factor the same norm bound holds irrespective of the column count. Therefore for any reading $f$ of $\mathcal C_I$ and $X$ alone,
$$
  \epsilon\,\operatorname{Var}_0(f\mid\mathcal C_I)
             \le\mathbb E_0[\operatorname{Var}_0(f\mid\mathcal C_I,Y)
                                           \mid\mathcal C_I].       \tag{5}
$$
No overlap of the full product rows was used.

For the moving score $W_j$ at tick $i$ choose time $i+1$ on the already processed links and $i$ on the others. These are the only active variables in that score outside the record. Through tick $n-2$ the integer score at $i+2$, denoted by $W_b$ with $b=(i+1)M$, is a function of $(\mathcal C_I,Y)$. It predicts $W_j$ with ordinary squared error at most $2(\xi_j-\xi_b)/p$ by [the two-sign calculation (4)–(6)](WILSON_SHIFT_FORCE.md#2-passing-from-a-random-closing-to-the-ordinary-measure). Here $p=1+\rho$, and $\xi_j$ is the auxiliary squared norm decreasing to $\rho$. In detail conditioning the squared difference on agreement costs at most $2/p$, and the auxiliary errors telescope by reverse martingale orthogonality. Since $p v_j\ge7\xi_j/8$, (5) gives
$$
    \frac{\mathbb E_0\operatorname{Var}_0(W_j\mid\mathcal C_I)}{v_j}
       \le\frac{16}{7\epsilon}\log(\xi_j/\xi_b).
$$
Each adjacent logarithmic decrement is counted at most $2M$ times. At the final tick use the bound one directly. Summing proves (1). At a uniformly sampled position independent of the field, the normalized score can thus be recovered in mean square from the same record and its index. This says nothing about recovering its small difference across that position at the scale $\sqrt{DM}$.

### A forward estimate with no sphere geometry

There is an alternative proof of (5) with $\epsilon=c e^{-8\beta/3}$. It only uses the two conditionally independent sides of (4) given one active site, and the bound $4\beta$ on the oscillation of each log likelihood ratio when changing the input. The argument also applies to general product channels with these two properties.

For two inputs take their output laws $P,Q$ and write $dP/dQ=R_1R_2$. Under $Q$ the factors are independent, of mean one, with $R_i\in[e^{-a_i},e^{B-a_i}]$, $B=4\beta$, $0\le a_i\le B$. Interchange the two inputs if needed to have $a_1+a_2\le B$. By separate concavity the smallest value of $\mathbb E_Q\min(1,R_1R_2)$ on these intervals is obtained by replacing each factor with its two-endpoint distribution of the same mean. If $a_1+a_2\le 2B/3$, the lower endpoints give overlap at least $e^{-2B/3}$. Otherwise some $a_i>B/3$ and the probability of its upper endpoint is at least $(1-e^{-B/3})e^{-2B/3}$. On that event the product is at least one. The bound for small $B$ follows from $R_1R_2\ge e^{-B}$ in this orientation. Use the two conditional products as above. This proof yields a vanishing bound in (1) for $\limsup_D\beta/\log D<3/8$.

## 4. Uniform conditional gradient inequality on a high-probability set

The proof of (2) proceeds from short pinned intervals to the whole column. Fix an exterior. On an arbitrary interval of $k$ free sites of (4) with pinned endpoints, let $\mu$ denote its law. For every $f$,
$$
 \operatorname{Var}_\mu f
     \le 2k e^{4\beta}\sum_{i=1}^k
                   \mathbb E_\mu\operatorname{Var}_\mu(f\mid x_{\ne i})
     \le \frac{8k}{7}e^{4\beta}\,\mathbb E_\mu|\nabla f|^2 .         \tag{6}
$$
For the first inequality connect two independent samples $x,y$ by replacing the prefix of $x$ by that of $y$ one site at a time. Each intermediate configuration has density at most $e^{4\beta}$ relative to $\mu$. Indeed swap the prefixes in the two samples simultaneously. Every external field contribution and every bond inside either piece cancels. The two terms on the single crossing bond change their total exponent by at most $4\beta$. Marginalize to one configuration. Bound the squared total difference by $k$ times the sum of squared successive changes. At site $i$ subtract the same conditional mean given all other sites in each of the two consecutive readings. The squared difference is bounded by twice the sum of the two resulting squared deviations. Use the density bound for both, then the factor $1/2$ for variance by independent sampling. The second inequality uses the [one-link bound](WILSON_SHIFT_PAIR_FORCE.md#2-a-one-link-poincaré-bound-uniform-in-the-staples), whose minimum over all tilt lengths is $7/4$.

### Separators

Let
$$
       m=\lceil 4\log(2+\beta)\rceil+5,\qquad h=K m ,
$$
with $K$ a fixed integer specified below. In each chain use separator sites $h,2h,\ldots$ strictly before $L$. Each complete interval of $h$ steps splits into $K$ runs of $m$ steps. Require at least one run in each complete interval, on every chain, whose interior fields have $|H_t|\ge3.9$ and consecutive interior directions $H_t/|H_t|$ at chord distance at most $0.1$. These are [the clean-run conditions](WILSON_LOG_STRIP.md#2-a-record-test-whose-failure-has-small-operator-norm). Their truth is determined by the record alone.

Failure in one run forces at least one of at most $5m$ face prices $S_f=1-\Re U_f$ above $1/5000$ in the **actual** field. Otherwise $H_t\cdot x_t\ge4(1-1/5000)$, the normalized field is within $0.02$ of $x_t$, and consecutive $x_t$ have the same chord bound. Candidate faces are disjoint between the $K$ runs. By [the simultaneous face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound), a specified choice of $K$ witnesses has probability at most $2^{3K/4} e^{-\beta K/20000}$, using the exponential moment at coefficient $1/4$. Union over choices and intervals and edges gives failure probability at most
$$
                3 L^4(5m\,2^{3/4} e^{-\beta/20000})^K .
$$
For large $\beta$ the parenthesis is at most $e^{-\beta/40000}$. Choose $K>40000(a+4)/c_0$. This proves the required exception estimate.

On the successful set the effective kernel between any two successive separator sites, obtained by integrating the interior spins, has log cross ratio at most $1/10$ for sufficiently large $\beta$. In fact [the clean-run coupling calculation](WILSON_LOG_STRIP.md#3-forgetting-an-endpoint-in-a-clean-run) gives the explicit bound
$$
 \sup_{x,x',y,y'}\log\frac{K_m(x,y)K_m(x',y')}{K_m(x,y')K_m(x',y)}
          \le 2\beta\left(\tfrac23\,4^{3-m}+8e^{-\beta/10}\right)
$$
on a clean subrun. This finite inequality holds for the stated $m$, by the recursions (6) in that proof. It only needs the two local field conditions and sufficiently large $\beta$. The right hand side tends to zero. Multiplication by positive endpoint factors preserves the bound. Integrating with arbitrary positive kernels on either side cannot increase it, as seen by integrating the cross-product inequality in the four interior endpoints. This use of a short clean subrun allows the rest of each interval to be arbitrarily disordered.

### From endpoint control to the interior generator

In the marginal law of the separator sites on a single chain, split them into the two parities of their indices along the chain. At fixed values of one parity the other sites are independent. Changing one neighboring site changes a normalized one-site conditional density by a ratio in $[e^{-1/10},e^{1/10}]$, by the log cross ratio just proved. Its total variation change is at most $q=e^{1/10}-1$. Couple the next parity site by site by maximal couplings. The expected number of disagreements is at most $2q$ times their previous number, by the triangle inequality over the two neighbors. Two successive updates on opposite parities therefore contract the Lipschitz seminorm for Hamming distance on the starting parity by $(2q)^2$. This gives the same bound for the centered $L^2$ operator norm of the two-update transition. Indeed every bounded test has finite Hamming seminorm. Upon iteration its oscillation is bounded by that seminorm times the finite site count times $(2q)^{2k}$ after $k$ pairs of updates. Apply the spectral argument of §3 on this fixed finite chain. It follows that the maximal correlation of the two parities is at most $2q$.

For a centered reading $f$ of the entire chain let $P_0,P_1$ be conditional expectations given the respective parities of separator sites. Then
$$
    (1-2q)\operatorname{Var}_\mu f
                  \le\sum_{b=0}^1\mathbb E_\mu\operatorname{Var}_\mu
                                        (f\mid\text{parity }b).
$$
Indeed for $u,v$ centered functions of the two parities, $\|u+v\|^2\le(1+2q)(\|u\|^2+\|v\|^2)$. The adjoint inequality gives $\sum_b\|P_b f\|^2\le(1+2q)\|f\|^2$. If a parity is empty take its centered projection to be zero. Given one parity the remaining sites form independent intervals of at most $2h$ free spins, including the end intervals. Apply (6) with tensorization of variance over intervals. Finally tensor over the different independent chains. This proves (2), with for instance $32h e^{4\beta}/(7(1-2q))$ multiplying the sum of gradients.

## 5. Consequences and limitations

Use $B$ for the [time integral of normalized smoothed shift scores](WILSON_SHIFT_PAIR_FORCE.md#6-a-single-ordinary-rayleigh-quotient) with frozen anchor. There $T_0=n-1$, and equations (11) there give
$$
 \|B\|_2^2\ge T_0^2/(1+\mathcal I/4)-T_0,\quad
 \sum_{t>0,e}\|D_{t,e}B\|_2^2\le\beta\mathcal I,\qquad
 \|B\|_\infty\le T_0 e^{\mathcal I/2}.
$$
The second bound uses only the spatial part of the derivation, and the last follows from the clipped numerator and the lower bound $e^{-\mathcal I}$ on its squared norm at every cut. Thus at sufficiently large $D$ at fixed $P$ with $\mathcal I=O(P)$,
$$
 \frac{\mathbb E_0\operatorname{Var}_0(B\mid\mathcal C_I)}{\|B\|_2^2}
 \le C_{a,c_0}(1+\mathcal I)
   \left(\frac{\beta\log(2+\beta)e^{4\beta}\mathcal I}{T_0^2}
                            +L^{-a}e^{\mathcal I}\right).           \tag{7}
$$
Apply (2) on the successful set, using the sup norm on its complement. Under $0<\liminf_D\beta/\log D\le\limsup_D\beta/\log D<1/2$ with a common lower margin for large $P$, the right side tends to zero in the retained ordered limits for every finite selected mass. With an exponent strictly below $1/2$, one could even repeat cyclic updates of the four whole colors a growing number of times at fixed $P$ with little change of this score. In fact if $\eta$ denotes the largest right hand side of (7), any prescribed sequence of $k$ conditional redraws in stationarity has relative mean-square change at most $4k\eta$.

To verify this last claim, let $P_i$ be the successive conditional expectation projections, $u_0=B$, $u_i=P_i u_{i-1}$. Then
$$
 R=\|B\|_2^2-\langle B,u_k\rangle
      =\sum_{i=1}^k\langle (1-P_i)B,u_{i-1}-u_i\rangle
      \le\sqrt{k\eta\|B\|_2^2(\|B\|_2^2-\|u_k\|_2^2)}
      \le\sqrt{2k\eta\|B\|_2^2 R}.
$$
The first bound uses orthogonality at each projection and the resulting norm telescope. The second uses $\|B-u_k\|_2^2\ge0$. The stationary mean-square change is $2R$ by the Markov operator identity and self-adjointness of each update. Thus at $\beta=(11/(3\pi^2)+o(1))\log D$ this change, divided by $\|B\|_2^2$, still vanishes after $\lfloor D^\gamma\rfloor$ entire-color redraws for any $0<\gamma<2-44/(3\pi^2)$, choosing $a>\gamma$. The update count here is an auxiliary Markov time.

The crucial obstruction is that separate conditional gaps do not combine automatically into a gap of the joint law. If $B$ has a substantial nonconstant component, it must be nearly measurable on each of these different records. A quantitative bound on the angle between their conditional expectation spaces on the signal of interest could then be useful. The anchor itself is shared, and the bounds above do not even establish a uniform lower bound for that nonconstant component. The result controls the possible source of slow modes. It gives no uniform lower bound on the accumulated shift loss or on the selected mass.

## 6. Finite checks

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_shift_stiffness.py | diff -u data/wilson_shift_stiffness.json -
~~~

The checker integrates the opposite-pole example in (3) after multiplying its overlap by $e^{2\beta}/\sqrt{\beta}$, with limit $4/\sqrt{\pi}$. It tests the minimax identity, binary endpoint comparison, projection inequalities, prefix swaps and logarithmic decrement count. The discrete chains are algebra checks for the Gibbs steps. They do not test the unknown collective estimate.
