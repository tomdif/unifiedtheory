# A weaker vacuum pressure test for the four-dimensional Wilson gap

Research draft · [Physical extraction and field implication](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md) · [Four-length theorem](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) · [Individual level comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md)

This is a conditional estimate on **physical periods**. Under the same rectangular assumptions as the companion four-length theorem, a dimensionless vacuum correction below $3/(4\log L)$ by any fixed relative margin eventually suffices for separation above finitely many levels. The more general test below uses averages. It allows a divergent sum of corrections on dyadic scales. The missing dynamical step is to establish the test on an actual continuum extraction.

## 1. Statement and normalization

Use [K1344](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) with a common full bulk subtraction. For all real periods above $R$ the same symmetric function has the representations
$$
 Z(T,X)=\sum_j e^{T\eta_j(X)},\qquad
 h(X)=\eta_1(X)=\max_j\eta_j(X)\ge0.
$$
Each sum is finite in value. The ordered list can be infinite and counts integer multiplicities. Take $L=L_0 e^u$, $L_0>R$, and write
$$
 W(u)=Z(L,L,L,L),\qquad c(u)=Lh(L,L,L),\qquad
 A(u)=\int_0^u c(v)\,dv,\qquad G(u)=\exp(4A(u)/3).
$$
For the periodic isotropic Wilson model, [D216](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md) gives $c(u)$ as the limit of $(LD)^4[w_b(LD,LD,LD)-f_b]$, using tick lengths tending to $L$ in physical units. Here $D$ is the number of ticks per unit, $w_b$ the infinite-clock vacuum log per four-site on the spatial box and $f_b$ the full bulk log per four-site. All auxiliary rectangles use the actual bare coefficient of the reference on which they are evaluated.

**Sufficient condition.** It suffices that
$$
                   G(u)-G(u-1)\longrightarrow0.                 \tag{1}
$$
The $1$ in this window can be replaced by any fixed positive number by monotonicity and finite subdivision. Changing $L_0$ just translates the argument and rescales $G$ by a fixed factor on the common tail.

Under (1), $W$ is bounded and $c\to0$. Consequently [K1345–46](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_four.md) give some $k\ge1$ and $\mu>0$ such that, for all sufficiently large $a=\min X$ with $\max X\le4a$,
$$
       \max_{1\le j\le k} a|\eta_j(X)|\le e^{-\mu a},
             \qquad \eta_{k+1}(X)\le-\mu.                      \tag{2}
$$
A missing exponent is $-\infty$. In particular $W\to k$ exponentially in $L$. Section 5 gives the extra hypotheses for a statement about local continuum fields.

Some useful forms of the test are as follows.

* If $\int_0^\infty c<\infty$, (1) holds. This includes [D220](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md), summability on an increasing mesh of lengths tending to infinity with bounded successive ratios, by $c(u+t)\le e^{4t}c(u)$ for $t\ge0$.
* If $\limsup_{u\to\infty}u c(u)<3/4$, then $G(u)=O(u^p)$ for some $p<1$ and $G'=(4/3)cG\to0$. The hypothetical profile $c(u)=\alpha/(1+u)$ with $0<\alpha<3/4$ meets the test and fails dyadic summability. The example compares the input inequalities only. The conclusion (2) rules out this exact tail in an admissible rectangular theory.
* The borderline upper bound $c(u)\le\frac{3}{4u}(1-1/\log u)$ for large $u$ also suffices, since $G(u)=O(u/\log u)$. The [endpoint argument](WILSON_SCALE_ENDPOINT.md) treats the constant $3/4$ itself. The [strict growth improvement](WILSON_SCALE_MARGIN.md) goes further by a nonnumerical absolute margin.

## 2. An integrality obstruction to growth

Power-sum monotonicity gives that $\log Z/\prod t_i$ is nonincreasing in every length. Taking one clock to infinity gives the same assertion for $h(X)/\prod X_i$. This proves the comparison of $c$ above and, in particular,
$$
         c(u)\le \frac4{1-e^{-4}}\int_{u-1}^u c(v)\,dv.        \tag{3}
$$
The clock sums can be differentiated at interior points by comparison to an earlier clock. Local boundedness and separate convexity of $\log Z$ give joint continuity by secant bounds. Each partial derivative is continuous by squeezing between neighboring secants, as in K1347. The same local continuity argument applies to $h$, a separately convex limit of clock-normalized logs.

Set $D_j=-L\eta_j(L,L,L)$ and $a_j=e^{-D_j-c}\in(0,1]$. With $S=\sum a_j=e^{-c}W$ and $E=\sum -a_j\log a_j$, symmetry of the four readings gives
$$
 W'=-4\sum_j D_j e^{-D_j}=4e^c(cS-E),\qquad
 P:=\sum_{D_j>0} D_j e^{-D_j}\le cW-W'/4.                      \tag{4}
$$
Here and below a prime on a function of $u$ denotes its logarithmic scale derivative. This identity uses only clock derivatives of the trace.

For $f(x)=-x\log x$ on $[0,1]$, $f(0)=0$, the discrete list implies
$$
                         E\ge f(\{S\}),                          \tag{5}
$$
where braces mean fractional part. For a finite list, fix the sum of any two fractional entries and move the pair to an endpoint of its admissible segment. Concavity permits choosing an endpoint with no larger total $f$, and at least one entry becomes zero or one. Repeat until at most one fractional entry remains. For an infinite list take partial sums and use continuity of the periodic extension, since $f(0)=f(1)=0$.

At any point where $W=m+2/e$ for an integer $m\ge1$ and $W'\ge0$, one must have
$$
                    W(1-e^{-c})>1/e.                             \tag{6}
$$
Indeed, put $d_0=W-S$. If $d_0\le1/e$ then $x=\{S\}=2/e-d_0\in[1/e,2/e]$. The increasing function $x+f(x)$ equals $2/e$ at $1/e$, so $E\ge f(x)\ge d_0$. But (4) gives $E\le cS\le(e^c-1)S=d_0$. The latter inequality is strict if $c>0$, and $f(2/e)>0$ excludes $c=0$. This proves (6). If $cW\to0$, any sufficiently late first upward crossing of these values is impossible. A fixed value above the trace at the start of that tail then bounds the entire future trace.

The crude bound $W\le W(0)\exp(4A)$ from (4) already proves the version with $1/4$ in place of $3/4$. The improvement comes from controlling the rate at which positive $D_j$ can move toward zero.

## 3. Transport when all three spatial lengths vary

We use [GBR1186–87](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md) one coordinate at a time. It is important to restore the planar subtraction in that comparison. Fix the two spectators $Y$, write $x$ for the remaining spatial coordinate, and let
$$
 \beta=\lim_{x\to\infty}h(x,Y)/x\ge0,\qquad
 \widetilde\eta_j(x)=\eta_j(x,Y)-\beta x,\qquad
 \widetilde h(x)=h(x,Y)-\beta x.
$$
The limit exists by normalized monotonicity. The planar function $e^{-\beta T x} Z(T,x,Y)$ has both positive spectral readings, the same multiplicities, and largest exponent $\widetilde h(x)\ge0$. Convexity of $h(x,Y)$ and the limiting slope $\beta$ make $\widetilde h$ nonincreasing. Each real reading extends in its clock to $\Re z>R$ with modulus bounded by the reading at $\Re z$. These are precisely the inputs of the [two-axis comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md) and the individual-level determinant argument. No joint complex extension in all lengths is required.

For clarity, the individual bound uses that the regularized product over $e^{\tau\widetilde\eta_j}$ defines an entire determinant in the spectral variable for arbitrarily short $\tau>0$. Its logarithmic series starts at any $N$ with $N\tau>R$. The real product estimates and the slit-disc argument of GBR1188–90 extend its coefficients normally to complex $x$. Its zeros $w$ at $\Re x\ge a>R$ obey $|w|\ge e^{-\tau\widetilde h(a)}$. Applying the sector bound GBR1192 to $(1-z)/(1+z)$, $z=e^{-\tau(\widetilde h(a)+\varepsilon)}/w$, and taking $\tau,\varepsilon\downarrow0$ gives
$$
 |\widetilde\eta'_j(x)|\le
       \frac{\widetilde h(a)-\widetilde\eta_j(x)}{x-a},\qquad x>a.
$$
Here the derivative is in $x$. The estimate holds almost everywhere for the locally Lipschitz ordered levels, including across changes of branch. Restoring the slope gives
$$
 |\partial_x\eta_j(x,Y)|\le 2\beta+
               \frac{h(a,Y)-\eta_j(x,Y)}{x-a}.                  \tag{7}
$$
The right side is nonnegative by the preceding planar inequality. In particular $0\le\beta\le h(x,Y)/x$.

For a fixed present rank the ordered exponent is jointly locally Lipschitz in the spatial lengths. Indeed, on a compact box choose $a$ below its shortest side. The bound (7) is at most $C(1+|\eta_j|)$ there, with $C$ uniform in the spectators. Rank is constant along each coordinate by [A72](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md). Integrating from one base point along three successive coordinate segments first bounds the values and then the Lipschitz constants. To bound a diagonal difference, telescope over the same three coordinates and integrate (7) along each segment, using $h(x,Y)/x$ for $\beta$. After division by the increment, continuity lets the bounds converge to the ones at the starting cube. This avoids assuming that coordinatewise exceptional sets miss the diagonal.

Choose $a=\delta L$ with $0<\delta<1$ and $a>R$. Normalized monotonicity gives $L h(a,L,L)\le\delta^{-3}c(u+\log\delta)$. At almost every $u$,
$$
 -D'_j\le \left(\frac3{1-\delta}-1\right)D_j
       +6c(u)+\frac{3\delta^{-3}}{1-\delta}c(u+\log\delta).
                                                                    \tag{8}
$$
In fact $-D'_j$ includes $-D_j$ from the prefactor $L$, followed by three spatial contributions each bounded using $L^2$ times (7). A common differentiability set works for the countable list, and the difference estimate allows the auxiliary $\delta$ to be chosen at each point. On compact scale intervals the same calculation with absolute values bounds $|D'_j|\le C(1+|D_j|)$ uniformly in $j$.

The coefficient tending to $2$ in (8) is the difference from the [two-axis transport estimate K1335](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_plateau.md). In that estimate only one spatial side moves and the leading coefficient cancels. Its $c^{3/2}$ test for two fixed spectators cannot simply be used for the four-dimensional cube.

## 4. A bound on trace growth and completion of the test

We prove the stronger intermediate estimate
$$
 G(u)-G(u-1)=O(1)\quad\Longrightarrow\quad
                  W(u)\le C G(u).                              \tag{9}
$$
If $G$ is bounded, (4) proves this directly and (3) gives $c\to0$. Hence assume $G\to\infty$. A bounded increment implies $G(u-1)\ge G(u)/2$ eventually. From (3) and the definition of $G$,
$$
 c(u)G(u)\le C G(u)\log\frac{G(u)}{G(u-1)}
             \le C' [G(u)-G(u-1)].                              \tag{10}
$$
Thus $G'=O(1)$ and $G(u)=O(1+u)$.

Set $d=G^{-1/8}=e^{-A/6}$, so $d'=-cd/6\le0$. Use $\delta=d$ in (8). Then $dL\to\infty$, $G(u+\log d)\ge G(u)-O(\log G(u))\ge G(u)/2$ eventually, and both corrections $c$ in (8) are $O(G(u)^{-1})$. For $D_j\ge d$ the additive error divided by $D_j$ is $O(d^{-4}/G)=O(G^{-1/2})$. Hence for some fixed $K$ and all large $u$,
$$
            -D'_j\le \alpha D_j\quad (D_j\ge d),\qquad
            \alpha=2+K d,\qquad \alpha'\le0.                   \tag{11}
$$

Use the truncated sum $N=\sum_j e^{-\max(D_j,d)}$. It obeys
$$
         e^{-d-c}W\le N\le W,\qquad
         N'\le \alpha P-d'N.                                    \tag{12}
$$
For the derivative use (11) above the cutoff and $-d'e^{-d}$ below it. The inequality holds almost everywhere also for ties. To justify summation, on a compact interval an earlier clock $rL>R$ with fixed $r<1$ bounds $\sum_j e^{-rD_j}$ uniformly. The ordered lists therefore have uniformly diverging positive tails if infinite. The bound $C(1+|D_j|)e^{-D_j}$ from §3 gives locally uniformly summable derivative tails by comparison with this earlier clock. Thus the sum is locally absolutely continuous and the a.e. inequalities pass to it.

Put $Q=N+\alpha W/4$. Equations (4) and (12) cancel the trace derivative,
$$
 Q'\le \alpha cW-d'N\le
   \left(\frac{\alpha}{e^{-d-c}+\alpha/4}+\frac d6\right)c Q
   \le (4/3+C d)c Q.                                             \tag{13}
$$
In the last step $c=O(d^8)$ and $\alpha=2+O(d)$. The constant $4/3$ is $2/(1+2/4)$. The error integrates to a finite number since $\int c d\,du=-6\int d'\,du$. Integration yields (9).

For explicit arithmetic, choose $M$ with $cG\le M$ on the tail. Eventually $c\le d\le1/4$ and $c(u+\log d)\le 2M d^8$. In (11) take $K=4+M$, since
$$
             \frac{3}{1-d}+6M d^6+\frac{6M d^3}{1-d}\le4+M.
$$
The denominator in (13) is at least $1-2d+\alpha/4\ge1$. Subtracting $4/3$ shows that $C=6+M$ suffices. A fixed cutoff $d>0$ used also for $\delta$ would instead leave a leading speed $v=3/(1-d)-1>2$ and a growth coefficient at least $v/(1+v/4)>4/3$ by this argument. The moving cutoff is what removes that loss. Run [the scalar check](scripts/wilson_scale_closure.py) with Python 3 to reproduce [the arithmetic record](data/wilson_scale_closure.json). It also checks (5) on a finite rational grid. The proof for general lists is in §2.

Under (1), (10) now gives $cW\to0$. The crossing argument (6) bounds $W$, and (3) or (10) gives $c\to0$. These are exactly the sufficient special case of K1345, so (2) follows.

**A variant allowing intermittent larger increments.** Under the bounded-increment hypothesis of (9), $W/G$ has a finite limit when $G\to\infty$. Indeed (13) makes $Q G^{-1}\exp(-C\int^u c d)$ nonincreasing, and $Q/W\to3/2$. Suppose there are intervals $[u_i,v_i]$ with $u_i\to\infty$, $G(v_i)\ge(1+\rho)G(u_i)$ for some fixed $\rho>0$, and
$$
             \sup_{u_i\le u\le v_i}[G(u)-G(u-1)]\to0.
$$
A positive limit of $W/G$ would force $W(v_i)-W(u_i)\to\infty$. By (9)–(10), $cW$ is uniformly small there, so (6) prohibits even a gain greater than one. A zero limit gives $cW\to0$ everywhere by (10). Thus these intermittent intervals also suffice for (2).

## 5. The remaining Wilson input

For the application, use [D216–21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/plateau.md) on a single extraction preserving all field limits. This requires the [A6 reference pressure bound](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md) uniformly at the actual bare coefficients. The positive ordinary transfer and exchange of the four axes give the rectangular setting above. For the upper ordered limit of log thermal trace in Perron units per original spatial volume, D217 gives
$$
         0\le p_{\mathcal E}(t)\le t^{-3}c(\log(t/L_0))
                            \le t^{-3} e^{-\mu t}
$$
at large integer physical clocks, using (2). The [bounded-observation estimate D67](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/direct.md) and the approximation, separated-copy, ordered-limit, reconstruction and density hypotheses of [D57](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/clocks.md) then give $E_H((0,\mu))=0$ for the chosen continuum fields.

Conversely, if those inputs hold and the reconstructed spectrum accumulates at zero from above, one necessarily has
$$
 \limsup_{u\to\infty}[G(u)-G(u-1)]>0,\qquad
 \limsup_{u\to\infty}u c(u)\ge 3/4.
$$
This is a constraint on the large physical volume behavior of the vacuum correction. The [short-time trace window](WILSON_THERMAL_COUNT.md) concerns lattice clocks and supplies no such control at arbitrarily large physical periods. The pressure test, the requisite continuum construction and vacuum uniqueness remain open. The argument yields no explicit numerical mass and makes no assertion of uniformity across different extractions.
