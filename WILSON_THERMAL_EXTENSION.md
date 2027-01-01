# A bounded likelihood test for Wilson thermal cuts

Research draft · [Earlier link omissions](WILSON_THERMAL_BOUND.md) · [Finite checks](scripts/wilson_thermal_extension.py) · [Record](data/wilson_thermal_extension.json)

At a proposed gap exponent one can weaken the entropy test [D249](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md). The new observable takes values in $[0,1]$. A second test in §3.1 uses only the histogram of one count for each local field and grid. It charges the square root of the information in each configuration, capped at the spatial volume scale. Rare configurations can therefore have much larger information than the old mean bound permits. The proof uses concentration of a whole layer of signs under conditional independence.

**Status.** This is a conditional spectral criterion. It preserves the proposed exclusion interval and works also on the three records omitting one quarter of the links. There is a strict improvement at fixed exponents for general positive transfer rings. Under the available Wilson trace bounds, obtaining *any* power saving still requires a power saving in the original problem, possibly with a smaller exponent. No such saving for Wilson is proved here.

## 1. The observable

Use the ordinary isotropic $SU(2)$ Wilson law of D249 on the original periodic cube, $D$ fine ticks per physical unit, $s=PD\in4\mathbb N$. Let $X_j$ be a spatial cut and $K$ the positive symmetric physical transfer in Perron units. For random variables under this law put
$$
 i(U;V\mid C)=\log\frac{d\mathbb P_{UV|C}}{d(\mathbb P_{U|C}\otimes\mathbb P_{V|C})}(U,V),
 \qquad g_L(t)=\min\{1,\sqrt{t_+/L}\},\qquad
 R_L(U;V\mid C)=\mathbb E g_L(i(U;V\mid C)).
$$
Here $L>0$ and $t_+=\max(t,0)$. The conditional laws are taken at the observed $C$. Use $L=P^3$, $q=\lceil a\log P\rceil$, $a>0$, $r=qD$, $u=D$. Write $R=R_{P^3}(X_0;X_r\mid X_{r+u})$ and $J=\mathbb E i(X_0;X_r\mid X_{r+u})$. At the cuts $x,y,z$ the logarithm is
$$
 i=\log\frac{K^r(x,y)K^s(z,z)}{K^{r+u}(x,z)K^{s-u}(y,z)} .         \tag{1}
$$
A scalar normalization of $K$ cancels. No estimate of the entropy of an individual continuum cut is used.

Under the single-reference pressure, independent-translation and reconstructed field hypotheses of [D240–257](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md), the following implication holds for $0<\delta\le3$ in the same ordered limits or on a common subsequence.
$$
 \boxed{\limsup_{D\to\infty}R\le P^{-\delta/2+o(1)}
       \quad\Longrightarrow\quad E_H((0,\delta/(2a)))=0.}          \tag{2}
$$
For example, the hypothesis follows if $i_+\le P^{3-\delta+o(1)}$ except with probability $P^{-\delta/2+o(1)}$, with no restriction on its size there. More precisely the hypothesis can be tested by the integrated tail
$$
                  R=\int_0^1\mathbb P(i>P^3 t^2)\,dt.
$$

## 2. Transporting the bounded cost

For a log density ratio $Z=\log(d\mathbb P/d\mathbb Q)$ under $\mathbb P$, write $Z_-=(-Z)_+$. Then $\mathbb E Z_-\le1/e$ by $-x\log x\le1/e$ on $[0,1]$. In particular
$$
 R\le \sqrt{(J+1/e)/P^3},\qquad \mathbb E g_L(-Z)\le (eL)^{-1/2}=:\epsilon_L .
                                                                    \tag{3}
$$
The function $g_L$ is increasing and subadditive on the reals, by the positive part inequality, the square-root inequality and truncation. The conditional information densities obey the chain rule **pointwise**, for example
$$
 i(U,W;V\mid C)=i(U;V\mid C)+i(W;V\mid U,C).
$$
Consequently discarding a variable on either side increases $R_L$ by at most $\epsilon_L$. The discarded term can have either sign. For a conditional Markov chain one can first adjoin a redundant variable at zero cost and then discard. No convexity of the capped cost is assumed.

Let $q<l<P/4$ be integers and put $C_- = X_{lD-s/2}$, $C=(C_-,X_{lD})$. Abbreviate $Y_j=X_{jD}$. The ring Markov property and the chain rule give
$$
 i(Y_0;Y_q\mid C)=
 \sum_{j=q}^{l-1} i(Y_0;Y_j\mid Y_{j+1},C_-).
$$
Indeed the log densities of $Y_0$ conditional on $C_-$ and the successive $Y_j$ telescope, since $Y_j,C_-$ separate $Y_0$ from $Y_{j+1}$. Each summand equals
$$
 i(Y_0;Y_j\mid Y_{j+1})-i(C_-;Y_j\mid Y_{j+1}).
$$
Here $Y_0,Y_{j+1}$ separate $C_-$ from $Y_j$. The first term costs at most $R+\epsilon_L$ for $L=P^3$ by inserting $Y_{j-q}$ between $Y_0$ and $Y_j$, discarding $Y_0$ and using stationarity. The $j=q$ case already has cost $R$. The subtracted term costs at most $\epsilon_L$. This proves
$$
 R_L(Y_0;Y_q\mid C)\le(l-q)(R+2\epsilon_L),\qquad L=P^3.            \tag{4}
$$

## 3. Concentration under the comparison law

Use the sparse layer of [D254](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#2-sparse-signs-inside-the-two-cuts) at spatial spacing comparable to $P^\eta$, $0<\eta<1$, with $M\asymp P^{3-3\eta}$ sites. Use
$$
 n=\lfloor\log P/\log\log P\rfloor,\quad
 B=2^{-n}(\tau_{2\sigma}-1)^n F,\quad
 l=\lceil(\log P)^6\rceil
$$
for a real bounded local positive-time cylinder $|F|\le1$ and unit $\sigma$ rounded to even ticks. Give each left site a private sign $U_j$ of conditional mean $\theta B_j$. Take $V_j=\tau_q B_j$ on the right and $S=M^{-1}\sum_j U_j V_j$. By translation invariance $\mathbb E S=c_B(q)$, the reflected correlation.

Under the actual law, conditional on $C$, the two readings factor through $Y_0,Y_q$ by separate kernels. Keep $C$ and the conditional marginals of $Y_0,Y_q$, sample those two cuts independently given $C$, then use the same reading kernels. Call this law $\mathbb Q$ on cuts and readings. The full log ratio against it is $Z=i(Y_0;Y_q\mid C)$. The vector $U$ has its actual law given $C$ and is independent of $V$ given $C$ under $\mathbb Q$.

For the next estimate it matters that [D248](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/conditional.md#2-time-reflection-and-the-two-arguments-of-a-pair) controls **all** Walsh coefficients. Write $f_C$ for the conditional density of $U$ against fair independent signs, $\nu$. By Parseval, with $L_0=\lceil(\log P)^4\rceil$,
$$
 A:=\mathbb E_C\int f_C^2d\nu,
 \qquad
 \limsup_{D\to\infty} A
 \le (1+16 n L_0(3/L_0)^{2n})^M=1+o_P(1).                        \tag{5}
$$
Indeed the squared coefficient for a nonempty subset of size $k$ is bounded in the upper mesh limit by $2[8 n L_0(3/L_0)^{2n}]^k$ after averaging over $C$. At each fixed $P$ the sum is finite.

For fixed $V$, fair signs have $\nu(|S|>t)\le2e^{-Mt^2/2}$ by the product bound $\cosh x\le e^{x^2/2}$. Cauchy–Schwarz against $f_C$ gives $\mathbb Q(|S|>t)\le\sqrt{2A}e^{-Mt^2/4}$. Splitting the actual event by $Z>Mt^2/8$ now gives
$$
 \mathbb P(|S|>t)\le\mathbb P(Z>Mt^2/8)+\sqrt{2A}\,e^{-Mt^2/8}.
$$
Integrate from zero to one. For $L=P^3\ge M$ the result with (4) is
$$
 \boxed{|c_B(q)|\le\sqrt{8L/M}\,(l-q)(R+2\epsilon_L)
                            +2\sqrt{\pi A/M}.}                    \tag{6}
$$
In particular the square root acts on the information **before** expectation. Only the comparison law needs the Gaussian tail.

By (2)'s hypothesis the upper mesh limit is at most $P^{-\delta/2+3\eta/2+o(1)}$. The transfer expansion [D256](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#3-from-varying-differences-to-a-fixed-spectral-interval) lower bounds the same correlation on each fixed interval $0<u<v<\delta/(2a)$ by $P^{-av-o(1)}\nu_{P,D}([u,v])$. The spectral measure here is for signed differences of energies. The multiplier $|(1-e^{-2\sigma E})/2|^{2n}$ costs only $P^{o(1)}$ on that interval. Choose $3\eta<\delta-2av$. This removes the interval. The passage to a single fixed difference, the negative tail estimate at physical time near $P/4$, and the field approximation are exactly those in D256–257. In particular this conclusion does not assert uniqueness of a vacuum or existence of the reconstructed field.

### 3.1 A test without conditioning on cut data

Give each right site a private sign $W_j$ with mean $V_j$, independent of the other randomizations given the field. Observe just the **number of agreements**
$$
 T=\#\{j:U_j=W_j\},\qquad p_k=\mathbb P(T=k),\qquad
 b_k=2^{-M}\binom Mk,\qquad
 R_{\rm count}=\sum_{k:p_k>0}p_k g_L(\log(p_k/b_k)).
$$
Only the $M+1$ bin probabilities enter. There is no conditioning variable in this test. At finite mesh and $L=P^3\ge M$,
$$
 \begin{aligned}
 |c_B(q)|&\le 2\sqrt{L/M}\,R_{\rm count}+2\sqrt{\pi/M},\\
 R_{\rm count}
 &\le(l-q)(R+2\epsilon_L)+2\epsilon_L+\sqrt{(\log A+1/e)/L}.
 \end{aligned}                                                       \tag{6a}
$$
Indeed $\mathbb E(2T/M-1)=c_B(q)$. For the first line repeat the likelihood split relative to the fair binomial tail $2e^{-Mt^2/2}$ at threshold $Mt^2/4$. The integral of $2e^{-Mt^2/4}$ over the positive half-line is $2\sqrt{\pi/M}$.

For the second line, projecting a log density ratio to a statistic increases its expected capped cost by at most $\epsilon_L$. Disintegration writes the full log ratio as the statistic's log ratio plus that of the conditional laws on the fiber, so (3) applies. Project the full comparison in §3 to $(U,W,C)$, giving $i(U;W\mid C)$ at this cost. Replace the comparison marginal of $U$ given $C$ by fair signs, adding $\log f_C(U)$ to the log ratio. Its mean is at most $\log A$ by Jensen, so its cost is at most $\sqrt{(\log A+1/e)/L}$. Under the modified comparison the count has exactly the binomial law, irrespective of $W,C$. Project to $T$ and use (4).

Thus it suffices to bound $R_{\rm count}\le P^{-\delta/2+o(1)}$ in the upper mesh limit for the relevant bounded approximating fields $F$ and arbitrarily small fixed $\eta>0$. This replaces a single universal cut test by a family of scalar histograms. One must still control atypical alignment of the two sign layers. The reduction alone supplies no estimate of those histogram tails.

## 4. The same test after link omissions

Use the three records $A,B,R_0$ of [the omission estimate](WILSON_THERMAL_BOUND.md#1-the-finite-inequality), writing $R_0$ for its conditioning record. The symbols $A,B$ in this section denote records. Write $X=X_0$, $Y=X_r$, $C=X_{r+u}$. At finite mesh take $r>2h$, $u>h$, $s-r-u\ge r$ and use the costs $\tau=hJ(r-2h,1)$ and $e_h$ from that estimate. The two likelihoods evaluated on the **same trajectory** satisfy
$$
 \mathbb E|i(X;Y\mid C)-i(A;B\mid R_0)|
     \le T+4\sqrt T,\qquad T=7\tau+14e_h .                          \tag{7}
$$

To prove this, subtract the two log ratios. First change $C$ to $R_0$, using the pointwise version of (3) of the omission estimate. Then insert $A,B$ into the two sides and remove $X,Y$. The result is the sum of the following four log ratios minus the sum in the right column.

| Added | Subtracted |
|---|---|
| $i(X;R_0\mid C)$ | $i(X;R_0\mid Y,C)$ |
| $i(X;C\mid Y,R_0)$ | $i(X;C\mid R_0)$ |
| $i(X;Y,B\mid A,R_0)$ | $i(A;Y\mid X,R_0)$ |
| $i(A;Y\mid B,R_0)$ | $i(X,A;B\mid Y,R_0)$ |

The added terms have sum of means at most $2\tau+6e_h$. The first costs $2\tau$ by the displacement estimate in [§5](WILSON_THERMAL_BOUND.md#5-proof-of-the-sandwich). The second costs $2e_h$ through the two halves of $R_0$. The last two cost $2e_h$ each through the observed separating slabs, also with the entire $B$ record alongside $Y$ in the third term. The upper half of the earlier sandwich bounds the subtracted sum of means by the added sum plus $3\tau+2e_h$. All eight means are nonnegative. For an individual log ratio $Z$ of mean $d$, $\mathbb E Z_-\le\operatorname{TV}(\mathbb P,\mathbb Q)\le\sqrt{d/2}$, using $-x\log x\le1-x$ for $x\le1$ and Pinsker. Thus $\mathbb E|Z|\le d+\sqrt{2d}$. Sum over the eight terms and use Cauchy–Schwarz to obtain (7). Passing to the gauge orbits of the records preserves the log ratios almost surely by the independent randomizations of §2 there.

In particular for any $L>0$ the difference in costs is at most $\sqrt{(T+4\sqrt T)/L}$ by the square-root inequality and Jensen. On the trajectory $b/\log D\to c_G=11/(3\pi^2)$ take $h=\lceil D^\alpha\rceil$ with $3c_G/2<\alpha<1$. Then $T\to0$ at fixed large $P$ by the earlier single-reference estimate. It suffices in (2) to use **any one** of the 64 record choices. Equation (7) controls the random log ratios, which would not follow merely from agreement of their means.

## 5. What can still be deduced about the original mean

Put $Y(j)=\log\operatorname{Tr}K^j$ and suppose $s-r-u\ge r$. A useful finite tail bound is
$$
 \mathbb E e^{i/2}\le e^{Y(r)-Y(s)/2}.                             \tag{8}
$$
To check it, use the comparison density $p_*(x)=K^r(x,x)e^{-Y(r)}$ against cut Haar. Write $i=\log[p(x|y,z)/p_*(x)]-\log[p(x|z)/p_*(x)]$. The exponential of the negative second logarithm has mean one. For the first ratio use
$$
 p(x|y,z)=\frac{K^r(x,y)K^{s-r-u}(z,x)}{K^{s-u}(y,z)}
 \le \frac{K^r(x,x)\sqrt{K^r(y,y)K^r(z,z)}}{K^{s-u}(y,z)} .
$$
This uses positive semidefiniteness and decreasing diagonal powers in Perron units. The marginal density of $y,z$ cancels the denominator, leaving $K^u(y,z)e^{-Y(s)}$. With $v(x)=\sqrt{K^r(x,x)}$, the first ratio therefore has mean at most $e^{Y(r)-Y(s)}(v,K^u v)\le e^{2Y(r)-Y(s)}$. Apply Cauchy–Schwarz.

For $0<t\le L=P^3$, split $i_+$ at $t$ and integrate the upper tail in (8). This gives
$$
 J\le\sqrt{tL}\,R+(t+2)e^{Y(r)-Y(s)/2-t/2}.                     \tag{9}
$$
By the rectangular pressure bound used in [D260](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md#4-a-one-tick-version-and-the-bound-currently-available), $Y(r)=O(P^3/q)$ in the upper mesh limit. Taking $t=C P^3/q$ for sufficiently large fixed $C$ gives $J\le O(P^3/\sqrt q)R$ up to exponentially small errors in that limit. Thus (2)'s hypothesis by itself would recover the D249 mean estimate with exponent $\delta/2$. The argument of §3 preserves the full $\delta$ in the spectral conclusion.

Conversely (3) and D260 currently give only $O(1/\log P)$ for $R$. Even a small positive power of $P$ in (2) is missing. Equations (3) and (9) explain why reducing rare-event costs does not by itself settle the existence of *some* gap.

## 6. Strict separation at a fixed exponent

Here is a comparison family of positive transfer rings. It illustrates a limitation of recovering the mean from the bounded test. The family has no Wilson spatial geometry.

Let $N=\lfloor P^3/q\rfloor$, $\rho=P^{-\delta/2}$. Form a block sum of a single state of transfer 1 and $N$ independent binary spins. In physical time $t$ each spin has transition
$$
             M_t(x,y)=(1+xy e^{-t/q})/2,\qquad x,y\in\{-1,1\}.
$$
On the spin block multiply $M_t^{\otimes N}$ by $e^{-\beta t}$, choosing
$$
          e^{-\beta P}(1+e^{-P/q})^N=\rho/(1-\rho).
$$
At large $P$, $\beta>0$. This is a symmetric semigroup and its $1/D$ power in physical units gives the fine tick. The probability of the spin block in the ring of physical period $P$ is exactly $\rho$. A cut identifies the block, so (1) has zero cost on the other block. In particular $R\le\rho$. For all physical $t>0$ the log trace is at most $\log 2+N e^{-t/q}\le\log 2+P^3/(e t)$.

For one spin the expected log kernel at displacement $t$ equals
$$
 h_t=\sum_{a=\pm1}
    \frac{(1+a e^{-t/q})(1+a e^{-(P-t)/q})}{2(1+e^{-P/q})}
                     \log\frac{1+a e^{-t/q}}{2}.
$$
The information is $j=h_q-h_{q+1}-h_{P-1}+h_P$. The last two terms cancel to exponential accuracy. At $q,q+1$ replacing the second factor and denominator correction by one costs exponentially little. The resulting function of $x=e^{-t/q}$ has derivative $\operatorname{arctanh} x$. Hence $qj\to e^{-1}\operatorname{arctanh}(e^{-1})>0$ and
$$
                 J=\rho N j=P^{3-\delta/2+o(1)}.
$$
This violates the D249 requirement with the *same* $\delta$ while satisfying (2)'s test. At $\rho$ fixed in $(0,1/2)$ it also shows why the order of D260 alone leaves no power gain. Indeed the spin-block log ratio is a sum of independent variables. Each has bounded second moment at large $P$ by (1) with $q,q+1,P-1,P$ and the displayed binary kernels. Its mean is of order $1/q$, so Chebyshev gives $R\asymp1/q$ in this fixed-weight variant, with the upper bound from (3).

Strictly positive entries can be arranged. If $G$ generates the block semigroup and $d$ is the state count, add $\varepsilon\mathbf1\mathbf1^T/d$ to $G$ and subtract the new top eigenvalue times the identity. The off-diagonal entries of this generator are positive, so all its positive-time exponentials have positive entries by a scalar shift and the exponential series. Eigenvalue displacement bounds increase the log trace by at most $t\varepsilon$. For each $P$ choose $0<\varepsilon<P^{-10}$ small enough to change $J,R$ by less than $P^{-5}$. This is possible by continuity of finite entropies and boundedness of the capped cost on disappearing atoms. The physical clocks in the comparison do not vary with $D$. No uniform perturbation size in the dimension is required.

## 7. Checks

Run `python3 -B scripts/wilson_thermal_extension.py --write` to regenerate the record. The script enumerates small positive transfer rings, verifies the likelihood decompositions, the analogue of (7) on two-link examples, the tail bound and finite sign and histogram comparisons. It evaluates the one-spin formula for the comparison family without constructing the exponentially large state space. These floating-point tests do not check the analytic continuation, the ordered limits or the field hypotheses.

For a check with both score bounds below one, the script uses 256 independent binary rings of period 24 with one-step eigenvalue ratio 0.32. The readings are the spins at ticks 0 and 2. Summing the four-category multinomial law gives a mean absolute score of 0.1050, bounded by 0.6422 from (6) and 0.3514 from (6a). This tests the finite likelihood and concentration estimates with the conditional second moment computed directly. The binary model supplies no test of the Wilson translation estimate (D248).

[The Lean file](UnifiedTheory/Audit/WilsonThermalExtension.lean) checks nine finite inequalities, including subadditivity, the change of cutoff, the sum of eight errors and the low part of (9). The analytic and probabilistic inputs remain separate.

~~~sh
lake build UnifiedTheory.Audit.WilsonThermalExtension
lake env lean scripts/CheckWilsonThermalExtension.lean
~~~
