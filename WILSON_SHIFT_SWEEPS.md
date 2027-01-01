# Spatial updates of a single intermediate Wilson slice

31 December 2026 · Research argument for review · [Signed loss](WILSON_SHIFT_FORCE.md) · [Gaussian interpolation](WILSON_SHIFT_FLOW.md#5-exact-dissipation-on-a-continuous-cut) · [Lean algebra](UnifiedTheory/Audit/WilsonShiftSweeps.lean) · [Checks](scripts/check_wilson_shift_sweeps.py) · [Record](data/wilson_shift_sweeps.json)

For a test that allows every link to change, see the [two-ended construction and local reflections](WILSON_SHIFT_COLUMNS.md#7-a-deterministic-test-in-order-d-sweeps) on the ordinary law.

## 1. A necessary stability property for a gapless limit

Work on the periodic four-dimensional $SU(2)$ Wilson lattice at the actual bare coefficient $\beta\ge1$, $D$ ticks per physical unit and $L=PD=2n\ge8$ ticks per side. Use every electric sector and the usual gauge-projected transfer $Q$. Write $H$ for a half-period spatial translation and also its action on fields and functions. Define
$$
       \chi=\frac{\operatorname{Tr}(H Q^L)}{\operatorname{Tr} Q^L},
       \qquad \rho=\frac{1-\chi}{1+\chi},\qquad
       \mathcal I=-\log(1-\chi).
$$
Take the following experiment.

* At time zero keep an anchor $Y$. On the two ends of the open ring use $Y$ or $HY$ according to two fair signs $\sigma,\tau$ chosen **before** multiplication by the Wilson weight. The result after weighting and normalization is the [mixed closing law](WILSON_SHIFT_FORCE.md#2-passing-from-a-random-closing-to-the-ordinary-measure).
* Choose $i$ uniformly from $1,\ldots,n-1$. Transport the spatial slice at $i+1$ back to the frame at $i$ by the intervening time links. Write $x,y$ for those lower and transported upper slices.
* Draw $T\sim N(0,1/(4\beta))$ independently. Set $s=(1+T/\sqrt{1+T^2})/2$, $\sigma_s^2=s(1-s)/\beta$. With $M=3L^3$ and $N$ a standard Gaussian array in $\mathbb R^{4M}$ independent of everything else, observe the single slice
$$
                       Z=(1-s)x+sy+\sigma_s N.
$$
* At the chosen $i,s$, use the conditional law of $Z$ given $Y$. The hidden links, future, and signs have all been integrated out. Let $W=W_{i,s}(Y,Z)=\mathbb E[\sigma\mid Y,Z]$, $\xi_{i,s}=\mathbb E W^2$, with the latter average including $Y$ but keeping $i,s$ fixed.

Let $P_e$ denote the conditional expectation given $Y$ and all the vectors of $Z$ except the one at spatial edge $e$. Write
$$
    \mathcal A=\sum_{e=1}^{M}(I-P_e),\qquad
    \mathcal E_{i,s}=\langle W,\mathcal A W\rangle
             =\sum_e\mathbb E\operatorname{Var}(W\mid Y,Z_{\ne e}).
$$
The law defining these operators depends on $i,s$. A bar denotes the average over those two variables, using the specified distribution of $s$. The estimate is
$$
    \boxed{\displaystyle
       -\log\rho\ \ge\
          c_* (n-1)e^{-2\beta}\,
             \overline{\frac{\mathcal E_{i,s}}{\xi_{i,s}}},
       \qquad c_*=\frac{\sqrt{8\pi}}{16}.}                         \tag{1}
$$
In particular it bounds the **sum** of all $3L^3$ conditional variances. Conditioning on a raw four-dimensional exterior would generally give smaller terms. The field held fixed here consists only of $Y,Z_{\ne e}$ from the preceding experiment.

Consider stationary continuous-time updates of $Z$, with a rate-one clock on each edge. On a ring of the clock, draw that coordinate conditionally given the rest and $Y$. For $a>0$ put
$$
       t_a=aD e^{-2\beta},\qquad
       C_a(i,s)=\frac{\langle W,\exp(-t_a\mathcal A)W\rangle}{\xi_{i,s}} .
$$
Time one gives one update per spatial link on average. This is an auxiliary dynamics. The physical mass bound, under the [one-shift continuum hypotheses](WILSON_ONE_SHIFT.md#1-result-and-quantifiers), is
$$
 \boxed{\displaystyle
       m_{\rm phys}\ \ge\ \frac{c_*}{2a}
          \limsup_P\limsup_D\ \overline{-\log C_a(i,s)}
       \ \ge\ \frac{c_*}{2a}
          \limsup_P\limsup_D\big[-\log\overline{C_a(i,s)}\big].}    \tag{2}
$$
In particular, if the selected mass is zero then $\overline{C_a}\to1$ in the ordered limits for **each fixed** $a$. If $\beta/\log D\to c<1/2$ at fixed $P$, these update times grow as $D^{1-2c+o(1)}$. With the illustrative slope $11/(3\pi^2)$ this power is about $0.257$. The finite estimate uses no running-coupling assumption. The specific scaling is an input to this interpretation.

The shift has no constant part here, even at fixed $Y$. The conditional law is invariant under $Z\mapsto HZ$ and $W(Y,HZ)=-W(Y,Z)$. Thus the unproved estimate in (2) would follow from decay of one odd reading. A lower bound on the relaxation rate of every observable is unnecessary.

## 2. A uniform bound for the conditional update

Let $\nu$ be **any** mixture of Gaussians $N(b,\sigma^2 I)$ with means in the closed unit ball of a real Euclidean space and $0<\sigma\le1$. Then
$$
 \operatorname{Var}_\nu F\le16\sigma^3 e^{1/(2\sigma^2)}
                                   \int|\nabla F|^2\,d\nu.          \tag{3}
$$
It is enough to prove this for smooth bounded functions with bounded first derivatives, which include the scores below at each fixed cutoff and interior time. Conditional Gaussian variance costs $\sigma^2$ times the gradient integral by the Gaussian Poincaré inequality. For the variance of the conditional means take two independent draws $b_1,b_2$ of the mean, and set $\ell=|b_1-b_2|/2\le1$. Translate to their midpoint. Along their common axis the two normal means are now $\ell,-\ell$ and the orthogonal variables have a common Gaussian law. Coincident means cost zero.

Write $\phi_\sigma$ for the centered one-dimensional normal density of variance $\sigma^2$, $\Phi$ for the standard normal distribution function and set
$$
 B(t)=\Phi((t+\ell)/\sigma)-\Phi((t-\ell)/\sigma),\qquad
 p(t)=(\phi_\sigma(t+\ell)+\phi_\sigma(t-\ell))/2 .
$$
Integrate by parts against the derivative of $B$. By Cauchy–Schwarz and averaging in the orthogonal variables, the squared difference of the two means of $F$ is at most the mean gradient square under their equal mixture times $I=\int_{\mathbb R} B(t)^2/p(t)\,dt$.

On $t\ge\ell$ use $B(t)\le1-\Phi((t-\ell)/\sigma)$ and $p(t)\ge\phi_\sigma(t-\ell)/2$. The cost from both tails is at most
$$
 4\sigma^2\int_0^\infty \frac{(1-\Phi(v))^2}{\phi_1(v)}\,dv
      \le\pi\sigma^2.
$$
Indeed $(1-\Phi(v))/\phi_1(v)=\int_0^\infty e^{-vw-w^2/2}dw\le\sqrt{\pi/2}$ for nonnegative $v$. For the inner interval use $B\le1$. Its cost is at most
$$
        4\sqrt{2\pi}\,\sigma
                   \int_0^\ell \exp((\ell-t)^2/(2\sigma^2))\,dt .
$$
For $\ell\le\sigma$ this is at most $4\sqrt{2\pi e}\,\sigma^2$. Otherwise use $(\ell-t)^2\le\ell^2-\ell t$ to bound it by $8\sqrt{2\pi}\,\sigma^3 e^{\ell^2/(2\sigma^2)}/\ell$. On $[\sigma,1]$ the last exponential divided by $\ell$ increases. Since $\sigma^2\le\sigma^3 e^{1/(2\sigma^2)}$, in both cases $I\le30\sigma^3 e^{1/(2\sigma^2)}$. The variance of the means is half the expected squared difference between two draws. Combining the two costs proves (3), independently of the dimension and prior.

### Why the exponential cannot be removed for arbitrary mixtures

Take equal normal components centered at $1$ and $-1$ on the line. For $0<\sigma\le1/2$ let $F$ interpolate linearly from $-1$ to $1$ on $[-\sigma^2,\sigma^2]$, constant off it. The variance is bounded below by a positive constant, whereas on this interval $p\le C\sigma^{-1}e^{-1/(2\sigma^2)}$. Hence the gradient integral is at most $C'\sigma^{-3}e^{-1/(2\sigma^2)}$. Smooth approximation gives the same order. Improving (3) in order uniformly at small noise requires restricting the class of priors. This example is not asserted to occur in the Wilson law.

## 3. Integration removes the prefactor in the cost

At an integer tick use the two incoming arms $Q^i(Y,x)$ and $Q^i(HY,x)$ times the same spatial half weight. Propagate each to the inserted $z$ by the Gaussian kernel of covariance $(s/\beta)I$, calling the results $A_s,B_s$. The outgoing weight is the average over the two possible final signs propagated back from the upper slice by the kernel of covariance $((1-s)/\beta)I$. All three use the same gauge frame at the crossing. Integrating over $z$ gives precisely the temporal weight up to a constant independent of the links and $s$, since $|x|^2=|y|^2=M$. This is the [simultaneous cut](WILSON_SHIFT_FLOW.md#5-exact-dissipation-on-a-continuous-cut). Thus the $Y,z$ density is proportional to $(A_s+B_s)$ times the outgoing weight and
$$
                 W=\frac{A_s-B_s}{A_s+B_s}.
$$
The half translation of $z$ exchanges $A_s,B_s$ and preserves the outgoing average. The fixed-$Y$ symmetry asserted above follows.

For clarity, use $\xi_i$ for the signed second moment at tick $i$ in this law. Then
$$
 \xi_{i,0}=\xi_i,\qquad \xi_{i,1}=\xi_{i+1},\qquad
 \xi_n=\rho,\qquad
      -\partial_s\,\xi_{i,s}
          =\frac1\beta\mathbb E\sum_e|\nabla_{z_e}W|^2 .             \tag{4}
$$
The midpoint follows by integrating the squared difference of the two incoming arms against the two-end density as in [the mixed closing identity](WILSON_SHIFT_FORCE.md#2-passing-from-a-random-closing-to-the-ordinary-measure). For the derivative put $G=A_s+B_s$. Both $G$ and $GW$ solve the forward heat equation with coefficient $1/(2\beta)$. Direct differentiation gives
$$
       \left(\partial_s-\frac{\Delta_z}{2\beta}\right)(GW^2)
                  =-\frac1\beta G|\nabla_z W|^2.
$$
The outgoing weight solves the backward equation. Integrate by parts, justified by Gaussian tails at fixed cutoff and $s$ in compact interior intervals. Indeed the incoming integrations are over a compact set and every first derivative of $W$ is bounded by the corresponding conditional mean difference times $\beta/(2s)$. For the lower endpoint the convolution ratio tends to the ratio on the old slice, by continuity and positivity on the compact support, evaluated at the Gaussian bridge tending to $x$. At the upper endpoint the convolution is the ordinary one-step integral with its common factors cancelling. The ratio there is independent of the temporal frame. Bounded convergence and monotonicity now justify the log integral to both endpoints. We have $\rho\le\xi_{i,s}\le1$ on all these intervals.

Crucially, given $Y,Z_{\ne e}$ the distribution of $Z_e$ remains a mixture with common covariance $\sigma_s^2 I_4$ and mean vectors of norm at most one. Indeed the new Gaussian in this coordinate is independent of those data and the old and new links are unit vectors. Taking the mixture over all unobserved links changes only the mixing law. By (3)–(4),
$$
       -\partial_s\log\xi_{i,s}\ge
           \frac{e^{-1/(2\sigma_s^2)}}{16\beta\sigma_s^3}
                     \frac{\mathcal E_{i,s}}{\xi_{i,s}}.            \tag{5}
$$
Substitute $s=(1+t/\sqrt{1+t^2})/2$. Then $s(1-s)=1/[4(1+t^2)]$ and $ds=dt/[2(1+t^2)^{3/2}]$. The coefficient times $ds$ equals
$$
  \frac{\sqrt\beta}{4}e^{-2\beta}e^{-2\beta t^2}\,dt
             =c_*e^{-2\beta}\,d\mathcal N_{0,1/(4\beta)}(t).
$$
After integration the left sides sum to $\log(\xi_1/\rho)\le-\log\rho$. This proves (1). Restricting to only $s=1/2$ would not follow from this argument.

The projections $P_e$ are orthogonal and preserve $Y$. The sum $\mathcal A$ is bounded, positive and self-adjoint at fixed lattice size. Jensen applied to its normalized spectral measure gives $C_a\ge\exp(-t_a\mathcal E_{i,s}/\xi_{i,s})$. Consequently
$$
      \frac{-\log\rho}{P}\ \ge\
        \frac{c_*}a\left(\frac12-\frac1{PD}\right)
                         \overline{-\log C_a}.                    \tag{6}
$$
Apply $-\log\rho=\mathcal I+\log(1+\chi)$ and the one-shift passage. Jensen in $i,s$ gives the last part of (2).

## 4. Independently hiding many pairs of spatial links

There is a second estimate for the raw links with an exact independence guarantee. At a fixed $i$ let $W_i$ denote the old signed score in (4). Choose an independent random subset $E$ of the spatial edge indices, with each edge included with probability $p=e^{-2\beta}$. At these positions hide **both** the old and new link in the same temporal frame. Keep only
$$
      \mathcal R_i=(Y,E,(x_e,y_e)_{e\notin E}).
$$
All unlisted raw variables have been integrated out. For the same mixed closing as in §1, with no Gaussian insertion,
$$
 \boxed{\displaystyle
  \frac1{n-1}\sum_{i=1}^{n-1}
       \frac{\mathbb E\operatorname{Var}(W_i\mid\mathcal R_i)}{\xi_i}
                    \le\frac{-\log\rho}{n-1}.}                    \tag{7}
$$
Thus for a finite selected mass the relative error averaged over an interior time is $O(D^{-1})$ in the ordered regime. For zero mass it is $o(D^{-1})$. When $\beta=(c+o(1))\log D$ at fixed $P$, the mean number of hidden pairs is $3P^3 D^{3-2c+o(1)}$. The surviving information can be spread over the remaining pairs.

### Construction and proof

The crossing weight is a product of $K(x_e,y_e)=e^{\beta x_e\cdot y_e}$. Split each factor as
$$
       K=e^{-\beta}+(K-e^{-\beta}).
$$
Expand with a mark $B_e$ indicating selection of the constant term. Conditionally on a full crossing, the marks are independent with probabilities
$$
       b_e=\Pr(B_e=1\mid x,y)
                =e^{-\beta(1+x_e\cdot y_e)}\ge p.
$$
The mark set itself carries information. A statement that these marks are independent of the Wilson sample would be false.

First keep the intermediate record $R=(Y,B,(x_e)_{B_e=0})$. Given $Y,x$, the mark generation and $y$ are independent of $\sigma$. Given $R$, the conditional law of $y$ has weight proportional to the outgoing arm times $\prod_{B_e=0}(K(x_e,y_e)-e^{-\beta})$. This expression has no missing old link. Thus the sequence from $\sigma$ to $(Y,x)$ to $R$ to $(Y,y)$ is a Markov chain. In particular $\mathbb E[W_i\mid Y,y]=W_{i+1}$ and
$$
       \mathbb E\operatorname{Var}(W_i\mid R)\le\xi_i-\xi_{i+1}.
$$
Now simulate $R$ knowing only $\mathcal R_i$. Mark all of $E$ and independently mark retained edges with probabilities $(b_e-p)/(1-p)$. Both links used to compute these numbers are available. Forget $E$, the extra old links and every new link. The resulting joint law of $(W_i,R)$ is exactly the preceding one. Thus conditioning on $\mathcal R_i$ is at least as informative in mean square. Divide by $\xi_i$ and use $1-z\le-\log z$ for $z=\xi_{i+1}/\xi_i$ to obtain (7).

This estimate permits hiding an extensive random set at fixed coupling. It is distinct from [hiding every member of a color through time](WILSON_SHIFT_STIFFNESS.md), which uses the entire complement and keeps the time links. Here the set is independent but the retained data include pairs, one member on each side. The proof would not support discarding the visible upper links before generating the marks.

### A lower bound for the loss from any one chosen test

In (7), for each retained record, take two independent conditional completions. Call the resulting old scores $W_i,W_i^*$. Then
$$
    -\log\rho\ \ge\ \frac12\sum_{i=1}^{n-1}
                         \frac{\mathbb E(W_i-W_i^*)^2}{\xi_i}.
$$
A uniformly positive lower bound on $D$ times the time average of the relative squared changes would suffice. In particular the independent masks need no exponentially tilted field samples. Existence of many missing links alone gives no lower bound on the squared change.

## 5. Updating every raw pair without using the rest of the ring

The last estimate has a stronger consequence than stability under a single mask. At each update choose a fresh independent $E$ at probability $p$ as above and redraw all pairs in $E$ jointly given the anchor and the other pairs. This kernel $T_i$ on $(Y,x,y)$ is the average of conditional expectation projections, hence $0\preceq T_i\preceq I$. It uses the actual pair marginal, including the effect of the integrated arms. Its normalized one-update loss on $W_i$ is the $i$th summand on the left of (7) before averaging. For $k\ge1$ set $C_i[k]=\langle W_i,T_i^k W_i\rangle/\xi_i$. By convexity of the $k$th power on $[0,1]$,
$$
  C_i[k]\ge C_i[1]^k\ge(\xi_{i+1}/\xi_i)^k,
  \qquad
  \boxed{\displaystyle
    -\log\rho\ \ge\ \frac1k\sum_{i=1}^{n-1}-\log C_i[k].}           \tag{8}
$$
There is no factor $c_*$ here. For $k=\lceil aD\rceil$ the selected mass therefore satisfies
$$
         m_{\rm phys}\ge\frac1{2a}\limsup_P\limsup_D
              \frac1{n-1}\sum_{i=1}^{n-1}-\log C_i[k].              \tag{9}
$$
At this clock each edge pair has been redrawn $aD e^{-2\beta}+O(1)$ times on average. The chance that any of the $M$ pairs has never been touched is at most $Me^{-kp}$ by independence of the masks, even though the states are dependent. For $\limsup_D\beta/\log D<1/2$ at each fixed $P$ this probability tends to zero. For a zero mass the normalized score nevertheless has mean squared change tending to zero at this clock **on average over the slice index** $i$, by stationarity, (8) and $1-C\le-\log C$. The exact ratio to $\xi_i$ of that stationary change is $2(1-C_i[k])$.

Indeed even for a finite positive mass, at $k=\lceil 2e^{2\beta}\log M\rceil$ the probability of missing any edge is at most $1/M$ while (8) bounds the relative squared change averaged over $i$ by $2k(-\log\rho)/(n-1)=o(1)$ in the same scaling. **Covering every coordinate does not by itself destroy the signal.** A proof from (9) must control the additional update time between coverage and $aD$, or show a different mechanism of forgetting.

These are statements on the mixed closing law, with independent refreshed masks, a fixed anchor and a fixed pair of slice times. They involve genuine conditional redraws of the entire masked set. Sequential single-link heat baths conditional on the raw four-dimensional exterior are different experiments.

## 6. Scope and reproduction

The [Lean file](UnifiedTheory/Audit/WilsonShiftSweeps.lean) checks finite algebra for the variance estimate, the change of variable, the sum of costs and the correlation comparison. The integrations, probabilistic constructions and continuum passage are written arguments. The [diagnostics](scripts/check_wilson_shift_sweeps.py) include quadratures for the Gaussian comparison, a direct test of (4) and conditional updates on small transfer models with the full law enumerated.

~~~sh
python3 -B -W error scripts/check_wilson_shift_sweeps.py | diff -u data/wilson_shift_sweeps.json -
python3 -B -W error scripts/check_wilson_shift_sweeps.py --lean
~~~

Neither calculation proves a positive rate of memory loss at the required time in four dimensions. The fixed-volume result in [the distance estimate](WILSON_SHIFT_DISTANCE.md) and the [many-state obstruction](WILSON_SHIFT_INFRARED.md) use different assumptions.
