# Information in separated Wilson slabs and in their walls

[One-link information](WILSON_LINK_REVEAL.md#12-conditional-moments-inside-geminis-restricted-slabs) · [Short thermal trace](WILSON_LARGE_VOLUME_THERMAL.md) · [Wall estimates](WILSON_WALL_STRIP.md) · [Joint cut comparison](WILSON_JOINT_CUT.md)

## 1. Two bounds for the actual Wilson law

Use the isotropic four-dimensional $SU(2)$ Wilson action on a periodic spatial cube of side $n$ with all electric sectors, plaquette prices $b(1-\operatorname{Re}U_f)$ and probability Haar. Let $P$ be the ordinary ring law of time period $T$, $V=n^3$, $K$ the physical transfer on spatial Haar space in Perron units and $H_j=\operatorname{Tr}K^j$. We allow $Q$ to be any law on this same ring with
$$
                 \kappa=D_{\rm KL}(Q\Vert P)<\infty .
$$
In particular, conditioning on accepted histories of probability $p$ costs $\kappa=-\log p$. All information is in nats.

**Complete slabs.** Put $m=2\lceil b^{1/4}/2\rceil$. For sufficiently large $b$ and even $n\ge b$, take two complete temporal slabs $A,B$ separated in each direction by at least $m$ ticks between their facing cuts. A slab can have width zero and then consists of its spatial cut. We obtain
$$
 \boxed{\displaystyle
 I_Q(A;B)\le\kappa+2\log H_m-\log H_T
          \le \kappa+C V b^{-3/4}\log^C(2+b).}                   \tag{1}
$$
The bound applies to the actual joint law and survives arbitrary separate observation channels. Section 3 removes the simultaneous-rectangle hypothesis of the earlier thermal estimate for this application. The $b^{-3/4}$ power was already available under that hypothesis. For comparison, the [joint local chart estimate](WILSON_JOINT_CUT.md#1-result-and-scope) without it gave $O(V b^{-3/10}\log^4 b)$ at $Q=P$, with a much thinner buffer.

**Unobserved information behind the walls.** Take $b\asymp\log n$, $L=\lfloor b^{1/100}\rfloor$, $m_0=L^{35}$ and any integer multiple $h$ of $m_0$ with $h\ge6L^2\log n$. Leave at least $2h+1$ ticks between $A$ and $B$ each way. On either side of each slab take the adjoining strip of length $h$. Reveal only the [spatial box walls](WILSON_WALL_STRIP.md#1-the-statement) in each of these four strips. Call the two records at $A$ together $R_A$, and similarly $R_B$. Use raw wall links, including the tangent links on the end cuts. For gauge-invariant $Q$ the mutual information **between records** is also that between their separate gauge orbits. Then
$$
 \boxed{\begin{aligned}
 0&\le I_Q(A,R_A;B,R_B)-I_Q(R_A;R_B)\\
  &\le (1+C b L/h)\kappa
       +n^6\exp[-(2-o(1))h/L^2] .
 \end{aligned}}                                                  \tag{2}
$$
In particular $I_Q(A;B)$ is bounded by the wall information plus the right side. At $Q=P$ and the shortest stated length the remaining information is at most $n^{-6+o(1)}$. At $h$ proportional to $n$ it is exponentially small in $n/L^2$. The cost per bad box and its probability must be compared **before** passing to $Q$. The estimate allows a changed law to select rare configurations.

Both results are analytic estimates for review. Neither assumes a measured spectral gap, an earlier physical pressure bound, nor the defect probabilities of [Gemini Wave 11 Route D](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE11_CURVED_RG_STEP_AND_BRG.md). At the physical cutoff (1) still grows with the spatial volume. Equation (2) controls information beyond the walls and leaves the information in the walls open.

## 2. A product comparison valid on arbitrary retained histories

For $j\ge m$ let $D_m(x)=K^m(x,x)$. Pointwise
$$
             0\le K^j(x,y)\le\sqrt{D_m(x)D_m(y)} .
$$
Indeed split off $m/2$ ticks on each side and use the operator contraction of the intervening power. If the widths of $A,B$ are $a,c$, write their unnormalized path measures with the usual half spatial weights on each end, Perron-normalized at every tick. For width zero use cut Haar measure. Multiply each path measure by $\sqrt{D_m}$ on **both** its ends. The mass of the first resulting measure is
$$
         \langle\sqrt{D_m},K^a\sqrt{D_m}\rangle\le H_m ,
$$
and likewise for the other. Normalizing gives probability measures $S_A,S_B$. The two omitted gaps give exactly the two kernels just bounded. Thus
$$
        P_{AB}\le (H_m^2/H_T) S_A\otimes S_B .
$$
Testing $Q_{AB}$ against this product and using $D(Q_{AB}\Vert P_{AB})\le\kappa$ proves the first inequality of (1). In particular the price of conditioning is additive and independent of the number of links.

For two opposite cuts on a long ring there is a refinement. For $T>m$ even and $\alpha=1-m/T$, [the finite information-density inequality (6)](WILSON_BULK_TRACE.md#5-energy-counts-and-information-on-the-two-complete-cuts) gives
$$
 I_Q(X;Y)\le\kappa+
 \frac{\kappa+\log H_m-(m/T)\log H_T}{1-m/T}.                      \tag{3}
$$
Indeed writing $i=\log[dP_{XY}/d(P_X\otimes P_Y)]$ gives $I_Q\le\kappa+\mathbb E_Q i$. The entropy inequality gives $\alpha\mathbb E_Q i\le\kappa+\log\mathbb E_P e^{\alpha i}$. The cited moment comparison uses just the squared kernel at this cutoff, independently of the later pressure extraction in that note.

## 3. A short-clock estimate without the simultaneous-rectangle input

Here we prove the part of [the thermal calculation](WILSON_LARGE_VOLUME_THERMAL.md#1-claims-for-review) needed in (1). That calculation takes the companion's simultaneous large-rectangle bound (R1) as an input to its small periodic upper integral. We need only **one** rectangle at a time on the $m^4$ torus, and only on a common plaquette event. The following specialization of the [ambient translation method](../yang_mills_mass_gap/circle/plaquette_gap_20261211/rectangles.md#the-nonlinear-one-tick-bound) avoids the exceptional-tick argument and proves this input directly. We include the normalization and Gaussian steps used for the final power.

### An estimate on a common event

Write $\ell=\log(2+b)$. On the $m^4$ torus let $E$ be the event that every elementary face chord is at most $C_0\sqrt{\ell/b}$. By the [marked-face bound](WILSON_WALL_STRIP.md#an-elementary-bound-on-sets-of-marked-faces) and a union bound, $P(E^c)\le b^{-12}$ for sufficiently large $C_0$ (here $P$ denotes the small-torus law). For a single coordinate rectangle with sides $1\le w,d<m$ and holonomy $W$, we show
$$
       P\{E,\ |1-W|>C_1\ell\sqrt{wd/b}\}\le b^{-16} .           \tag{4}
$$
Use the $d$ direction as time. By time translation the marked steps can be the first $d$. Gauge to identity the two temporal columns on the two sides of length $d$ for these steps. They are disjoint open paths and their Haar variables integrate out by successive site changes of frame. The transfer on those steps averages rotations at every spatial vertex except the two path endpoints $J$. Elsewhere it averages at every vertex. Write $\Pi_J$ for the partial projection, $\Pi$ for the full one.

At a marked step let $x_i,y_i$, $1\le i\le w$, be the two arrays of path links in the lower frames, using the actual temporal links to transport the upper cut. Then $|y_i-x_i|\le C_0\sqrt{\ell/b}$ on $E$. Their ordered products do not change under internal site rotations. Put
$$
 v=\sqrt{b/(wd)},\qquad F(z)=g\cdot\prod_{i=1}^w r(z_i),
 \qquad r(z)=2z/(1+|z|^2),\qquad |g|=v ,
$$
on the ambient quaternion space. On unit vectors $r(z)=z$. The step differences $F(y)-F(x)$ telescope. Among the eight signed coordinate choices for $g$, one total difference is at least $v|1-W|/2$.

Write $K_0=B^*B$ for the raw unprojected transfer, suppressing per-step normalization. The electric kernel is $\exp(-b\|x-y\|^2/2)$ on the whole cut. The two factors use $\exp(-b\|z-x\|^2)$ and $\exp(-b\|z-y\|^2)$ in ambient Lebesgue measure with the common matching constant and the respective magnetic half weights. On the marked path apply the two opposite changes
$$
              \phi_\pm(z)=z\pm\nabla F(z)/(2b)
$$
to the factors, using minus for $x$ and plus for $y$, including square roots of their Jacobians. Since $|r|\le1$ and its first three derivatives are bounded,
$$
      \|\nabla^j F\|_{\rm op}\le C_j v w^{j/2}\quad (j=1,2,3).
$$
This follows by expanding the ordered product and summing absolute block norms of each unit variation, at cost at most $\sqrt w$ each. Thus the maps are global diffeomorphisms by contraction for their inverses. They commute with rotations fixing the endpoints because the extension $r$ is equivariant.

The resulting kernel $A$ is pointwise positive and equals $B^* U B$ for a unitary $U$ between the two pullbacks. For $a=(x+y)/2$, $\delta=y-x$ on the path and $Z$ Gaussian with mean $a$ and covariance $I/(4b)$, completion of squares and Jensen give
$$
 \log(A/K_0)\ge
    \delta\cdot\mathbb E\nabla F(Z)
               -C\left(wv^2/b+w^3v^2/b^2\right).
$$
In the Gaussian expectation the exponent difference is $\delta\cdot\nabla F(Z)-|\nabla F(Z)|^2/(2b)$. The volume factor is $\det(I-(F''(Z)/(2b))^2)^{1/2}$ in $4w$ dimensions, giving the second cost. Taylor's theorem at $a$ and $\mathbb E(Z-a)=0$ give
$$
 \begin{aligned}
 |F(y)-F(x)-\delta\cdot\mathbb E\nabla F(Z)|
 &\le C v w^{3/2}\big(\|\delta\|^3+\|\delta\|\mathbb E\|Z-a\|^2\big)\\
 &\le C v w^3\ell^{3/2}/b^{3/2}\qquad\text{on }E .
 \end{aligned}
$$
Over $d$ steps the scalar costs are bounded by $C(1+w^2/b)$, and the last error is at most $C m^3\ell^{3/2}/b=o(1)$. Thus on $E$ the tilted product is dominated by $e^C$ times the product of the comparator kernels with the same gauge integrations. After this pointwise comparison discard $E$ by positivity. There is no loss for a path having an exceptional step outside $E$.

For clarity, the partial projections have polynomial cost. By invariance $A$ commutes with $\Pi_J$, so $A\Pi_J=(B\Pi_J)^* U(B\Pi_J)$. Schatten Hölder gives
$$
         \|A\Pi_J\|_m\le
         \big(\operatorname{Tr}[(K_0\Pi_J)^m]\big)^{1/m},
$$
with the power taken before the trace. Relative to $\operatorname{Tr}[(K_0\Pi)^m]$, the trace in this bracket is the joint density of the two straight temporal holonomies at identity. Gauge all links in those columns except the final ones to identity to see this equality. A remaining temporal link given all other links has spherical exponential density with tilt at most $6b$, hence supremum $C b^{3/2}$ by a cap of radius $b^{-1/2}$ at its maximum. Equivalently one can bound the original two holonomy probabilities on arbitrary product neighborhoods, using one such link in each and iterating conditioning. Continuity gives the density bound $C b^3$. Applying trace Hölder over all $m$ steps gives
$$
        \mathbb E_P[\mathbf1_E\exp(\textstyle\sum(F(y)-F(x)))]
                        \le e^C (C b^3)^{d/m}.
$$
Exponential Markov on the eight tilts proves (4). This proof used a single rectangle and requires no independence between rectangles.

### Passing to the short thermal trace

There are $O(m^6)$ rectangles to consider. Splitting any full-period side into two shorter pieces and adding transported chords extends the bound to full sides. Independently of this argument the [four-root-loop inequality](WILSON_LARGE_VOLUME_THERMAL.md#2-four-root-loops) puts all four straight windings at one root in radius $b^{-1/2}$ with probability at least $c b^{-6}$. Its proof uses positive type of one closing rotation with a nonnegative insertion of the preceding restrictions on its perpendicular cut. The union bound from (4) and $P(E^c)$ therefore leaves probability at least $c' b^{-6}$ for these root restrictions and the common rectangle bounds together.

Here are the analytic steps used after this intersection. Use $Z$ with each electric link divided by $z_b=\int e^{-b(1-\operatorname{Re}u)}du$ and $\lambda_n$ the Perron eigenvalue in the same units. Put $I=\int_{[-\pi,\pi]^4}\log(4\sum_i\sin^2(p_i/2))\,dp/(2\pi)^4$. Tildes allow fixed powers of $\ell$.

* On the small torus apply [the periodic chart upper integral, §3](WILSON_LARGE_VOLUME_THERMAL.md#3-upper-bound-on-a-small-periodic-torus) starting **after** its use of (R1). The rectangle estimates just proved are exactly what it uses there. To recall the powers, the dyadic interpolation of the unit corner seed raises each maximal transported slope by $O(\ell/\sqrt b)$ per level. Sorting the paths using the rectangle bounds costs $O(m\ell/\sqrt b)=o(1)$ before normalization. The co-closed gauge correction then uses a periodic inverse gradient of sup norm $O(m)$ and gradient projection of norm $O(\log m)$, so the scaled link logs remain polylogarithmic. The normalized site derivative has squared Hilbert–Schmidt error $\widetilde O(m^4/b)$ and zero first trace by color skew. In the transverse integral the cubic has log-moment upper bound $\widetilde O(m^4/b)$ by [shell cancellation](WILSON_SHELL_ESTIMATE.md), since the nonzero Fourier shells are independent and have identical projections in each color. The 12 constant coordinates have only polynomial volume. The cost $-\log(c' b^{-6})$ is $O(\ell)$. Hence $\log Z(m^4)\le-3\log\det'\Delta_4+\widetilde O(m^4/b+1)$. By [the periodic Fourier grid estimate (8)](WILSON_WALL_SAMPLING.md#4-a-short-thermal-trace-from-finite-integrals) this gives $m^{-4}\log Z(m^4)\le-3I+\widetilde O(1/b)$.
* The [periodic lower integral, §4](WILSON_LARGE_VOLUME_THERMAL.md#4-lower-bound-on-the-actual-torus) uses no rectangle event. Its [pinned chart](WILSON_ADAPTIVE_CHART.md#4-injectivity-and-volume) is applied to the entire co-closed Gaussian with mass squared $1/b$ plus pin gradients. For the vacuum one may always take the time period large. Cells of side comparable to $b^{1/4}/\ell^4$ have $O(b/\ell^{16})$ sites, giving small total squared radius for link cutoffs $C\ell/\sqrt b$. One pin per cell costs $\widetilde O(1/b)$ in log per site. The uniform inverse diagonal bound follows from the spatial inverse frequency sum and $b/V$ at spatial zero. Gaussian rectangle restriction at scaled radius $\ell$ costs $O(e^{-c\ell^2})$ per site and preserves the odd cancellation of the cubic. The added determinant mass costs $O(1/b+1/(V\sqrt b))$ per site. Taking the time period to infinity and using [the spatial sum estimate (8)](WILSON_LARGE_VOLUME_THERMAL.md#5-periodic-sums) gives $V^{-1}\log\lambda_n\ge -3I-\widetilde O(1/b)$, since $n\ge b$.

The normalizing factor $z_b^{-3}$ per site is the same in every direction. The per-site log partition decreases in each integer period by positivity and monotonicity of the $\ell^p$ norm of a transfer spectrum. Thus
$$
 \log H_m=\log Z(n,n,n,m)-m\log\lambda_n
       \le m V\,[m^{-4}\log Z(m^4)-V^{-1}\log\lambda_n]
       \le C V b^{-3/4}\ell^C .
$$
This proves (1). Only the small comparable-period torus required a rectangle bound. The argument does not claim the full simultaneous estimate on much larger scales.

## 4. Information left after observing four wall strips

Write $R=(R_A,R_B)$. Use the partition into spatial boxes with side lengths in $[L,2L]$ from [the wall-strip proof](WILSON_WALL_STRIP.md). Each strip is divided into $N=h/m_0$ runs. A run is irregular in a given box if the observed links on the box walls strictly between its end cuts cannot be gauged within $L^{-26}$ of identity there. Call the box bad in this strip if at least $k=\lceil h/L^{38}\rceil$ runs are irregular. Let $Z_R$ be the number of bad box-strip pairs, with no identification between different times. Here $Z_R$ denotes a count, unrelated to a partition function.

### Joint tail and conditional cross ratios

We claim for the actual periodic law, uniformly for the indicated $h$,
$$
                   P(Z_R\ge j)\le e^{-c j h L^2},\qquad j\ge1.    \tag{5}
$$
Each failed run supplies a face of price above $L^{-60}$ strictly between the two cuts by [the tree argument](WILSON_WALL_STRIP.md#2-a-test-on-the-observed-walls). For $j$ specified pairs choose $k$ runs per pair and a witness face in each. A face can be used by at most a fixed number of boxes because only their boundaries overlap. Within a strip the internal run times are disjoint, and the four strips do not share internal times. Thus at least $c_1 jk$ distinct faces are required. The [joint marked-face bound (3)](WILSON_WALL_STRIP.md#an-elementary-bound-on-sets-of-marked-faces) gives a cost $\exp(-c_2 j k b L^{-60})$ after absorbing $C\log(2+b)$ per face. The number of choices is at most
$$
                (4n^3)^j\left[\binom Nk(C L^3 m_0)^k\right]^j .
$$
Here $N/k\le L^3$, so the log of the bracket is $O(k\log L)$ even for very long strips. Also $b\asymp L^{100}$, $k bL^{-60}\gtrsim hL^2$ and $hL^2\gg\log n$. This proves (5).

Given raw wall links, integrate each strip at fixed configurations of the remaining spatial links at its two ends. Its kernel splits over spatial boxes up to factors depending only on the walls and individual ends. In any good box the log cross ratio is at most
$$
 C bL^3\exp[-(1-o(1))h/L^2] .
$$
Indeed [the regular-run bound (10)](WILSON_WALL_STRIP.md#5-from-the-chart-back-to-the-original-operator) is uniform in the two end arrays and uses only the run length $m_0=L^{35}$. Reserve the first run for the arbitrary-end log diameter $CbL^3$. At least $N-k$ regular runs remain since a good box has at most $k-1$ failures, and $k/N\to0$. On a bad box retain the single-end bound $CbL^3$, valid for an arbitrarily long positive kernel by varying its first step only. Therefore the sum of the four strip log diameters is bounded by
$$
       \Omega_R=\Omega_0+C bL^3 Z_R,\qquad
       \Omega_0=C n^3 b L^3\exp[-(1-o(1))h/L^2] .               \tag{6}
$$

### A product law given the walls

For a strip kernel $K_r(x,y)$ in this calculation, take fixed reference free arrays $x_0,y_0$ and replace the kernel by
$$
              K_r(x,y_0)K_r(x_0,y)/K_r(x_0,y_0).
$$
All factors are positive. By definition of log diameter the ratio of the original kernel to this replacement is between the exponentials of plus and minus its log diameter. The replacements split the ring into separate pieces. After normalization, the conditional law of the piece containing $A$ depends only on $R_A$ and the piece containing $B$ only on $R_B$. Any other pieces integrate out. In particular for probability kernels $S_{A\mid R_A},S_{B\mid R_B}$ obtained from these pieces, set
$$
       f=\log\frac{dP_{AB\mid R}}{d(S_{A\mid R_A}\otimes S_{B\mid R_B})}.
$$
Then $|f|\le2\Omega_R$, allowing for the normalization at fixed $R$. The statement is one of conditional measures. Wall coordinates already in $A$ or $B$ stay fixed in both measures. The construction works at width zero, since the two factors on the inner cut then just multiply. This is also why both arms at each complete cut are included.

For gauge-invariant $Q$, the marginal of the two raw records is invariant under independent gauge rotations on the two disjoint vertex sets. Such rotations extend to the whole lattice. Conditional on their separate orbits, the raw records therefore have the product of the two invariant orbit laws by averaging Haar independently. Hence the mutual information of the raw records equals that of the orbits. No such identification is needed for general $Q$.

### Paying for a change of law only once

Write $\Delta_Q=I_Q(A,R_A;B,R_B)-I_Q(R_A;R_B)$ and $\kappa_R=D(Q_R\Vert P_R)$. The chain rule gives
$$
 \begin{aligned}
 0\le\Delta_Q
 &=D(Q_{AB\mid R}\Vert Q_{A\mid R_A}\otimes Q_{B\mid R_B}\mid Q_R)\\
 &\le D(Q_{AB\mid R}\Vert S_{A\mid R_A}\otimes S_{B\mid R_B}\mid Q_R)
 \le\kappa-\kappa_R+\mathbb E_Q f .
 \end{aligned}
$$
The middle difference is a sum of two conditional divergences. In the last inequality the cost relative to $P_{AB\mid R}$ is at most $\kappa-\kappa_R$ by the chain rule. All displayed informations are finite at fixed volume, by domination of the original finite-link density above and below and finite relative entropy of $Q$.

Take $t=c_3 h/(bL)$ with a sufficiently small constant $c_3>0$. Then $t\to\infty$, since $h\gtrsim bL^2$. On $Z_R=0$ we have
$$
       \mathbb E_{P_{AB\mid R}} e^{t f}
       =\mathbb E_{S_{A\mid R_A}\otimes S_{B\mid R_B}} e^{(t+1)f}
       \le \exp[2(t+1)^2\Omega_0^2].
$$
Indeed under the latter product $\mathbb E f\le0$ by Jensen and $\mathbb E e^f=1$. The interval of $f$ has length at most $4\Omega_0$, so the elementary bounded-variable exponential estimate gives the result. On the other records (5)–(6) give
$$
       \mathbb E_P[\mathbf1_{Z_R>0}e^{tf}]
       \le e^{2t\Omega_0}\sum_{j\ge1}
                 \exp[-c j hL^2+C t b L^3 j]
       \le e^{-c_4 hL^2}.
$$
The last inequality uses $t\Omega_0=o(1)$ uniformly over $h\ge 6L^2\log n$ and the choice of $c_3$. Applying the entropy inequality now yields
$$
       \mathbb E_Q f\le \frac{\kappa}{t}
              +2(t+1)^2\Omega_0^2/t+e^{-c_4 hL^2}/t .
$$
The polynomial factors in $b,L,h$ are absorbed by the $o(1)$ in the exponential of (2), since $\log(b+h)=o(h/L^2)$ uniformly in this range. This proves (2). In particular small acceptance probability is handled without dividing the bad-record bound by that probability.

For conditioning on an event of probability $p$ there is also a small absolute error. Put $u=n^3\exp[-(1-o(1))h/L^2]$, increasing the $o(1)$ if needed. By (5)–(6), $\mathbb E_P f^2\le u^2$. The preceding exponential estimate at $t=1$ and Jensen also give $\mathbb E_P f\le u^2$. Since $\mathbb E_P[(dQ/dP-1)^2]=p^{-1}-1$, Cauchy–Schwarz yields
$$
              \Delta_Q\le\kappa-\kappa_R+u^2+u\sqrt{p^{-1}-1}.     \tag{7}
$$
This improves the remainder when $p$ is bounded below. In particular the correction to $\kappa-\kappa_R$ at the shortest $h$ is $n^{-3+o(1)}$ or smaller.

## 5. Consequences for the one-link question

Take $A=X$ and $B=Y_*$ the two opposite cuts at period $T=2s$ on the spatial cube $n=4s$. For any fixed order of the raw links $U_j$ of $X$, with $r_j$ the preceding links, the ordinary conditional information sum is exactly
$$
       \sum_j I_Q(U_j;Y_*\mid r_j)= I_Q(X;Y_*) .
$$
Thus (1) bounds this sum, and the average over $3V$ steps is $O(b^{-3/4}\log^C b+\kappa/V)$. There is also a bound on the actual Hellinger losses for **posterior** pins. Given $r_j$, draw $y,y'$ independently from $Q(Y_*\mid r_j)$. Let $p_y$ be the conditional density of $U_j$ with this prefix and pin and $p$ the prefix-only density. The conditional mean loss is
$$
  1-\int (\mathbb E_y\sqrt{p_y})^2
   \le 2\left(1-\int\sqrt p\,\mathbb E_y\sqrt{p_y}\right)
   \le \mathbb E_y D(p_y\Vert p).
$$
The first inequality is the nonnegativity of $\int(\sqrt p-\mathbb E_y\sqrt{p_y})^2$ and the second follows from the affinity bound by relative entropy. This calculation does **not** cover the independent foreign pin with unchanged prefix in [§10 of the link experiment](WILSON_LINK_REVEAL.md#10-a-direct-bound-on-the-purity-shortfall).

For the retained-history law in [§12](WILSON_LINK_REVEAL.md#12-conditional-moments-inside-geminis-restricted-slabs), use the moment degree there and tolerance $\zeta$. Its fitted sum satisfies
$$
 F_d\le \kappa+\zeta+\min\left\{
 \kappa+2\log H_m-\log H_T,\quad
 I_Q(R_A;R_B)+(1+C bL/h)\kappa+n^6 e^{-(2-o(1))h/L^2}
 \right\}.
$$
For $Q=P$, revealing $R_A$ before the links of $X$ leaves at most the last exponential term in the **entire** sum $\sum_j I_P(U_j;Y_*,R_B\mid R_A,r_j)$, by the chain rule and (2). The information initially paid to reveal the walls is still present. To establish the one-size purity threshold, one needs a small total information budget at a physical scale. The present per-link saving and the small conditional remainder do not supply it.


### Fitting only at the walls

In the same setting let $F^{\rm wall}_d$ be the fitted entropy difference of [the one-link moment procedure](WILSON_LINK_REVEAL.md#12-conditional-moments-inside-geminis-restricted-slabs) with $X$ replaced by the **raw** record $R_A$ and $Y_*$ by $R_B$. List each link just once, including any shared by strips within $R_A$. Use the prescribed degree with $M$ replaced by this number of links. It is still $O(\log^2 n)$ for $b\asymp\log n$ and inverse-polynomial $\zeta$, since $M=O(n^3 h/L)$ and $h\le s$.

For any such prefix, with or without the other record, the unconditioned one-link reference law is a mixture of the same six-staple heat baths by conditioning on every other link first. This includes temporal links. The moment approximation proof therefore applies. Its two sums of conditional KL errors are bounded by
$$
 D(Q_{R_A}\Vert P_{R_A})\le\kappa_R,\qquad
 \kappa_R-D(Q_{R_B}\Vert P_{R_B})\le\kappa_R ,
$$
respectively, by the chain rule on the raw record coordinates. Thus
$|F^{\rm wall}_d-I_Q(R_A;R_B)|\le\kappa_R+\zeta$.
Combining with (7) **cancels the record divergence**. For $Q$ conditioned on the accepted event of probability $p$,
$$
 \boxed{\displaystyle
 I_Q(X;Y_*)\le F^{\rm wall}_d+\zeta+\kappa+u^2+u\sqrt{p^{-1}-1}.} \tag{8}
$$
Here $\kappa=-\log p$ is paid once for the whole comparison. The wall histories occupy a vanishing fraction of their strips, although their total raw link count can exceed the size of one spatial cut.

For the two identical restricted halves of [the purity test](WILSON_LINK_REVEAL.md#the-outstanding-upper-estimate), the right side of (8) at most $-\tfrac12\log(0.940218)$ would suffice at the stated relative Hilbert–Schmidt error $0.005$. The only pressure input used to prove (1)–(8) is a short-clock comparison proved above using the cited Gaussian integration arguments. Neither (2) nor (8) needs even that input. A small value of $F^{\rm wall}_d$ on the physical sequence is unproved.
