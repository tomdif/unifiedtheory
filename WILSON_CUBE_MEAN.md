# How often two Wilson slices must remain dependent if the gap test fails

30 December 2026 (New York) · Conditional argument for review · [One sign and heat baths](WILSON_CUBE_SIGN_HEAT.md) · [Lean](UnifiedTheory/Audit/WilsonCubeMean.lean) · [Checks](scripts/check_wilson_cube_mean.py) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. A bounded test across physical sizes

Take ordinary isotropic periodic four-dimensional $SU(2)$ Wilson measures. Keep all sectors and the **same bare coefficient** on every auxiliary shape at each cutoff. Write $P$ for physical side, $k$ for ticks per unit and $s$ for the integer cube side with $s/k\to P$. Use multiples of 12 for $s$. At each size choose any two distinct time slices and let $v(P)$ bound the mesh lower limit of the total variation distance of their complete spatial link records from **any product law**. The product of their marginals is a possible choice. Total variation is the supremum over events. One may take $v=1$ at unmeasured sizes.

Use the common rectangular and spectral extraction of [the diagonal pressure calculation](WILSON_ENTROPY_OF_CUBES.md#2-local-entropy-controls-the-cost-of-the-earlier-clock), including convergence with earlier-clock slack, and the one-sided differential estimate of [the diagonal Fisher argument](WILSON_DIAGONAL_FISHER.md#1-statement) with its strip and operator hypotheses. Use the [fractional shift propagation](WILSON_FRACTIONAL_SHIFTS.md#2-the-trace-statement) on the actual lattices. For the selected physical mass use also the [sampling, projection, common-limit and selection hypotheses](WILSON_FRACTIONAL_SHIFTS.md#7-a-direct-implication-for-the-low-mass-problem), for the same theory on the subsequences used. These are conditional inputs throughout. All mesh limits for auxiliary shapes are taken first at fixed physical sizes.

Choose $x_i=\log P_i$ increasing to infinity, with $P_0/2$ above the reference thresholds. Set $h_i=x_{i+1}-x_i\le .001$. Write
$$
  T_n=x_n-x_0,\qquad
  \langle f\rangle_n=\frac1{T_n}\sum_{i=0}^{n-1} h_i f(P_i).
$$
On a geometric grid this is the ordinary arithmetic mean. On any fixed arithmetic progression of admissible lengths the spacing requirement holds after removing a finite prefix. Here is one sufficient estimate.
$$
 \boxed{\displaystyle
       \liminf_{n\to\infty}\langle v\rangle_n
                       <\frac{3}{5120}=.0005859375 .}                \tag{1}
$$
It implies a positive selected mass gap under the cited inputs. The required probability estimate for the refining Wilson family is **open**. On grids with $h_i\to0$, [§8](#8-stronger-mean-bounds-from-the-individual-thermal-weights) also gives a sufficient lower limiting mean below $.01115$ nats for the mutual information of a quarter-period pair. Section 5 gives a finite stopping bound. For example, on a geometric grid an upper bound of $.0004$ with one completely uncontrolled size in every 6000 would suffice. No particular rate of convergence of $v$ to zero is required.

There is a separate test using only **one sign per slice** at a fixed fraction of the period, with a supremum over choices of the sign. The [companion proof](WILSON_CUBE_SIGN_HEAT.md) specifies the starting entropy bound needed for that fraction. It also gives a test on unpinned heat baths with a constant additive error.

## 2. What failure costs at a single size

Let $p_4$ be the limiting log partition per physical four-volume above bulk, $q(P)=p_4(P,P,P,P)$, $L=\log 2$ and $x=\log P$. Use the positive spectrum of the transfer in units of its Perron value, with excitation energies $E_j(P)$ in physical units. Set
$$
\begin{aligned}
 U_P(t)&=\sum_{j>0}e^{-tE_j(P)},\qquad Y_P(t)=\log(1+U_P(t)),\\
 p_j&=e^{-P E_j(P)-Y_P(P)},\qquad E_0(P)=0,\qquad e(x)=1-p_0,\\
 H(x)&=-\sum_j p_j\log p_j,\qquad Q(x)=P^4[q(P/2)-q(P)] .
\end{aligned}
$$
Here $e$ is the probability of the indices other than the first, including any ties. $Q$ is a pressure difference, equal to the limiting $d_2$ at side $P/2$. The time derivative of pressure at fixed spatial periods is minus entropy divided by time and four-volume. Differentiate in the four equal directions to get $d q(P)/dx=-4H(x)/P^4$. Pressure decreases in each side. In particular
$$
 \begin{aligned}
 Q(x)&=4\int_0^L e^{4u}H(x-u)\,du,\\
 H(x)&\le 2\log\sum_j\sqrt{p_j}
     =2Y_P(P/2)-Y_P(P)\le Q(x).
 \end{aligned}                                                       \tag{2}
$$
The first inequality is Jensen under $p$. For the last, the pressure difference on the spatial $P$ cube uses $p_4(P/2,P,P,P)$ in place of $q(P/2)$. The [affinity bound for arbitrary lags](WILSON_QUARTER_PAIR_RECORDS.md#3-a-total-variation-test-with-the-optimal-power-of-the-earlier-trace) gives $1-v(P)\le\sqrt{p_0}$, hence $e(x)\le 2v(P)-v(P)^2$ for $0\le v(P)\le1$. The inequality is spectral so the lower limits used at different fixed sizes can be attained separately on the common extraction.

The following two estimates will suffice.
$$
 \boxed{\begin{aligned}
 H&\le 9.17e+Q/160+eQ,\\
 U_P(2P/3)\ge .03880&\quad\Longrightarrow\quad Q\ge .57-151e .
 \end{aligned}}                                                      \tag{3}
$$
The second statement is essential. A very small excited probability at the full clock can coexist with many states at an earlier clock. If that happens, the earlier trace must grow and the pressure difference in (2) pays for it.

**Entropy estimate.** For each $r=\sqrt{p_j}>0$ with $j>0$ apply $\log y\le y-1$ to $y=\exp(-Q/2)/(160r)$. This gives
$$
 -r^2\log r^2\le (Q+2\log 160-2)r^2+\exp(-Q/2)r/80.
$$
By (2) and $\sqrt{p_0}\ge1-e$,
$$
  \exp(-Q/2)\sum_{j>0}\sqrt{p_j}
      \le 1-(1-e)\exp(-Q/2)\le e+Q/2.
$$
Sum and add $-p_0\log p_0\le e$. Since $\log160<5.078$, this proves the first line. All sums converge by the half clock. There is no dimension factor multiplying the small excited probability.

**Pressure estimate.** Write $a=U_P(2P/3)$, $u=U_P(P/2)$, $y=\sqrt e$ and $b=.00764$. Hölder on the excited sum gives $a^3\le u^2 U_P(P)=u^2 e/(1-e)$. Under the second hypothesis in (3), $y>0$ and $a^3>b^2$. Hence
$$
 \exp(Q/2)\ge \sqrt{1-e}(1+u)\ge(1-e)(1+b/y).
$$
For $e\le1/2$ use $\log(1-e)\ge-2e$ and $\log(1+z)\ge2z/(2+z)$ for $z\ge0$, the latter by differentiation. Then
$$
 Q\ge \frac{2b}{y+b/2}-4y^2 \ge .57-151y^2 .
$$
For the last step multiply by $y+b/2$. Subtracting $147(y-.0348)^2(y+2\cdot.0348+b/2)$ from $(147y^2-.57)(y+b/2)+2b$ leaves a linear polynomial with positive coefficients. For $e>1/2$ the bound follows from $Q\ge0$.

## 3. Keeping track of a preceding interval

Consider the nonnegative integral
$$
 B(x)=\int_0^L w(u) H(x-u)\,du,\qquad
 w(u)=\frac{57e^{-2u/5}-2e^{4u}}{55}.
$$
The weight decreases from 1 to $(57\cdot2^{-2/5}-32)/55>.202$. It solves $w'=-.4w-.16e^{4u}$. Thus $B\le Q/4$, $1.006 Q\le320 B$ by $Q\le64\int_0^L H(x-u)\,du$, and
$$
 \begin{aligned}
 B'&=H-.4B-.04Q-w(L)H(x-L),\\
 Q'&=4Q+4H-64H(x-L)\le8Q,\qquad H'\le11(H+Q).
 \end{aligned}                                                       \tag{4}
$$
The last inequality is where the diagonal Fisher input enters. It follows by dropping the nonnegative Fisher term in its inequality (1). It holds almost everywhere with $H$ locally absolutely continuous. The first two identities follow by moving the endpoints of the integrals in (2) and above. Keeping the outgoing term $w(L)H(x-L)$ allows arbitrary decreases of $Q$.

Here is a bound using the measurements only at the **left endpoints**. For $0<h\le.001$, with unmarked quantities at $x$,
$$
    B(x+h)-B(x)\le h[1.006 H-.034 Q-.399 B].                        \tag{5}
$$
Indeed $Q(x+t)\le e^{8t}Q$, so $H(x+t)\le e^{11t}(H+11tQ)$ for $0\le t\le h$. Since $e^{11t}\le1.012$ and $e^{11t}-1\le1.012\cdot11t$, the average of $H$ is at most $1.006H+.0056Q$ over this cell. On the other side $Q(x+t)\ge Q-64J$, $J=\int_0^h H(x+v-L)\,dv$. Integrate the first identity of (4) with the integrating factor. The initial multiplier is $e^{-.4h}\le1-.399h$, and all the kernel factors on the negative terms are at least $.9996$. The resulting upper bound on $B(x+h)$ is
$$
 (1-.399h)B+h(1.006H+.0056Q)
    -.04\cdot.9996hQ+(64\cdot.04h-.202\cdot.9996)J .
$$
The coefficient of $J$ is negative. This proves (5), with no regularity of the measured distances assumed.

## 4. The cost of a failed list

Assume $U_{P_i}(2P_i/3)\ge.03880$ at the first $n$ sampled sizes. At each such point, insert (3) into (5) and spend $.0275Q$ in the entropy estimate using $Q\ge.57-151e$. In detail,
$$
 \begin{aligned}
 H&\le (9.17+151\cdot.0275)e-.57\cdot.0275
                      +(.0275+1/160)Q+eQ,\\
 1.006H-.034 Q-.399 B&\le (B+.042)(320 e-.375).
 \end{aligned}
$$
For the second line use $1.006Q\le320 B$. The constant term on the first line after multiplication is $-.01576905$, while $-.042\cdot.375=-.01575$. Since $\log y\le y-1$, (5) gives
$$
 \log\frac{B(x_{i+1})+.042}{B(x_i)+.042}
       \le h_i(320 e(x_i)-.375).
$$
Summing and using $B(x_n)\ge0$ yields
$$
 \boxed{\displaystyle
 .375\,T_n\le \log(1+B(x_0)/.042)
                    +320\sum_{i<n} h_i e(x_i)
       \le \log(1+B(x_0)/.042)+640 T_n\langle v\rangle_n .}          \tag{6}
$$
Thus a failed list requires a positive logarithmic mean even though $\sup H$ on the growing interval could diverge. A large exceptional pressure enters the logarithm on the left of the preceding step. No uniform upper bound on exceptional entropies at later sizes enters (6).

For a continuous version, suppose the lower-limit distances are bounded by a measurable envelope at almost every physical size, with a common extraction. If all sizes fail, use $B'$ in (4) directly in place of (5). Its upper bound is at most $1.006H-.034Q-.399B$. Integrating gives (6) with integrals over log size. **This continuous version needs no diagonal Fisher or strip estimate**, only (2), (3), and the derivative identities for $B,Q$. It concerns real physical sizes on the extraction. A condition at discrete admissible periods alone uses the preceding grid argument.

## 5. Selecting a bounded size and returning to the field

For any fixed list it suffices that
$$
  T_n(.375-640\langle v\rangle_n)>
                  \log(1+Q(x_0)/.168).                              \tag{7}
$$
Indeed $B(x_0)\le Q(x_0)/4$. Condition (1) supplies such a **finite** $n$. At some listed $P_i$ with $i<n$ we then have $U_{P_i}(2P_i/3)<.03880$. The strict inequality passes to the original fine meshes at that fixed size with $s$ even and $a=2s/3$ integral. Use the $3/2$ row of the [integer propagation argument](WILSON_FRACTIONAL_SHIFTS.md#2-the-trace-statement) with its early trace estimate. It gives gap per tick at least $.10904903/s$ on all triples of sides at least $s$, with trace excess at most $\exp(-.05801602 t/s)$ for $t\ge s$ and sides at most $3t/2$ in that range.

Under the [reflected walk assumptions](WILSON_FRACTIONAL_SHIFTS.md#7-a-direct-implication-for-the-low-mass-problem), take any $R>P_i$, eventually $s\le Rk$. For a walk of strip width at most $Ck$ the absolute second difference at fixed delay $j$ and large reference period $P_{\rm ref}$ is bounded by
$$
      e^{-(.10904903/R)j}
       +4e^{-.05801602(P_{\rm ref}-2C-j-2)/R}.
$$
Take the same mesh subsequence and then let $P_{\rm ref}$ increase. Sending $R$ down to $P_i$ gives selected mass at least $.10904903/P_i$, hence at least $.10904903/P_{n-1}$. If several extractions are needed, impose the hypotheses with the same selected theory and a common successful finite range for a uniform bound. The proof does not pick a successful size tending to infinity with the cutoff.

An alternative positive result holds in the previously covered fixed-coupling intervals. With their [graph and propagation inputs](WILSON_FRACTIONAL_INTERVALS.md#4-an-actual-two-cube-estimate-in-these-intervals), the opposite-pair law at side $s$ satisfies $v^2\le 1-e^{-3Y_s(s)}\le3e^{-gs}$ from the [affinity inequalities](WILSON_ANTIPODAL_INFORMATION.md#1-two-sided-estimates) and Cauchy on the difference of square roots. Here $g=.59162$ through $b=1.020$ or $.00966$ through $b=1.02328535$, past the respective starting sides. For $gs\ge16$, $3e^{-16}<(3/5120)^2$. Thus for opposite slices and the actual product of marginals the distance is below the threshold for every multiple of 12 from 36 or 1668, respectively. These estimates do not cover the required weak-coupling trajectory.

## 6. Information and a bounded version of the test

Use now the two-cube criterion. If $Q(x)<d=.19337$ at any fixed physical size, take $n$ a multiple of 60 approaching $P/2$ in physical units. The limiting $d_2(n)$ is $Q(x)$, so the [two-cube conclusion](WILSON_FRACTIONAL_SHIFTS.md#7-a-direct-implication-for-the-low-mass-problem) gives selected mass at least $.18932/P$. Thus in searching for such a size one may suppose $Q\ge d$ throughout the interval.

For any bound $H(x_i)\le I_i$ we have
$$
 1.006H-.034Q-.399 B
     \le (B+.0175)\,[\min(320,57.5 I_i)-.375].
$$
Indeed $1.006H$ is bounded both by $320 B$ and by $1.006 I_i$, and $.034d>.375\cdot.0175$. Repeat the log summation to obtain
$$
 .375 T_n\le\log(1+B(x_0)/.0175)
                    +\sum_{i<n}h_i\min(320,57.5 I_i).               \tag{8}
$$
On the fine cube take two slices at distance $s/r$, for any fixed even $r\ge4$ dividing the chosen $s$. Let $I_{\rm pair}$ denote a bound on their mesh lower-limit mutual information, in nats. By [the one-pair entropy bound](WILSON_PAIR_RENYI.md#2-from-one-pair-to-a-spectral-moment), $I_i=r I_{\rm pair}(P_i)/(r-2)$ suffices. Thus a lower limiting mean of $\min(I_i,128/23)$ strictly below $3/460$ gives a successful two-cube size. The cap permits arbitrary or unknown information at individual observations.

If $h_i\to0$, an **uncapped** mean has a higher allowance. For any starting index $m$ set $\Delta=\sup_{i\ge m}h_i$, $S=\int_{x_m}^{x_n}H$, $J=\int_{x_m-L}^{x_m}H$, $T=x_n-x_m$. From (2) and nonnegativity, $dT\le\int_{x_m}^{x_n}Q\le15(S+J)$. The differential estimate of (4), integrated from the left endpoints, gives
$$
 \begin{aligned}
 S&\le\sum_{i=m}^{n-1} h_i H(x_i)+11\Delta(16 S+15 J),\\
 (1-176\Delta)dT&\le15\left(\sum_{i=m}^{n-1}h_i H(x_i)+J\right).
 \end{aligned}
$$
Take $n$ to infinity first at fixed $m$, then $m$ to infinity. In the absence of any two-cube success, the necessary bound is
$$
 \boxed{\displaystyle
   \liminf_n\langle I_{\rm pair}\rangle_n
            \ge \frac{r-2}{r}\frac{.19337}{15}.}                   \tag{9}
$$
For a quarter period the right side is $.00644566\ldots$ nats. Either type of measurement can be on an admissible grid of fixed physical increments after the initial prefix. The quarter-period inference from information uses $r=4$. The total variation argument in (6) also works at a half period.

## 7. The estimate left on the sampled Wilson law

Use the additional calendar and history inputs on the same sequence. For total variation, [V17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#4-removing-many-levels) allows replacing the two opposite cuts by the actual level-zero strips of half-width $K\log(2P)/4$ about those cuts. Their TV distance from a product, plus $C(1+P)^4 e^{-cK\log(2P)}$, bounds the fine distance from a product by independent channels. Choose $K$ sufficiently large. The error has vanishing log mean. The [finite label construction](WILSON_PAIR_REGENERATION.md#3-finite-labels-with-a-linear-total-bit-budget) also works for this test, with $O(P^3\log(2P))$ bits per strip and vanishing extra error. It uses the stipulated random labels.

For mutual information at separation $P/r$, use instead [V27](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/information.md#4-iteration-and-a-bound-on-the-trace) on the two strips. The additive error is at most $C P^3 e^{-cK\log(2P)}$. Enlarge the strips to include incident links if needed. These comparisons keep the joint law of the two actual input strips.

There is a consequence for the [one-link heat bath in the sampled field](WILSON_CUBE_CHANNELS.md#1-test-on-the-actual-law). Use its hypotheses, notation and upper bound $M$ on conditional densities and their reciprocals. Put the second strip at $P/r$ and order the links of the first strip arbitrarily. For each link $j$, hold its predecessors $J_j$ fixed at their observed values. Let $L_{J_j}$ be the rate-one generator in the positive sign convention on all other links, and $f_j$ the one-link conditional density given all the other links. Define
$$
 \mathcal S_r(P)=\sum_j
  \left\|\mathbf1_{(0,\lambda]}(L_{J_j})f_j\right\|_2^2,\qquad
       \lambda=K_r\log^8(2P)/P^2 .
$$
The norm integrates both the original field and a candidate link value against Haar. Take mesh lower limits on the common extraction. Under these assumptions, on grids with $h_i\to0$, the absence of a selected gap would force
$$
 \boxed{\displaystyle
      \liminf_n\langle\mathcal S_r\rangle_n
               \ge \frac{2(r-2)}{rM}\frac{.19337}{15}.}            \tag{10}
$$
The same estimate holds with the [stationary time correlation](WILSON_CUBE_CHANNELS.md#1-test-on-the-actual-law) at twice heat time $c_rP^2/\log^7(2P)$ in place of each squared projection.

To verify the constant, write $a,b$ for the conditional densities of a link after and before observing the second strip, with the same predecessors. The second derivative of $u\log u$ on $u\ge1/M$ is at most $M$. Hence $\int a\log(a/b)\le (M/2)\int(a-b)^2$, by Taylor's formula and normalization. Chain over the first strip. The [propagation proof](WILSON_CUBE_CHANNELS.md#4-propagation-with-any-fixed-subset-omitted-from-the-generator) applies with the free time separation at least $P/(2r)$ in place of $P/3$. Take $\theta=256r\log(2P)/P$, choose the radius constant there large enough to offset the changed $e^{\theta P}$, then $c_r$ small and $K_r$ large in that order. The proof of (9) in that note gives the norm of $a-b$ at most the corresponding heat norm plus $O(P^{-55})$. Its squared contribution above $\lambda$ is at most $M^2P^{-60}$. Squaring and summing over at most $4P^4$ links gives the upper bound $(M/2)\mathcal S_r+o(1)$ on the strip information. Apply V27 and (9). The constants are for each fixed $r$, with no uniformity claimed as $r$ increases.

In particular at $r=4$ it would suffice to have lower limiting mean slow spectral weight **strictly below $.19337/(15M)$**. This is a constant allowance on a mean. The earlier [one-size sufficient condition](WILSON_PAIR_REGENERATION.md#5-an-improvement-for-existing-one-link-bounds) asks for a quantity of order $(\log P)^2/P^6$ at one large size. The information and spectral-weight bounds needed here have not been proved at weak coupling.

The [squared link response](WILSON_STRIP_RESPONSE.md) gives an alternative exact expression for the strip information using a four-coordinate prediction at each of two links. Under the tagged locality estimate its fully conditioned contribution is exponentially small. The remaining conditional covariance concerns only local functions of the sampled field under partial observations. That note also gives a slow-mode test with the noise strength in place of a density ratio, using a different generator.

## 8. Stronger mean bounds from the individual thermal weights

On grids with $h_i\to0$ we can raise the threshold in (9). For the quarter period the new threshold is **$.01115$ nats**. The argument also raises the lower bound on mean entropy to $.0200$. Use the hypotheses from §1. In this section write $Y=Y_P(P)$ at the current size.

First retain the vacuum term in the information estimate. The [grouped cut inequality (2)](WILSON_QUARTER_ENTROPY.md#1-an-inequality-at-a-single-period) and [its pair estimate](WILSON_QUARTER_ENTROPY.md#3-the-matching-lower-measurement) give, with $D_r$ the divergence of all $r$ cuts from the product of their individual marginals and $I$ the information of one consecutive pair,
$$
    (r/2-1)H\le D_r-(r/2)I,\qquad D_r+Y\le r I .
$$
The second inequality comes from nonnegative relative entropy to the normalized one-edge kernel. Both hold before the mesh limit. Eliminate $D_r$ and take limits to get
$$
         I_{\rm pair}(P)\ge (1-2/r)H+(2/r)Y.                       \tag{11}
$$

**A scalar cost for each level.** Suppose the $2P/3$ test fails at a listed point. Then
$$
  \boxed{\qquad
   .325H+Y+.045Q\ge.0223,\qquad .4 H+.04Q\ge .0200 .
       \qquad}                                                     \tag{12}
$$
Put $a=.03880$, $z_j=\exp(-P E_j(P)/6)$ for $j>0$ and $\omega_j=z_j^4/U_P(2P/3)$. The $\omega_j$ sum to one. For parameters $(t,u)=(.045,1)$ or $(.04,0)$ set $m=1-15t$ and $d=m+u-t>0$. By (2),
$$
 mH+uY+tQ
 \ \ge\ 2t\log(1+\sum z_j^3)+d\log(1+\sum z_j^6)
                  +6m e^{-Y}\sum z_j^6(-\log z_j).
$$
For $Y<.02$, $e^{-Y}>.98$. Write each sum using $\omega_j$, use $U_P(2P/3)\ge a$ and take Jensen on the concave logarithms. The result is at least the $\omega$ average of
$$
      2t\log(1+a/z)+d\log(1+az^2)
                     +6m\cdot.98\,a z^2(-\log z).                  \tag{13}
$$
The first two expectations are finite since their unlogged arguments have finite expectations. This step preserves the same level in all three terms.

For $u=1$ take $0<z\le1$. For $u=0$ one can take $z\le 5/8$ since $z^6\le e^Y-1<1/49<(5/8)^6$. For a fully rational lower bound on $(l,h]=(j/1024,(j+1)/1024]$ use
$$
    2t\,\frac{2a}{2h+a}
     +d\,\frac{2al^2}{2+al^2}
     +12m\cdot.98\,a l^2\sum_{k=0}^6
          \frac{1}{2k+1}\left(\frac{1-h}{1+h}\right)^{2k+1} .
$$
This uses the lower bound for $\log(1+x)$ in §2 and the positive series for $-\log h$. The [exact check](scripts/check_wilson_cube_mean.py) gives lower bounds $.022318834$ and $.020201602$ respectively, over all 1024 and 640 intervals. This proves (12) for $Y<.02$.

For $Y\ge.02$ the first inequality follows from $H\ge Y$. For $Y\ge.05$ so does the second. If $.02\le Y<.05$, the total excited probability lies between $.019$ and $.05$, so every excited weight is at most $.05$. Their entropy contribution alone is at least $.019\log20>.019\cdot2.9>.05$. This finishes (12).

**Summation.** Suppose all sampled sizes fail. Use $\Delta,S,J,T$ as in §6, with starting index now denoted $b$. Write $[f]=\sum_{i=b}^{n-1}h_i f(x_i)$ in log coordinates. The lower differential bound $Q'\ge-64 H(x-L)$ gives
$$
 [Q]\le \int_{x_b}^{x_n} Q+64\Delta\int_{x_b}^{x_n} H(x-L)\,dx
        \le (15+64\Delta)(S+J)
        \le\frac{15+64\Delta}{1-176\Delta}\,([H]+J).
$$
For the last step use the upper bound on $S$ in §6. Thus for the respective lower bounds $c=.0223,.0200$ in (12) we get
$$
  c T \le
     \left(m+t\frac{15+64\Delta}{1-176\Delta}\right)[H]
       +u[Y]+ t\frac{15+64\Delta}{1-176\Delta} J.
$$
The coefficient of $[H]$ is at least one and tends to one as the starting index increases. Take $n\to\infty$ at each fixed start, then send the start out along the grid. Nonnegativity allows the finite initial prefix to be dropped in a lower bound. We have shown
$$
 \boxed{\begin{aligned}
   \liminf_n\langle H+Y\rangle_n &\ge .0223,\qquad
   \liminf_n\langle H\rangle_n \ge .0200,\\
   \liminf_n\langle I_{\rm pair}\rangle_n
       &\ge \max\left\{\frac{r-2}{r}\,.0200,\
              \frac{2}{r}\,.0223+\frac{r-4}{r}\,.0200\right\}.
 \end{aligned}}                                                     \tag{14}
$$
The last line uses (11) with $r\ge4$. In particular at $r=4$ the necessary mean is $.01115$. Even on a grid of fixed log spacing at most $.001$, the same calculation with the displayed coefficient gives a necessary mean above $.00971$ at $r=4$. A strict violation supplies some **fixed listed size** passing the $2P/3$ test, with the rate in §5.

This also improves the quarter-period slow-weight requirement in (10) to $.0223/M$ on the vanishing-step grid. In the [strip response argument](WILSON_STRIP_RESPONSE.md#5-a-quantitative-target-for-the-remaining-local-responses) it gives the threshold $.01115$ for each expression for the strip information. The stronger constants do not establish an upper bound on those quantities.

## 9. Verification and scope

The [rational checks and Arb controls](scripts/check_wilson_cube_mean.py) verify the constants, including the support for the pressure bound and the exponential inequalities. The [record](data/wilson_cube_mean.json) includes 504 spectra with up to $10^{100}$ equal excited levels, 44 combinations of exponential entropy profiles and steps, 160 finite pair laws and 1200 sign comparisons modulo global reversal. These test numerical and algebraic steps. They do not represent measurements of the continuum Wilson theory. The [prediction checks](scripts/check_wilson_strip_response.py) are separate floating point controls.

The [Lean source](UnifiedTheory/Audit/WilsonCubeMean.lean) and [axiom list](scripts/CheckWilsonCubeMean.lean) check 36 deductions. They include the entropy tangent and finite sum, the pressure lower bound given the clock comparison, the log increment and weighted summation, the sign and heat arithmetic, and parts of the link response calculation. The analytic differential estimate, operator comparisons, Wilson measure, radial integration and field limits remain mathematical arguments or hypotheses for review. Run from the repository root.

~~~sh
python3 -B -W error scripts/check_wilson_cube_mean.py | diff -u data/wilson_cube_mean.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_strip_response.py | diff -u data/wilson_strip_response.json -
python3 -B -W error scripts/check_wilson_cube_mean.py --lean
~~~
