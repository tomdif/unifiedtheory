# Improving the Wilson lattice gap with two heat-bath estimates

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Earlier comparison](WILSON_ENTROPY_EXTENSION.md) · [Verifier](scripts/wilson_shifted_resolvent.py) · [Witnesses](data/wilson_shifted_witnesses.json) · [Record](data/wilson_shifted_resolvent.json) · [Lean](UnifiedTheory/Audit/WilsonShiftedResolvent.lean)

## 1. Result and scope

For ordinary four-dimensional periodic isotropic $SU(2)$, use a single coefficient $b$ multiplying $\operatorname{Tr}(U_p)/2$ in the log weight. Include all electric sectors. Write $U(t;\mathbf M)$ for the excited transfer trace at integer time $t$ on the spatial rectangle $\mathbf M$ in Perron units. Under the [analytic inputs of the earlier comparison](WILSON_ENTROPY_EXTENSION.md#1-what-the-calculation-gives), the following bounds hold in lattice ticks.

| Range of $b$ | Lower bound $g$ on the gap | Verified upper bound on $U(4;5,5,5)$ |
|---|---:|---:|
| $[0,0.810]$ | $12/25$ | $0.00132606$ |
| $[0,0.813]$ | $21/100$ | $0.00225415$ |
| $[0,0.814]$ | $1/25$ | $0.00284326$ |

The gap bound holds for **every spatial rectangle of sides at least five**. The stronger trace statement is
$$
       U(t;\mathbf M)\le e^{-gt}\qquad
                  (t\ge140,\quad 5\le M_i\le2t).                  \tag{1}
$$
For the raw cube integral $Z(n)$ and a real reading $|F|\le1$ supported anywhere in a slab of width $w$ of the $L^4$ ring, this gives
$$
 \begin{aligned}
  16\log Z(n)-\log Z(2n)&\le30e^{-gn} &&(n\ge140),\\
  \nu_{F-\mathbb E_LF}((-\infty,g))&\le4e^{-g(L-2w)}
                    &&(L\ge280,\quad 0\le 2w<L).                   \tag{2}
 \end{aligned}
$$
The measure is the reflected **signed energy difference** measure. The bound includes transitions between excited states, even at zero energy. It is uniform in the number of spatial links used by $F$. See [the derivation from the trace](WILSON_ENTROPY_EXTENSION.md#6-pressure-and-signals-on-the-ordinary-wilson-cube), [the centering argument](WILSON_ENTROPY_SEED.md#signed-spectral-mass) and [the extension to wider slabs](WILSON_SLAB_PERIODS.md#4-observations-up-to-half-the-period). The [periodic vacuum argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/growth.md#12-the-periodic-vacuum-and-the-os-gap) then yields the same site-reflection gap in the periodic infinite-volume state. Neither the numerical range nor the path expansion used here covers the weak-coupling continuum trajectory.

The changes are a second bound on the centered transfer and a bound on **all** its neutral features. The two transfer bounds can be used together even though the transfer and the heat bath need not commute.

## 2. A second bound from the same cuts

On the magnetic $5^3$ slice, work on centered gauge-invariant functions of neutral electric flux. Let $E_i$ be the one-link conditional averages, $P_i=I-E_i$, $H=\sum_i P_i$. Write $D$ for the positive scaled compression of the transfer on this space, as in [the normalized path estimate](WILSON_STRONG_EXTENSION.md#3-normalization-and-centering-over-the-entire-interval). Use the quantities from [the joint projection comparison](WILSON_ISOTROPIC_BOUND.md#3-keeping-the-joint-projections-in-all-eight-sectors). The nonnegative path weights $w(k)$ bound the feature traces on support $S(k)$. Put
$$
 Y_i=\sum_{k:i\in S(k)}w(k),\quad y=\max_iY_i,\quad
 W_{ij}=\sum_{k:i,j\in S(k)}w(k),\quad d_{ij}=1-W_{ij}/y.
$$
For the endpoints in this note the numerical upper estimates use $y>0$, including when the actual coupling is smaller. Write $\gamma=0.633$ at the first two endpoints and $0.629$ at the third. The earlier arguments give $H\succeq\gamma I$ and
$$
     D\preceq A_0=y(I+JH^{-1})\preceq vI,\qquad
     v=y(1+J/\gamma).
$$
Here $\eta$ is the lower corner bound, $\bar d_c,\bar d_o$ the upper corner and opposite-edge bounds, $\Lambda$ the neutral weighted cut lower bound and
$$
   J=4(1-\mu)\eta+4C(2\bar d_c+\bar d_o-3\eta)-\Lambda,
              \qquad \mu=0.735 .
$$
The [common verifier](scripts/wilson_strong_extension.py) checks on each **neutral** calculation
$$
        d_{ij}\ge s=0.675\quad(i\ne j),\qquad
        J\ge0.260,\qquad J+\Lambda\le0.820 .                     \tag{3}
$$
This uses every pair orbit on the $5^3$ slice. Bounds only on pairs sharing a face would not suffice for the first inequality.

For $F=Hu$ the feature estimate gives $\langle F,DF\rangle\le\sum_k w(k)\|\sum_{i\in S(k)}P_i u\|^2$. Deduct this upper estimate from $y(1-s)\|Hu\|^2$ and divide by $y$. The diagonal part is at least $-s\langle u,Hu\rangle$. The rest is the sum over ordered distinct pairs of
$$
            (d_{ij}-s)\operatorname{Re}\langle P_i u,P_j u\rangle .
$$
When the pair shares no face, the projections commute and (3) makes this nonnegative. For pairs on a common face split the weight into $\eta-s$ and $d_{ij}-\eta$, both nonnegative. On a plaquette $p$ the first part uses $h_p^2-h_p\succeq-(1-\mu)h_p$ with $h_p=\sum_{i\in p}P_i$. For the second use the pair lower bound $-C(\|P_i u\|^2+\|P_j u\|^2)/2$. Summing costs $4(1-\mu)(\eta-s)+4C(2\bar d_c+\bar d_o-3\eta)$ times $\langle u,Hu\rangle$. We used no cut credit in this second comparison. Including the diagonal cost gives
$$
    D\preceq y\,[ (1-s)I+\{J+\Lambda-0.060s\}H^{-1}]
          \preceq A_1=y\,(0.325I+0.780H^{-1}).                    \tag{4}
$$

## 3. Combining the two inverses

Take any unit eigenvector $u$ of $D$ with eigenvalue $\lambda v>0$. Then $0<\lambda\le1$. The rank-one bound $\lambda v|u\rangle\langle u|\preceq D\preceq A_i$ implies $\langle u,v A_i^{-1}u\rangle\le1/\lambda$ by conjugation. Both inverses exist on the centered space. For $h\ge\gamma$ use the scalar lower bounds
$$
 f_0(h)=(1+0.260/\gamma)\frac{h}{h+0.260},
      \qquad f_1(h)=\frac{1.410h}{0.325h+0.780}.
$$
Indeed $v/A_0(h)$ increases in $J$ on this range and $v/y\ge1.410$.

Put $p=0.975,\ q=0.4,\ a=p+p^2+p^3,\ b_*=(p^3-q^3)/(1/q-1/p)$. Define
$$
 G(h)=\max\{1-a(f_0(h)-1),\quad
            p^3-b_*(f_1(h)-1/p),\quad q^3\}.
$$
For $1/\lambda\in[1,1/p]$ bound its inverse cube by the chord of $x^{-3}$ on this interval. Because the chord is decreasing, replacing $1/\lambda$ in this affine bound by $\langle u,f_0(H)u\rangle$ increases the upper bound. On $[1/p,1/q]$ do the same with the second chord and $f_1$. Beyond that interval use $q^3$. Thus in **all** cases $\lambda^3\le\langle u,G(H)u\rangle$. Multiply by the eigenvalue and sum to get
$$
           \operatorname{Tr}D^4\le v^3\operatorname{Tr}(D\,G(H)).
                                                                    \tag{5}
$$
This order of operations gives one operator on the right before decomposing the trace into features. Choosing a separate eigenvector estimate for each feature could be invalid.

The scalar checks at both $\gamma$ values give
$$
      0\le G(h)\le1,\quad
      G(h)\le0.10+1.28(1-h/4)^2,\qquad G(h)\le0.10\ (h\ge4).
$$
For the middle bound use 8,192 intervals on $[\gamma,4]$, comparing the left endpoint of the decreasing envelope to the right endpoint of the quadratic. The first chord equals one at $\gamma$. The last bound uses monotonicity. For every $m\ge4$ this implies
$$
      G(h)\le0.10+1.28
        \left(\frac{1-\gamma/4}{1-\gamma/m}\right)^2(1-h/m)^2.     \tag{6}
$$
On $[\gamma,4)$ use the decreasing ratio $(1-h/4)/(1-h/m)$, constant for $m=4$. Above that interval the constant alone suffices.

For the 375 individual elementary fundamental features apply (6) at $m=4$ with the [two-link residual](WILSON_ENTROPY_EXTENSION.md#3-keep-the-covariance-of-two-link-averages). Their endpoint price per feature, apart from $u_B^4$ with $u_B=c_1(B)$, is at most $0.10Q_c+1.28D_*$ where $Q_c=Q-4u_B^2$. Next we control the rest of the neutral trace.

## 4. Averaging links outside a feature

Consider a single nonconstant gauge-invariant Haar basis feature $\phi$ in the neutral sector with link support $S$ of size $m$, counting each link once. On an occupied link $i$ it has a definite representation degree $j_i\ge1$. The projection $\Pi$ removes its magnetic mean. The path estimate can use a uniform factor if
$$
           \langle\Pi\phi,G(H)\Pi\phi\rangle\le0.855\|\Pi\phi\|^2
                                                                    \tag{7}
$$
for every such feature except the elementary fundamental features. We prove (7) here.

### A single occupied link

Condition on all other links. The law on $i$ is a radial tilt on the unit quaternions, translated by the direction of the staple sum, of strength $t\le4B$. On the matrix-coefficient space of degree $j$ the squared ratio of mean to root mean square is bounded by
$$
    \eta_j(t)=\frac{(j+1)^2 c_j(t)^2}
                        {\sum_{a=0}^j(2a+1)c_{2a}(t)} .
$$
Translate the center to the identity and average the function by conjugation. This keeps the mean, reduces the second moment and leaves a multiple of $\chi_j$. Its squared norm uses $\chi_j^2=\sum_{a=0}^j\chi_{2a}$. Thus
$$
             |E_i\phi|^2\le\eta_{j_i}(t) E_i|\phi|^2 .
$$
The right side integrates to $\mathbb E[\eta_{j_i}(t)|\phi|^2]$ because $t$ does not depend on the link itself.

For $j\ge2$ the ratio of $(j+2)c_{j+1}$ to $(j+1)c_j$ is at most $t/[2(j+1)]<1$ by the termwise Bessel series (with continuity at zero). Thus
$$
         \eta_j(t)\le 9c_2(4B)^2/(1+3c_2(4B))<0.4.
$$
For $j=1$ use five affine bounds $\eta_1(t)\le(k+l t^2)/1000$ on the entire interval $0\le t\le3.256$. The pairs $(k,l)$ are
$$
    (355,49),\ (409,40),\ (465,32),\ (523,25),\ (783,0).
$$
The checker uses 4,096 cells, with the upper endpoint in $4c_1^2$, the lower endpoint in $1+3c_2$ and in the affine function.

### A transverse layer

Of the four links parallel and opposite to $i$ in the four plaquettes through it, let $h_i$ belong to $S$. In the last integrated estimate condition on everything **except** the $4-h_i$ missing opposite links, in particular keeping $i$. The factor $|\phi|^2$ is now fixed. The missing links are pairwise noncofacial even modulo five, so their conditional laws are independent and their means have norm at most $\mu_1=c_1(4B)$. Each missing link occurs in its own staple, with fixed left and right unit factors and possibly inversion. Expanding the squared norm of the sum of four staples therefore gives
$$
 \mathbb E[t^2\mid\text{retained links}]
 \le B^2\{4+h_i(h_i-1)+2h_i(4-h_i)\mu_1+(4-h_i)(3-h_i)\mu_1^2\}.
$$
Use the five lines in order for $h_i=0,\ldots,4$ as well as the last one uniformly. With the separate $j\ge2$ bound, this yields
$$
     \|E_i\phi\|^2\le r_i\|\phi\|^2,\qquad
     r_i=\min(0.783,0.625+0.043 h_i).
$$
Subtracting the squared magnetic mean preserves the estimate for $\Pi\phi$ since $r_i\le1$.

For a fixed axis and fixed starting coordinate in that axis, the $k$ occupied positive links in that layer have $2k$ distinct endpoints. The support has no vertex of degree one by gauge invariance. Each endpoint needs another edge, so $2k\le2(m-k)$. The opposite pairs in the layer form a triangle-free subgraph of a transverse $5$ by $5$ periodic grid. Thus there are at most $k^2/4$ pairs and the layer average of $h_i$ is at most $k/2$. If $m=6$, equality $k=3$ would require a perfect matching of the six endpoints by the three other edges. The only links joining the two transverse planes on those endpoints are the three already used. Neither plane admits a perfect matching of three vertices. Hence $k\le2$ then. Consequently
$$
 \frac1m\sum_{i\in S} r_i\le R_m=\min(0.783,0.625+0.043 b_m),
 \qquad b_6=1,\quad b_m=\tfrac12\lfloor m/2\rfloor\ (m\ne6).
$$

### Pairs with no common face

For distinct noncofacial $i,j$, $E_i,E_j$ commute. Furthermore $E_j\phi$ still has degree $j_i$ in link $i$, since the conditional law at $j$ is independent of that link. The uniform $0.783$ bound thus gives, for $\psi=\Pi\phi$,
$$
  \langle E_i\psi,E_j\psi\rangle=\|E_i E_j\psi\|^2
           \le 0.783\,\frac{r_i+r_j}{2}\|\psi\|^2 .
$$
Use both orders and subtract the same constant as before. For the diagonal and cofacial pairs Cauchy–Schwarz gives the factor $(r_i+r_j)/2$.

The cofacial graph on occupied links has clique size at most four. Parallel members must be opposite, with no three mutually opposite. Any other member of a clique containing a parallel pair must be one of the two transverse sides of their square, since it must share an endpoint with each. With no parallel pair there are only three axes. This proves the clique claim. For either graph bound used here one can maximize $\sum_{\{i,j\}\ {\rm edge}}x_i x_j$ on the probability simplex. If two positive coordinates are nonadjacent, move their combined mass to the one with larger neighbor sum without decreasing the value. The resulting clique of size at most $q$ gives a maximum at most $(1-1/q)/2$ by Cauchy–Schwarz. Apply to uniform weights with $q=2,4$ respectively.

There are therefore at least $m^2/4-m$ ordered noncofacial pairs. Each saves at least $0.217\cdot0.625$ in the normalized upper estimate. Since $P_i\psi=0$ outside $S$, for $m\ge6$
$$
 \frac{\|(I-H/m)\psi\|^2}{\|\psi\|^2}
     \le R_m-0.217\cdot0.625\left(\tfrac14-\tfrac1m\right).
$$
Apply (6). For $m=6,\ldots,16$ the largest resulting coefficient is at most $0.84875259$ using the smaller $\gamma=0.629$. For $m\ge16$ the cap in $R_m$ is active and both the residual upper bound and the multiplier in (6) decrease.

A nonempty support with fewer than six edges and minimum degree two has to be a four-cycle or five-cycle. Indeed the girth is four, there is no chord on a four-cycle, and a fifth edge to a new vertex would leave a leaf. A four-cycle is elementary and a five-cycle winds straight around the torus. At a two-valent vertex the incident degrees agree by the invariant tensor condition. The fundamental winding cycle has nonzero flux. After excluding the elementary fundamental feature, every remaining neutral cycle in this range has $j_i\ge2$. The average of the four or five projections has squared norm at most $0.4\|\psi\|^2$ by convexity. Equation (6) gives (7) in all cases.

## 5. Endpoint witnesses and propagation

For $B=0.810,0.813$ take the existing [strong-coupling](data/wilson_strong_extension.json) and [entropy](data/wilson_entropy_extension.json) tables. Use $Q$ from the calculation that produced each table. The $D_*$ bounds for both come from [the two-link calculation](WILSON_ENTROPY_EXTENSION.md#3-keep-the-covariance-of-two-link-averages). The full replay checks (3) while recomputing the pair costs before discarding the individual orbits.

For $B=0.814$ the verifier repeats the local and path calculations. The pair field grid in units of $1/1024$ has width 32 up to 512 and 64 thereafter with the last interval truncated. The 61 intervals certify $C_{ij}\le0.19935007< C=0.1994$. Fourteen integer duals cover 3,060 four-spin boxes with unchanged coefficients $\mu=0.735,\ \alpha=0.5$. In the [tree packets](data/wilson_strong_extension.json) multiply **only** each cut lower bound by $4971/5000$ before the rational pivot test with this new $C$. This gives a heat gap of at least $0.62929476$. For the four flux packets additionally multiply **both** weights and cut lower bounds by $0.966$, verifying their new capacity restrictions. The repeated traversal, path, and character inequalities are checked again. In particular $5c_1(B)<1$, $Q=1.1274$, $D_1\le0.34557535$, $D_2\le0.12145150$ and $D_*\le0.21100018$.

With $Q_c=Q-4u_B^2$ put $X_{\rm rest}=X_0-375u_B^4Q_c$. This is the positive path budget after removing just the individual elementary features. The projection estimates apply to the actual feature traces before passing to these budgets. Equations (5)–(7) give the following upper bound by the same compression interlacing as before,
$$
 U(4;5,5,5)\le
 \frac{
 v_0^3\big[0.855 X_{\rm rest}
          +375u_B^4(0.10Q_c+1.28D_*)\big]
       +\sum_{f\ne0}X_f v_f^3}
      {(1+1500u_B^6)^4}.
$$
The sum includes each nonneutral sector. The upper trace and operator entries are rounded up separately. Only the neutral sector uses the shifted estimate.

The [three schedules](data/wilson_shifted_witnesses.json) start at time four on spatial side five and use the [binary propagation and clipping proof](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks) with 136 time changes, ending on side 280.

| $B$ | Input rounded up | Lower bound on $z_{140}$ | Tail cost $c$ | Lower bound on $z_{140}/140-c/139$ |
|---|---:|---:|---:|---:|
| 0.810 | 0.001328 | 70.31522555 | 3.003 | 0.48064729 |
| 0.813 | 0.002256 | 33.78712436 | 3.003 | 0.21973228 |
| 0.814 | 0.002850 | 9.62236817 | 3.3 | 0.04499019 |

For the first two rows the proof with $z_t\ge15$ applies directly. For the last use $z_t\ge6$. During three enlargements the binary odds remain below $0.01$ since $\exp(6-3.3/140)>100$. The order increase costs at most $(2/t)y(1+0.05)$ for odds $y\le0.01$ since $y\log(1/y)<0.05$. Taking $1.1/t$ off the parameter per axis covers that cost by $1.1(1-0.01)>(1+0.05)(1+0.01)(1+0.01^2)$. In all three rows the clock change gives
$$
         z_{t+1}/(t+1)\ge z_t/t-c/t^2,\qquad
         z_t/t\ge g+c/(t-1)\quad(t\ge140).
$$
The second inequality follows by induction, maintaining the required lower bound on $z_t$. This proves (1).

Run `python3 -B scripts/check_flux_gaps.py --wilson` to include all dependent records, interval witnesses and named Lean declarations. The [Lean checks](scripts/CheckWilsonShiftedResolvent.lean) verify the scalar shift, inverse-cube chord, centering, counting implications and last tail induction. The operator and gauge-measure arguments remain analytic proofs for review.
