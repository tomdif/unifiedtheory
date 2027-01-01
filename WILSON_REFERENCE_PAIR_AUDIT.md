# From one reference pressure contrast to the fixed-pair Wilson test

Analytic proof for review, 1 January 2027

I use the [transfer report T](wilson_swarm/results/transfer-20270101T113153364047Z.md), [continuum report C](wilson_swarm/results/continuum-20270101T094542184024Z.md), and the [fixed-pair formulation](WILSON_FIXED_PAIR.md). The pressure comparison in §1, the elementary propagation in §2 and the entropy lift in §4 are finite arguments independent of the proposed reverse sampler. The larger allowance uses the separate [coupled-corner implication](WILSON_COUPLED_CORNERS.md). The estimates applying those arguments to the particular continuum trajectory remain conditional.

## 1. Four possible starts from a single rectangle

Use probability Haar on the ordinary periodic Wilson lattice. Fix the actual reference coefficient at one retained period $P$ and mesh denominator $D$, put $L=PD$, and use this coefficient everywhere. Write $F(A)=\log Z(A)$, $p_A=F(A)/|A|$ and $p_L=p_{(L,L,L,L)}$. For the positive all-sector transfer $Q_c$ in Perron units on spatial triple $c$, put $Y(t;c)=\log\operatorname{Tr}Q_c^t$ and $U_t(c)=e^{Y(t;c)}-1$. All that is used in the elementary comparisons is positive transfer, coordinate symmetry and the trace interpretation. In particular $p$ decreases in each length by the power norm inequality. There is no running between the comparisons.

Define
$$
 A_N=(N,2N,2N,2N),\quad B_N=8N^4(p_{A_N}-p_L),\quad
 u_N=U_N(2N,2N,2N).
$$
This $B_N$ is a raw finite-volume pressure difference. Keep the reference term even if its value is unknown. With $c=(2N,2N,2N)$,
$$
 \boxed{B_N\ \ge\ Y(N;c)-\tfrac14Y(4N;c)+\tfrac1{16}B_{2N}.} \tag{1}
$$
Indeed $F(A_N)-F(4N,c)/4$ cancels the Perron term exactly. On sorting the sides, $(4N,c)$ is coordinatewise no larger than $A_{2N}$. This proves (1). The loss of $1/16$ applies only to the *next* pressure. The inequality does not require $N$ to divide $L$.

For $0<a\le .15$, let $g(a)=\log(1+a)-\tfrac14\log(1+a^4)$. If $a<u_N\le1$, the first two terms on the right of (1) exceed $g(a)$ by $U_{4N}(c)\le u_N^4$ and monotonicity up to one. For $u_N>1$ they are at least $\tfrac34\log2>g(a)$ by clock monotonicity. Consequently when $L\ge 2^{J+1}N$,
$$
 B_N\le g(a)\sum_{j=0}^{J-1}16^{-j}
 \quad\Longrightarrow\quad
 \min_{0\le j<J} u_{2^j N}\le a.                                  \tag{2}
$$
The terminal $B_{2^J N}$ is nonnegative. This proves the claim by contradiction with strict inequalities at the failed clocks. One can instead use the common bulk pressure in (1)–(2) without the restriction on $L$.

Here are sufficient bounds for $J=4$. The first two rows improve T §8 using the *same* rectangle and denominator, without evaluating a second test at a larger input size.

| Allowed $B_N$ | Resulting $a$ | Subsequent step |
|---|---|---|
| $.14259$ | $.14315$ | coupled corners |
| $.10482$ | $.10330$ | coupled corners or joint moments |
| $.02529$ | $.024$ | elementary proof below |

Each comparison allows a strictly positive error margin. For example the first exact threshold exceeds $.1425926$. For all three lower bounds take the alternating log sum through degree 18 for the first term in $g$ and subtract $a^4/4$. An alternative single-cube condition is $N^4(p_{N^4}-p_L)\le .01782$ for the first row, since $B_N\le8N^4(p_{N^4}-p_L)$, with $N^4$ in a subscript denoting four equal sides.

## 2. Reaching the literal Lean predicate at a fixed size

Take $N=2D$ and $P\ge64$. If (2) succeeds write $n_0=2^j N$ with $0\le j\le3$. At another clock $t=2RD$ write $c_i$ for a triple with $i$ sides $2t$ and $3-i$ sides $t$. Successive doublings and rotations give exactly
$$
 \Delta_R=16F(t^4)-F((2t)^4)
  =\sum_{i=0}^3 2^{3-i}\{2Y(t;c_i)-Y(2t;c_i)\}
  \le30\max_i U_t(c_i).                                            \tag{3}
$$
For defining $SU(2)$ take as an additional analytic input [coupled corners §1](WILSON_COUPLED_CORNERS.md#1-result). With the first row, $R=31696=8\cdot3962$ gives $t/n_0\ge3962$, and all the required sides lie between $2n_0$ and $2t$. Hence
$$
 \Delta_R\le30e^{-.017\cdot3962}<16/1500
$$
on sufficiently fine meshes. The last inequality follows already from $e^x\ge x^3/6$ at $x\ge67$. The second row permits $R=504=8\cdot63$ using the $.10330$ coupled-corner constants $B=63,g=1.216$.

**Elementary alternative.** The third row requires no momentum-sector argument. It works under the positive transfer and symmetry assumptions above, including the ordinary matrix Wilson transfer with nonnegative coefficient. I give details to avoid importing any estimate about selected phases into the pressure test.

At clock $n$ enlarge one spatial side $2n$ to $2m$ with $n\le m\le6n/5$, leaving the other two sides fixed. Write $x,v$ for the old and new $U_n$, $d=m/n$, and $C=\ell_{\rm old}^{m}/\ell_{\rm new}^n$ for the Perron ratio. Monotonicity and then interchange of the clock and the changed side give
$$
 1+v\le C(1+x)^d,\qquad
 C^2=\frac{1+U_{2n}(\mathrm{new})}{1+U_{2m}(\mathrm{old})}
       \le1+v^2 .
$$
Also $C^2\le1+v$, so $1+v\le(1+x)^{2d}$. This places $v<1$ for all the small inputs below. Put
$$
 b_0=.024,\quad b_1=.02932,\quad b_2=.03596,\quad b_3=.04434.
$$
For $i=0,1,2$ these rational numbers obey
$$
 (1+b_i)^{12}(1+b_{i+1}^2)^5<(1+b_{i+1})^{10}.
$$
On $[0,1)$ the function $2v/(1+v^2)$ is increasing. Its inverse $r\mapsto r/(1+\sqrt{1-r^2})$ is convex there. Combining the inequalities gives $v\le f(x)$ for the convex map
$$
 f(x)=\frac{r}{1+\sqrt{1-r^2}},\qquad r=(1+x)^{12/5}-1 ,
$$
with $f(0)=0$ and $f(b_i)<b_{i+1}$. Thus an input $\theta b_i$ with $0\le\theta\le1$ costs at most $\theta b_{i+1}$, including a skipped enlargement.

Fix a target triple $c$ among (3), and set $n_{k+1}=\lfloor6n_k/5\rfloor$. At each stage use the sides $\min(c_l,2n_k)$ and the clock $n_k$. If the input is at most $\theta_k b_0$, change up to three sides at the old clock as above, reaching at most $\theta_k b_3$. Raising the clock to $n_{k+1}$ by the power norm inequality gives a new input at most $\theta_{k+1} b_0$ with
$$
 \theta_0=1,\qquad
 \theta_{k+1}=.995\,\theta_k^{1.19}.
$$
Indeed on late meshes $n_k\ge1000$, the clock ratio is at least $1.199$, and $b_3^{1199}<(.995 b_0)^{1000}$.

Choose $R=8192$. Then $t/n_0\ge1024>(6/5)^{35}$, so the last stage $k$ with $n_k\le t$ has $k\ge35$. Moreover $\sum_{l=0}^{34}(119/100)^l>2300$ and $.995^{2300}<10^{-4}$. Change any remaining sides to $c_l\le2t$ at clock $n_k$, using $t<n_{k+1}$, and then use clock monotonicity. This gives $U_t(c)\le10^{-4}b_3$ for each triple and (3) gives $\Delta_R<16/1500$. All scalar checks in this paragraph use only integer powers of rationals.

Thus on arbitrarily late retained periods with arbitrarily late retained meshes at each, any of the listed sufficient bounds on $B_{2D}$ implies the literal [Starts](external/yang_mills/ThreeReadings/WilsonBoxGap.lean) for the indicated *fixed* $R$ and every listed Lean row, including fast. The successful $j$ may vary arbitrarily. No need arises to take a limit of $j$ or to tune $R$ to a probe. Connecting this to a mass still needs the finite identity or approximation hypotheses in the [fixed-pair note](WILSON_FIXED_PAIR.md).

## 3. Precisely what T would supply

With $N=2D$ let $M=P^4/128$. This is an integer, since $4\mid P$. Let $R_s$ be the actual pointwise reference density at level $s$ in T (4), let $p_s=R_s/Z(L^4)$, and let $U^\uparrow$ denote periodic repetition. Here $p_s$ with the level index denotes the normalized density, unlike the pressure indexed by a geometry above. T (19) would give directly
$$
 B_N\le \log\int_{G_s(A_N)} p_s(U^\uparrow)^{1/M}\,dU
                   +C e^{-cH_s^2}.                                  \tag{4}
$$
Indeed $B_N=F(A_N)-F(L^4)/M$. There is no need for T (23), the reference-to-bulk correction. The denominator estimate in T §8 would likewise give
$$
 B_N\le \log K_s(2d,4d,4d,4d)-128d^4 h^{-4}\log K_s(h^4)
            +CH_s^C d^{-2}+Ce^{-cH_s^2}+o_P(1),                      \tag{5}
$$
where $d=D_s$, $h=d^6$, and $K_s$ uses exactly the local reference coefficients in T (24). Take the mesh lower limit at fixed $s,P$, then the retained-period lower limit, then the lower limit as $s$ increases. A value at most $.14259$ for the contrast in (4) or (5) suffices, because the exact threshold in (2) is strictly higher. The mesh lower limit must be on the actual retained meshes of the specified extraction. Fixed $s$ precedes the choice of sufficiently large $P$ for (5).

This is a conditional improvement of the numerical allowance. In particular (4) uses the good-event and transfer estimates T (9), (14) and (19). The strong and weak conditional split, the determinant cancellation in (17), the sparse repair and signed comparison and the cover exchange are substantive analytic claims in T. The relative normalization in (4) cannot be set to one by integrating the full density, since the repeated configurations form a lower-dimensional subset. The two conditional history papers do not give the required upper bound on (4) or (5).

## 4. An exact reflected lift with an entropy cost per copy

This is an independent way to combine the strip comparison in T §3 with the entropy argument in C §5. It avoids the factor of order $P^4$ per patch in C (16) and allows a patch tilt without translation invariance.

Take an ordinary rectangle $A$ of integral sides at most $L$. Let $w$ divide $L$ with $q=L/w$ even, and let each side of $A$ exceed $w+1$. Take a patch strictly inside a $w^4$ cell. Embed it in $A$ and in a reflected array of $q^4$ cells of the reference. Denote the patch readings in the latter by $X_j$ in the corresponding reflected coordinates. Write $\mu$ for the ordinary reference law and $\rho$ for the patch marginal on $A$. For $l=0,1,2,3$, replace axis $l+1$ of the current rectangle by $L$ in that order. Just before that change let $t_l$ be its old length and $c_l$ the other lengths. Define
$$
 \begin{aligned}
 \alpha&=w/L,\qquad s_l=(t_l-w)/(1-\alpha),\\
 K&=\sum_{l=0}^3\alpha^l\left[
 (1-\alpha)Y(s_l;c_l)+\alpha Y(L;c_l)-Y(t_l;c_l)\right].
 \end{aligned}                                                     \tag{6}
$$
Each bracket is nonnegative by convexity. Fractional clocks have only their spectral meaning. For every patch tilt $\eta$ of finite relative entropy with respect to $\rho$ there is a full reference tilt $\nu$ with
$$
 \operatorname{Law}_\nu(X_j)=\eta\quad\text{for every }j,
 \qquad
 D(\nu\Vert\mu)\le q^4[K+D(\eta\Vert\rho)].                       \tag{7}
$$
No independence of the $X_j$ under $\nu$ is asserted.

To prove it let $U=e^f$ for a bounded continuous patch function $f$. In the current direction the occupied strip kernel $M_U$ has width $w$. Apply Schatten Hölder with exponents $q,q/(q-1)$ to $M_U T^{t_l-w}$ inside the trace. The $q$-th power of the first norm is the raw partition with alternating reflected copies on the new circle, since the adjoint reverses the strip. The second norm is $(\operatorname{Tr}T^{s_l})^{1-\alpha}$. Dividing by the partition before the change gives exactly the bracket in (6) as the logarithmic cost, including cancellation of the linear Perron parts. Using the operator norm and a complementary trace as in T gives a weaker version. Iterate on the reflected product, which still fits in width $w$ in the next axis. This proves
$$
 \log\mathbb E_\rho e^f
 \le K+q^{-4}\log\mathbb E_\mu\exp\left(\sum_j f(X_j)\right).
$$
The entropy variational formula gives $\sum_j\int f\,d\eta-\log\mathbb E_\mu e^{\sum_j f(X_j)}\le q^4(K+D(\eta\Vert\rho))$. This same upper bound holds replacing the common $f$ by an arbitrary list $f_j$. Indeed the cell reflections permute the patch readings transitively and preserve the reference law. Averaging the list over that group leaves the linear term unchanged and decreases the logarithmic term by convexity.

For completeness the infimum of $D(\nu\Vert\mu)$ with a prescribed tuple of patch marginals is convex and lower semicontinuous in that tuple. This follows from compactness of the full probability space in the weak topology on the finite product of compact groups, continuity of the projections and lower semicontinuity of entropy. Its conjugate on tuples of continuous functions is the displayed log moment generating function by the entropy variational formula. Convex separation gives equality with the supremum of the dual objectives just bounded. The finite infimum is attained by compactness. This proves (7).

If $a'\le\min_l(t_l-w)$ is an integer and the sides of $A$ are at most $2a$, then
$$
   K\le64 a^4(p_{(a')^4}-p_L).                                     \tag{8}
$$
In fact each bracket after weighting is at most $\alpha^l t_l\operatorname{vol}(c_l)(p_{(a')^4}-p_L)$ by pressure monotonicity. Compare the fractional clock first with the shorter integer $t_l-w$, before changing other axes. The factor $\alpha^l$ cancels the $l$ long directions. Taking $a=4D/D_j$, $a'=4D/D_{j+1}$, $w=a'/2$ gives $K\le64(D_{j+1}/D_j)^4 W_{j+1}$ in T's notation. For fixed physical sides one may instead take $w=2D/D_k$ at a fixed sufficiently high $k$, always giving even $q$. No divisibility of the test side into the retained period is needed.

## 5. Consequence for reverse information and the finite pressure step

Here is the precise additional hypothesis for a uniform application. Assume the reference one-step entropy estimate C (9) with constants and high-level cutoff **uniform in $P$** for the local colorings used there. Its proposal can even be chosen after seeing the individual tilt, provided the range and local conditioning bounds are uniform. Keep the local generation, recovery, forward cones, density bounds and exact factorization C (18). C works at fixed $P$ and therefore does not by itself supply this uniform version. The [earlier continuum report](wilson_swarm/results/continuum-20270101T012158744131Z.md) proposes a uniform version in (11) with a different signed expansion and a strip extension. The new ingredient here is the direct entropy lift (7).

Use $\eta=\rho$. At least $q^4/16$ copies, the ones even in all four coordinates, have the original orientation. Their shifts by multiples of $2w$ align with the forward blocks down to any $s\ge k$ when $w=2D/D_k$. Fit one patch with its margins inside each such cell. Extend the small separated coloring on the interiors to a separated coloring of the reference, with additional colors outside. Use the same local forward rules on $A$ and the reference. Under the lifted tilt each of these patches has exactly the small law for its local raw variables and parents whose forward cones fit. The lifted relative entropy cannot increase through the conditional forward draw.

At a site take as small proposal its true small conditional given the prescribed local held data. Given any enlarged past inside the patch including these data, this local proposal minimizes the expected divergence to kernels measurable in the local data. Thus the expected cost is bounded by the cost against the corresponding reference proposal on each copy. One may only increase that latter cost by revealing the full earlier reference past. Include the whole coarser history using the true reverse Markov chain rule, at additional cost at most $D(\nu\Vert\mu)$ once per level. Sum over the disjoint copies before applying the assumed reference estimate, then divide by their number. This gives the following replacement for C (17), per patch at level $i$, with $V_i=(P D_i)^4$,
$$
 C H_i^C\left[K+(wD_i/D)^4 e^{-c H_i^2}\right].                     \tag{9}
$$
Here $q^{-4} V_i=(wD_i/D)^4$. Conditional Jensen also gives (9) for earlier recovered sublists, with the same margin requirements as C. Neither independence of the reflected patches nor identical numerical proposals on different copies enter.

Under the remaining tape and separator hypotheses of C §5 put $h=w/D$, $r=a/D$, $d=D_s$, $R_i=C(1+\log D_{i-1})^C/D_{i-1}$. Use $R_{s+1}\le h/1000$ with a sufficient fixed margin. The cut pair is at opposite times on a small ring of time $a$ and spectator sides $a$ or $2a$. The decoding entropy cost conditional on the starting field satisfies
$$
 E_s\le C(r/h)^3 \sum_{i>s}\frac{R_i}h H_i^C
                 \left[K+(hD_i)^4e^{-cH_i^2}\right]
 \le C(r/h)^3\frac{(1+\log d)^C}{hd}(1+K)                         \tag{10}
$$
for bounded $r,h$. To see the averaging, divide the two cuts into $O((r/h)^3)$ tiles of width a small fraction of $h$. Vary their common time through an interval of length $h/100$. For each current tile reveal a surrounding separator with radius uniform on $[h/8,h/5]$ and widths $O(R_i)$ in the level-$i$ tape and $O(R_{s+1})$ in the starting field. By the factorization of C (18), after revealing the separator one can forget exterior earlier tiles and exterior starting data. By the chain rule the current conditional cost is bounded by the local tape cost of the union of the separator, current tile and preceding interior cut sublists given the local starting field. Compare every member with a fixed enlarged local past in generation order, then use (9). Each level-$i$ site enters the union with probability $O(R_i/h)$, by the common time for the cuts and the random radius for the separator. This gives (10) for some placement. The last sum uses geometric growth of the denominators. This argument needs an ordinary small law for the separator identity.

In particular at $a=4D/D_j$, $w=2D/D_{j+1}$, the starting strips have mutual information at most $C(rd)^3(1+\log d)^C$ by the last-noise cap. Against the product of their marginals and independent tapes the divergence is at most this amount plus (10). Data processing to the two fine cuts and maximal product affinity therefore bound $Y(a;c)$ by the same sum. Use the exact doubling decomposition (3), and C (21) with the reference pressure in place of the bulk. For that last step start at the $2a$ cube and extend one side at a time to $L$. Reciprocal length convexity bounds each further drop by the drop from $a$ to $2a$ with those spectators, at most the current deficit from the $a$ cube. Thus the deficit at most doubles four times. For $P\ge8$ this gives $W_j\le1+30\max_c Y(a;c)$.

Choose the first high $s\ge j+1$ with $rd\ge C_0 H_s^B W_{j+1}^{1/4}$, with $B$ large enough for the margins. Since $r/h=2D_{j+1}/D_j$ is at most a logarithmic power on the high tail, (8)–(10) and the starting cost give $W_j\le C H_s^C W_{j+1}^{3/4}$. This uses the first-crossing upper bound $rd\le C H_s^C W_{j+1}^{1/4}$. If the crossing is absent or terminal use the bare seam bound $W_j\le1+C b a^3$ instead, with $a=rD$ bounded by the same overshoot. Taking logs gives $H_s\le C(1+H_j+\log W_{j+1})$, with $s=n$ in the terminal case. Absorb logarithms to get $W_j\le C(1+H_j)^C W_{j+1}^{.80}$. Iterating from $W_n\le1+CH_n$ as in T §7 gives $W_j\le C(1+H_j)^C$, since $H_{j+l}\le C(1+H_j+l)^2$. This conditional route needs no cover exchange from T (14). It proves boundedness only. A bound by an unspecified constant here cannot be substituted in the numerical test (2).

## 6. A way to remove one source of period dependence in C

The estimate $V_i^k\le e^{C_P H_i k}$ used for signed decorations in C §2 is unsuitable for §5 above. Here is a simpler replacement **conditional on the sparse log estimate T (12) and the two macrocell repairs in T §§4,7**. Only the $K=\lceil H^5\rceil$ application of C (5) is needed. Suppress the level index and put $m=\exp((\log\log H)^2)$.

Call a center dense if its ball of radius $H^{112}$ contains at least $H^4$ faces with chord exceeding $H^{-1/2}m^{.6}$. Let $b_*$ count dense centers. On high levels there exists a sum $g_*$ of bounded local terms of polynomial size and radius at most $H^{115}$ with
$$
 |\log\Gamma-g_*|\le H^C b_*+CV e^{-c H^3},\qquad
 \log\mathbb E\exp(b_*/H^C)\le CVe^{-c H^3}.                         \tag{11}
$$
The constants are volume independent given the uniform inputs. In the exponential bound one can increase the polynomial power freely.

Use the short-component formula $\sum_C\log\gamma_C$ from T §4 with the local bounded fallback there. Extend it to all fields this way to define $g_*$. For the pointwise bound repair every dirty macrocell touching a ball of radius $H^{111}$ about a dense center, together with its whole connected component of dirty macrocells, using the lower threshold and macrocell side in T §7. The edits are contained in radius $H^{113}$ of the dense centers. Indeed if a component reaches far from its marked part, any point on it farther than $H^{111}+H^{15}$ from all dense centers would admit a simple path within the component extending distance $H^{14}$. Taking its initial vertices, polynomial macrocell diameter less than $H$ and bounded multiplicity of cells per witnessing face give more than $H^4$ witnesses within distance $H^{112}$, a contradiction. With no dense centers there are no edits. By the repair input the filled cells have chords below $H^{-1/2}m^{.8}$. An $H^{110}$ ball with originally dense center has all its dirty cells repaired. Any other such ball originally had fewer than $H^4$ lower-threshold failures. Thus the repaired field satisfies T's sparse requirement uniformly. On it apply T (12). Undoing the edits changes both $g_*$ and $\log\Gamma$ by at most $H^C b_*$ by their respective locality and per-link oscillation estimates. No logarithm of a dense truncated signed sum is used.

For the exponential bound color the centers with at most $H^C$ colors so that same-color balls are disjoint. For any list of $k$ centers of one color, C (4) and enumeration of prescribed faces bound the joint dense probability by $e^{-c kH^4}$ since $m^\eta$ eventually dominates $\log H$. Expand the exponential for one color and use Hölder across colors. This proves (11). On the conditioning surface of C §4 an available radius-$H^{150}/2$ interior and its guard contain at most $2H^2$ marks. A changed dense test can only see that interior and its guard. The mark-to-field bound there limits its possible witnesses to $2H^2$ times a polylogarithmic multiplicity, below $H^4$. Hence $b_*$ is fixed on the surface. The local terms that can be nonzero from the gas have a nearby dirty witness, so increase the exceptional halo in C (11) to $H^{120}$ if needed. The diameter bound $CH^2(H^{120}+H^4)\ll H^{150}$ still fits. The entropy variational bound for the error now reads $\mathbb E_\nu b_*\le H^C[D(\nu\Vert\mu)+CV e^{-cH^3}]$, which is sufficient for the polynomial losses in C (10).

This resolves that volume-counting issue subject to the specified sparse and repair inputs. It does not verify C's uniform conditional coordinate estimates (7)–(8) at arbitrary pins, the marked exchange, or the corresponding local sampler on the funded history. Using C only with its stated fixed-$P$ constants gives a fixed-$P$ conclusion, with the stop potentially depending on $P$.

## 7. A numerical alternative to repeating densities

If (10) is available on $A_{2D}$ with bounded $K$, one can use just two strips sampled by the actual forward rules on this ordinary small rectangle. For this purpose choose a fixed sufficiently small $h=2/D_k$ and $a=2D$ in the patch comparison. The bounded $K$ follows from (8) and the preceding boundedness at a sufficiently large fixed calendar index. Let $\sigma_s$ be the largest singular value of the pointwise square root of their *joint* density against product Haar, using the starting strips needed by the two cut decoders. Their widths are $O((1+\log d)^C)$ level-$s$ ticks. At fixed $s$ they have bounded dimension independent of $P,n$, though their law can depend on both. Then
$$
 (1+u_{2D})^{-1/2}\ \ge\ \sigma_s-\sqrt{E_s}.                       \tag{12}
$$
Indeed the true fine-cut density has square root $Q^{D}/\sqrt{z(2D)}$, so its largest singular value is the left side. Decoding the two strips with independent private tapes produces a law at relative entropy cost at most $E_s$ from the true law. The distance of their square roots in Hilbert–Schmidt norm is at most $\sqrt{E_s}$ by Jensen for affinity. The largest singular value is the maximum affinity with a product probability, since the kernel is nonnegative. It cannot decrease under independent channels by Cauchy–Schwarz on each fiber. This proves (12), with no fourth root of the entropy error. The [coarse pressure comparison](WILSON_COARSE_PRESSURE.md#3-the-width-cost-in-the-opposite-direction) also bounds the other direction under a bounded earlier trace. The upper test (12) alone does not require that direction.

In particular $\sigma_s\ge.93530$ on arbitrarily late retained periods and meshes at arbitrarily high fixed stops would suffice under uniform (10), since $.93530^2(1+.14315)>1$. This yields the first propagation with $R=3962$ because the successful clock is now exactly $2D$. In (12) the small law comes from the bare rectangle followed by forward observations. The integral in (4) uses a restriction of the normalized *reference* density. There is no established identity between them.

**Open estimate.** Neither the repeated-density contrast nor the strip affinity has been bounded at the stated threshold. A proof of uniform mesh boundedness alone, including one obtained by the conditional entropy route, supplies no such number. Even the elementary alternative needs a small comparison on the actual weak-coupling family. No new Lean declaration or verification of the selected construction is asserted here.
