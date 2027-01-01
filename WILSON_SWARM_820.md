# A conditional Wilson clock bound at the proposed 0.820 endpoint

[Replay](scripts/wilson_swarm_820.py) · [Local and clock record](data/wilson_swarm_820.json) · [Route C verifier](mass_gap_swarm_20261221/route_c_crossover/verify_b0820_certified.py) · [Witness](mass_gap_swarm_20261221/route_c_crossover/wilson_b0820_witnesses.json) · [Previous endpoint](WILSON_SWARM_819.md) · [Wave 10 audit](WILSON_WAVE10_AUDIT.md)

## 1. What the calculation gives

Take the ordinary isotropic four-dimensional periodic $SU(2)$ Wilson transfer divided by its Perron eigenvalue. Write $U(t;\mathbf M)$ for its trace at integer clock $t$ minus one, including all electric sectors. The [positive transfer and axis exchange](WILSON_FINITE_ENTROPY.md#2-facts-at-integer-periods) and the clock calculation below give the implication
$$
 \boxed{U(4;5,5,5)\le3063/10^6
 \quad\Longrightarrow\quad
 U(t;\mathbf M)\le e^{-0.021t}\quad(t\ge359,\ 5\le M_i\le2t).}            \tag{1}
$$
For any fixed spatial rectangle with sides at least five, sending $t$ to infinity gives a gap of at least $21/1000$ per tick. For the equal-side periodic box and a real reading $|F|\le1$ in a slab of width $w$, the [two-period argument](WILSON_SLAB_PERIODS.md#4-observations-up-to-half-the-period) then gives
$$
 \nu_{F-\mathbb E_L F}(({-}\infty,0.021))\le4e^{-0.021(L-2w)}
 \qquad (L\ge718,\ 0\le 2w<L).
$$

**The left side of (1) remains an input here.** The [Wave 11 replay](WILSON_820_REPLAY.md) gives the stronger starting bound $0.00300221$ and a gap of $0.06266975$ through $b=0.820$ under the additional path, feature, projection and numerical assumptions. The saved replay checks the local comparisons and the implication from that proposed trace bound. It skips the large matrix calculation supplying the trace. Even success throughout this interval would leave open the gap on a refining trajectory with $b\to\infty$.

## 2. Local checks at the proposed coefficient

The [replay](scripts/wilson_swarm_820.py) uses the sibling mass-gap checkout and the original witness. It checks 61 pair intervals, 20 four-spin duals covering 3,060 boxes, and the first rational tree-cut packet. With cap $0.2008$, $\mu=0.723$ and $\alpha=0.535$ the output bounds are

| Quantity | Bound |
|---|---:|
| Pair comparison | $\le0.20077706$ |
| Cut contribution | $\ge0.73805699$ |
| Heat gap | $\ge0.63005699$ |
| Single residual $D_1$ | $\le0.34959547$ |
| Pair residual $D_2$ | $\le0.12549976$ |
| Weighted residual $D_*$ | $\le0.21527250$ |
| Endpoint vacuum expression | $\ge1.09551078$ |

The heat calculation uses $4\mu-3$ plus the cut contribution. With $c=0.2008$ the residual is $((1+3c)D_1+3(1-c)D_2)/4$. The code also verifies the 4,096 mode cells and four sets of 8,192 chord cells at $\gamma=0.630$. The zero mode and the final chord endpoint already use the [endpoint corrections](WILSON_SWARM_819.md#2-two-endpoint-repairs).

The elementary enumeration finds 15,375 pairs used in the vacuum expression, 58,500 compatible plaquette pairs, 4,987,875 compatible triples and 25,875 eight-loops in nine classes. The automaton has 1,536 states. The 42 removed states induce a directed acyclic graph and receive no edge from the 1,494 retained states. The exact positive-vector maximum row ratio is $1043523603493/212292960000\le4.9155$. These checks leave the sector budgets $X_r,y_r$ undetermined. In particular the heat packet uses different capacities from the four sector packets.

## 3. Propagation and rounding

The [fixed-clock comparison](mass_gap_swarm_20261221/route_a_pressure/WAVE10_FINITE_BOX_RG_EXIT.md) starts at clock four. Use $Y(z)=\log(1+e^{-z})$ and $h_v(z)=vY(z)-Y(vz)$. For the thermal probabilities at time $t$ write $H_v=-\log\sum_i p_i^v$. Under the antecedent of (1), the first side change from five to seven costs at most $(7/4)\log(1+3063/10^6)$. Invert $h_{5/4}$ for a lower parameter. For each of the next two changes evaluate $h_{7/4}$ at the incoming parameter and invert $h_{5/4}$ again. Lift the final order from $5/4$ to $7/4$ at the same clock by the [binary order comparison](WILSON_SWARM_BRIDGE.md#2-changing-a-single-side). The extra cube of side six uses its own changes with $6/4$ in place of $7/4$.

The [Wave 10 schedule](mass_gap_swarm_20261221/route_a_pressure/wave10_finite_box_rg_exit.py) uses the [Wave 8 supporting tangent](mass_gap_swarm_20261221/route_a_pressure/wave8_3clock_extreme.py). The clipped rectangles follow the [same three cases](WILSON_SWARM_BRIDGE.md#4-side-lengths-rectangles-and-the-infinite-tail). At a step with a saving, full growth has exactly the required spectators. If one axis freezes, compare against two full plain changes. If an axis is only partly enlarged, check all positions of $k-1$ among three changes to $k$. A smaller active side only reduces the cost. The replay finds 50 steps with savings, 50 frozen-axis checks and 33 partial-growth checks. At the other 17 saving steps the side grows by one, ruling out partial growth.

One endpoint needs care. For $\sigma>1$, $h_\sigma(z)$ decreases at $z>0$. Substituting a lower endpoint for $-\log\rho$ inside it gives the wrong direction for a lower bound. The temporary copy takes the lower endpoint **after** evaluating $h_\sigma(-\log\rho)$ on the whole ball. Floating proposals for the schedule are tested by interval inequalities. The replay records lower endpoints using integer floors at scale $10^{12}$ before conversion to decimal display. At $t=359$ and nominal side 718 it gives
$$
 z_{359}\ge10.656281834470,\qquad
 \frac{z_{359}}{359}-\frac{3.06}{358}\ge0.021135750274>0.021 .
$$
The nearest six-decimal display $0.021136$ would round the computed lower endpoint up.

For completeness, use the [tail argument](WILSON_ENTROPY_EXTENSION.md#5-carrying-a-power-sum-between-integer-clocks) with $z_t\ge10$, $t\ge359$ and $\varepsilon=10^{-4}$. Spend $1.02/t$ per side. Throughout the three changes $y=e^{-z}\le e^{-10+3.06/359}<\varepsilon$. Concavity in order and $y\log(1/y)\le10\varepsilon$ give $h_{2+2/t}(z)-h_2(z)\le(2/t)y(1+10\varepsilon)$. The derivative of $h_2$ in $y$ is $2(1-y)/((1+y)(1+y^2))$. Increasing $y$ by the factor $e^{1.02/t}$ covers the cost because
$$
 1.02(1-\varepsilon)>(1+10\varepsilon)(1+\varepsilon)(1+\varepsilon^2).
$$
The clock change gives $z_{t+1}/(t+1)\ge z_t/t-3.06/t^2$. Thus $z_t/t\ge0.021+3.06/(t-1)$ by induction, and $0.021t+3>10$ keeps the step applicable. This proves (1).

## 4. What the optional path replay changes

The temporary copy handles the source versions encountered during the December 22 review. The original swarm files are untouched.

* The last inverse character transform uses only the 48 requested keys out of 57. Passing those 48 inputs to a routine that iterates over all 57 misses keys such as $(0,1)$. The replay preserves the restricted transform when already present and checks the eight-character orthogonality identity.
* There are six self-loops at the straight states $(d,d,d,d)$. All retained ordered pairs occur at most once among transition rules. In the two resolvent workers the identity and a self-loop used separate entries at the same sparse coordinate. Summing their binary64 midpoints can move the result outside the sum of the input radii. At phase zero the error for $1-u\rho_4$ was about six such radii. The overlay packs $1+\operatorname{Re}z$ directly in Arb before inserting a self-loop. The local check verifies this packing on all ten phases at the real evaluation point. Overlap with other error allowances in a later residual estimate could still protect the final result of an earlier run.
* The overlay encloses the two Perron endpoints by their interval hull, evaluates the final circle point at $\pi$, and avoids several downward roundings of error radii. It unwraps the raw logarithms before correcting the linear factors. On adjacent arcs the raw change has magnitude at most $2(1.35)<\pi$ under the supplied variation estimates. For $\lambda R>1$ the argument of $1-\lambda R e^{i\theta}$ varies continuously from $-\pi$ to zero on the upper semicircle. At positive angles its change from the initial value is the principal argument plus $\pi$. The two added constants cancel in a ratio of such factors. This avoids requiring the same phase-step estimate after division.
* The [swarm header](mass_gap_swarm_20261221/route_c_crossover/CheckWilsonStrongB0820.lean) assumes the step for all $z_t\ge6$. The generated Lean induction in this replay only requires it for $z_t\ge10$. This weaker assumption suffices because the inductive lower bound stays above ten. Older generators left literal placeholders or mixed division with products by reciprocals in the final linear combination. The overlay interpolates the constants and normalizes reciprocals. The audit passed for 14 declarations, nine generated and five imported, with only the standard axioms. The Lean inputs for the residuals are $3496,1255,2154$ in units of $10^{-4}$, including the generator's extra unit on $D_*$.

A complete endpoint proof still needs the [path classification and projection hypotheses](WILSON_SWARM_819.md#3-what-the-path-calculation-must-supply), the new length-131 replacement for every relevant twist, the length 13 through 21 excess bounds, valid feature inequalities for all new classes, and the resulting positive-convolution and shifted sector bounds uniformly over the stated interval. The large calculation also relies on the error model for binary64 products, summation, norm estimates and conversions. Local interval tests and scalar Lean checks cannot establish those enclosures.

## 5. Replay

Run `python3 -B scripts/wilson_swarm_820.py` to reproduce the [record](data/wilson_swarm_820.json). Add `--write` to refresh it and `--lean` to audit the temporary Lean file with the two imported libraries already built. Both ordinary and Lean runs produced byte-identical JSON. The field `matrix_seed_checked` describes only the saved local record.

The separate option `--full --workers 2` attempts the expensive matrix calculation on the temporary sources and sends its diagnostics and result to standard error. This optional calculation was not run for this record. It does not overwrite the swarm's own output.
