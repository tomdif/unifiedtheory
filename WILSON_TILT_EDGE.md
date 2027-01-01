# Bounding the neutral spectral edge before the fourth moment

27 December 2026 (New York) · Proof for review · [Spectrum calculation](scripts/wilson_tilt_edge.py) · [Inputs and vertices](data/wilson_tilt_edge.json) · [Pressure continuation](scripts/wilson_capped_pressure.py) · [Rates](data/wilson_capped_pressure.json) · [Lean comparisons](UnifiedTheory/Audit/WilsonTiltEdge.lean)

## 1. Result and dependencies

Consider the four-dimensional $SU(2)$ Wilson model with exponent $b\,\operatorname{Tr}(U_p)/2$ and periodic boundaries. Write $B=1.020$, $x=b/B$ and $U_b(k;c)$ for the trace of the $k$th power of the gauge-projected transfer on the spatial rectangle $c$, divided by the $k$th power of the Perron eigenvalue, minus one. The [original square and graph estimates](WILSON_MAGNETIC_INTERVAL.md) give the following stronger conclusion:
$$
 \boxed{\begin{aligned}
 U_b(4;6^3)&<.00970600\,x^6 && (0<b\le B),\\
 U_b(t;c)&\le e^{-.10006\,t} && (t\ge200,\quad 6\le c_i\le2t,\quad 0<b\le B).
 \end{aligned}}                                                     \tag{1}
$$
Hence the transfer gap is at least $.10006$ on **every** spatial rectangle with sides at least six. The estimate gives the same lower bound for the lattice Hamiltonian in [weak periodic limits along even cubes](WILSON_INFINITE_TRANSFER.md), using the [finite-$b$ inverse bound](WILSON_MAGNETIC_INTERVAL.md) when $b<1$. The spectrum is nontrivial for fixed $b>0$. At zero the transfer is rank one.

The last two rows below use the additional family estimates from [Gemini Route A Hunt 1K](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1K_PURE_WILSON_1020_CLOSURE.md), with the [Wave 137 corrections](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE137_MH1K_SUPERCHARGE_AND_PHASE1_CLOSURE.md). Those rows use these estimates only at $B$. The listed extension endpoint uses [the Bessel field and score calculation](WILSON_BESSEL_FIELD_SCORE.md) at the smaller rate $.0110$.

| Inputs | $U_B(4;6^3)$ upper | Gap at $B$ | Right endpoint at $.0110$ |
|---|---:|---:|---:|
| Original | .00970600 | .10006 | 1.0200936 |
| Also Hunt 1K Tier 2, corrected | .00888500 | .16235 | 1.0201972 |
| Also Hunt 1K Tier 3, corrected | .00878700 | .16924 | 1.0202103 |

All rates are **per lattice step**. These are deductions from the indicated inputs, not independent verifications of the graph enumeration. No estimate uniform under removal of the lattice spacing follows.

## 2. A bound on each direction without fixing the Hilbert–Schmidt norm

Use the actual compression and normalization of [the magnetic estimate §5](WILSON_MAGNETIC_INTERVAL.md#5-the-scale-in-the-spectral-test):
$$
 R=x^{-3} P T_\mu^2P/\ell_0^2,\qquad P\text{ projects off } T_\mu^{1/2}L .
$$
Here $L$ is the coherent square column of [the eigenvalue budget](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression). By interlacing $U_b(4;6^3)\le x^6\operatorname{Tr} R^2$. Use an orthonormal eigenbasis on the nonzero spectrum respecting electric center flux. In the neutral sector write $Rh=z^2h$, $z>0$. In particular $x^{-3}\|T_\mu h\|^2=\ell_0^2 z^2$, so the unmodified directional estimates at this scale apply. We make no hypothesis about $U_b$.

Use $x_i(h)$ for the rotated square readings of degree $i$, $G_i$ for their enlarged gains, and $e_j(h),u_j(h)$ for the empty and other readings in each graph family $j$. All readings are sums of squares. With $r(h)$ the remaining neutral charge we have
$$
 z^2\le \sum_{i=1}^{648}G_i x_i+
                 \sum_j(e_j+u_j)+r(h).
$$
The precise input list is
$$
 \begin{aligned}
  f_i&=i2^{i-1},\qquad \sum_{h,i} f_i x_i(h)\le V=.191773,\\
  x_i(h)&\le z d_i,\qquad
  10^6 (d_1,\ldots,d_8)=(12791,753,880,772,543,318,161,71),\\
  e_j(h)&\le z a_j,\qquad
       \sum_h(e_j(h)+u_j(h))\le T_j,\qquad \sum_h u_j(h)\le U_j,\\
  \sum_h r(h)&\le D+B_0.
 \end{aligned}                                                      \tag{2}
$$
Use [the gains from the square comparison](WILSON_UNUSED_SIDES.md#5-one-sufficient-remainder-for-all-the-selected-graphs) computed with the same fixed $\omega$. In the first row of §1 take $D=.036820$ and use the first three columns of [the nine-family table](WILSON_ADJOINT_DETOURS.md#6-resulting-comparison) for $(a_j,T_j,U_j)$. The sector bounds $B_0,B_1,B_2,B_3$ **per sector** are
$$
                 (.016607,.004325,.001332,.000542).
$$
They round up the full entries in [the parallel contact record](data/wilson_parallel_contacts.json), before the looser rounding in the text. On the whole interval [the dilation bounds](WILSON_DILATION_INTERVAL.md#8-application-to-the-trace-estimates) apply to the individual positive estimates before taking their sums, minima and outward roundings. Their powers of $x$ pay for $x^{-3}$, including for these per-sector entries. The [magnetic scale argument](WILSON_MAGNETIC_INTERVAL.md#5-the-scale-in-the-spectral-test) uses only $\alpha\le x^{-3}$ in establishing (2). In particular the directional bounds use $\sqrt\alpha$ times a magnetic Gram estimate and do not assume a bound on $z$.

The ratios $G_i/f_i$ decrease through 648. Set $\lambda=G_9/f_9<.002312778$. For a **single** eigenvector subtract $\lambda f_i x_i$ in every degree, pay the positive differences with the first eight directional estimates, and use $V$ on the rest. Thus
$$
 \begin{aligned}
 z^2&\le C+Az,\\
 C&=D+B_0+\sum_j U_j+\lambda V,\\
 A&=\sum_j a_j+\sum_{i=1}^8 (G_i-\lambda f_i)d_i.
 \end{aligned}                                                       \tag{3}
$$
It is legitimate to use all the trace bounds for one vector since all the summands are nonnegative. The purpose of (3) is only to bound the edge. We return to (2) to sum over vectors. In the order of the three rows above we obtain

| $C$ up | $A$ up | $H$ | $p$ | $m$ |
|---:|---:|---:|---:|---:|
| .07163252826 | .07714157233 | .308980 | .000674 | .125182 |
| .06801852826 | .07701557233 | .302140 | .000670 | .120409 |
| .06754852826 | .07701557233 | .301248 | .000621 | .119830 |

In each case $H^2>C+AH$ and $2H>A$, giving $z<H$. This bound concerns the neutral compression. It does **not** imply $\operatorname{Tr}R^2\le H^4$. Several directions can contribute.

## 3. Summing over the actual eigenvectors

Use the appropriate $p,m$ from the table. In millionths the prices $q_j$ of the empty readings are

| Family | Original | Tier 2 | Tier 3 |
|---|---:|---:|---:|
| $J$ | 6781 | — | — |
| $J_4$ | — | 6767 | 7419 |
| $J_8$ | — | 4208 | 4254 |
| $K$ | 1789 | 1598 | 1681 |
| $Y$ | 13122 | 10484 | 10484 |
| polygon | 10640 | 8276 | 8278 |
| leaf | 15677 | 12696 | 12696 |
| theta | 3734 | 5998 | 5998 |
| chain | 4093 | 6448 | 6448 |
| bridge | 17046 | 16989 | 16989 |
| four | 2969 | 2624 | 2624 |
| $Y_{68}$ | — | 14681 | 14990 |

Put
$$
 X=\min\left(H,\frac{\sum_i G_i x_i+\sum_j e_j}{z}\right),
 \qquad Y=\frac{p\sum_i f_i x_i+\sum_j q_j e_j}{z}.
$$
The lower polygon for $Y$ starts at the origin, with segments $(G_i d_i,p f_i d_i)$ for $i=1,\ldots,8$ and $(a_j,q_j a_j)$ for the graph families sorted together by slope. Extend at slope $.18$ up to $H$. Indeed for every included slope $w$ the supporting bound on $Y-wX$ uses only the negative coefficients, whose variables are capped by (2). The clipping to $H$ preserves this lower bound. The ratio for degree nine exceeds $.18$ and all later ratios are larger. These checks and the two inequalities at every vertex
$$
                      X^3\le Y,\qquad H^3\le Y+m(H-X)
$$
are done at both interval precisions. Both hold on the polygon by convexity. They imply $z^3\le Y+m(z-X)_+$ by convexity between $X$ and $H$ when $z>X$. The original directional bound gives $z(z-X)_+\le r(h)+\sum_j u_j$ even when $X$ was clipped. Thus
$$
 z^4\le p\sum_i f_i x_i+\sum_j q_j e_j+m\left(r(h)+\sum_j u_j\right).
$$
As $q_j<m$, the summed cost of family $j$ is bounded by $q_j T_j+(m-q_j)U_j$. All sums are justified by nonnegativity. This is where the better bound on $H$ enters the price of the full residual.

Use the [flux split](WILSON_PARALLEL_CONTACTS.md#8-the-fourth-moment-and-propagation), $w=.001015$ for each one-axis sector and $y=.005565,.005543,.005531$ respectively for the other old nonzero contributions in total. The nonneutral higher-spin contributions were included in $D$ and can be moved at cost $m$ since $2(w+y+B_1)+.000454<m$. In detail remove their actual charge from the neutral sum. Adding $s$ to a sector with bound $v\le w+y+B_1$ costs at most $(2v+s)s\le ms$. Bound each nonneutral squared norm by the squared trace, using $B_1\ge B_2,B_3$. This gives
$$
 \begin{aligned}
 \operatorname{Tr} R^2 &\le
 p V+m(D+B_0)+\sum_j [q_j T_j+(m-q_j)U_j]\\
 &\qquad+3(w+B_1)^2+3B_2^2+B_3^2+2y(w+B_1)+y^2\\
 &\le .009705863095,\quad .008884546212,\quad .008786867999
 \end{aligned}
$$
respectively, where the final numbers round up the entire expression. This proves the three seed estimates.

## 4. The two optional substitutions

For Tiers 2 and 3 replace $J$ by $J_4,J_8$, reduce the cap for $K$, and add the family $Y_{68}$. The triples $(a_j,T_j,U_j)$ in millionths are
$$
 J_4=(1843,4007,1308),\quad J_8=(11311,30851,6481),\quad
 K=(9284,46670,5960),\qquad Y_{68}=(6900,4461,716).
$$
Use [Route D Hunt 4J](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4J_3D_K0_CRUSH_AND_OMEGA_CLOSE.md), [Route A Hunt 1H](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1H_OMEGA_STAR_CLOSURE.md) and the additional grouped estimates of [Hunt 1J](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1J_B22_FINAL_CLOSURE.md). The verifier reads the supplied records and checks rounding of each replacement. These calculations rely on the underlying analytical estimates for the transferred families.

Use $D=.032591,.032121$ for these two rows. In removing $Y_{68}$ from [the polygon sum](data/wilson_polygon_insertions.json), the old **sum of upper estimates** in units of $10^{-12}$ after removing that summand is $7967835985-3562539967=4405296018$. Using $4405000000$ here would round the wrong way. Subtracting an upper estimate from the actual unknown trace would also be invalid. The comparison uses the regrouping of the positive estimates, under the hypotheses of the respective hunts. Tier 3 additionally relies on Wave 137's extension of the channel assignment to a chain of degree 12 or 14 accompanied by a disjoint rung. Tier 2 does not use this extension. We do not use the variable-coupling scan in Hunt 1K.

## 5. Pressure and interval replay

Use the [integer dual verification](WILSON_PRESSURE_PROGRAM.md) at side 16 and time 9 with the three new witnesses, followed by [the clipped induction](WILSON_PRESSURE_GROWTH.md). Here $J_*$ bounds $D_9-(9/16)D_{16}$ on the spatial sixteen-cube with $D_t=\log(1+U(t))$. The four parameters in parentheses are the growth ratio, additive cap, stop clock and terminal clock of that induction.

| Seed | $J_*$ | Parameters | Direct lower rate | Tail lower rate |
|---:|---:|---|---:|---:|
| [.00970600](data/wilson_pressure_dual_970600.json) | .0157627411 | $(1.55,68,76,2600)$ | .10122113 | .10006543 |
| [.00888500](data/wilson_pressure_dual_888500.json) | .0113164660 | $(1.47,43,76,1900)$ | .16393312 | .16235130 |
| [.00878700](data/wilson_pressure_dual_878700.json) | .0108663096 | $(1.47,43,76,1900)$ | .17082182 | .16924004 |

This proves the second line of (1) and its analogues for the other rows at $B$. For a fixed spatial rectangle let the integer clock tend to infinity. Its first excited eigenvalue ratio is at most $e^{-g}$ since its $t$th power is bounded by $U_b(t;c)$. For the small extensions in §1 use the [last-crossing test](WILSON_BESSEL_FIELD_SCORE.md#5-the-two-slopes-and-the-crossing-test), with the three inputs from the first table. The intervals are $[1.0198890,1.0200936]$, $[1.0197653,1.0201972]$, and $[1.0197497,1.0202103]$, respectively. The original interval result up to $B$ applies in all cases.

~~~sh
python3 -B scripts/wilson_tilt_edge.py
python3 -B scripts/wilson_capped_pressure.py
python3 -B scripts/wilson_bessel_field_score.py
~~~

The search used the existing pressure solver, with arguments 970600, 888500 and 878700. The above replays check the integer witnesses without that solver. Each compares the indicated rounded outputs at 160 and 256 bits. The Lean file covers scalar implications only. None of these replays checks the entire upstream mathematical argument.

