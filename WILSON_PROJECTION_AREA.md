# The cost of projection onto all spatial symmetries is at most of area order

26 December 2026 (New York) · Conditional proof for review · [Shifted lists](WILSON_SHIFTED_TRACE_LIMIT.md) · [Normalized translations](WILSON_SMOOTH_SHIFTS.md) · [Planar pressure](WILSON_CUBE_THERMAL_COST.md) · [Projected test](WILSON_PROJECTED_PRESSURE_DENSITY.md)

## 1. Statement and hypotheses

Take an ordinary isotropic $SU(2)$ Wilson extraction with the continuous joint energy and integer momentum lists, arbitrary compatible roundings, unshifted rectangular pressures and positive axial and diagonal comparisons in the first two links. This is an assumption about the same bare parameters throughout each comparison. Denote by $Z$ the trace after the **true bulk** subtraction, by $z$ the trace in **Perron** units, and by $Y=\log z$. Assume
$$
          0\le\log Z(s,s,s,s)
                    \le C(1+s^{-1}+s^{2-a}),\quad 0\le a\le1.        \tag{1}
$$
At small sizes we use just the weak short-cube bound in the second link. At large sizes $a=0$ follows with the planar hypotheses of the third link. If the additional one-period decay $p_1(s)=O(s^{-2-a})$ there holds one can use that $a$. All constants below may depend on a fixed positive lower clock. No exponential infrared estimate is assumed.

Let $\mathcal V$ impose all spatial translations, center flips and the full signed spatial permutation group on the $P^3$ spatial cube. The projected and unprojected traces use the same operator and vacuum. The following estimate holds for $t_0\le t\le P$ in physical units, $P$ large, after mesh refinement:
$$
 \boxed{\displaystyle
     0\le Y_P(t)-Y_{\mathcal V,P}(t)
       =\log\frac{Z(t;P^3)}{Z_{\mathcal V}(t;P^3)}
       \le C\{\log(2P)+P^2/t^a\}.}                                 \tag{2}
$$
Use an upper limit on the difference if the remaining finite group data have not been extracted. It follows at every fixed clock $u>0$ that
$$
 \lim_{P\to\infty}P^{-3}Y_{\mathcal V,P}(u)=u p_1(u),\qquad
 \lim_{P\to\infty}P^{-3} B_{\mathcal V}(u)
                         =2u\{p_1(u)-p_1(2u)\}.                     \tag{3}
$$
Here $p_1$ is the ordinary one-period pressure above infinite-volume bulk per four-volume on the extraction, $B_{\mathcal V}(u)=2Y_{\mathcal V,P}(u)-Y_{\mathcal V,P}(2u)$. We assume the ordinary mixed-volume pressure limits as in [the bulk argument](WILSON_UNIFORM_BULK_LIMIT.md#2-removing-the-common-normalization-in-the-scaling-limit). Thus the fixed-clock projected density test and the ordinary pressure test have the same exponential rate. This comparison does not show that the rate is positive.

## 2. A normalized angular estimate with only two large spectators

Use two spectator periods $P,P$ throughout. Let $Z(v,y;\theta)$ mean time $v$, spatial width $y$ in the tested direction, and a time closing by a spatial translation through the fraction $\theta$ of $y$. Write $f(v,y;\theta)=Z(v,y;\theta)/Z(v,y;0)$ and omit the angle on ordinary traces. The positive lattice integrals and spectral lists give $0\le f\le1$. For $t_0/8\le y\le P$ and $v\ge 2y$, we claim
$$
 \begin{aligned}
    \sum_i \pi_i(v,y)(1+|k_i|)^{1/8}
                   &\le \exp\{C\log(2P)+2Y(y,y)\},\\
           1-f(v,y;\theta)
                   &\le C |\theta|^{1/8}
                          \exp\{C\log(2P)+C P^2/y^a\},              \tag{4}
 \end{aligned}
$$
where $\pi_i$ are the normalized thermal probabilities, $k_i\in\mathbb Z$ the corresponding momentum labels on width $y$, and $Y(y,y)$ uses these two spectators.

Here is the dependence on the spectators in the [balanced-clock estimate (3)](WILSON_SMOOTH_SHIFTS.md#3-a-pointwise-estimate-at-a-balanced-clock). In its proof take $W=C(2P)^C$ in the bounds $W l^5$ for comparable active widths of order $y$ and the auxiliary widths of order $y/l,ly$. Indeed the total volume is at most $C y^2 P^2$ and the pressure per volume is bounded by that of the cube of side $c y/l$, by monotonicity. Bound (1) then suffices with a fixed polynomial in $P$ since $y$ is bounded below. The same applies to the clock derivative estimates by taking a fixed earlier fraction. Thus the one-sided variation is $CW\log(2J)$ and the Fejér test at denominator $2|k_i|$ with $J$ of order $|k_i|^{1/7}$ gives
$$
                  \pi_i(y,y)(1+|k_i|)^{1/8}\le C(2P)^C .
$$
Use this estimate on just $y$ units of time and sum the remaining $v-y$. On **dividing by the ordinary trace** the extra factor is
$$
       \frac{z(y,y) z(v-y,y)}{z(v,y)}\le z(y,y)^2
$$
by monotonicity and $z(v,y)\ge1$. In bulk units the Perron exponent is nonnegative by taking the infinite-time limit of nonnegative ordinary log traces divided by the clock. Therefore $Y(y,y)\le\log Z(y,y)\le C P^2/y^a$, by comparing to the $y$ cube. This proves (4) using $1-\cos(2\pi u)\le C|u|^{1/8}$. The normalization removes the potentially extensive cost of the long clock.

## 3. Returning the short clock without an extensive exponential loss

First take $t=P/m\ge t_0/2$, $m\ge4$ integral. For $0<h\le t/8$ the two tori
$$
 \begin{array}{c|cc}
              &\text{first generator}&\text{second generator}\\ \hline
   \mathrm{in} &(t-h,h)&(0,P)\\
   \mathrm{out}&(t-2h,0)&(-mh,P-mh)
 \end{array}
$$
have the same diagonal spatial cycle $m(t-h)(1,-1)$ and the same closing, by the [reciprocal crossing](WILSON_SMOOTH_SHIFTS.md#4-exchanging-a-short-clock-with-the-spatial-length). The respective diagonal clocks are $t/2$ and $t/2-h$. Write $Q_{\rm in},Q_{\rm out}$ for the shifted traces in bulk units, $Z_{\rm in},Z_{\rm out}$ for their **axial** unshifted versions. In particular
$$
 \frac{Q_{\rm out}}{Z_{\rm out}}
      = f(P-mh,t-2h;mh/(t-2h)).
$$
Apply the [positive-kernel comparison A3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#2-closing-with-a-shift) at earlier diagonal clock $r=(t-h)/8$. It gives, for $\epsilon=h/(t/2-h-r)\le4h/t$,
$$
        \log Q_{\rm in}\ge(1+\epsilon)\log Q_{\rm out}
                                      -\epsilon\log Z_{\rm diag}(r).
$$
One can first use rational $h/P$ and common period roundings satisfying all divisibilities for each fixed rational calculation. The earlier diagonal clock divides the diagonal spatial period with quotient $8m$ and its unshifted trace is at most the ordinary trace with active sides $r,2m(t-h)$ by the axial reading with its shift dropped. The same bulk factor applies on the two sides of this last comparison. Passing to the limits uses just the axial traces and their upper bounds. The resulting inequality extends by continuity. Where taking logarithms, we use it for positive output, which gives positive input by the power comparison.

By pressure monotonicity on the two axial sides,
$$
 \log Z_{\rm out}\ge (1-2h/t)\log Z_{\rm in},
 \qquad \max(\log Z_{\rm in},\log Z_{\rm diag}(r))
                            \le C P^3/t^{1+a}
$$
with the last diagonal bound only needing an upper estimate. The volume ratio is $(t-2h)(P-mh)/((t-h)P)=1-2h/t$. The upper estimates follow by (1) at side comparable to $t$. Thus
$$
 \log f(t-h,P;h/P)\ge
     (1+\epsilon)\log f(P-mh,t-2h;mh/(t-2h))
                         - C(h/t)P^3/t^{1+a}.                      \tag{5}
$$
Crucially the extensive cost is multiplied by the small displacement **in the logarithm**. Applying an absolute bound on the unnormalized difference of traces here would not prove the desired estimate.

The expected energy at any clock in $[t-h,t]$ in Perron units is bounded by $C P^3/t^{2+a}$, by log convexity and the bound on $Y_P(t/2)$. Therefore returning the left ratio to clock $t$ costs $C h P^3/t^{2+a}$ in absolute value by differentiating the normalized expectation of the translation character. Use $1-x^{1+\epsilon}\le (1+\epsilon)(1-x)$ on $[0,1]$ in (5), then (4) with $v=P-mh$, $y=t-2h$. For a sufficiently large constant $L$ we obtain
$$
       1-f(t,P;h/P)\le 1/32
       \quad\text{whenever}\quad
       |h|\le r_*=\exp[-L\{\log(2P)+P^2/t^a\}].                    \tag{6}
$$
Indeed the new fraction is at most $2P|h|/t^2$. Both the algebraic displacement cost in (5) and the prefactor in (4) are absorbed with this choice. Negative displacements follow by reflection.

## 4. Projection and arbitrary clocks

For three spatial displacements with each component bounded by $r_*$, the joint normalized closing is at least $1-9/32>1/2$. Apply $|1-z_1z_2z_3|^2\le3\sum_j|1-z_j|^2$ to the unit characters and average. The closing is real and nonnegative for every shift. Integrating over all fractions on the unit three-torus isolates momentum zero and gives at least $(2r_*/P)^3/2$ of the full trace. At a finite mesh the same conclusion in the limit follows by summing over the small cube of shifts in the lattice translation group, using the convergence of the joint lists including the momentum labels and the thermal tail at the fixed periods. No exchange between a growing physical volume and a single mesh error is involved.

The remaining projections lose a factor of at most 384 by the positivity of all combined shifted integrals, [as in (6) here](WILSON_POLYNOMIAL_INVARIANT_TEST.md). This proves (2) at $t=P/m$. For $t_0\le t\le P/4$ take $m=\lceil P/t\rceil$, so $t'=P/m\ge t_0/2$ and $0\le t-t'\le t^2/P$. Both $Y_P$ and $Y_{\mathcal V,P}$ are nonnegative, nonincreasing and convex, bounded at $t'/2$ by $C P^3/t^{1+a}$ using the full unprojected trace. Each log changes by at most $C P^2/t^a$. These comparisons can also be performed directly with integer approximations at finite mesh before taking limits. For $P/4\le t\le P$ the ordinary bound itself suffices. This proves (2). For $t>P$ the trivial difference bound is $O(P^{2-a})$ by monotonicity.

At fixed $u$, the full trace in Perron units divided logarithmically by $P^3$ tends to $u p_1(u)$, since the vacuum subtraction per spatial volume tends to zero by the bulk estimate. Hence (2) yields (3). In particular the two fixed-clock density ratios agree to leading order even if their traces are exponentially different on an area scale. At clocks of order $\log P$ the error in (2) can still be much larger than a polynomial trace's logarithm. One cannot infer that an upper bound on polynomially many symmetric states applies at the same strength to all states.

