# Coupling intervals and two-cube pressure for the Wilson transfer

30 December 2026 (New York) · Proof for review · [Trace theorem](WILSON_FRACTIONAL_SHIFTS.md) · [Coefficient calculation](scripts/wilson_fractional_intervals.py) · [Record](data/wilson_fractional_intervals.json) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. Consequences of the six-cube graph estimates

Use the four-dimensional isotropic periodic $SU(2)$ Wilson measure with weight $\exp(b\operatorname{Tr}U_p/2)$ on each plaquette. The transfer includes all electric sectors. Under the [original graph inputs](WILSON_TILT_EDGE.md#1-result-and-dependencies) and the [coefficient estimates](WILSON_HALF_SHIFT_INTERVALS.md), the following are proposed lower bounds on the spectral gap per lattice time step for all spatial triples with sides at least six and in [periodic limits along even cubes](WILSON_INFINITE_TRANSFER.md).

| Range of $b$ | Bound on $U_4(6^3)$ | Gap per step |
|---|---:|---:|
| $0<b\le1.020$ | .009706 | .68682 |
| $0<b\le1.02171409$ | .02000 | .45427 |
| $0<b\le1.02267490$ | .03000 | .27695 |
| $0<b\le1.02305362$ | .035214 | .17137 |
| $0<b\le1.02323549$ | .03800 | .08610 |
| $0<b\le1.02328535$ | .03880 | .01817 |
| $0<b\le1.02328659$ | .03882 | .00996 |

In particular at the older ceiling $.035214$ the [previous propagation](WILSON_HALF_SHIFT_INTERVALS.md#1-wilson-interval-in-lattice-units) gave $.00327$ per step. The increase here comes primarily from taking powers separately within the momentum groups. All rates above use the first row of graph inputs, without the optional replacements below.

The [additional corrected estimates](WILSON_TILT_EDGE.md#4-the-two-optional-substitutions) at $B=1.020$ give two separate extensions to the right of $B$.

| Additional input | Bound at $B$ | Right endpoint for gap $.08610$ | Right endpoint for gap $.01817$ |
|---|---:|---:|---:|
| Tier 2 | .008885 | 1.02342922 | 1.02347900 |
| Tier 3 | .008787 | 1.02345347 | 1.02350000 |

For Tier 3 the outward bound on $U_4$ at $1.0235$ is $.038747442682$. The comparison stops there. All these statements depend on earlier analytical and enumeration estimates requiring review. The continuation calculation starts with their trace bounds at $B$. It supplies no estimate as $b\to\infty$.

## 2. Propagate the fourth moment in the temporal coupling

First change the temporal coefficient from $B$ to $b\in[B,1.0235]$ at fixed spatial coefficient $B$. Write $Y=U_4(B,b)$ for the excited fourth moment in Perron units. Use the seven panels of [the electric comparison](WILSON_HALF_SHIFT_INTERVALS.md#3-electric-scores-with-a-changing-lower-level), with the [outward bounds](data/wilson_half_shift_slopes.json) on the neutral hinge $H_{c,0}$, the sum $H_k^*$ over nonzero sectors, the largest and total nonzero second moments $v,t$, the full excited second moment $Q$, and the **lower** vacuum derivative bound $M$. These include the previous occupied-link and square-position corrections.

On a panel, for $c=42,\ldots,48$ put
$$
 \begin{aligned}
 A_c&=4(c/B-M),\qquad J_c=4H_{c,0}/B,\\
 C_c&=\frac{4v}{B}\min_{k=60,62,\ldots,72}
                      \{(k-c)t+H_k^*\}.
 \end{aligned}
$$
The cited comparison at the current level $L=Y>0$ gives
$$
                Y'\le A_cY+J_c\sqrt Y+C_c.                        \tag{1}
$$
The coefficients are positive. One can also use positive lower levels tending up to $Y$. The calculation uses only ordinary trace derivatives and the simple Perron value.

Start each subinterval with $Y\le L$ and $L>0$. The elementary inequality $2\sqrt{LY}\le L+Y$ gives
$$
  Y'\le a_cY+d_c,\qquad
  a_c=A_c+J_c/(2\sqrt L),\qquad d_c=C_c+J_c\sqrt L/2 .
$$
At elapsed coefficient distance $h$ the resulting upper bound is
$$
             u(h)=\min_c\{ L+(L+d_c/a_c)(e^{a_c h}-1)\}.            \tag{2}
$$
Integrate with the factor $e^{-a_ch}$ for each $c$. Alternatively start at the last crossing of $L$ if the current value exceeds $L$. This covers any intervals below the starting ceiling. Use twelve equal subintervals per panel. At the next subinterval reset $L$ to the upper endpoint of (2). This keeps the square-root term in (1) throughout the comparison.

## 3. Retain the spatial vacuum contribution along the whole interval

Let $C=648$, $A=1.28$, $x=b-B$, $\theta=x/(A-B)$, and $z(t)=2I_1(t)/t$. The temporal link factors are divided by $z(b)$ throughout the spatial step. Put $q=(\log z)'(B)$ and use $D=.072614266$ from the [nested pressure comparison](WILSON_HALF_SHIFT_INTERVALS.md#2-a-spatial-step-without-differentiating-excited-eigenvalues). For the Perron value $\ell$ that argument gives
$$
   \log\ell(A,b)-\log\ell(B,b)\le C(A-B)(D+q).
$$
Integrate the [deleted-face derivative](WILSON_THERMAL_SLOPES.md#2-a-vacuum-pressure-estimate-with-a-deleted-face) on the actual spatial interval to get
$$
   \log\ell(b,b)-\log\ell(B,b)\ge C\log[z(b)/z(B)] .
$$
The individual min-max interpolation of the first link, followed by Hölder on the excited list, now gives
$$
 \boxed{\displaystyle
 U_4(b,b)\le
  \exp\!\left(4C[(D+q)x-\log(z(b)/z(B))]\right)
                      u^{1-2\theta}Q^{2\theta}.}                   \tag{3}
$$
Here $u$ is (2) at the point in question. The pressure exponent increases since $D+q>(\log z)'(1.0235)$ and $(\log z)'$ increases by the variance formula. On each subinterval $u$ increases, $0<u<Q$ and $2\theta<1$, so the whole bound increases. The verifier rechecks the two sides of each panel change. Every interval endpoint in §1 is rounded down in units of $10^{-8}$, followed by the [fractional power bound](WILSON_FRACTIONAL_SHIFTS.md#2-the-trace-statement) with $(s_0,a_0)=(6,4)$. There is no extrapolation of a thermal slope away from its panel.

## 4. An actual two-cube estimate in these intervals

The early-time part of (1) in the [trace theorem](WILSON_FRACTIONAL_SHIFTS.md#2-the-trace-statement) has a useful consequence. Assume $U_t(c)\le e^{-g t}$ for $t\ge s_0$ and $s_0\le c_i\le3t/2$. At each $n\ge\max(s_0,6)$, with $d_2,F$ defined there, we have
$$
       \boxed{\displaystyle
          0\le d_2(n)\le 56 e^{-gn},\qquad
          0\le F(n)\le (56/15)e^{-gn}.}                            \tag{4}
$$

For $n\le m\le3n/2$, let $r=m/n$ and $S(r)=r+r^2+r^3+r^4$. Multiply the pressure drop by $m^4$ and change the four lengths one at a time. With $j$ spectators already at $m$, the corresponding term is
$$
     r^{4-j}[D_n(c)-(n/m)D_m(c)]\le r^{4-j} e^{-gn}
                      \qquad (0\le j\le3).
$$
This gives $r^4\log Z(n)-\log Z(m)\le S(r)e^{-gn}$. Take $m=\lceil4n/3\rceil$, so $4/3\le r\le3/2$ and $2/r\le3/2$. Use this estimate twice. The coefficient on $e^{-gn}$ is at most
$$
    (2/r)^4 S(r)+S(2/r)
       \le16(1+3/4+9/16+27/64)+S(3/2)=55.9375.
$$
Iterate $16F(n)=d_2(n)+F(2n)$. The residual $16^{-k}F(2^kn)$ tends to zero by the definition of the bulk pressure. Summation gives (4).

With the original inputs, $g=.59162$ works through $b=1.020$ and $g=.00966$ works through $1.02328535$. These use $H/6$ rounded down. Thus $d_2(n)<.19337$ for every $n\ge10$ in the first range and every $n\ge600$ in the second. In both cases $gn\ge5.7$ and $56e^{-5.7}<.19337$. The latter comparison also follows from the first 14 terms of the exponential series. At the Tier 3 endpoint the second estimate applies as well.

This proves smallness of the proposed pressure difference at fixed spacing under the stated graph inputs. For a continuum application, the same threshold must be reached at a bounded physical size on a refining sequence. The coefficient intervals above leave that problem open.

## 5. Replay

~~~sh
python3 -B -W error scripts/wilson_half_shift_slopes.py
python3 -B -W error scripts/wilson_fractional_shifts.py
python3 -B -W error scripts/wilson_fractional_intervals.py
~~~

The first command recomputes the previous seven panels. The last uses their saved rounded bounds as input and reads the new trace rates. Both precision runs agree at 160 and 256 bits. The [independent integer calculation](scripts/check_wilson_fractional_shifts.py) verifies entry into the small-trace range for all the trace inputs. It does not check the coefficient propagation or the starting graph estimates.
