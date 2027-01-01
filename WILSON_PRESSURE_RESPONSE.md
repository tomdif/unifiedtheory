# Using the nested pressure and the number of occupied links

27 December 2026 (New York) · Proof for review · [Replay](scripts/wilson_pressure_response.py) · [Record](data/wilson_pressure_response.json)

## 1. Fixed-lattice implications

For the ordinary four-dimensional $SU(2)$ Wilson transfer with $\exp(b\operatorname{Tr}U_p/2)$, these are proposed right endpoints starting at $B=1.020$. Column headings are gaps per lattice step for spatial periods at least six and [periodic limits along even cubes](WILSON_INFINITE_TRANSFER.md). In the second column $s_0$ is the required upper bound on $U_4$ on $6^3$ at $B$. Each row assumes its indicated estimates and the [previous graph and pressure results](WILSON_TILT_EDGE.md).

| Input | $s_0$ | .0110 | .0237 | .0532 | .10006 | .13450 |
|---|---:|---:|---:|---:|---:|---:|
| Original | .00970600 | 1.0201855 | 1.0201697 | 1.0201171 | 1.0200000 | |
| Corrected Tier 2 | .00888500 | 1.0203921 | 1.0203764 | 1.0203240 | 1.0202075 | 1.0200904 |
| Corrected Tier 3 | .00878700 | 1.0204179 | 1.0204022 | 1.0203499 | 1.0202334 | 1.0201164 |
| Also M3Z-2B | .00869917 | 1.0204412 | 1.0204255 | 1.0203732 | 1.0202568 | 1.0201399 |

The last row takes the input from [Route C §2.2](mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3Z_HK0975_PURE_WILSON_1021_AND_361TILT.md) with the rounding in [its record](mass_gap_swarm_20261221/route_c_crossover/mech3z_result.json). It is conditional on that calculation. This replay does not check that census. These are fixed-lattice bounds only.

## 2. Electric leg

Use [the grade response proof](WILSON_GRADE_RESPONSE.md), with $R=1.02055$ and $z=(R/B)^2$. For degree $k$, total degree $N$ and occupied links $F$, replace the reading $N$ by
$$
                 X=N-.07965\,|F|.
$$
Indeed for $B\le b\le R$ each nonzero $j$ gives $b(\log c_j)'=j-b(r_1-r_{j+1})\le j-.07965$ since $B(r_1(B)-r_2(R))>.07965$, and for $i\ge3$, $r_i(b)\le R/8<r_2(R)$, with $r_i=I_{i+1}/I_i$. Hence the same derivative and integrated comparison hold with $X$ throughout, including the symmetric two-label inequality for nonnegative increasing readings of $X$.

After $m$ removals put $n=N-4m$. For flux of Hamming weight $h$ the remaining occupied set has at least $f=6h$ links if $h>0$, and at least $f=4\mathbf1_{n>0}$ otherwise. The first follows from crossing every transverse cut oddly in those directions. The second follows from a cycle in any nonempty graph with minimum degree two. Thus $X\le n-.07965 f+4(1-.07965)m$.

In the binomial moment bound (2) of the grade proof distinguish $r$ squares as there. After bounding the residual pairing by its walk price, the placements for the distinguished squares must avoid all residual links and earlier distinguished squares. A set of $u$ links meets at least $u$ squares by four incidences on each link and at most four per square. Hence at placement $i+1$ at most $(648-f-4i)_+$ positions remain. This restriction concerns links, even if a vertex is shared. The residual walk list keeps its own labels, multiplicities and flux. Its weights after the earlier bound no longer depend on the positions of the distinguished squares. This replaces $\theta^r$ in that proof by
$$
 \theta^r\prod_{i=0}^{r-1}(648-f-4i)_+/648
$$
where $\theta=648(1.090420)(.178532)^4(1+3(.967413)^4)$, with the division by 648 inside each factor. Minimize after multiplication by $(j-r)!/j!$ over $0\le r\le j$, to bound the $m\ge j$ tail in units of $\rho E_{n,\sigma}$. Use the same summation by parts on $z^X(X-c)_+$ with the upper reading above. For $n\ge300$ the old estimate using $X\le n+648$ suffices. For total masses use $z^X\le z^c+(\log z)z^X(X-c)_+$, valid for real $X$.

With thresholds 44 for the full trace and 62 for the nonzero sectors we get $1+U_2\le1.532280397$, $v\le.012216970$, $t\le.028845089$ on this leg. On $U_4\ge s_0$ the mean reading in the fourth moment is at most
$$
  c+H_{c,0}/\sqrt{s_0}+v\left((60-c)t+\sum_{\sigma\ne0}H_{60,\sigma}\right)/s_0,
$$
with $H$ the new hinge bounds. Take $c=45$ in the first row and 46 in the other three.

For the vacuum subtract at least
$$
 4(1/R+r_2(B)-r_1(R))\left(1-\frac1{1+648\cdot4r_1(B)^6}\right)>1.287637515
$$
from the mean divided by $B$, before division by 648. In fact the constant harmonic has probability at most $1/\|H_3\|$ by the unit constant column in [the normalized magnetic space](WILSON_NESTED_PRESSURE.md#2-normalize-in-the-lower-dimension-first). Use its trial-vector lower bound there. All other harmonics have at least four active links and the derivative per link is at least the first parenthesis, since $1/R>r_2(B)$ at degrees two and above.

## 3. Spatial leg

Use the [two-leg path and last-crossing proof](WILSON_ACTIVE_DETOURS.md#4-two-legs-of-a-path-in-coefficient-space) with stop $R$. On the period-two torus first bound the temporal mean by $.623329392$ using [only the two temporal links](WILSON_BESSEL_FIELD_SCORE.md#3-propagation-of-the-second-moment-on-the-six-cube). This holds for arbitrary coefficients up to $R$ by deletion and the cap test. For a spatial target all four links remain conditionally independent after deletion. Use [update (5)](WILSON_BESSEL_FIELD_SCORE.md#2-an-upper-bound-that-uses-the-mean-strength-of-a-field) with $H=5R$, $D=R(3m_s+2m_t)$ and the fixed temporal upper bound, starting at $m_s=1$ for 24 updates. The result is $m_s\le.395720797$. Thus on the second leg $U_2\le.706531880$ by integration as before.

For a state of energy $E_i=-\log(\ell_i/\ell)$, congruence of the transfer inequality $T\ge\ell_i|\psi_i\rangle\langle\psi_i|$ by $\exp((A-a)S/2)$ gives
$$
 (A-a)\langle S\rangle_i\le E_i+\log\ell(A,b)-\log\ell(a,b).
$$
Use [the nested pressure estimate (2)](WILSON_NESTED_PRESSURE.md) at $A=1.28$ and the lower vacuum derivative $648r_1(B)$. Thus on $U_4\ge s_0$ the spatial leg costs at most
$$
 \partial_a\log U_4/(4\cdot648)\le
   .071994549+\frac{\log(.706531880/s_0)}{2\cdot648(A-R)}.
$$
The replay uses the internal upper enclosures before display rounding. The sums of normalized leg bounds are $.163464219,.164306536,.164412449,.164508805$ respectively. Multiply each by $4\cdot648(b-B)$ and compare with $\log(T/s_0)$ for $T=.01050,.01043,.01020,.009706,.00923402$ as in the cited crossing proof.

~~~sh
python3 -B scripts/wilson_nested_pressure.py
python3 -B scripts/wilson_pressure_response.py
~~~

Both agree at 160 and 256 bits. The estimates and earlier analytic proofs require review.

