# A boundary rotation seen through every layer of an overlapping block

23 December 2026 · Research proof for review · [Gemini Route C, Wave 17](mass_gap_swarm_20261221/route_c_crossover/WAVE17_BL4_SCALING_AND_R0_MODES.md) · [Route F simulations](mass_gap_swarm_20261221/route_f_formal_comp/WAVE15_B44_W2_CHASM_LAB.md) · [Geometry and interval check](scripts/wilson_overlap_ramp.py) · [Record](data/wilson_overlap_ramp.json)

## 1. Lower bound with the overlap factor included

Use Gemini's $B_{L^4}$ for even $L\ge2$ in four dimensions. Update the eight incident links of every even site in $\{0,\ldots,L-1\}^4$ conditional on the exterior, with ordinary $SU(2)$ Wilson log weight $b\sum_p \tau(U_p)$, $\tau=\operatorname{Tr}/2$. Each star records all 24 two-link products between odd neighbors in distinct unsigned directions. Use as boundary coordinates the exterior two-link products of cut plaquettes. Both metrics are the square root of the sum of squared product distances, using chords or intrinsic lengths. Let $\alpha$ be the uniform boundary-to-full $W_2$ Lipschitz coefficient and $\theta=\sqrt{2L-1}\,\alpha/L$. A local coefficient at the flat exterior suffices for the lower bound. It still holds when output distances are minimized over interior odd gauge changes.

Put
$$
 \begin{aligned}
 D&=(7L^4-(L-2)^4)/2,\qquad \lambda_L=12\sin^2(\pi/(2(L+1))),\\
 A_L&=\frac{D\log 24}{L^3}
         \left(\sqrt{\frac{L+1}{\lambda_L}}+\frac1{\sqrt6}\right)^2 .
 \end{aligned}
$$
Then
$$
 \boxed{\displaystyle
      \theta\ \ge\ \sqrt{2-1/L}\ (1-A_L/b)_+ .}                         \tag{1}
$$
Thus at **every fixed even $L$**, $\liminf_{b\to\infty}\theta\ge\sqrt{2-1/L}>1$. Uniformly for $L=o(b^{1/4})$ this rules out the overlapping contraction test at sufficiently large $b$. More precisely $A_L/L^4\to\log(24)/\pi^2$. These estimates apply to actual exterior fields, even though the coefficient in Wave 17 also allows independent boundary coordinates.

| $L$ | Limit inferior at least | Sufficient $b$ for $\theta>1$ |
|---:|---:|---:|
| 2 | 1.224744871 | 241 |
| 4 | 1.322875655 | 1127 |
| 6 | 1.354006400 | 3659 |
| 8 | 1.369306393 | 9171 |

These large finite thresholds are sufficient only. They do not decide any of the reported $SU(2)$ crossings near $b=1.2$. The [earlier exposed-spoke bound](WILSON_BLOCK_OBSTRUCTION.md) by itself loses the overlap factor for $L\ge4$, as observed in Wave 17. Here the same coherent perturbation is read along $6L^3$ paths, compensating for that factor. The result leaves open blocks growing faster than the indicated scale, as well as changes to the input metric or averaging over the exterior.

## 2. A clipped time coordinate

Start with all exterior links one. At each odd vertex $o$ set $\phi(o)=\max(0,\min(o_0,L-1))$. Use the gauge transformation $\exp(s\,\phi(o)T)$ at odd vertices with a fixed unit imaginary quaternion $T$. On a sufficiently large torus prescribe the values only on the relevant lifts, extending arbitrarily elsewhere. This is a smooth variation of **actual** exterior links. The output law is its gauge translate by invariance.

At each updated star there are 12 time-space pairs. The pairs involving an outward time spoke from the two end planes have zero change of $\phi$. Orient every other time-space pair from earlier to later. Their endpoint differences are one. The number of these active pairs is $6L^3(L-1)$. Among them a cut plaquette occurs precisely when the spatial step points out, giving $6L^2(L-1)$ active boundary inputs. Indeed the even sites in each time slice give total spatial outward degree $3 L^2$, and the number of inward or internal time signs summed over slices is $2(L-1)$. Purely spatial pairs never contribute. The input speed is therefore $\sqrt{6L^2(L-1)}$.

Here is the partition of **all** active output pairs into paths. For each spatial point $x$ in the box and each of its six spatial step directions $k$, at the interface $a\to a+1$ take the temporal link above $x$, with even endpoint $v$ and odd endpoint $o$. The pair at $v$ uses the two odd sites $o,v+k$. Concatenate these pairs forward in time for $0\le a\le L-2$. Consecutive endpoints agree. Both endpoint odd sites are outside the interior odd group because they have times $0,L-1$. There are $6L^3$ paths, each of length $L-1$ in pairs, each active pair used once. Denote their products by $Y_{x,k}$.

By global conjugation at the flat exterior the expectation of each $Y$ is a real scalar $m_{x,k}=\mathbb E\tau(Y_{x,k})$. Its speed under the chosen variation is $(L-1)|m_{x,k}|$. For any two outputs the squared distance of the path products is at most $L-1$ times the sum of squared pair distances along the path. This holds after **any** interior gauge changes, since they cancel along the paths. Sum, take expectations under a coupling and bound the squared differences of means by mean square differences. Taking the infimum and dividing by the squared input speed yields
$$
 \alpha^2\ge L\,\frac{\sum_{x,k}m_{x,k}^2}{6L^3},\qquad
 \theta\ge\sqrt{2-1/L}\,
          \left|\frac{\sum_{x,k}m_{x,k}}{6L^3}\right|.                 \tag{2}
$$
In particular the right side can be checked at any $b$ using a single flat-boundary ensemble. Unlike a fitted upper bound on a transport norm, (2) requires only first moments under this particular law. In the linear Maxwell calculation the same path differences hold with unit response, yielding the stronger analytic lower bound $\sqrt{2-1/L}$ there too.

## 3. The cost of the vertical paths

Extend all links outside the update by one. Write $W_x$ for the temporal product from $(-1,x)$ through $(L,x)$. This is one for $x$ outside the spatial box. For neighboring columns, telescope the strip of $L+1$ plaquettes between them. The horizontal links on the outer ends are fixed to one. Thus
$$
       \sum_x |W_x-1|^2\le \frac{L+1}{\lambda_L}
                           \sum_{p\ {\rm temporal}}|1-U_p|^2 .         \tag{3}
$$
Here use Cauchy for the strip, sum each neighboring pair once including edges to the exterior, then the Dirichlet Poincaré inequality on the spatial cube. Its first eigenvalue is $\lambda_L$ by the three one-dimensional sine bases.

In each $Y_{x,k}$ consecutive spatial steps at internal even endpoints cancel. Since $L$ is even, exactly one end of the path has a spatial connector, at whichever of $(0,x)$ or $(L-1,x)$ is even. Relative to $W_x$ it replaces one outer temporal link by the spatial connector. Their chord difference is precisely a boundary face chord because the two other sides are fixed to one. All these faces for $(x,k)$ are distinct, each with exactly one updated even corner. The triangle inequality in the product norm and (3) give
$$
 \left(\sum_{x,k}|1-Y_{x,k}|^2\right)^{1/2}
   \le \left(1+\sqrt{6(L+1)/\lambda_L}\right)
                    \left(\sum_{p\ {\rm temporal}}|1-U_p|^2\right)^{1/2}.
                                                                         \tag{4}
$$
Put $S=\sum_p(1-\tau(U_p))$ counting all affected faces once. By permutation symmetry of the box, the mean of the last sum of squared chords in (4) is $\mathbb E S$. Indeed half of the six orientations involve time and each squared chord is twice the face cost.

## 4. A free-energy comparison with exactly $D$ powers of the Haar integral

Let $Z(b)=\int e^{-b S}$ with independent probability Haar base on the updated links. Put $w(b)=\int e^{-b(1-\tau(U))}dU$. The following two-sided comparison will avoid a loss of $\log b$,
$$
                      w(6b)^D\le Z(b)\le w(b)^D .                      \tag{5}
$$
To see the dimension $D$, use gauge freedom at every updated even vertex and at every strictly interior odd vertex. In the time direction fix the following links to one.

* At each even site up to and including slice $L-2$ fix the backward time link. At the top even sites fix the forward time link.
* For each strictly interior odd site fix the link to the preceding even site in time.

These are a rooted forest. Following the chosen edges downwards reaches a pinned odd site, and the top even sites go directly to pinned sites above. The root gauges are kept fixed. This removes $(L^4+(L-2)^4)/2$ of the $4L^4$ links with probability-Haar Jacobian one. The remaining $D$ have independent Haar base.

For the lower bound use a product trial distribution on these $D$ links, each tilted by $e^{-6b(1-\tau)}$. If its mean is $a\in[0,1]$, a face with $k$ such links has mean cost $1-a^k\le k(1-a)$. The total count of their appearances is $6D$. Apply Jensen to $Z(b)/w(6b)^D$ in this trial law to obtain the bound.

For the upper bound reveal the other links using one square apiece.

1. Process even sites from time zero through $L-2$. All spatial spokes at the current site can be revealed using the known backward link and the corresponding faces. The opposite even site is exterior or on the preceding slice, with its spatial and relevant time spokes known. Below slice $L-2$ the forward time link is already fixed if the following odd site is strictly interior. Otherwise choose an outward spatial step at the spatial boundary. The opposite even site of this forward face is exterior, so the new spatial spoke recovers the forward time link.
2. At time $L-1$ use the fixed forward link and the exterior above to reveal every spatial spoke.
3. On the remaining interface from $L-2$ to $L-1$, spatial links in both planes are known. For each spatial column recover the missing time link using its neighbor in the negative first spatial direction, starting from the exterior. This uses one square per column.

Each square has precisely one unknown link when used. Discard all other nonnegative costs, then integrate the pivots in reverse order to get the second inequality in (5). The [script](scripts/wilson_overlap_ramp.py) verifies all these dependencies, the active-pair partition and the end connectors for $L=2,4,6,8$.

Finally $b^{3/2}w(b)$ increases in $b>0$. With $r=b(1-\tau)$ it is a constant times $\int_0^{2b}e^{-r}\sqrt{r(2-r/b)}\,dr$. Convexity of $\log Z$ and (5) now imply
$$
 \mathbb E_b S\le \frac{\log Z(b/4)-\log Z(b)}{3b/4}
       \le\frac{4D}{3b}\log\frac{w(b/4)}{w(6b)}
       \le \frac{2D\log 24}{b}.                                       \tag{6}
$$
Combining (2), (4), (6) and $1-\tau(Y)=|1-Y|^2/2$ proves (1). The integer thresholds in the table were checked with Arb at 160 and 256 bits.

