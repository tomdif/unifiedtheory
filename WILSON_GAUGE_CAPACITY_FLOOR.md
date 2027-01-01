# A limit on pointwise gauge rotations at a selected Wilson link

28 December 2026 · Analytic argument for review · [Upper construction](WILSON_THIRD_POWER_CHARGE.md) · [Original weighted charge](WILSON_WEIGHTED_COLOR_CHARGE.md)

**Follow-up, 29 December.** The [matching estimate](WILSON_SHARP_GAUGE_CAPACITY.md) gives the sharp leading constant for the ordinary and indicated selected laws.

## 1. Capacity lower bound

Use the same four-dimensional $SU(2)$ Wilson law, with $R$ in ticks, $\sqrt\beta=O(R)$, periods greater than $4R+8$ and $\beta\to\infty$. Select the link $i$ and field $U$ by weights $|c_i|^2/G$ against the ordinary measure, $G=\sum_i\|c_i\|^2>0$. This note needs only
$$
                  \sum_{i,k}\|Q_k c_i\|^2=o(G),                    \tag{1}
$$
as holds for [the critical color triples](WILSON_CRITICAL_LINK_COLOR.md#3-stability-under-resampling). Set $w_{ik}=1+\min(|x_i-x_k|^2,R^2)$ using link midpoints. Center site coordinates at the tail of $i$. Consider **all** assignments $b_y\in\mathbb R^3$ to vertices with $|b_0|=1$, with no support, smoothness or frame restriction. Put
$$
          \mathcal C_i(U)=
           \inf_b \sum_{k=(y,z)}
                \frac{|b_y-\operatorname{Ad}_{U_k}b_z|^2}{w_{ik}} .
$$
Then for every $\epsilon>0$,
$$
           \boxed{\displaystyle
              \Pr_c\!\left((\log\beta)\mathcal C_i(U)
                                     <4\pi^2-\epsilon\right)\to0.} \tag{2}
$$
In particular one cannot attain cost $O(1/\beta)$ on a nonvanishing fraction of this mass even by optimizing the gauge on the whole torus. This is a lower bound on the cost of rotating the gauge, not a lower bound on the Wilson spectral gap.

## 2. Many sites obstruct parallel transport in every color

Fix $m=\lfloor c_0\sqrt\beta\rfloor$ with small fixed $c_0>0$ so $4m+8<R$ eventually. In the maximum-norm cube $B_m$ choose a grid of sites separated by four ticks on each axis and at least two ticks from the boundary. At each such $y$ take the two positive plaquettes at $y$ of types $12$ and $34$, with imaginary parts $F_1,F_2$ in the same frame. Mark two links, the edge on axis 1 based at $y+\hat 2$ and the edge on axis 3 based at $y+\hat 4$. No two marked links in the entire list share a plaquette. Condition on all other links. The marked links are independent under the ordinary conditional law. Each face word is an orthogonal transform of its one marked quaternion, so the two words have independent spherical densities proportional to $\exp(r q\cdot v)$ on $S^3$, where $v$ is unit and $0\le r\le6\beta$.

Uniformly in those parameters and any fixed line $L$ through zero in $\mathbb R^3$, the imaginary part $F$ satisfies
$$
                  \Pr(\operatorname{dist}(F,L)<s/\sqrt\beta)
                                      \le C s^2\qquad (0<s\le1).    \tag{3}
$$
For a proof project onto the two coordinates perpendicular to $L$. Under Haar these are uniform on the disk, with the remaining pair uniform on the corresponding circle, as follows from the normalized Gaussian representation. Write the pole as $(a,b)$ in the two planes. The tilted density of the projection $z$ is bounded by
$$
 C (1+r)^{3/2} e^{-r+r a\cdot z}
           \int_0^{2\pi} \exp(r |b|\sqrt{1-|z|^2}\cos\phi)
                                             \frac{d\phi}{2\pi}
$$
by the spherical cap lower bound for the normalizing integral. For $|z|\le1/4$ and $|b|\le1/2$ the exponential product is at most $e^{-r/4}$. Otherwise for $|b|>1/2$ the integral is at most $C(1+r)^{-1/2}$ times its maximum by the quadratic bound on $1-\cos\phi$ on $[-\pi,\pi]$. The total exponential after this maximization is at most one by Cauchy–Schwarz. Hence the density near zero is $O(1+\beta)$ and (3) follows.

For small fixed $s>0$ a grid site has conditional probability at least $3/4$ of satisfying
$$
         \max_{j=1,2}|F_j\times e|\ge s/\sqrt\beta
                                     \qquad\text{for all unit }e.    \tag{4}
$$
Indeed if both cross products are smaller for some $e$, the **shorter** vector is within $2s/\sqrt\beta$ of the line spanned by the longer. To see this, bound its perpendicular component to $e$ and multiply the sine between the longer vector and $e$ by the shorter length. Zero vectors form a null event. Take the union over the two possible orders, dropping the ordering constraint when applying (3) conditionally on one of the vectors. Choose $s$ so the resulting bound is below $1/4$. By conditional independence across sites and the variance bound for sums of indicators, with probability $1-O(m^{-4})$ at least half of the grid satisfies (4), uniformly in the conditioning.

This transfers to the selected law. Let $P_{\mathcal K_i}$ integrate all marked links keeping the others. It is the product of commuting projections $P_k$ over the chosen set, by conditional independence and absence of any shared interaction. Thus
$$
          \sum_i\|c_i-P_{\mathcal K_i} c_i\|^2
                         \le\sum_i\sum_{k\in\mathcal K_i}\|Q_k c_i\|^2
                         =o(G).
$$
The corresponding change in the joint squared densities divided by $G$ is $o(1)$ in $L^1$ by Cauchy–Schwarz. After this change the weights are constant in the marked variables, so the uniform conditional estimate applies. We obtain an event of selected probability tending to one on which at least a fixed positive fraction of all sites of $B_m$ satisfy (4).

## 3. A discrete unit flux

Write $C(b)$ for the cost in §1 and $g_y=|b_y|$. Then $|g_y-g_z|\le|b_y-\operatorname{Ad}_{U_k}b_z|$. On the event above, at each site obeying (4), transport $b_y$ around each of the two plaquettes. The error norm for plaquette $j$ equals $2|F_j\times b_y|$ by the quaternion commutator, and is at most the sum of the four velocity norms by telescoping, including inverse traversals. Bounded multiplicity gives
$$
              \sum_{y\ {\rm satisfying}\ (4)} g_y^2
                                  \le C\beta m^2 C(b).
$$
The cube Poincaré inequality on $g$ gives $\sum_{B_m}|g-\bar g|^2\le C m^4 C(b)$ by $w_{ik}\le C m^2$ there. This inequality follows by even reflection and the first nonzero Fourier frequency of the resulting period. Bounding the mean by its differences and the values on the positive fraction of good sites shows
$$
                         m^{-4}\sum_{B_m} g_y^2\le C C(b) .         \tag{5}
$$
We used $\beta/m^2=O(1)$. This event and (5) work simultaneously for all gauge assignments.

To retain the leading constant define a continuum flux
$$
                  j(z)=\frac{z}{2\pi^2 |z|^4}\psi(|z|/m)
$$
with smooth nonincreasing $\psi$ equal to one up to $1/4$ and zero from $1/2$ on. Its divergence is a unit mass at zero minus a nonnegative density of total mass one supported in the cutoff shell and bounded by $C/m^4$. This follows from the area $2\pi^2 r^3$ of the three-sphere and direct differentiation. Integrate $j$ in the positive coordinate normal over the common face of the unit cubes centered at each neighboring pair $y,z$. Write $J_k$ for these fluxes. By the divergence theorem, removing a small sphere for the central cell, their discrete divergence is $\mathbf1_0-\rho$ with $\rho$ supported in $B_m$, $\sum_y\rho_y=1$ and $\max\rho_y\le C/m^4$.

We have
$$
                \sum_k w_{ik}J_k^2=\frac{\log m}{2\pi^2}+O(1).       \tag{6}
$$
Indeed for $2\le r=|y|<m/4-2$, the outgoing flux in direction $\mu$ equals $y_\mu/(2\pi^2 r^4)+O(r^{-4})$, and $w_{ik}=r^2+O(r)$ there. Summing the four terms gives $1/(4\pi^4 r^4)+O(r^{-5})$. Comparison with unit-cube integrals gives the leading term and a bounded error. The outer annulus costs $O(1)$ by the $O(m^{-3})$ bound on its fluxes and the fixed central region also costs $O(1)$.

Pair the divergence with $g$, which has $g_0=1$. Using (5), (6) and Cauchy–Schwarz,
$$
    1=\sum_y\rho_y g_y+\sum_{k=(y,z)}J_k(g_y-g_z)
              \le \left[C+\sqrt{\frac{\log m}{2\pi^2}+O(1)}\right]
                                                     \sqrt{C(b)} .
$$
The constants do not depend on $b$. Infimize and use $\log m\sim(\log\beta)/2$ to get (2).

## 4. Consequence for the proof strategy

On the subsequences in [the cube-root proof](WILSON_THIRD_POWER_CHARGE.md#1-statement), the rotations constructed there also give $\mathcal C_i(U)\le (6\pi^2+o(1))/\log\beta$ in probability in the sense of a limsup, by taking the outer exponent up to $1/3$ and the inner one down to zero. Their reduced weights do not exceed $w$ on the support. For any fixed positive tolerance first choose the exponents, then refine.

Thus the order $1/\log\beta$ for inverse-weight rotation cost is already optimal for pointwise choices of infinitesimal gauges under these hypotheses. The exact constant between $4\pi^2$ and $6\pi^2$ is not determined. Even a sharp pointwise rotation estimate used alone in the [weighted gradient comparison](WILSON_LOCAL_COLOR_SMOOTHING.md) cannot turn its factor $\beta$ into a uniform positive lower bound on the normalized update cost by this Cauchy–Schwarz argument. The proof leaves open estimates on the derivative pairing averaged over the Wilson field, and it gives no upper bound on the true spectral gap.
