# A test without pins on one intermediate field at each size

27 December 2026 (New York) · Conditional proof for review · [Growth on cubes](WILSON_ENTROPY_OF_CUBES.md) · [Heat propagation](WILSON_HEAT_PROPAGATION.md) · [Fixed level-zero alternative](WILSON_CUBE_CHANNELS.md)

## 1. The test

Use the common rectangular and reconstruction assumptions of [the entropy proof](WILSON_ENTROPY_OF_CUBES.md). In the [calendar T1](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md#1-the-calendar-and-the-limits), $D_i$ is the number of level-$i$ ticks per physical unit and $b_i=B+\xi\log D_i$. For an interval $[p,2p]$ with $p$ a large power of two take $h$ minimal with $D_h\ge p$. In that interval test the physical sides
$$
           P=r/D_h,\qquad 16\mid r .
$$
Keep the endpoints as well (eventually they are on this grid). Here $p\le D_h\le p^{1+o(1)}$ by the scheduling bound $D_i/D_{i-1}\le C(1+\log b_i)^C$. Thus the number of tests on this interval is $p^{2+o(1)}$ and the relative spacing is $O(P^{-2})$. The resolution is chosen before the mesh limit. At a mesh $N>h$ the fine cube has $s=r D_N/D_h$ ticks per side. This is an integer divisible by 16.

Require the **actual** sampled histories down to $h$ on these cubes at the reference bare coefficient and the estimates of §2. The additional input is a relaxation estimate for the ordinary law $\nu_h$ of $Y=U_h$ on the $r^4$ cube. Let $L$ now denote the sum of $1-P_i$ for the single-link conditional integrations of this marginal, each at rate one. For a sufficiently large fixed $K$ the following **open hypothesis** suffices, on each tested cube for all sufficiently fine meshes:
$$
       \boxed{\displaystyle
       \operatorname{gap}(L)\ \ge\ K\frac{\log^{488}(2P)}{r^2}.}    \tag{1}
$$
The high logarithmic exponent comes from using V14 with its stated length $b^{80}$ verbatim. For example any bound $r^{-2+\epsilon}$ with fixed $\epsilon>0$ would suffice. With $D_h=P^{1+o(1)}$, (1) asks for a gap of order $P^{-4+o(1)}$ in units of the indicated update rates. There is **no conditioning on a revealed slab** in this criterion. One can restrict (1) to the gauge-invariant space if the sampling kernels used below are gauge equivariant. Section 3 gives an alternative allowing slow modes.

Then the selected theory has positive physical gap. All boxes used in the new dynamic hypothesis are cubical. No identification of a transfer matrix of the blocked action or reflection positivity for that action is assumed. The inequalities measuring the physical gap come from the original fine tori.

## 2. Precise history inputs and the costs of moving the stopping level

Use [V14 including tags](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#2-local-conditional-sampling) with uniform constants on the segment above $h$, its inverse Markov sampling and the following noise hypotheses at $h+1$. The conditional noises given the previous links and tags are independent, each reading only a fixed power of $1+\log b_{h+1}$ in lattice range. Their positive normalized densities on the group have log gradient at most $C b_{h+1}$, as in [the tagged score formula](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#3-a-score-covariance-bound-for-the-actual-kernel). Use the elementary volume bound by the fourth power of the linear size. These hypotheses imply:

* The four fine cuts at quarter positions can be jointly sampled to TV error $O(P^{-50})$ by **four separate kernels** from $Y$ reading strips of half-width at most $r/32$ about the corresponding positions at level $h$.
* For links $i,k$ at level $h$, let $\rho_{ik}$ be their conditional maximal correlation given the other links, with no further pins. For any fixed $A$ and sufficiently large $C_A$,
$$
        d_4(i,k)\ge R=C_A\log^{81}(2P)
           \quad\Longrightarrow\quad
               \mathbb E_{\nu_h}\rho_{ik}\le P^{-A}.               \tag{2}
$$
Here $d_4$ is the circular maximum metric in the four coordinates of the $r$ cube. Distances and nonintegral widths can be rounded with one unit of slack.

To prove the first item repeat the [telescoping argument of V17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#4-removing-many-levels). At step $i>h$ use $d_i=\lfloor c r\sqrt{D_{i-1}/D_h}\rfloor$ in V14, for a sufficiently small fixed $c$. Summing the added radii in units of the $h$ grid costs at most $c r\sum_{j\ge0}3^{-j/2}+O(1)<r/32$ and leaves all required separations. Put $u=D_{i-1}/D_h$. The calendar gives $b_i\le C(\log(2P)+\log u)$, hence $b_i^{80}\le C\log^{80}(2P)\,u^{1/4}$. The error in V14 is therefore at most
$$
        C(1+r u)^C\exp[-c' r u^{1/4}/\log^{80}(2P)] .
$$
It sums to the claimed error since $u\ge 3^{i-1-h}$. Replace stages from the finest toward $h$ so the true input marginal is present at each replacement. Quarter positions agree on every grid.

For (2), the diameter of $SU(2)$ and normalization bound all last noise densities and their reciprocals by $\exp(C b_{h+1})\le P^{C'}$. The same bounds apply after marginalizing. Apply [the one-link proof (6)](WILSON_CUBE_CHANNELS.md#3-exponential-locality-on-average) at radius $\lfloor R/3\rfloor$. In the proof of C784 the ratio bounds and the conversion of log to ordinary densities cost at most a fixed power of $P$. The input neighborhood of a single noise is inside the required radius with room for V14 at distance $\lfloor R/10\rfloor$. The error before conversion is at most a fixed polynomial in $P,R$ times $\exp(-cR/b_{h+1}^{80})$. Since $b_{h+1}\le C\log(2P)$, increasing $C_A$ proves (2), allowing the square roots used in that proof.

## 3. From relaxation to the one-lag covariance

Put $\ell=\log(2P)$, $\theta=128\ell/r$. Apply the four separate kernels to the two tests of the [lag bound](WILSON_LAG_VARIANCE.md#1-a-single-thermal-law), obtaining functions $F,G$ on the $r$ grid, centered by their own means. They have norms at most one and pointwise magnitudes at most two. The two free time sets have distance at least $r/8$. The error in covariance is $O(P^{-50})$ uniformly in the tests. When gauge covariance holds, one can use the true conditional kernels in V14 and their gauge-invariant integrated tests.

For the two weighted energy evolutions in [propagation (3)](WILSON_HEAT_PROPAGATION.md#1-only-the-norms-of-the-observations-enter) split the pairs in the derivative at radius $R$ for $A=400$ in (2). Nearby pairs cost a row
$$
             A_\theta\le C R^4(e^{\theta R}-1)^2
                            \le C_1 R^6\theta^2=:a .
$$
For distant pairs use the conditional two-projection comparison with (2), as in [the pinned estimate (8)](WILSON_CUBE_CHANNELS.md#4-propagation-with-any-fixed-subset-omitted-from-the-generator). The supremum bound two persists under the heat semigroup. Thus for the weighted energies with $\sinh$ weights,
$$
            W'\le a(W+E)+C r^8 e^{\theta r}P^{-400}
                          \le a(W+E)+P^{-200} .
$$
Take $t=16\ell/a$ and $\lambda=8\ell/t$. This $\lambda$ has exactly the order on the right of (1), since $6\cdot81+2=488$. The [error form of propagation](WILSON_HEAT_PROPAGATION.md#3-averaged-errors) applies with $t\le P^5$ eventually. It gives
$$
   |\operatorname{Cov}_{\rm fine}(f,g)|
       \le C P^{-8}
           +\|\mathbf1_{(0,\lambda)}(L)F\|_2
                       \|\mathbf1_{(0,\lambda)}(L)G\|_2 .           \tag{3}
$$
Indeed $\theta r/8=16\ell$, $at/2=8\ell$ and $t\lambda=8\ell$. The null space only contains constants by the positive densities on this finite grid. Equation (1) removes the last term for sufficiently large $K$. Alternatively just require the supremum of its product over these tests to be $o(P^{-4})$ in mesh upper limit. Apply the entropy proof to the listed sizes. The argument applies with the same hypotheses and constants to a subextraction defining the same selected fields.

## 4. Distinct inputs

The schedule here asks for trajectories only down to $h$ on the auxiliary sizes. In particular it does **not** ask for a history on a nonintegral level-zero torus. At level $h$ the side $r$ is an admissible multiple of 16 under an even-period convention. Any more restrictive scheduling conditions need to hold on the segment in use. The prior [matching comparison Y1](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/matching/inputs.md#1-statement) is formulated for segments, while [Y32](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/matching/stability.md#5-consequences-for-the-choice-of-bare-parameter) uses complete admissible calendars. We require the common-coefficient history hypotheses above explicitly. No assertion that Y32 as stated already constructs fractional level-zero periods is needed or made. The dynamic estimates (1) and (3)'s small spectral input remain unproved. The alternative [fine-grid criterion](WILSON_HEAT_PROPAGATION.md#2-application-to-the-original-wilson-four-cube) avoids all intermediate histories in the covariance estimate.
