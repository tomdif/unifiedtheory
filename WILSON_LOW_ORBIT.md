# How many low neutral scalar states a local Wilson signal requires

[Wall displacements](WILSON_WALL_SHIFT.md) · [Stationary cylinder states](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/span.md) · [Companion low multiplicities](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/cube_rank.md) · [Signed periodic energies](WILSON_SLAB_PERIODS.md)

A local gapless branch visible in stationary Wilson cylinders would require **more than any fixed power of the physical side** in the number of states in every fixed positive energy window, even at zero momentum, trivial electric character and full cubic symmetry. Here the window runs from the vacuum up to a fixed positive energy. This statement requires visibility at nonzero physical spatial momentum. The precise finite implication below uses no pressure estimate, no estimate on the first gap and no assumption of independent excitations.

This is a restriction on the spectrum. A sufficiently sparse low neutral spectrum would exclude a local gapless branch, even allowing the first few finite-volume energies to collapse. I do not have that sparsity bound for Wilson theory. The distinction between a stationary signal and one on a periodic time ring matters.

## 1. Statement

Use the ordinary four-dimensional isotropic pure $SU(2)$ Wilson law in stationary infinite time, on the periodic spatial cube of $n$ ticks. Let $D$ be ticks per physical unit and $L=n/D$. Use any sequence with $L,D\to\infty$ and $n$ eventually divisible by each fixed power of two. Equivalently the proof for any one set of signal parameters needs only one fixed such power, specified in §3. The coefficient can vary. Let $P$ be the physical Perron-normalized Markov transfer on $L^2(\pi)$ of the stationary cut, with site gauge invariance. Write $H=-D\log P$ and take momentum $p$ on the grid $2\pi\mathbb Z^3/L$ in $[-\pi D,\pi D)^3$. A nullspace of $P$ is assigned infinite energy. Let $N_{\rm sc}(u)$ count levels through $u$, including the vacuum, fixed by translations, the three electric center flips and all 48 signed coordinate permutations.

Take a real gauge-invariant reading $|F|\le1$ in a spatial box of bounded physical size and bounded positive times, allowed to vary with the lattice. Its state is $f=\mathbb E[F\mid X_0]$, with $X_0$ the cut at time zero. For constants $v>0$, $0<a<A<\infty$, $\eta>0$, and $1\le r\le3$, assume
$$
 \left\|\mathbf1_{\{0\le H\le v,\ \|p\|_\infty\le A,\,
                |p_i|\ge a\ (1\le i\le r)\}} f\right\|^2\ge\eta .
                                                                    \tag{1}
$$
One can permute the axes. For any fixed **even** integer $k\ge2$ and $u>2kv$, we obtain
$$
                 N_{\rm sc}(u)\ \ge\ c L^{rk-3}.                 \tag{2}
$$
The positive constant may depend on the displayed parameters, $k,u$ and the support bound. The content for $rk>3$ is an increasing multiplicity in one fixed symmetry sector. For example, with $r=3,k=2$ the bound is cubic at every threshold strictly above $4v$. With only one nonzero momentum component the fourth products already give linear growth at thresholds above $8v$.

A variant of the argument of [C1504](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/crossover/orbit_force_tight.md#2-product-counting-before-the-mesh-limit) alone would require an invariant energy hypothesis to control products of eigenfunctions. Here we use products of localized **readings** before taking conditional expectations. A spatial transfer bound controls their Gram matrix. We then convert high multiplicity to neutral scalar states by a matrix square root.

## 2. Producing weight with many translated readings

Fix $kv<\sigma<u/2$ and an integer $m$ with $2m>rk$. Smooth $F$ by a uniform spatial average in a cube of $\lfloor bD\rfloor$ ticks per side for fixed small $b>0$. On $\|p\|_\infty\le A$ this has Fourier multiplier of modulus at least $1/2$ by taking $3Ab<1/2$. Apply in each of the first $r$ axes the filter $2^{-m}(1-\tau_{i,l})^m$, with $\tau_{i,l}$ translation by $l=\lfloor bD\rfloor$ ticks. Denote the result by $B$, real with $|B|\le1$ and still of bounded physical support. The filter multipliers have moduli $|\sin(p_i l/(2D))|^m$, bounded below on (1). Translation commutes with conditioning to the cut. Thus for the time reflection $\theta$, a positive fixed time $t$, and $t_D=\lceil tD\rceil/D$,
$$
 c_B(t_D)=\mathbb E[(\theta B)\tau_{t_D}B]
     =\langle f_B,e^{-t_D H} f_B\rangle\ge c_0 e^{-v t_D},
     \qquad f_B=\mathbb E[B\mid X_0],
$$
with $c_0>0$ independent of $t$. Here and below time translations use physical units. Choose $t$ so large that $e^{-\sigma t}<c_0^k e^{-kv(t+1)}/4$. Put $\alpha=c_0^k e^{-kv(t+1)}$.

Use a regular grid of $M\asymp L$ points per active axis, for instance the first $M=\lfloor L/4\rfloor$ multiples of $\lceil D\rceil$ ticks. All points lie in the first half of the circle for large $D$. Write $B_x$ for the corresponding translates, with the other coordinates fixed. For ordered $k$-tuples $X=(x_1,\ldots,x_k)$ set
$$
            B_X=\prod_{j=1}^k B_{x_j},\qquad
            g_X=\mathbb E[B_X\mid X_0].
$$
Every $\|g_X\|\le1$. At first allow all tuples, including repetitions. By the Markov property and reflection,
$$
 \begin{aligned}
 \sum_X \langle g_X,e^{-t_D H}g_X\rangle
  &=\mathbb E\left(\sum_x(\theta B_x)\tau_{t_D}B_x\right)^k\\
  &\ge M^{rk}c_B(t_D)^k\ge\alpha M^{rk}.                           \tag{3}
 \end{aligned}
$$
This is Jensen for the even power of a real variable. The products on each side can have arbitrary dependencies.

Keep only tuples with pairwise distances at least $\gamma L$ in **each** active coordinate, for a sufficiently small fixed $\gamma>0$. The discarded fraction is at most $C r k^2(\gamma+1/M)$ by counting pairs on the grid. Hence their total contribution in (3) is at most $\alpha M^{rk}/4$ for large $M$. The part above $\sigma$ costs at most another $\alpha M^{rk}/4$.

We also keep only momenta $\|p\|_\infty\le K$ for a sufficiently large fixed $K$. A one-tick translation in any spatial axis changes the smoothed mark by at most $2/\lfloor bD\rfloor$ in sup norm, by cancelling the interior of the average. The filters preserve this bound. For $g_X$ the norm cost is at most $2k/\lfloor bD\rfloor$. On each character the squared multiplier of a unit difference is $4\sin^2(p_i/(2D))\ge4p_i^2/(\pi D)^2$. Thus the squared norm beyond $K$ is at most $C_{b,k}/K^2$, uniformly in the tuple. With $Q$ the joint projector through $\sigma$ and $K$, the retained tuples satisfy
$$
                  \sum_X\|Qg_X\|^2\ge \alpha M^{rk}/4 .              \tag{4}
$$

## 3. A spatial bound for one isolated reading

For a pair $X,Y$ of retained tuples let $d$ be the largest, over all active coordinates, of the Hausdorff distances of the two projected sets of $k$ coordinates, in physical length on the circle. We claim
$$
       |\langle g_X,g_Y\rangle|
          =|\mathbb E[(\theta B_X)B_Y]|\le C(1+d)^{-m}.           \tag{5}
$$
The constant can depend on the fixed parameters. In particular it is uniform in $n,D$ and in the time period used to approximate stationary time.

Take an even power of two $J>16/\gamma$ and suppose $J\mid n$. First work with a finite periodic time direction of arbitrary sufficiently large length. When $d$ is below a large fixed constant the estimate is trivial. Otherwise in the maximizing spatial direction one factor has center at distance at least $d$ from the entire opposite tuple and at least $\gamma L$ from its own other centers. Use $J$ equal rows in that direction, of physical length $l_0=L/J$. The selected mark alone can be placed inside one row with both clearances at least $c\min(d,l_0)$, all other marks strictly inside rows. Here are placement details.

* Within $2l_0$ of the chosen center there is at most one other center, necessarily from the opposite tuple. If present, put the nearer seam on its side at a distance between $\min(d,l_0)/8$ and $\min(d,l_0)/4$ from the chosen center. Without a nearby center either side works. This isolates the chosen mark with room for its filter and a displacement of size $c\min(d,l_0)$.
* Avoid seams meeting any of the finitely many other supports by varying the origin in that interval. They exclude at most $2k$ intervals of bounded length modulo $l_0$, up to splitting at the origin. For large enough $d$, since $l_0\ge d/J$, there is ample room including rounding the seam to an integer tick.

Use the ordinary positive transfer $T$ in this spatial direction with the other three periods fixed. An unshifted marked row operator is dominated in absolute kernel by $T^{n/J}$, since its inserted factors have modulus at most one. Its Schatten $J$ norm is at most $(\operatorname{Tr}T^n)^{1/J}$ by expanding the alternating product with its adjoint, since $J$ is even. This is the row argument of [D35](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/chess.md). Multiple marks in one row cause no problem.

Remove the order-$m$ difference in this one coordinate from the isolated mark, leaving the other filters and the smoothing. Translate that mark by $z$ ticks inside its row. At integer shifts this changes the two empty gaps of that row as
$$
                  T^{a_1+z}\,A\,T^{a_2-z}.
$$
Here $A$ is the fixed insertion across its support, and both gaps have room for shifts through $|\Re z|\le R$ with an integer $R\ge c' Dd$, reducing $c'$ by a fixed factor depending on $J$. Use spectral powers, zero on a nullspace. The normalized trace of the full row product is holomorphic inside this strip and bounded at each finite geometry, by the strictly positive real gaps. On the two vertical edges the inserted imaginary powers are contractions at the ends of the row with real displacement $\pm R$. Thus trace Hölder bounds the normalized modulus by one. The bounded strip maximum principle gives the same bound inside. No normalization error proportional to the other three periods occurs.

For $d$ large the $m$th difference uses shifts in $[0,R/2]$. Integrate the $m$th derivative over the $m$ step intervals and use Cauchy's estimate with radius $R/4$. The result costs at most $m!(4l/R)^m$ before the filter normalization. Reflection in time preserves these spatial translations. This proves (5) on each such torus. Sending the time period to infinity at this fixed mesh gives the stationary expectation by the Perron limit. The two halves are conditionally independent at the inner cut in that limit, giving the equality in (5).

For fixed $X$, at most $C_k(1+R')^{rk}$ choices of $Y$ have $d\le R'$. In each active coordinate each of its $k$ entries must lie within $R'$ of one of $k$ specified grid sites. This loose count allows different matchings in different coordinates. Dyadic summation of (5) gives
$$
                     \sum_{X,Y}|\langle g_X,g_Y\rangle|^2
                                  \le C M^{rk},                    \tag{6}
$$
by $2m>rk$. The same upper bound holds with both vectors projected by $Q$, since the Gram matrix decreases in positive semidefinite order. Cauchy–Schwarz on the eigenvalues of that projected Gram matrix, with (4), shows that its rank is at least $c M^{rk}$.

Only $O_K(L^3)$ fine momenta occur in the fixed momentum cutoff. The electric center group has eight characters and commutes with translations on gauge orbits, as explained in [the wall comparison](WILSON_WALL_SHIFT.md#additional-randomization-for-rare-events). Taking a joint eigenbasis of the full range of $Q$ gives at least $c' L^{rk-3}$ orthogonal states through $\sigma$ in a single joint character. No statement that the Gram range itself is invariant is required.

## 4. Neutral scalar rank from one character

The next bound applies independently at finite volume. If $d_0$ orthonormal energy eigenfunctions $f_1,\ldots,f_{d_0}$ through $\sigma$ have a common translation and electric character, then for $u>0$,
$$
 N_{\rm sc}(u)\ \ge\ \frac{d_0}{48}
          \left(1-2\frac{1-e^{-\sigma/D}}{1-e^{-u/D}}\right).     \tag{7}
$$
Write $F$ here for the column of these functions. With $B$ the group of signed coordinate permutations and $x$ the cut, use the matrices
$$
 Y(x)=48^{-1/2}\big[F(\omega x)\big]_{\omega\in B},\qquad
 A(x)=\big(Y(x)Y(x)^*\big)^{1/2} .
$$
Each column of $Y$ changes by a scalar of modulus one under translations or center flips. Cubic transformations permute the columns. Thus every entry of $A$ belongs to the neutral scalar space. We have
$$
       \mathbb E A^2=I_{d_0},\qquad
       \mathbb E\|A\|_{\rm HS}^2=d_0,\qquad \operatorname{rank} A\le48.
$$
For any matrix $C$, $|\operatorname{Tr}(AC)|^2\le48\|AC\|_{\rm HS}^2$ by the rank bound, so $\mathbb E|\operatorname{Tr}(AC)|^2\le48\|C\|_{\rm HS}^2$. By duality the sum of the squared projections of all entries of $A$ onto any unit vector of $L^2(\pi)$ is at most 48.

For two rectangular matrices $Y,Z$,
$$
 \big\|(YY^*)^{1/2}-(ZZ^*)^{1/2}\big\|_{\rm HS}^2
                                      \le2\|Y-Z\|_{\rm HS}^2 .
$$
Indeed form the self-adjoint dilations with upper right blocks $Y,Z$, adjoints below and zero diagonal blocks. Taking absolute values contracts Hilbert–Schmidt distance on self-adjoint matrices. In the two eigenbases each matrix element of the difference is the eigenvalue difference times an overlap, and replacing both eigenvalues by their absolute values decreases the magnitude. Keep the upper diagonal block of the difference of the absolute values.

Apply this estimate on a stationary one-tick pair and divide by two. The sum of the $I-P$ forms of the entries of $A$ is at most $2d_0(1-e^{-\sigma/D})$. The squared norm above $u$ therefore costs at most $2d_0(1-e^{-\sigma/D})/(1-e^{-u/D})$. Each orthonormal low scalar vector accounts for at most 48 of the remainder. This proves (7). With $\sigma<u/2$ its parenthesis stays bounded below as $D\to\infty$. This completes (2).

## 5. Consequences and scope

If at some fixed $u>0$ the neutral scalar count is $O(L^b)$, then for every fixed even $k$ with $rk-3>b$ a nonvanishing signal of the form (1) is impossible below $u/(2k)$. This includes the case of a uniform positive first gap in that sector, and allows polynomially many levels below $u$. In the reverse direction, if (1) holds along the same sequence at arbitrarily small fixed $v>0$ with parameters and readings allowed to depend on $v$, then at every fixed $u>0$
$$
                   \frac{\log N_{\rm sc}(u)}{\log L}\to\infty.
$$
For each desired exponent fix $k$ first, then choose $v<u/(2k)$. In particular every fixed number of lowest neutral scalar levels must tend to zero in physical energy on that sequence. If visibility is only subsequential, the conclusion has the corresponding subsequential quantifiers.

For a continuum interpretation one sufficient set of additional hypotheses is convergence of the **stationary** cut-state spectral measures of bounded local approximations on open finite energy-momentum sets in the lower-limit sense, density of their vectors, and no positive-energy spectral weight at $p=0$. The last condition suffices with $r=1$. To take $r=3$ use no positive-energy weight on the union of the coordinate planes. Under these hypotheses any nonzero spectral projection in an open positive energy interval is detected by a bounded local approximation and then on a finite momentum region as in (1), by countable exhaustion. Complex approximations can be separated into real and imaginary parts by the triangle inequality. Thus polynomial growth as above would give $E_H((0,u/(2k)))=0$ in that reconstruction. These hypotheses require separate verification. In particular the [periodic band argument](WILSON_BAND_UPPER.md) concerns signed energy differences and cannot by itself supply the stationary convergence.

For a reconstruction with a Lorentz-covariant joint energy-momentum spectral measure one can also obtain the $r=3$ visibility requirement directly, assuming stationary convergence and density as above. Choose a compact subset of an open energy band strictly above zero, with bounded momenta and nonzero projection. Around any support point one can make a small boost so the energy remains in the band and all three new momentum components are nonzero. Indeed at zero boost the momentum derivative in the three boost parameters is the energy times the identity, up to sign. A sufficiently small neighborhood of the point has the same property. Spectral covariance transports its nonzero projection to the new region. Local vector density then applies there.

## 6. Which periodic signals give a similar conclusion?

On a time ring of physical length $T$ a mark across width $w$ has reflected pairing at gap $t$ of the form
$$
   z(T)^{-1}\sum_{i,j}|A_{ij}|^2
               e^{-(T-2w-t)E_i-tE_j},\qquad z(T)=\sum_i e^{-T E_i}.
$$
The exponent measured by increasing $t$ is $E_j-E_i$. Positive low weight there need not start at an energy $E_i$ close to zero. For stationary cylinders the incoming state is the Perron vector, which is why (3) gives (4).

Here is a periodic variant with an explicit additional input. Let $T\to\infty$ and suppose (1) holds for the signed measure at gap zero, using $E_j-E_i$ and $p_j-p_i$ on the momentum torus. Suppose for some $d\ge0$, $b_0\ge0$ there are incoming index sets $I$ with $E_i\le d$ and at most $O(L^{b_0})$ distinct spatial momenta, with
$$
       \frac1{z(T)}\sum_{i\notin I}e^{-(T-a')E_i}\to0
                     \qquad\text{for each fixed }a'>0.            \tag{8}
$$
Then for $u>2(d+kv)$,
$$
                   N_{\rm sc}(u)\ge c L^{(rk-3-b_0)/2}.           \tag{9}
$$

Indeed choose $d+kv<\sigma<u/2$ and take $t$ in §2 with $\sigma-d$ in place of $\sigma$ when choosing $\alpha$. Write $A_X$ for the marked transfer of width $w$ for the product reading, with the Perron normalization. Its norm is at most one by pointwise kernel domination by the unmarked transfer. Replace $g_X$ in the Gram argument by the vectors with entries
$$
       z(T)^{-1/2}e^{-(T-2w-t_D)E_i/2-t_DE_j/2}(A_X)_{ij}.
$$
Their Gram entries are precisely the periodic reflected pairings at gap $t_D$. The sum of their squared lengths has the Jensen bound (3). The upper bound one, the variation bound under a spatial translation, and (5) all hold directly on the ring. The latter uses exactly the same spatial rows, now with one group of marks displaced in time. Dropping $i\notin I$ costs $o(1)$ per tuple by the row norm of $A_X$ and (8) with $a'$ larger than $2w+t_D$. For $i\in I$, dropping $E_j>\sigma$ costs at most $e^{-t_D(\sigma-d)}$ times the squared norm at gap zero, at most $e^{-t_D(\sigma-d)}$. Use a larger $K$ for the momentum difference if necessary to absorb these errors. Thus rank at least $c L^{rk}$ remains.

There are at most $O(L^{b_0+3})$ ordered pairs of momenta in the retained coordinates, since each incoming momentum allows only $O_K(L^3)$ differences. By (7) both indices at any given momentum have multiplicity at most $C N_{\rm sc}(u)$, summing over the eight electric characters. Counting coordinates proves (9). In particular with (8) for arbitrarily small $d$ and a common exponent $b_0$, a gapless signed local signal again requires growth faster than every power. The incoming hypothesis (8) is open, even with $T=L$. Without it, (5) cannot eliminate contributions from high incoming energies.

## 7. A limitation of the growth obstruction

For comparison, in the free transverse photon Fock space corresponding to the oscillator factors in [the Maxwell calculation, (8)](WILSON_MAXWELL_OBSTRUCTION.md#4-fixed-physical-sizes-and-the-continuum-trace), the neutral scalar count at fixed $u>0$ can already grow at least as $\exp(c_u L^{3/4})$. Take integer wave vectors $0<|n|\le R$ on the cube, grouped by the signed permutation group. There are at least $cR^3$ orbits, each of size at most 48. For each orbit form the sum of pair creation operators at $n,-n$, contracted over a common real orthonormal transverse basis for the two signs and summed over the orbit. The contraction is basis independent and the orbit sum is cubic invariant. It has momentum zero, leaves the global fluxes at zero and adds energy $4\pi |n|/L$. Products choosing any subset of the orbits give nonzero orthogonal vectors on the vacuum because the occupation totals on the disjoint orbits distinguish the subsets. All have energy at most $C R^4/L$. Take $R=\lfloor c'_u L^{1/4}\rfloor$ with $c'_u$ small. This example is an oscillator comparison without the nonabelian Wilson dynamics.

This argument supplies neither the neutral scalar count bound nor a proof that the periodic and stationary reconstructions agree. The suppression of high total momenta by smoothing and the spatial estimates for separated readings do not exclude a dense family of actual low neutral levels.
