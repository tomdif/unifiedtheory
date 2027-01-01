# A local neutral reading on an aligned plane

29 December 2026 (New York) · Proof for review · [Averaged criterion](WILSON_EXCHANGE_STIFFNESS.md) · [Typical data for general odd readings](WILSON_EXCHANGE_OVERLAP.md) · [Finite checks](scripts/wilson_exchange_direction_checks.py)

## 1. Why even the restricted inequality needs averaging

This example concerns a bound on **every conditional field** in the midpoint problem. It gives an obstruction with an invariant difference of two readings made out of short contractible paths. The data used here can have very small probability. The separate [overlap theorem](WILSON_EXCHANGE_OVERLAP.md) gives a typical-data obstruction for the larger, unrestricted odd space.

Use the two-sided bridge with pins at the identity on both ends, spatial cube of even side $L\ge6$ and a crossing strictly inside it with at least one further step on either side. Call its lower and upper fields $X,Y$ in common frames. For two copies condition on their sums as in [the exchange geometry](WILSON_EXCHANGE_DIRECTIONS.md). Consider large $b,L$ with
$$
                  \frac{\log L}{b}\longrightarrow\frac{3\pi^2}{11}.
$$
This relation is a chosen scale for the example. It is not an assertion about the continuum limit. For every such size there is an invariant midpoint reading $|H|\le1$ and there are open sets of pins and sums of positive probability on which
$$
    \operatorname{Var}_{\nu_{I,S}} A_H\ge c_0>0,\qquad
         \int\sum_i|\nabla_{n_i} A_H|^2 d\nu_{I,S}\le C/L^2            \tag{1}
$$
for fixed constants $c_0,C$ once the sizes are large. Here $\nu$ is the conditional angular probability and $A_H=(H(M^{(1)})-H(M^{(2)}))/\sqrt2$. Thus a uniform lower strength of order $b/L$ cannot work.

## 2. Choice of sums and the two-dimensional spin law

Start at boundary values of the sum variables, using continuity from the interior at the end. All lower links are the identity in both copies except the $x$ links from plane zero to plane one. On these links, at transverse sites $u=(y,z)$, put
$$
       X^{(1)}_u=\tfrac12+\tfrac{\sqrt3}2 n_u,\quad
       X^{(2)}_u=\tfrac12-\tfrac{\sqrt3}2 n_u,\qquad n_u\in S^2
          \subset\operatorname{Im}\mathbb H .
$$
This fixes their copy sums and leaves the $n_u$ to integrate. Take the upper links identical in the two copies, with any fixed values. The two kinetic terms joining the lower to the upper field now sum to a constant in $n$. The upper marginal factors are constant as well.

In the lower marginal retain the full spatial weight on that slice, integrating only earlier variables into a function $J(X)$, including the temporal links into the lower field. This convention follows by multiplying the two half weights on the interior slice. Every transverse neighbor pair of active links contributes twice the fundamental inner product $\tfrac14+\tfrac34 n_u\cdot n_v$. The angular density is proportional to
$$
    \exp\left(-\frac K2\sum_{\langle u,v\rangle}|n_u-n_v|^2\right)
       J(X^{(1)}(n)) J(X^{(2)}(n)),\qquad K=3b/2 .                   \tag{2}
$$
Each undirected edge of the two-dimensional torus is counted once. This law is translation invariant and invariant under a common $SO(3)$ rotation of all spins by conjugating the integrated fields and the boundary. Reversal of all spins swaps copies.

## 3. Gaussian domination with the past retained

Here we give the reflection argument explicitly, following the method of [Fröhlich, Simon and Spencer](https://math.caltech.edu/SimonPapers/65.pdf) and [Biskup, §5.2](https://www.math.ucla.edu/~biskup/PDFs/papers/Biskup-Prague-notes.pdf#page=41). The factors $J$ are important since (2) is a marginal of the actual bridge.

For vector shifts $h_u$, let $Z(h)$ replace each difference $n_u-n_v$ in (2) by $n_u-h_u-(n_v-h_v)$. Leave both past factors unchanged. Across a transverse bond reflection, through both opposite seams, the two past factors together have a positive reflected decomposition. Indeed keep the two histories until after the reflection calculation. Fix links normal to the seams and crossing them to identity by vertex gauges on interior time layers. At each layer the seam edges are disjoint, so the fixing has unit mass by Haar invariance. It does not change fixed boundary links since the gauges are trivial at the two end slices. The normal seam links there are already identity. A past plaquette straddling a seam now gives $\exp(b\,A\cdot B)$ for the two reflected parallel links, a positive kernel by its tensor-power expansion. All other past terms occur within halves exchanged by reflection. This also handles the kinetic faces adjacent to the lower slice, whose transverse crossing links at that slice are identity. The same decomposition holds in the two histories separately.

The crossing Gaussian bonds factor into separate positive half weights and the positive kernel $\exp(K(n_u-h_u)\cdot(n_v-h_v))$. Cauchy–Schwarz gives $Z(h)^2\le Z(h^+)Z(h^-)$ with either half of the shifts reflected to fill the other. Choose a maximizing shift modulo constants with the fewest edges of unequal shifts. A maximum exists since the integral tends to zero when the discrete gradient of $h$ becomes unbounded at fixed size. Both reflected choices still maximize. If a crossing edge has unequal shifts, the sum of the two new unequal-edge counts is strictly less than twice the old count. This is impossible. Reflecting in each direction and position shows $Z(h)\le Z(0)$.

Let $\mathcal L$ be the unnormalized positive nearest-neighbor graph Laplacian on the plane. Differentiation in a real direction of the shift gives
$$
   \mathbb E|\langle n,\mathcal L h\rangle|^2
                       \le K^{-1}\langle h,\mathcal L h\rangle .
$$
Use a real orthonormal eigenbasis and sum over three components. For $\bar n=L^{-2}\sum_u n_u$,
$$
 \mathbb E|\bar n|^2\ \ge\ 1-\frac3K G_L,\quad
 G_L=L^{-2}\sum_{(i,j)\ne(0,0)}
     \frac1{4\sin^2(\pi i/L)+4\sin^2(\pi j/L)}
           =\frac{\log L}{2\pi}+O(1).
$$
The sum is over the torus frequencies. On centered representatives the difference from the sum of $1/(4\pi^2(i^2+j^2))$ is bounded by $C/L^2$ per term by the fourth-order error for the squared sine and its quadratic lower bound. Comparing to the integral on unit squares costs a bounded total by the order-three decay of the gradient. Therefore the liminf of the magnetization second moment is at least $1-3\pi/11> .14$.

## 4. A midpoint probe

Use the quarter of the transverse sites with both coordinates even. At each such site choose the positive $yz$ square based at the two ends of the active $x$ link. Make the upper field identity everywhere except on the first link of each such square, using $\mathbf i$ on plane zero and $\mathbf j$ on plane one. The chosen squares in each plane have no common link. In the midpoint the two based square products are
$$
                P=(1+\mathbf i)/2,\qquad Q=(1+\mathbf j)/2 .
$$
The active link midpoint in the respective copies is $m_\pm=a\pm d n_u$ with $a=3/4$ and $d=\sqrt3/4$. Use the average over the chosen sites of the contractible loop reading
$$
                        \operatorname{Re}(P m Q\bar m).
$$
Here $P,Q,m$ are computed from each input field. For reversed edges use quaternion conjugation. The formula is invariant under the vertex gauges and electric flips, bounded by one on the product of unit balls, and has uniformly bounded local derivatives. If global bounds in the ambient coordinates are desired, use a radial cutoff per link equal to one through radius one and zero from radius two on, and divide each word by $2^{10}$. This fixed rescaling only changes the constants in (1).

The difference of the two unscaled readings at $u$ is $ad\,(n_u)_3$ by quaternion multiplication. The second moment of the average of $(n_u)_3$ over the chosen subset is at least $\mathbb E|\bar n|^2/3$. Indeed its average over the four translates is the full average. Use Jensen, translation invariance and common rotation symmetry. Thus the conditional variance of the normalized difference stays positive. The angular gradient energy is bounded by a constant times $L^{-2}$ by the disjoint supports or directly by differentiating the spin average.

Finally the probability integrals and angular energies are continuous at these data for each finite lattice. Use local frames perpendicular to the nonzero sums, so that passive directions carry coefficients tending to zero as the half-sum lengths tend to one. The densities obtained by integrating the past and future are strictly positive continuous functions of their boundary data. Compactness and differentiation of the fixed smooth reading justify the limit. One can therefore replace these boundary data by interior open sets, retaining half the variance lower bound and twice the stated energy upper bound. Positive Wilson densities give those sets positive probability. There is no quantitative lower bound on that probability here.

