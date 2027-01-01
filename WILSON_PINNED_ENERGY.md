# Centering the full pinned Wilson energy on small-curvature outputs

27 December 2026 · Proof for review · [Block estimates](WILSON_BLOCK_BURN_IN.md) · [Relaxation theorem](WILSON_PINNED_RELAXATION.md) · [Earlier comparison at identity](WILSON_NORMALIZED_INTEGRAL.md#2-uniform-classical-comparison-on-the-identity-chart)

## 1. Model and conclusion

The question is whether conditioning on the output can actually give a well-mixing fine field, allowing **all** integrated links in the compact group. We prove estimates on a restricted set of outputs. They apply also to outputs with nontrivial flat holonomy. Their constants allow a small multiple of $\log b$ blocking steps.

On a periodic four-dimensional lattice use $SU(2)$ unit quaternions and probability Haar. Start at level 0 with $bS_W$, $S_W=\sum_f(1-\operatorname{Re} U_f)$. Use $J\ge1$ scale-two steps with $N=2^J$, and final lattice $\Lambda$. At each outgoing link $h$ use the [79 transverse paths](WILSON_FIRST_STEP_FLUX.md#1-result-and-interpretation), with mean $M_h$, $t_h=|M_h|$, $D(t)=\sqrt{c+(1-c)t^2}$, $c=1/401$, $r(t)=t/D(t)$. Let $Q_h$ be the observed link and $\alpha$ either of the two flat precisions in that calculation. The classical price and the probability density at a pin are respectively
$$
 p_h=\alpha\,\frac{t_h-Q_h\cdot M_h}{D(t_h)},\qquad
 k_b(Q_h\mid M_h)=\frac{e^{-b p_h}}{w(b\alpha r(t_h))},\qquad
 w(s)=\int_{S^3}e^{-s(1-q_0)}\,dq .
$$
The density at $M_h=0$ is one. The same $b$ is used at all pins. Let $U$ stand for **all** integrated fields below the prescribed $V=U^J$. Define $H=S_W+\sum_h p_h$. Set
$$
  \delta(V)=\max_f|1-V_f|,\quad
  \chi_b(t)=w(b\alpha)/w(b\alpha r(t)).
$$
The posterior in the simultaneous tree section is proportional to
$$
                       e^{-bH(U,V)}\prod_h\chi_b(t_h(U))\,dU .       \tag{1}
$$
All results below also work for positive level weights in a fixed compact subinterval of $(0,\infty)$ multiplying $b$, including in the normalizers. In that case include the same weights in $H$.

Use $P$ for a positive upper bound $C N^k$, enlarged by a fixed number of sums, products and powers as necessary. No $P$ depends on the periods or on $b$. A lower bound $P^{-1}$ can decrease correspondingly. Distances between final cells are periodic maximum distances. A free link is assigned to the cell containing its starting point with floor projection in the cover. Every interaction has range at most an absolute $R$ in these units. There are polynomially many variables or interactions per final cell.

**Claim.** If $\delta(V)\le P^{-1}$ there is a stationary field $U_*(V)$, unique as an absolute minimizer on the simultaneous tree section. For every configuration in the section, set
$$
 Y_x(U)=\sum_{e\text{ free in }x}|U_e-U_{*,e}|^2 .
$$
Then
$$
 P^{-1}\sum_xY_x\le H(U,V)-H(U_*,V)\le P\sum_xY_x.                    \tag{2}
$$
On a product of log-coordinate cubes of side $2/P$ about $U_*$, the Hessian of $H$ is between $P^{-1}I$ and $PI$. The minimizer and all fixed-order derivatives are exponentially local with polynomial constants. For example the first derivative with respect to link $v$ has norm at most $P\exp(-d(e,v)/P)$ at $e$.

The stronger depth-independent [classical minimum theorem](WILSON_ISOTROPIC_MINIMUM.md) uses a different measure of roughness. Here the two-sided inequality for **all free coordinates** is used to analyze actual thermal updates. In particular the estimates need no assertion of global convexity.

## 2. Reference and local comparison

At each level below the last use 15 tree links in each binary cell rooted at the even corner. Fix them to one starting on the coarsest integrated level, acting also on the finer copies of its vertices. The internal vertex rotations at the finest mesh, fixed at final vertices, are the gauge group for this operation. Haar disintegrates into product Haar on those rotations and on the remaining free links. One way to see this is to expose the tree links and change successive group variables along the rooted trees, making every other incident change by left and right multiplication. At a step the rotations at the newly fixed vertices preserve the coarser fields. There are $49(N^4-1)/15$ free links per final site.

Use the reference $\bar U$ obtained by copying the final field to finer links which cross the corresponding final face of a cell and putting one on the other links. Equivalently lift one level at a time, assigning 1 to the first half and the observed link to the second half, independently of the transverse bits within a binary cell. It obeys every tree constraint. On a fixed bounded box of final cells **on the lattice cover**, the final links in that box can be made $O(\delta(V))$ from identity. Use ordered coordinate paths to a corner, filling each discrepancy with a bounded number of elementary squares, and extend the gauge by a constant within each final cell to every finer level. The section is preserved, and all reference links in the box become $O(\delta(V))$ from identity. This is a local comparison of functions of the lifted variables. It requires no global gauge or injectivity of the projected box.

Here is a local estimate at trivial output. For each fine link in the section there is a list of original Wilson or pin prices based in an absolute-radius box of final cells such that its squared chord from identity is at most $P$ times the sum of the list. The list includes multiplicities. To verify this, let $d_l$ be the collection of face chords of level $l$, $a_l$ its link chords and $u_{l+1}$ the square roots of the new pin prices. With $\mathcal N$ denoting a sum over a bounded neighborhood in the corresponding pair of lattices,
$$
 d_{l+1}\le C\mathcal N(d_l+u_{l+1}),\qquad
 a_l\le C\mathcal N(d_l+u_{l+1}+a_{l+1}),\qquad a_J=0 .               \tag{3}
$$
A path differs from the straight double by at most a bounded sum of face chords, by filling its detour with squares and using unitary multiplication. If the local face sum is small, $t\ge1/2$, and the pin controls the chord between its observation and the projected mean. The difference between that mean and the double is controlled by twice the original detour bound. If the face sum is larger, it already controls any chord with a constant, even if $t=0$. Four straight doubles bound four elementary faces. A free interior link closes along tree paths, and a crossing link closes with two such paths and the reverse straight double. This proves (3).

Going up with faces and down with links costs at most $C^{2J+2}$ terms and coefficients, hence only a polynomial including the final squaring. The distances in final units sum a geometric series of level spacings during each pass. This is why a fixed bounded cover box suffices in the preceding paragraph. Short periods merely identify entries with multiplicity. The remaining arguments use this local version of (3).

## 3. Subtracting linear terms before summation

Consider any center $Z$ in the section at maximum chord $\eta$ from $\bar U$. Write $U_e=\exp(\xi_e)Z_e$ with $|\xi_e|\le\pi$, choosing a logarithm arbitrarily at an antipode. Tree links have zero displacement. Each local price $h$ contributes its centered term
$$
 R_h=h(U,V)-h(Z,V)-\mathrm dh(Z,V)[\xi] .
$$
The derivative is in free links at fixed output. We claim that for $\eta+\delta(V)$ sufficiently small inverse polynomial,
$$
          P^{-1}\sum_e|\xi_e|^2
                    \le\sum_h R_h\le P\sum_e|\xi_e|^2 .              \tag{4}
$$
Here $h$ ranges over all original terms, including Wilson faces.

Fix the local frame of §2 for all terms in one comparison list. Let $\xi'$ be the rotated left tangents in that frame and $h^0$ the corresponding price evaluated on the links $\exp\xi'$ at trivial output. It is nonnegative. With $I_h$ the stencil of the price,
$$
      |R_h-h^0|\le C(\delta(V)+\eta)\sum_{e\in I_h}|\xi_e|^2 .         \tag{5}
$$
For displacements below a small absolute radius this is Taylor's formula with the value and linear term subtracted at both backgrounds. Second derivatives differ by at most $C(\delta+\eta)$ by smoothness in the small chart. For a larger displacement on the stencil the sum of squares pays a fixed positive constant. The prices are globally Lipschitz since $c>0$, including at $M=0$. The gradient at the center is $O(\delta+\eta)$ in this frame. This proves (5) also there. Each statement is on a bounded stencil, with repeated variables allowed.

For each free link apply the local comparison to the configuration $\exp\xi'$ in the chosen lift of its neighborhood, at trivial output. Use $|\xi|\le(\pi/2)|1-\exp\xi|$. Estimate (5) then bounds $|\xi_e|^2$ by $P$ times the sum of **positive parts** $(R_h)_+$ on its list plus a polynomial times $(\delta+\eta)$ times the sum of nearby squares. The $R_h$ themselves and the squared norms do not depend on the chosen frame. The lists have polynomial overlap by the range and count in §2. Moreover (5) bounds the sum of negative parts by $P(\delta+\eta)\sum|\xi_e|^2$. Sum and absorb, choosing the inverse polynomial for $\eta+\delta$ last. This proves the lower bound in (4). The upper bound is immediate from bounded local second derivatives for small displacements and boundedness for the others.

## 4. Solving for the center

Taking infinitesimal displacements in (4) at $\bar U$ bounds its Hessian $H_0$ above and below by polynomial and reciprocal-polynomial multiples of identity. Use left exponential coordinates at $\bar U$ in this paragraph. The gradient there has maximum norm $O(P\delta)$ by the local frame comparison. The inverse Hessian has an exponential row bound with polynomial constants. Indeed if $H_0\le D I$ with $D$ polynomial, the series $D^{-1}\sum_{j\ge0}(I-H_0/D)^j$ has geometric norm ratio at most $1-P^{-1}$, and a term cannot reach beyond $jR$. Summing over lattice shells and the free variables in each cell costs another polynomial, also with a small reciprocal-polynomial exponential weight.

The iteration $z\mapsto z-H_0^{-1}\nabla H(z)$ now contracts in maximum norm on a sufficiently small inverse-polynomial cube. The Hessian difference has row norm at most $P\|z\|_\infty$ by finite range and bounded derivatives. The first step is at most $P\delta$. By further reducing the allowed curvature, the cube maps into itself. Its fixed point gives $U_*$ within $P\delta$ of the reference, so (4) applies at $U_*$ with the summed linear term zero. This proves (2) and uniqueness. The Hessian remains positive on a smaller inverse-polynomial log cube based at $U_*$ by the same derivative estimate. Differentiating the stationary equation at that center gives the inverse-Hessian bound on the first derivative. Each further fixed derivative uses fixed-order local vertices and the same inverse, contracted on a connected tree of bounded size. A smaller exponential weight on the diameter leaves polynomially summable tails. This proves the remaining locality assertion.

The proof is for the exact finite-range stack at the prescribed strengths, with neither a cutoff on the integrated group nor a bound on total output energy. Requiring *every* output face to be small is still a strong restriction in large volume.

