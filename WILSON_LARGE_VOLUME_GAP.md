# A reflected comparison for arbitrarily large periodic Wilson cubes

Research draft · [Progress and scope](WILSON_MASS_GAP_PROGRESS.md) · [Lower bound](WILSON_ADAPTIVE_CHART.md) · [Finite tests](scripts/wilson_large_volume.py)

## 1. Bound and assumptions

Let $P=T/\lambda_0$ be the ordinary isotropic four-dimensional SU(2) Wilson transfer on the periodic spatial cube of even side $N$, $V=N^3$. Use the kinetic normalization, half endpoint magnetic weights and full vertex projection of [the companion periodic comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/periodic.md). All electric sectors are retained. Write $q$ for the largest nonvacuum eigenvalue of $P$. Put
$$
 \ell=\log(2+b),\qquad R=m=\lfloor\sqrt b/\ell^{40}\rfloor .
$$
For sufficiently large $b$ the proposed estimate is
$$
 \boxed{\qquad -\log(1-q)\le\widetilde O(V/\sqrt b),\qquad
                        N\ge 2R .\qquad}                         \tag{1}
$$
Constants and logarithmic powers are independent of $N$, which has **no upper cutoff**. The original [periodic proof](../yang_mills_mass_gap/circle/plaquette_gap_20261211/periodic.md) gives $\widetilde O(V b^{-1/4})$ for $N\ge C_0\sqrt b$. A separate, stronger [companion argument GBR235](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/fifth_gap.md) gives $\widetilde O(V/b^2)$ for $N\ge C_0 b$ with its higher-order analytic inputs. All three losses are extensive. Even with the improvement, (1) is far too weak to provide a continuum gap on the exponentially growing cubes.

We use the [companion rectangle estimate (R1)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/rectangles.md), its gauge interpolation and trace-power argument, the linear Gaussian identities in the companion periodic comparison, and the analytic estimates in the linked local notes. This is a conditional research argument. The full operator comparisons still require independent verification.

The old upper comparison deleted spatial faces crossing a partition. Their log cost over $m$ ticks was of order $mV/R$ up to logs. Instead integrate the boundaries by the Hilbert–Schmidt inequality in each spatial direction. This gives a product of small **periodic** tori with reflected endpoints. Their bulk determinants have a substantially smaller discrepancy than those of open boxes. Averaging the location of the partitions also controls the endpoint loss using just a global fourth moment.

## 2. Good cuts and slabs

In each spatial direction partition the cycle into $J=\lfloor N/R\rfloor\ge2$ intervals with consecutive integer lengths between $R$ and $2R$ **in edges**. The resulting cells $Q$ are closed, with shared boundary vertices. Write $v_Q$ for the product of the three edge lengths, so $\sum_Q v_Q=V$. Take all translations $\theta$ of this fixed partition with uniform probability. Declare a cell irregular if a coordinate rectangle in its product with the closed slab $[0,m]$ violates
$$
                  |1-U_{\rm rect}|\le C\ell\sqrt{wd/b}.
$$
Use the analogous definition on a single cut. These cells fit the cutoff of (R1). They can be colored in at most $3^3$ colors so that cells of one color are vertex-disjoint, also across seams. Each has only polynomially many possible witnesses in $b$. The arguments in (R5)–(R7) work with this smaller $R$. In detail, take $j_0=\lceil J^3 b^{-6}\rceil$. A prescribed set of $h$ bad cells has probability at most $b^{-Ah}$ for any fixed $A$ after increasing the mark constant, by taking the largest disjoint color and summing its witnesses. On consecutive slabs select alternating times as well. The union over choices costs at most $(e b^6)^{j_0}$ per slab. Taking arbitrarily large even trace powers therefore bounds the normalized kernel with at least $j_0$ bad cells for a fixed translate by $b^{-10}$ in operator norm.

Call a path retained when **at least half** of the translations have fewer than $j_0$ bad cells. Write $G$ for $P^m$ with this restriction. Its complement kernel is bounded pointwise by twice the translation average of the excluded kernels. Nonnegative kernel domination therefore gives $\|P^m-G\|\le 2 b^{-10}$. This avoids a union bound with an $N^3$ cost.

For single cuts use one fixed partition and the same threshold. Its regular set $\mathcal A$ has missing squared mass at most $2b^{-10}$ for each unit eigenvector of ratio at least $1/2$ by (R6). Choose a periodic endpoint gauge there with scaled logs $u$ satisfying
$$
                             \sum_e |u_e|^4\le\widetilde O(V).      \tag{2}
$$
Indeed the random initial seeds of (R7) give expected scaled fourth powers $O(b^2R^{-4}\log(2R))$ per regular edge. On cells failing the marks there are $O(V b^{-6})$ incidences, each charged at most $\pi^4 b^2$. At least two intervals in each direction ensure distinct corner seeds. The constants here may use larger log powers than in (R7). One can select a measurable gauge from a countable dense family using continuity of the fourth-power sum.

For such cuts use
$$
 f(x)=\mathbf1_{\mathcal A}(x)e^{-(u,L_m u)/2},\qquad
 g=(\lambda_0^{-m}\mathcal B_m)^{1/2}f
$$
with [the earlier definitions of $L_m,\mathcal B_m$](WILSON_GROWING_BOX_GAP.md#2-the-two-time-scales). The [adaptive chart estimate](WILSON_ADAPTIVE_CHART.md) gives $P^m(x,y)\ge e^{-\widetilde O(V/\sqrt b)}g(x)g(y)$.

## 3. The reflected integral

Fix the endpoints, a translate, and an allowed set of fewer than $j_0$ exceptional cells. Impose the regularity indicator on each of the other cells. No constraint is imposed on exceptional cells. For a cell $Q$ of edge lengths $L_i$, double it to the torus $Q^*$ of periods $2L_i$. Reflect the endpoint spatial links evenly in transverse directions, inverting a link whenever its direction reverses. In the doubled integral require all eight copies of each marked cell to satisfy their own indicator. **The free variables in different copies are integrated independently except on their shared planes.** Denote this slab kernel on $Q^*$ by $K_Q^*$, including its own kinetic normalizers. The original integral with these marks, before dividing by $\lambda_0^m$, is at most
$$
                         \prod_Q (K_Q^*)^{1/8}.                    \tag{3}
$$

For one spatial axis fix all free links tangent to each cutting plane, including time links. In each strip integrate the remaining free links with endpoints fixed. Allocate half the price of each face lying on the boundary plane to either strip. Split each kinetic normalizing factor on such a plane the same way. Every face with an edge normal to the plane belongs to just one strip. This expresses the integral as the cyclic trace of a product of $J$ kernels on the plane variables with product Haar measure. They are bounded and Hilbert–Schmidt. For $J\ge2$ the trace is bounded by the product of their Hilbert–Schmidt norms by two-factor Cauchy–Schwarz and the operator norm bound by that norm. The square of a strip norm is its integral with a reflected copy with both planes identified. Reversing normal links preserves Haar and the unoriented Wilson price. The split plane shares reassemble exactly. Apply this argument in the second and third spatial directions to each doubled integral. The mark in each already reflected copy lies in one closed strip at each step. This proves (3) including cells of unequal width.

## 4. Each small torus

A regular cell admits a slab gauge with link logs bounded by $C\ell^2/\sqrt b$ by (R5) and its open interpolation. The eight fields in $Q^*$ need not agree under folding. To construct a gauge on their union, split every rectangle at the mirror planes into a bounded number of rectangles contained in single copies. All chords obey the same bound with a larger constant by the triangle inequality, cancellation of common edges and Cauchy–Schwarz on the areas. Thus the periodic slab construction applies with a constant reference. At time zero its straight windings at the base corner are all identity because the **prescribed endpoints** were reflected. The reference is therefore the identity with no seam signs. At the top the straight windings are identity too. Use the same relative interpolation as [the periodic tube argument](WILSON_PERIODIC_SLAB.md#2-a-periodic-tube-for-the-upper-bound) with the two time seeds joined by their vertical transport. All lengths are comparable to $R$, so dyadic interpolation works directly on the rectangular slab. No equality of reflected interior links is required.

Let $u^*,v^*$ be the doubled logs of the two fixed endpoint representatives from (2). At an inverted antipodal link use the negative of the original log. Write $L^*_m,\mathcal B_m^*$ for the small periodic torus products. For a regular cell we claim
$$
 \log K_Q^* \le \log\mathcal B_m^*
       -(u^*,L_m^*u^*)/2-(v^*,L_m^*v^*)/2
       +\widetilde O\!\left(\frac{v_Q+\|u^*\|_4^4+\|v^*\|_4^4}{\sqrt b}\right).
                                                                    \tag{4}
$$
A zero integral satisfies all multiplicative bounds automatically.

Here are the scale and endpoint checks. Use the [divergence gauge estimates](WILSON_DIVERGENCE_GAUGE.md) and [the shell integral and determinant calculation (B)–(H)](WILSON_SHELL_GAP.md#2-the-upper-bound-at-fixed-endpoints) with spatial high cutoff $\ell^{20}/R$ and zero reference. The proofs only require spatial lengths and duration comparable to $R$, $R\ell^{20}/\sqrt b=o(1)$, $R$ dominating fixed powers of $\ell$ and polynomial dimension on the one block. For the orbit argument the projected inverse sums and Fourier row estimates hold on rectangular periods by the same shell counts. The time length in the sine and cosine bases is $m$. The omitted spatial count is $O(\ell^{60})$ and each low coordinate has polynomial radius. The determinant and integrated shell errors are $\widetilde O(v_Q/R)$ in log. In particular the global spatial volume does not occur in any single-block Fourier estimate.

Only the change of endpoint price now involves possibly large links. On the tube let $a$ be the full scaled log at one endpoint, with site gauges $h_i$ satisfying $e^{u^*_{ij}/\sqrt b}=h_i e^{a_{ij}/\sqrt b}h_j^{-1}$. Its omitted low price is at most $\widetilde O(v_Q/R)$. On its equal-end minimizing path $z_t$ with zero time links apply the affine map of [the companion estimate (12)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/periodic.md)
$$
        z_{t,ij}\longmapsto
         \sqrt b\,\operatorname{Im}(h_i h_j^{-1})
                   +\operatorname{Im}(h_i z_{t,ij}h_j^{-1}).
$$
Time differences contract. The spatial gradient part of $z_t$ is constant in time with polylogarithmic sup norm by the periodic gradient projector. The transverse part is harmonic with the same sup bound. On each spatial layer the squared curl discrepancy after a common face rotation is at most $\widetilde O((v_Q+\|u^*\|_4^4)/b)$. Indeed $|h_i-h_j|\le(|u^*_{ij}|+|a_{ij}|)/\sqrt b$. In the constant part of the curl the first differences telescope, leaving $\sqrt b$ times a sum of squared differences. The link-dependent term costs a polylogarithmic multiple of first differences. Correcting the two endpoint layers to the exact $u^*$ has the same squared error by the quadratic remainder of the exponential. These bounds apply even at the antipode. In the cross term use the layer sum (D) of the shell calculation, which is $\widetilde O(\sqrt{v_Q})$ here. The total price error is bounded by
$$
 \widetilde O\!\left(
 \sqrt{v_Q(v_Q+\|u^*\|_4^4)/b}
       +m(v_Q+\|u^*\|_4^4)/b\right).
$$
This gives (4) after both endpoints. Over all cells the doubled fourth powers have bounded multiplicity.

For an exceptional cell drop its magnetic prices and bound its kinetic densities by $z_b^{-1}$ per spatial link using convolution at fixed time connections. The replacement by the right side of (4) costs an additional $O(v_Q(m+\ell)+\|u^*\|^2+\|v^*\|^2)$ since $|\log\mathcal B_m^*|\le C v_Q(m+\ell)$ by the spectral products. The total exceptional log cost is $\widetilde O(mVb^{-6}+Vb^{-3})$ by (2) and Cauchy–Schwarz. There are at most $2^{J^3}$ allowed choices of the exceptional set, an additional $O(V/R^3)$ in log.

## 5. Matching the periodic products

For any spatial rectangular torus with periods $n_i\ge 2R$, volume $v$, the products obey
$$
 \log\mathcal B_m=v\,c_{b,m}+\widetilde O(v/R),                     \tag{5}
$$
with the same $c_{b,m}$ for every such torus. In this statement $m=R$. Let $s^2=\Lambda(p)$, $\omega=2\operatorname{arsinh}(s/2)$. At every spatial momentum the curl singular values are $s,s,0$ per color, also at zero. From the scalar product formula one obtains a term constant in momentum plus
$$
 -3\log\left(\frac{\sinh(m\omega)}{\sinh\omega}\right)
               -\tfrac32\log(\Lambda+m^{-2}) .
$$
Take the continuous value at zero and replace the momentum average by the integral on the three-torus. Away from the central ball of radius $C/R$, the second derivatives of this expression are bounded by $C(m/|p|+1/|p|^2)$, using principal representatives. This follows from $\omega\asymp |p|$, bounded first derivatives and $O(1/|p|)$ second derivatives of $\omega$, and the derivatives of $\log\sinh$. On centered grid cells the linear errors integrate to zero. Summing the Taylor errors over dyadic annuli costs $O((m+1)/R^2)$ per site by three-dimensional integration. Cells near zero have total volume $O(R^{-3})$ and the expression there is $O(\log(2R))$. Periodic cells crossing a coordinate branch away from zero are smooth. This proves (5) uniformly, also when the periods are unequal. Since $|Q^*|=8v_Q$, the eighth powers in (3) in log sum to the global normalization with error $\widetilde O(V/R)$.

## 6. Matching the diagonal prices

For any fixed $u$ put
$$
 E_\theta(u)=
 \left|(u,L_m u)-\tfrac18\sum_Q(u_Q^*,L_{m,Q}^*u_Q^*)\right|.
$$
For a given link there are two reflected copies in its own direction. In each transverse direction an interior vertex has two copies, and a partition vertex has one copy in each of its adjacent cells. Therefore the total squared norm across all reflected inputs is exactly $8\|u\|^2$.

We claim
$$
                  \mathbb E_\theta E_\theta(u)
                        \le C\,\ell^2\|u\|^2/R .                  \tag{6}
$$
Use the dyadic polynomial approximation in [the companion proof, (14)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/periodic.md). The multiplier $L_m(s)=\sinh(\omega)\tanh(m\omega/2)$ is uniformly Lipschitz in $s$ by boundedness of $x\operatorname{sech}^2 x$. After $s^2=C(1-\cos t)$, Fejér means give polynomials of degree $j$ in $s^2$ with error $O(\log(2j)/j)$. Telescope at dyadic degrees up to order $R$. An increment has operator norm $O(\log(2j)/j)$, including the first term. Its range in the link graph is at most $Cj$. Pull the doubled operators back to the original links by the reflection map divided by $\sqrt8$, which is an isometry by the count above. Away from a $Cj$ neighborhood of the cutting planes each reflected row agrees after pullback with the original row, since the local incidence maps transform under reflection with the link orientation signs. The difference is self-adjoint, hence supported on the neighborhood in **both** indices. Its quadratic form is bounded by the operator norm times the squared mass in that neighborhood. The chance any fixed link is in the neighborhood is $O(\min(1,j/R))$ under the translation. Sum the expectations and use the uniform last remainder. This proves (6) without requiring a uniform sup norm of $u$.

At fixed good endpoints, at least three quarters of the translations have combined error $E_\theta(u)+E_\theta(v)\le\widetilde O(V/R)$ by (2), (6) and Markov's inequality. For a retained path at least one quarter of the translations satisfy this requirement and the exceptional count simultaneously. Bound its indicator by four times the average over those translations. Apply (3)–(5) to the resulting integrals. This yields
$$
            G(x,y)\le g(x)g(y)\exp[\widetilde O(V/\sqrt b)]
                      \quad(x,y\in\mathcal A).                   \tag{7}
$$
The spectral argument only uses this upper bound at good endpoints.

## 7. Consequences

The [restricted Dirichlet calculation](WILSON_GROWING_BOX_GAP.md#8-extracting-the-gap) applies with both durations equal to $m$ and the additional factor two on the discarded operator. For a common log loss $A=\widetilde O(V/\sqrt b)$ the lower estimate gives $\|g\|^2\le e^A$. In the slow branch $q^m\ge0.9$, (7) and the missing-mass bounds supply a set carrying at least $0.99$ of each of the first two squared eigenfunctions on which the vacuum is bounded by $2e^{3A/2}g$. The restricted Dirichlet form gives $m(1-q)\ge0.98 e^{-4A}/4$. In the other branch $1-q\ge0.1/m$. Both give (1).

The same proof also gives $\log\operatorname{Tr}P^m\le\widetilde O(V/\sqrt b)$. On the time circle of length $m$ use the two-half rectangle convention in the companion appendix, splitting a full time side at the midpoint. The halves may differ by one tick. Apply (R1) to each witness class to see that the retained paths with good initial cut carry at least half of the trace for large $b$. Integrate (7) on the diagonal and use $\|g\|^2\le e^A$. This consequence needs an even time period, so for this trace assertion choose $m=2\lfloor R/2\rfloor$ in the argument, which changes none of its estimates. Positivity extends it to all longer times.

The [separate torus pressure argument](WILSON_LARGE_VOLUME_THERMAL.md) addresses the thermal trace at shorter times. Neither conclusion gives a nonzero limiting mass on the physical sequence. The remaining log losses scale with the entire spatial volume. The [numerical and exact finite checks](scripts/wilson_large_volume.py) cover the reflection identities, boundary localization, adaptive chart and power accounting. They do not test (R1) or establish the nonlinear integral comparisons.
