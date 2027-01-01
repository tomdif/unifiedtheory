# Arbitrary observations of a growing set of Wilson links

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Variance bounds for rare readings](WILSON_SCATTERED_LINKS.md) · [Direct mean estimate](WILSON_MEAN_DIRECT.md) · [Box comparison](WILSON_QUANTITATIVE_COVARIANCE.md#2-an-independent-gaussian-part-in-each-box) · [Checks](scripts/wilson_sparse_links.py) · [Record](data/wilson_sparse_links.json)

On the ordinary periodic four-dimensional $SU(2)$ lattice, the **joint law of the link matrices themselves** becomes insensitive to the distant exterior for sparse growing sets. This includes arbitrary discontinuous functions of small Wilson loops, joint traces and their products. The argument uses only the leading mean, local gauge invariance and elementary box integrals. The [direct estimate](WILSON_MEAN_DIRECT.md) supplies this mean without a pressure bound, a prescribed recursion or a transfer hypothesis.

## 1. Estimate

Use Haar probability and the action $\sum_f X_f$ with $X_f=b(1-\frac12\operatorname{Tr} U_f)$. Write $V=n^4$. Let $b$ and $L$ be sufficiently large, $L$ integral, and suppose
$$
 L^{29}\le b,\qquad L^2\le n,\qquad
     V^{-1}\mathbb E\sum_f X_f\le \tfrac92+C_0/L.                 \tag{1}
$$
For instance $n\ge b$ and $L\le\lfloor(b/2)^{1/29}\rfloor$ suffice by [the direct argument (13)](WILSON_MEAN_DIRECT.md). The simpler estimate (3) there suffices if we divide this upper limit on $L$ by $\log b$. For a deterministic nonempty set $S$ of $m$ positive edges write $U_S$ for the entire record. Suppose component $i$ of its vertex-edge graph has $m_i$ edges and fits in a translated coordinate cube of side $s_i$ in lattice ticks. Take $s_i$ minimal, so $s_i\le m_i$ by lifting a spanning tree when $m_i<n$ and using the whole period otherwise. Put
$$
                      P_S=\sum_i m_i(1+s_i)^2 .
$$
Let $\mathcal E$ be any information from links at minimum vertex sup distance at least $4L$ from $S$. In total variation with tests of modulus at most one,
$$
 \boxed{\displaystyle
    \mathbb E\|\mathcal L(U_S\mid\mathcal E)-\mathcal L(U_S)\|_{\rm TV}
                          \le C\sqrt{P_S/L}.}                     \tag{2}
$$
The constant depends only on $C_0$. In particular $m=o(L^{1/3})$ suffices anywhere. With uniformly bounded component diameters, $m=o(L)$ suffices. On a four-dimensional cube of side $a$ **in ticks** the full observation is allowed when $a=o(L^{1/6})$. The result is averaged over the exterior.

## 2. Choosing one packing

We need only treat $P_S\le c L$ with a sufficiently small numerical $c$, since two is always an upper bound. Use all translations of the [box packings](WILSON_DIRICHLET_VARIANCE.md#2-boxes-and-the-boundary-condition) of side $L$. Call a translation suitable if every endpoint of every measured edge is strictly interior to a box. An adjacent pair of such endpoints lies in the same box. Each vertex has probability $O(1/L+L/n)$ to be missed, so at least half the translations are suitable. On them each measured component lies in a box with its whole coordinate hull strictly interior. This hull is the same after lifting for every suitable translation, up to period vectors, since $L\ll n$.

We recall exactly what is needed from [the conditional construction](WILSON_QUANTITATIVE_COVARIANCE.md#2-an-independent-gaussian-part-in-each-box). Freeze the noninterior links. Each box $j$ has conditional success probability $\alpha_j$, with $\mathbb E(1-\alpha_j)\le C/L$. On success in the combined tree gauge its links are $\exp(x_e/\sqrt b)$ with imaginary quaternion coordinates, zero on the tree, and
$$
                    d x=z_j+r_j .
$$
Here $d$ is the additive curl, $z_j$ a standard normal on the three-color Dirichlet curl range restricted to $\|z_j\|\le 2L^{5/2}$, and $r_j$ the frozen perpendicular shift of norm at most $2L^{5/2}$. On inadmissible boundaries put $r_j=0$, $\alpha_j=0$. Different boxes are conditionally independent. By [the chart bounds](WILSON_SCALAR_SATURATION.md#7-a-quantitative-version-for-growing-boxes), $x$ is affine in $z_j$ on this ball, $\max_e |x_e|\le C L^{9/2}$ and its linear part satisfies
$$
                 \max_e |D x_e[v]|\le C L^2\|v\|.                 \tag{3}
$$
Indeed the variation has zero tree values and curl $v$. These statements concern the conditional mixture, so the distribution of $z_j$ given success is exactly the truncated normal.

For each packing we have
$$
       \mathbb E\sum_j \alpha_j\sum_{f\ {\rm variable\ in}\ j}
                         |r_j(f)|^2\le CV/L.                      \tag{4}
$$
To see the required input, sum the successful quadratic energies. Their expected centered Gaussian part contributes at least $\tfrac32\sum_j(3L+1)(L-1)^3-CV/L=\tfrac92 V-O(V/L)$ by the rank count and the omitted probabilities. The cross term vanishes by orthogonality, also when summing only variable faces. The chart error is at most $C/L$ per box. The remaining shift energy is bounded by (1) and nonnegativity, proving (4). This is the argument of (7) in the box comparison. It uses no second derivative of pressure.

For a fixed face $f$ average the expectation of $\alpha_j|r_j(f)|^2$ over translations, setting the value to zero unless it is a variable face of box $j$. By translation covariance and (4) the result is at most $C/L$. Conditioning the translation to be suitable costs a factor at most two.

## 3. Cycle coordinates and the boundary shift

In each used box let $H$ have real orthonormal rows spanning the cycle space of its measured graph, the kernel of the vertex-edge incidence matrix. Extend by zero on all other links. Use the same notation after tensoring with the three-dimensional identity. A forest has zero rows. For a field $x$, $Hx$ depends only on $dx$, since any field with zero curl on the box is a gradient. On success write
$$
                  Hx=B_j z_j+a_j .
$$
Here $B_j$ is deterministic, and $a_j$ is the value for curl $r_j$. For any output $v$ define $T_j v=dH^\mathsf T v$, where the edge field is supported strictly inside the box. This belongs to the Dirichlet curl range, and
$$
                  B_j T_j=I,\qquad \|T_j\|_{\rm op}\le 4 .         \tag{5}
$$
The first equality follows by using $H^\mathsf T v$ as a primitive. For the second, extend the interior edge field by zero and use the Fourier curl $z\wedge$ with $\|z\|^2=\sum_i |e^{ip_i}-1|^2\le16$, or use any fixed incidence bound.

To bound $a_j$, take the canonical coordinate paths from the lower corner of each component hull to its vertices. For each positive measured edge in component $i$, the path to its tail followed by the edge differs from the path to its head by at most $4s_i$ adjacent swaps. Subtract the gradient of the path integrals from the primitive of $r_j$. Each remaining edge value is a signed sum of $r_j$ on these at most $4s_i$ deterministic faces, all variable in the same box. By Cauchy–Schwarz, the translation bound after (4) and $\|H\|_{\rm op}\le1$,
$$
        \mathbb E_{\rm suitable}\mathbb E\sum_{j\ {\rm used}}
                        \alpha_j |a_j|^2\le C P_S/L.              \tag{6}
$$
Fix a suitable translation with this estimate, removing the outer average. The union bound on failures is at most $Cm/L$ in expectation for every such translation.

Freeze only the complement of the used interiors from now on. This still includes $\mathcal E$. The box measures, $\alpha_j$ and $a_j$ have the same conditional formulas because only the boundary data matter.

## 4. Exact group products in total variation

A small error in a loop matrix need not be a small error for a discontinuous test. We therefore change variables **before** testing.

On the measured graph choose a fixed spanning forest and gauge the forest links to identity by transports from each component root. Write $\tilde x_e$ for the principal scaled logarithms on the remaining edges in this gauge, with zero on the forest. The vector $H\tilde x$ determines all these logarithms. Indeed restriction of $H$ to fields vanishing on the forest is a square isomorphism, since a gradient vanishing on the forest vanishes throughout each component. Its inverse need have no uniform norm bound. Recover a representative by inverting and exponentiating. Apply independent Haar gauge rotations at the measured vertices to obtain a probability kernel from cycle coordinates to the raw measured links. This last randomization recovers the exact law after averaging over all mixture outcomes, including failures for which one can simply use the sampled links and randomize. The conditional measure given frozen links is invariant under every such rotation since all these vertices are strictly interior. Both box tree gauging and measured tree gauging change the measured links only inside their gauge orbit.

Fix a successful box and write $m_j'$ for the number of measured edges there. Each nonforest canonical link is a product along a closed walk of at most $2m_j'+1$ factors. On the Gaussian ball consider
$$
           F_j(z)=H\tilde x=B_j z+a_j+e_j(z).
$$
The linear part of the logarithm of each product is the sum along the walk, which differs from $x$ by a gradient. If $m_j'\le L$, the sum of the norms of the unscaled logarithms along each walk is $O(m_j'L^{9/2}/\sqrt b)=o(1)$. Taylor expansion and (3) give
$$
 \sup\|e_j\|\le C(m_j')^{5/2}L^9/\sqrt b,\qquad
 \sup\|D e_j\|_{\rm op}\le C(m_j')^{5/2}L^{13/2}/\sqrt b.         \tag{7}
$$
For details, on this neighborhood all first and second partial derivatives of the unscaled log product with respect to any one or two unscaled inputs are bounded by an absolute constant. Multiplication by other unit quaternions is isometric and the logarithm has bounded derivatives near identity. Taylor's integral formula thus bounds a remainder by the squared sum of input norms, and its directional derivative by that sum times the sum of variation norms. Repeated factors count with multiplicity. Restore $\sqrt b$, sum squares over at most $m_j'$ outputs and project by $H$.

On the ball apply $z\mapsto z'=z+T_j e_j(z)$. Indeed $F_j(z)=B_j z'+a_j$. By (5) and (7) this is injective with derivative within $C(m_j')^{5/2}L^{-8}$ of the identity in operator norm. Its log Jacobian is at most $C m_j'$ times that error in absolute value, since the derivative perturbation has rank at most $3m_j'$. The change of Gaussian exponent is at most $C(m_j')^{5/2}L^{-3}$ using $\|z\|\le2L^{5/2}$ and $\sqrt b\ge L^{29/2}$. Thus the law of $z'$ is within
$$
               C(m_j')^{5/2} L^{-3}+C e^{-cL^5}
$$
of the full standard Gaussian in total variation. To justify the boundary of the ball, on the image the density ratio is between the exponentials of plus and minus this error up to enlarging $C$, by change of variables and the exponentially small Gaussian truncation. Its integral is one, so the missing Gaussian mass outside the image has the same bound. A forest needs no such change. Summing over boxes costs $O(m^{5/2}L^{-3})=O(L^{-1/2})$.

## 5. Comparing with a fixed law

Take independent full standard normals $z_j$ on the used Dirichlet ranges. The product law of $B_j z_j$ followed by the orbit kernel of §4 is a deterministic reference law for this packing. The cost of translating the Gaussian outputs by $a_j$ is at most $C(\sum_j |a_j|^2)^{1/2}$ by (5). Indeed translate the independent inputs by $T_j a_j$ and integrate the absolute Gaussian directional derivative.

For fixed frozen data, compare first on joint success. The conditional joint success probability is $\alpha=\prod_j\alpha_j$. After weighting by $\alpha$, the expected translation cost is at most
$$
 C\left(\mathbb E\sum_j\alpha_j |a_j|^2\right)^{1/2}\le C\sqrt{P_S/L}
$$
by (6) and $\alpha\le\alpha_j$. Add the errors of §4 and twice the expected failure probability. Both are bounded by $C\sqrt{P_S/L}$ since $1\le m\le P_S\le L$. Passing down to $\mathcal E$ by convexity and comparing the marginal with the same fixed law proves (2).

For a slab of width $r$ with $n-2r\ge16L$ and tick energy $0\le\theta\le1/(8L)$, any function of $U_S$ bounded by one, centered to give $F$, satisfies
$$
                     \nu_F(E\le\theta)\le C\sqrt{P_S/L}.
$$
Use the ordinary Wilson [reflected heat pairing](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference) at gap $8L$ as in [the growing rank estimate](WILSON_GROWING_RANK.md#4-low-energies-and-rare-events). With the extra trace assumptions of [Rare observations](WILSON_RARE_BAND.md), the stationary conclusion there also holds for every unit-variance function on thin slabs when $P_S=o(L)$. The estimate leaves open arbitrary observations of full spatial cuts and paths of fixed positive physical length during refinement.

## 6. Fixed windows without any pressure assumption

On the ordinary cube with $b\to\infty$ and $n\ge b$, finitely many windows of fixed size at mutually diverging lattice distances have the following weak limit. Transport each face loop to a common vertex in its own window by fixed local paths. In appropriate local frames the vectors $\sqrt b\,\operatorname{Im}U_f$ converge jointly to three independent copies of the infinite-lattice Gaussian curl field, independently across windows. Reversing a loop changes the corresponding sign. In particular all rotation-invariant functions continuous in these vectors converge in distribution, including their inner products.

Here are details avoiding any prescription for $b$. Take $L\to\infty$ satisfying (1) and much smaller than the mutual distances. Include all window paths in the measured sets. Take a uniformly translated packing. Except with probability $O(1/L)$ all windows lie strictly inside boxes and those boxes succeed. By (4), for each of the finitely many used faces the perpendicular shift on success has mean square $O(1/L)$, setting it to zero elsewhere. Couple the unrestricted box Gaussian to three independent projected Gaussian face vectors $P\xi_c$ by adding independent Gaussian coordinates on $P-Q$, where $P$ is the full curl projection and $Q$ the sum of the Dirichlet projections. The expected added square per fixed face is $O(1/L)$ after translation averaging because $\operatorname{rank}(P-Q)=O(V/L)$. This coupling can start with unrestricted Gaussians, using the radial success rule of [the box argument](WILSON_QUANTITATIVE_COVARIANCE.md#2-an-independent-gaussian-part-in-each-box). Success is only needed in the finitely many used boxes.

By [the chart estimate (8)](WILSON_SCALAR_SATURATION.md#7-a-quantitative-version-for-growing-boxes) the scaled imaginary face components in the box frame differ from $dx$ by $o(1)$ on success. Each fixed path in this frame is $o(1)$ from identity by (3) and the size bound on $x$. Transport therefore makes an error tending to zero in probability since the scaled face components are tight. Gauge changes back from the box frame rotate all transported components at a given root together. One may use independent Haar rotations at the distinct roots to restore the original law, which is invariant under these rotations.

The finite Gaussian projection kernel at fixed offsets converges by Riemann sums of its bounded multiplier with a single possible discontinuity. Cross-window entries tend to zero by the deterministic Fourier estimate [in (9)](WILSON_QUANTITATIVE_COVARIANCE.md#3-comparing-fourier-modes-away-from-the-corners), whose proof concerns the Gaussian multiplier alone. Hence the limit is independent across windows and invariant under separate root rotations. The real parts of the unscaled plaquettes tend to one and $X_f$ converges jointly to half the squared length of the limiting vector, by the same chart estimate. This proves the claimed weak convergence. It also supplies the two-window input in [the Boolean argument](WILSON_GROWING_TESTS.md#2-randomizing-one-bit-while-fixing-its-neighbors).
