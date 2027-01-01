# A sharp floor for plaquette action around a link selected by resampling

28 December 2026 · Analytic argument for review · [Ordinary local limit](WILSON_LOCAL_CURL_LIMIT.md) · [Growing neighborhoods](WILSON_GROWING_ROOT_FLATNESS.md) · [Charge bound](WILSON_LOGARITHMIC_CHARGE.md)

## 1. Root selection and the lower tail

On homogeneous four-dimensional periodic $SU(2)$ Wilson lattices take $\beta\to\infty$ in the half-trace convention. Let $g_i$ be any square-integrable real vectors indexed by the positive links, $G=\sum_i\|g_i\|^2>0$. Sample $(i,U)$ by
$$
               d\nu(i,U)=|g_i(U)|^2\,d\mu_\beta(U)/G .
$$
Use the cube $B_i$ of sites of maximum radius $L$ at the starting point of $i$, $V=(2L+1)^4$, $L$ integral and tending to infinity, with shortest period greater than $2L+4$. Define
$$
 T_i=\frac{\beta}{V}\sum_{p:\,\mathrm{base}(p)\in B_i}
                           (1-\operatorname{Re}U_p).
$$
Count all six positive plaquettes at each base. The only regularity hypothesis on the weights is
$$
 \frac{1}{VG}\sum_i\sum_{k:\,\mathrm{tail}(k)\in B_i}
                         \|Q_k g_i\|^2\longrightarrow0,             \tag{1}
$$
where $Q_k=1-P_k$ and $P_k$ integrates one link given the others. Then for each $\epsilon>0$,
$$
              \boxed{\displaystyle
                     \nu(T_i<9/2-\epsilon)\longrightarrow0.}       \tag{2}
$$
In particular (1) allows the cost of updating *all* links in the box to stay bounded relative to $G$. There is no assumption that the selected law is absolutely continuous with a uniformly bounded density.

Both $g_i=Q_i h$ under [the critical moment assumptions](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion) and $g_i=c_i$ under [the color assumptions](WILSON_CRITICAL_LINK_COLOR.md#1-necessary-form-of-the-response) qualify. For the former, the distinct noncofacial terms cost $o(G)$ and the bounded number of others per root cost $O(G)$ by contraction. For the latter use (3) of the color estimate.

## 2. Conditioning on low action without differentiating the weights

Suppose the probability in (2) stays bounded below along a subsequence, with $0<\epsilon<9/2$. Multiply $\nu$ by a nonnegative smooth cutoff $\psi(T_i)\le1$ equal to one up to $9/2-\epsilon$ and zero above $b=9/2-\epsilon/2$, then normalize. The normalizing integral stays bounded below. Independently given $i$, choose $x$ uniformly in the concentric cube $B_i^-$ of radius $L-\lfloor\sqrt L\rfloor$, of size $V^-\sim V$. Use $\mathbb E_*$ for this law.

For every fixed finite set of faces at offsets from $x$, the expectation of the sum of their $\beta S_p$, $S_p=1-\operatorname{Re}U_p$, is bounded. Indeed, for a single offset with all six orientations the sum over $x$ is bounded by $V b$ on the cutoff support. Write
$$
             Z_{\beta,p}=\sqrt\beta\operatorname{Ad}_{P_y}
                                             \operatorname{Im}U_p
$$
for faces at offsets from $x$, using fixed finite paths from $x$ to their bases $y$ and path products $P_y$. In this formula the path symbol is separate from the conditional projection. Since $|Z_{\beta,p}|^2\le2\beta S_p$, the laws are tight on every finite list. Take a diagonal subsequential limit $Z$ on the infinite lattice in these coordinates. For a cube of $M^4$ bases at fixed offsets and its $6M^4$ faces $\mathcal B_M$, lower semicontinuity gives
$$
         \mathbb E\sum_{p\in\mathcal B_M}|Z_p|^2
                    \le \liminf\mathbb E_*\sum_{p\in\mathcal B_M}|Z_{\beta,p}|^2
                    \le 2b M^4 .                                    \tag{3}
$$

Fix one link $k$ at a fixed offset from $x$ and one unit color $e$. Let $D$ act by left multiplication there with velocity $\operatorname{Ad}_{P_{\mathrm{tail}(k)}^{-1}}e/\sqrt\beta$. Its Haar divergence is $O(\beta^{-1/2})$ by the fixed path length. For a smooth bounded cylindrical function $f=f(Z_\beta)$ with bounded first derivatives, $Df$ is uniformly bounded, including contributions of the paths. Write $Y=D(\beta\sum_p S_p)$. Then $D T_i=Y/V$ for all large $L$, and
$$
       |Y|^2\le12\beta\sum_{p\ni k}S_p,\qquad P_k |Y|^2\le18.         \tag{4}
$$
The first follows by Cauchy–Schwarz and the face derivative bound. The second follows by bounding by the squared full link force times $\beta$, using [the conditional sphere calculation](WILSON_LOGARITHMIC_CHARGE.md#2-interior-force-at-a-weighted-root). It holds even if the direction depends on $U_k$.

For each $i,x$ replace $g_i$ by $u_{ix}=P_k g_i$. In the following estimates average over $x$ and sum over $i$, integrating against $d\mu_\beta/G$ before the cutoff. By (1), the squared difference has integral $o(1)$ since $x\mapsto k$ is injective at a fixed offset. Both squared norms have integral at most one. On $\{T_i\le b\}$, $|Y|^2 |g_i|^2$ has bounded integral by the first part of (4) and averaging in $x$, and $|Y|^2 |u_{ix}|^2$ has bounded integral by the second part and independence of $u_{ix}$ from the integration coordinate. Thus for any multiplier supported there and bounded by $C(1+|Y|)$, the change from $|g_i|^2$ to $|u_{ix}|^2$ costs $o(1)$ by Cauchy–Schwarz applied to the difference of squares.

Now integrate by parts in link $k$ with the latter weight. The terms from $D\psi$ and the Haar divergence cost $O(V^{-1}+\beta^{-1/2})$ after integration by (4). Returning to the original weight and dividing by the normalizing integral gives
$$
                        \mathbb E_* Df=\mathbb E_* fY+o(1).          \tag{5}
$$
The normalization and the site average are essential. There is no pointwise assertion about the force at the marked link.

## 3. Counting the directions tested by (5)

Let $d$ be the ordinary forward curl on one-forms, $v=d(\mathbf1_k e)$. On each fixed finite patch in the frames above, every transformed link $P_y U_{yz}P_z^{-1}$ has expected squared chord $O(1/\beta)$. To see this, fill the corresponding fixed loop by a bounded number of elementary face moves on the cover and use the chord triangle inequality and the local action bound in §2. It follows that
$$
             D Z_\beta=v+o_{L^2(*)}(1),\qquad
             Y=\langle v,Z_\beta\rangle+o_{L^1(*)}(1)              \tag{6}
$$
on the finite lists in question. For the first identity the insertion in a forward factor gives $e$ at identity, the inverse gives $-e$, and differentiating the outer frame costs $O(|\operatorname{Im}U_p|)$. The errors from the other factors are bounded by a constant times the sum of their chords. For the second identity differentiate $\beta S_p=\tfrac12|\sqrt\beta(1-P_y U_p P_y^{-1})|^2$ on each incident face. The imaginary errors cost $o(1)$ by the first identity and Cauchy–Schwarz. The real component of the scaled chord is $\sqrt\beta S_p$, of expectation $O(\beta^{-1/2})$, and its derivative is bounded. These computations only need second moments of the scaled chords.

Pass to the limit in (5) for smooth bounded $f$ with bounded continuous first derivatives. The linear factor on the right is uniformly integrable by the second moments. Thus
$$
                  \mathbb E\,\partial_v f(Z)
                          =\mathbb E\,f(Z)\langle v,Z\rangle .
$$
By linearity this holds for any finite linear combination of these columns. Testing with $\exp(it\langle v,Z\rangle)$ gives the characteristic function $\exp(-t^2\|v\|^2/2)$. Consequently each unit vector in this span has projected second moment one. No exclusion of a harmonic background is required.

Use one color and the $4(M-2)^4$ links based one site or more inside the boundary of the cube in (3). Each column is supported in $\mathcal B_M$. Their nullity is at most $M^4$. Indeed extend a vector of link coefficients by zero. If its curl vanishes, it is a gradient on $\mathbb Z^4$, by path integration and elementary square moves. The potential is constant on the connected exterior since every exterior edge is zero, so one can choose it zero there. This leaves at most $M^4$ parameters. Taking orthonormal bases of the span for all three colors therefore forces
$$
           3[4(M-2)^4-M^4]\le \mathbb E\sum_{p\in\mathcal B_M}|Z_p|^2
                             \le (9-\epsilon)M^4 .
$$
First $M$ is fixed while taking the subsequential limit, then it can be arbitrarily large. This is a contradiction, proving (2).

## 4. Sharpness and the range of flatness

The coefficient cannot be increased for all lists satisfying (1). For a deterministic root and constant weight the [ordinary local limit](WILSON_LOCAL_CURL_LIMIT.md) gives $\mathbb E T_i\to9/2$ by translation invariance. Indeed the curl projection has trace three per site per color by its Fourier symbol, and $2\beta S_p-|Z_{\beta,p}|^2=\beta S_p^2$ tends to zero in mean by the [face bound](WILSON_FACE_LAPLACE_ORDER.md). Together with (2) this gives convergence to $9/2$ in probability for that example. We have not established this upper limit for general weighted roots.

Under the hypotheses of [growing-root flatness](WILSON_GROWING_ROOT_FLATNESS.md), the total unscaled price goes to zero in mean on cubes of radius $\lfloor\beta^\theta\rfloor$ for each $0<\theta<1/4$. At $L\sim t\beta^{1/4}$, $t>0$ fixed, that price is bounded in mean by §2 of that argument and bounded below by $72t^4-o(1)$ in probability by (2). Here the latter phrase means that the probability of falling below $72t^4-\eta$ tends to zero for every fixed $\eta>0$. For $L/\beta^{1/4}\to\infty$ it diverges in probability whenever the cubes fit. Thus the power $1/4$ is a genuine boundary for a proof using vanishing **total** bare action. This says nothing by itself about the physical mass or about the action of a smoothed field.
