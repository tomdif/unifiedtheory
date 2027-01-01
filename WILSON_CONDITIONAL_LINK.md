# How much can a neighboring Wilson link still reveal?

22 December 2026 · [Cut information](WILSON_CUT_INFORMATION.md) · [Patch calculation](WILSON_PATCH_INFORMATION.md) · [Many last links](WILSON_SAME_CUT.md) · [Finite tests](scripts/wilson_conditional_link.py) · [Lean](UnifiedTheory/Audit/WilsonConditionalLink.lean)

## 1. Local conditional statement

Take the ordinary periodic four-dimensional $SU(2)$ Wilson law with probability Haar and price $b(1-\operatorname{Re}U_f)$ for each plaquette in quaternion convention. Let $X,Y$ be the spatial cuts at times $0,s$ on the $n^3\times 2s$ torus, with $n$ even, $n,2s\ge 2b$, and $b\to\infty$. Use the pressure and local chart estimates of [the patch calculation, §§2–5](WILSON_PATCH_INFORMATION.md). No pressure bound at an earlier **physical** time is needed here. The argument is analytic and the constants below are asymptotic.

Let $H$ be a fixed set of already disclosed spatial links of $X$ and also denote their actual values by $H$. Let $e\notin H$ be the next link. There exist absolute $C,\eta>0$ such that
$$
              \boxed{I(U_e;Y\mid H)\le C b^{-\eta}}.             \tag{1}
$$
The assertion is for the following geometries, uniform over the permitted choices. These are expectations over the pins. No worst-case estimate at each pin is asserted.

* **Arbitrary holes with detours.** Around $e$ each missing spatial link, including $e$, has a three-edge path between its endpoints in $H$ around a spatial plaquette. A set of holes with no two on a common spatial plaquette works, in any order. The detour condition is needed only for links inside distance $4R$ of $e$, where $R$ is the largest power of two at most $b^{1/200}$.
* **A moving interface.** Sweep the vertices in lexicographic order with coordinate 1 slowest. At each vertex $v$ disclose its three positive incoming links ending there in order $1,2,3$. Use the periodic links with representatives $0,\ldots,n-1$. At every vertex more than $4R$ from the seams in each coordinate, each of the three increments obeys (1). The first is exactly zero by independent gauge rotation at the new vertex. The other two have near neighbors already pinned on just one side of the interface. We make no assertion (1) at the $O(n^2 R)$ exceptional vertices of this order.

In fact (1) holds with **all** links outside the four-dimensional box of radius $R$ around the observation in place of $Y$. Boxes are centered on the head of $e$, using the maximum norm. The bounds are unchanged for additional earlier observations made from that exterior.

The proof matches two bounds on the differential entropy of the next raw link against Haar. Spatial loop data give a prediction using the earlier pins. A localized variation that fixes those pins gives a lower entropy bound even with the exterior known. The Gaussian constants have to match. A nonvanishing constant loss per comparison would defeat (1).

## 2. A four-dimensional energy and its spatial current

For now use one real color on the infinite lattice of unit mesh. Write $d$ for forward coboundary, $d^*$ for its counting adjoint, and $P$ for the orthogonal projection of square-summable faces onto the closed span of compactly supported curls. Let $H_R$ be the part of $H$ with both endpoints in the spatial cube of radius $R$ centered at the head of $e$. Use the finite graph $G=H_R\cup\{e\}$ in the middle time plane. It contains a square through $e$ in the two applications with three-edge detours. Omit the gauge-free step henceforth.

For a square-summable curl $w$ take its canonical primitive
$$
                u=\Delta^{-1}d^*w,\qquad du=w.
$$
Here the positive scalar Laplacian acts componentwise. This is a bounded map into bounded link arrays since its multiplier is $O(|p|^{-1})$ at zero in four dimensions and hence square integrable. Also $\|\nabla u\|_2\le C\|w\|_2$. Fourier multiplication verifies the identities, including $d\Delta^{-1}d^*=P$. Two primitives differ by a gradient on the infinite lattice, by summing along paths and filling loops with plaquettes.

Minimize $\|w\|_2^2$ subject to
$$
           \langle j,u\rangle=j_e
       \quad\text{for every real cycle current }j\text{ on }G .   \tag{2}
$$
A cycle current has zero divergence. Thus $u-\mathbf1_e=df$ on $G$ for a vertex potential $f$ chosen separately on each component. The constraints are continuous and finite in number. The trial primitive $\mathbf1_e$ has curl energy six. A square through $e$ forces a unit face value. Write $w$ for the minimizer and $c=\|w\|_2^2$, so $1\le c\le6$.

The minimum belongs to the span of the Riesz representatives of (2). Each such representative is $d\Delta^{-1}j$, with $d^*d\Delta^{-1}j=j$ by the divergence condition. Consequently
$$
        J=d^*w\ \text{is supported on }G,\quad
        J_e=\langle J,u\rangle=c,\qquad
        \|J\|_2\le C,\qquad \|J\|_1\le C R^{3/2}.                \tag{3}
$$
For example, fill $J$ with a finite array of faces $\psi$ so that $d^*\psi=J$. Then $P\psi=w$, by pairing with every compact curl. In a three-color Gaussian curl of covariance $P$ per color, the variance per color of $\langle \psi,\cdot\rangle/c$ is $1/c$. This is the current used to predict $e$.

## 3. Localizing the variation without moving any pin

We prove there is a real link array $v$ supported strictly inside the four-dimensional box of radius $R$, with
$$
        v_e=1,\quad v|_H=0,\qquad
        \|dv\|_2^2\le c+C R^{-\alpha},\quad \|v\|_\infty\le C     \tag{4}
$$
for some absolute $\alpha>0$. The energy must approach $c$ even though the constraints extend through the annulus used to cut off the primitive.

### Extending the potential on the slice

For a dyadic $r\ge8$ with $16r\le R$, extend $f$ from $G$ to the spatial cube of radius $3r$ so that
$$
         \sum_{B_{3r}^3}|df|^2
              \le C\left(1+\sum_{B_{5r}^3}|u|^2\right),\qquad
            \|df\|_{\infty,B_{3r}^3}\le C .                      \tag{5}
$$
In the first geometry every vertex there already belongs to $G$. Use the detours on missing edges and sum squares, observing that each edge on a detour can occur only a bounded number of times. Use the unit correction at $e$. In the second geometry put the current vertex at the origin. The region $x_1\le-1$ is filled, and every incident vertex of $G$ with $x_1=0$ in this neighborhood has its incoming 1-link pinned. There are no vertices of $G$ further forward there. For $x_1\ge0$ first reflect values from $-1-x_1$ and then restore the specified ones at $x_1=0$. The corrections are the incoming 1-link differences, proving (5) by bounded incidence. The path back one layer, across and forward is the three-edge detour for both transverse observations.

Use this extension independently of time for $|t|\le3r$. For a vertex cutoff $\chi$ equal to one on the box of radius $r$, zero outside radius $2r-1$, with forward differences bounded by $C/r$, take
$$
                      v=\chi_{\rm tail}(u-df)
$$
and extend by zero. It fixes the pins and has the required value at $e$. Its curl agrees with $w$ inside and equals $\chi w$ plus terms involving differences of $\chi$ times neighboring links of $u-df$. The extra squared cost on the annulus, allowing a constant times the original annular energy as well, is bounded by
$$
       C\left(\sum_{r/2\le |x|\le 3r}|w|^2+
          r^{-2}\sum_{B_{3r}^4}|u|^2+
          r^{-1}\Big(1+\sum_{B_{5r}^3}|u|^2\Big)\right).           \tag{6}
$$
The factor $r^{-1}$ comes from repeating the spatial extension through $O(r)$ times. Counting uses positive orientations and the base site for the location of a face or link. Since $dv$ is admissible in (2), the same bound controls the energy of $w$ outside radius $4r$ by minimality.

### Why the cost decays by a power

Set $r=2^j$. Let $a_k$ be the energy of $w$ on $2^k\le |x|<2^{k+1}$ for $k\ge0$, including the origin and one extra unit in $a_0$. Thus $\sum a_k=c+1\le7$. For $q=3/4$, (6) is at most
$$
                         C_0\sum_{k\ge0}q^{|k-j|}a_k .            \tag{7}
$$
Here are details of the trace estimate needed on the spatial slice. Write $u_k$ for $\Delta^{-1}d^*$ applied to the $k$th piece of $w$. On the whole lattice $\|\nabla u_k\|_2\le C\sqrt{a_k}$ and $\|u_k\|_2\le C2^k\sqrt{a_k}$. For the latter split frequencies at $2^{-k}$, using the multiplier bound above this frequency, and below it the Fourier sup bound $C 2^{2k}\sqrt{a_k}$ on the input and the integral of $C|p|^{-2}$. Telescoping the squares on time lines gives
$$
          \|u_k(\cdot,0)\|_2^2\le 2\|u_k\|_2\|\nabla_t u_k\|_2.
$$
Thus at $k\le j+4$ the two scaled norms in (6), before squaring, cost at most $C2^{(k-j)/2}\sqrt{a_k}$. For $k>j+4$ use the $C(1+|x|)^{-3}$ kernel estimate of [the patch projection proof](WILSON_PATCH_INFORMATION.md#3-the-dirichlet-curl-supplies-all-but-bounded-interior-energy). Cauchy–Schwarz on the shell gives $\sup_{B_{5r}^4}|u_k|\le C2^{-k}\sqrt{a_k}$. Hence both scaled norms cost at most $C2^{j-k}\sqrt{a_k}$ there. Summing and using weighted Cauchy–Schwarz proves (7), since $1/2<q<1$. The resolvent is applied to each piece before summing. The pieces need not themselves be curls.

Put $F_j=\sum_{k\ge j}a_k$ and $A_j=\sum_{k<j}q^{j-k}a_k$. Choose a fixed $K\ge3$ with $C_0q^K\le1/2$. For $8\le2^j\le R/16$, the minimality bound following (6) gives
$$
 \begin{aligned}
  F_{j+K} &\le C_0(A_j+F_j-F_{j+K})+F_{j+K}/2,\\
  A_{j+K} &\le q A_j+q(F_j-F_{j+K}).
 \end{aligned}
$$
Indeed separate the terms $k\ge j+K$ in (7). The sum $A+F$ decreases in one block by at least $(A_j+F_j-F_{j+K})/4$, which is at least $(A_j+F_j)/(4+8C_0)$. This step and the iteration are [checked in Lean](UnifiedTheory/Audit/WilsonConditionalLink.lean). Start at $j=3$ and stop at the last block index with $2^j\le R/16$. The size of $A_j+F_j$ there is $O(R^{-\alpha})$ with
$$
                  \alpha=-K^{-1}\log_2(1-1/(4+8C_0))>0 .
$$
Since this controls (7), the cutoff at this final radius proves (4). No volume estimate on the conditional Gaussian normalization is needed.

## 4. Fisher information with the full exterior known

Write $E$ for exactly the links outside the box interior, including the boundary. For a link law of positive density $p$ use the round metric on the unit quaternion sphere and $I_{\rm F}(p)=\int p|\nabla\log p|^2$ against probability Haar. We claim
$$
        \mathbb E I_{\rm F}(p_{e\mid H,E})
        \le 3b\left(c+C R^{-\alpha}+C R^{10} b^{-1/2}\right).      \tag{8}
$$
For a unit imaginary quaternion $a$, start at the tail of $e$ and choose paths to the other sites of the box of length $O(R)$ inside it. Take the empty path at the root. Let $A_x$ be the transport of $a$ into the frame of site $x$, namely $T_x^{-1}aT_x$ for path product $T_x$ from root to $x$. Use the smooth vector field $D$ on the product of all links specified by
$$
                     D U_\ell=v_\ell A_{\mathrm{tail}(\ell)}U_\ell .
$$
It leaves $H,E$ fixed and moves $U_e$ by $aU_e$. All derivatives below include the dependence of $A_x$ on the configuration. For $S$ the **unscaled** total price put $B=\operatorname{div}D-b DS$ with Haar divergence. Integrating by parts first on the whole compact product and then on the measured link gives
$$
   \partial_a\log p_{e\mid H,E}=\mathbb E[B\mid U_e,H,E],
   \qquad
   \mathbb E B^2=b\,\mathbb E D^2 S-\mathbb E D\operatorname{div}D. \tag{9}
$$
For the first identity test against smooth functions of the displayed variables and use zero divergence of $aU_e$ on the link. Duplicated observations are simply removed. Sum conditional Jensen over three orthonormal choices of $a$.

Here are explicit error bounds for (9). In the $O(R^4)$ affected faces all products used by $D$ lie in a box of radius $2R$. With the root frame fixed, gauge that box along a coordinate tree. For each fixed change of frame the vector field transforms equivariantly by the path formula, so scalar derivatives can be evaluated on this representative. No derivative of a gauge choice enters (9). If $\rho$ is the maximum chord distance of the resulting links from one, then
$$
                     \mathbb E\rho\le C R^3/\sqrt b .
$$
Indeed a chord in the coordinate tree gauge costs at most $C R$ times the largest face chord by commuting the added step along the ordered path. The expected squared maximum of the face chords is at most the sum, $O(R^4/b)$ by [the total mean price](WILSON_PATCH_INFORMATION.md#2-mean-energy-in-the-actual-torus) and translation invariance.

At the identity the second derivative of a face price is $|(dv)_f|^2$ because the price is half the squared chord from one, and its first link variation in the face product is $(dv)_f a$. At the gauged configuration the error is at most $C R^3\rho$ per face. To see this, differentiating a face word once gives at most four insertions with bounded coefficients. Each transported generator is a word of length $O(R)$. Differentiating again gives $O(R)$ terms of length $O(R)$, including all path derivatives. Telescope the differences of these unit quaternion products from their values at identity. This even gives $C R^2\rho$. In a frame of invariant link derivatives the divergence has one derivative of a path coefficient per component, costing at most $C R$ words per link. One more $D$ costs at most $C R^2$ terms per link in total. Thus $|D\operatorname{div}D|\le C R^6$. Applying (4) proves (8).

### Entropy on the sphere with the sharp leading constant

Let $h$ use probability Haar and put $V_3=2\pi^2$. With $\mathcal P$ any conditioning record and $J=\mathbb E I_{\rm F}(p_{e\mid\mathcal P})$, for small $\delta>0$,
$$
 h(U_e\mid\mathcal P)
 \ge \frac32\log\frac{6\pi\mathrm e}{(1+C\delta^2)J+C\delta^{-2}}
              -\log V_3-C\delta^2 .                              \tag{10}
$$
Here $\mathrm e$ denotes Euler's number. For detail, given $U_e$, draw an auxiliary point by a radial kernel centered on the link and supported in the ball of radius $\delta$. Take the normalized square of a fixed smooth radial bump rescaled by $\delta$. The mean Fisher information of the link conditional also on that point increases by at most $C\delta^{-2}$, by expanding the squared score and integrating the cross term to zero using normalization of the kernel. Conditioning decreases entropy. In normal coordinates about the extra point the Jacobian is $(\sin r/r)^2$, its log is $O(\delta^2)$ and its log derivative $O(\delta)$. The normal metric differs from the Euclidean one by $O(\delta^2)$. The Euclidean density includes this Jacobian divided by $V_3$. Its Fisher information is bounded in mean by the denominator in (10) using $|x+y|^2\le(1+\delta^2)|x|^2+(1+\delta^{-2})|y|^2$.

For a Euclidean density $p$ in dimension three, $h_{\mathbb R^3}(p)\ge(3/2)\log(6\pi\mathrm e/I_{\rm F}(p))$. One derivation is to add independent Gaussian noise of variance $t$ per coordinate. The new score is the conditional expectation of either input score given the sum. Taking their optimal convex combination bounds the new Fisher information by $3J_p/(3+tJ_p)$ for $J_p=I_{\rm F}(p)$. The derivative of the entropy is half this information or less, by the heat equation and integration by parts. Integrate from zero to $T$ and lower bound the final entropy by that of the noise, then let $T\to\infty$. For the localized smooth compact densities convergence at zero follows from boundedness on compacts and the Gaussian tail. Applying this inequality, Jensen for minus log and the Jacobian correction proves (10).

With $\delta=b^{-1/4}$, $R\le b^{1/200}$ and
$$
                 h_0=\frac32\log(2\pi\mathrm e/b)-\log V_3,
$$
(8)–(10) give
$$
        h(U_e\mid H,E)\ge h_0-\tfrac32\log(c+C R^{-\alpha})
                                          -C b^{-1/16}.          \tag{11}
$$
There is no small-field restriction in this lower bound on conditional entropy. The paths used for the variation may traverse unknown links. Only its vanishing velocities on the pins are needed.

## 5. Predicting from the earlier spatial links

To upper bound $h(U_e\mid H)$, connect a single root to all vertices of $G$ by paths in $H$ of length $O(R)$ inside the spatial cube of radius $R+2$. In the detour geometry replace missing steps of coordinate paths by their detours, allowing the paths to go just outside $G$. In the sweep use the filled region and incoming links as in (5). Write $T_x$ for these observable paths and
$$
        L_\ell=T_x U_\ell T_y^{-1}\quad(\ell=xy),\qquad
        Z=\frac{\sqrt b}c\sum_{\ell\in G}J_\ell\log L_\ell .
$$
Use principal imaginary quaternion logs of length at most $\pi$, choosing any version at the null cut locus. Conditional on $H$ this is exactly $\sqrt b\log L_e$ plus a known translation by (3). We will use
$$
                           \mathbb E |Z|^2\le 3/c+C b^{-1/16}.   \tag{12}
$$

Take a larger box of side $L$ rounded up to a multiple of 16 from $b^{1/16}$, centered at the observation. Its middle region includes all the paths for large $b$. Apply [the conditional chart, (7), (12) and §6](WILSON_PATCH_INFORMATION.md) in this larger box without conditioning on $H$. On the regular retained part, in a common frame the links have logs $x/\sqrt b$, with $\|x\|_\infty\le C L^{5/2}$ by the tree row bound and chart ball. Write $dx=z+r_*$ with $z$ a tilted standard Gaussian on the Dirichlet curls and $r_*$ the harmonic shift fixed by the larger exterior. Restoring the arbitrary vertex frames only conjugates all $L_\ell$ at the common root. Norms of their weighted log sums are unchanged.

In this frame the linearization of the scaled sum is $\langle J,x\rangle/c$. The path terms cancel exactly by zero divergence of $J$. Each word has $O(R)$ factors, so the total pointwise error is bounded by
$$
                     C R^{7/2} L^5/\sqrt b .
$$
Indeed the scaled error per log is at most $C(R L^{5/2})^2/\sqrt b$ by Taylor expansion of the product and the log near one, since $R L^{5/2}/\sqrt b=o(1)$. Multiply by the bound on $\|J\|_1$. Fill $J$ by $\psi$ as in §2, using ordered paths from the lower corner of the spatial cube and commuting each target step through later coordinates. A link needs $O(R)$ faces and the extra path terms cancel by divergence, so $\|\psi\|_1\le C R^{5/2}$. Now
$$
                  \langle J,x\rangle=\langle\psi,z+r_*\rangle .
$$
The harmonic term has root mean square at most $C R^{5/2} L^{-2}$ on the retained part, by the interior harmonic estimate and the bounded expected central energy of $r_*$. In the untilted Gaussian the second moment of the vector $\langle\psi,z\rangle/c$ is $3\|\Pi\psi\|^2/c^2\le 3/c$, since the Dirichlet curl space lies inside the infinite curl space and $\|P\psi\|^2=c$. Its fourth moment is bounded uniformly. Hence the conditional tilt changes that second moment by at most $C L^5/\sqrt b$ by Cauchy–Schwarz and (7) of the patch calculation.

Off the retained part, use $|Z|\le C\sqrt b R^{3/2}$ and probability $O(\exp(-c' L^2))$. Combining the root mean square bounds proves (12), since $R^{7/2} L^5/\sqrt b$, $R^{5/2} L^{-2}$ and $L^5/\sqrt b$ are all $O(b^{-1/16})$. This use of the larger box is only for an **unconditional** second moment. Its boundary can be correlated with the previously observed links.

The Haar Jacobian in normal coordinates is at most $1/V_3$ relative to Lebesgue. Using conditional translations and scaling, then dropping the conditioning and bounding Euclidean entropy by the Gaussian with the same mean square per coordinate, gives
$$
 \begin{aligned}
 h(U_e\mid H)
 &\le h_{\mathbb R^3}(Z\mid H)-\tfrac32\log b-\log V_3\\
 &\le \tfrac32\log\big(2\pi\mathrm e\,\mathbb E|Z|^2/(3b)\big)-\log V_3\\
 &\le h_0-\tfrac32\log c+C b^{-1/16}.                            \tag{13}
 \end{aligned}
$$
Subtract (11). Since $c\ge1$, the answer is at most $C(R^{-\alpha}+b^{-1/16})$. This proves (1) with $\eta=\min(1/16,\alpha/200)$. The same proof allows arbitrary observations from $E$ to be included among the earlier measurements by the chain rule.

## 6. What can still carry a signal

The result controls every individual interior step of one specified order, even midway through the cut. For example the combined conditional information of **any** $o(b^\eta)$ consecutive such links tends to zero. They can touch each other and the previously disclosed region. Under the same conditions the [unrestricted fitted entropies](WILSON_LINK_REVEAL.md#12-conditional-moments-inside-geminis-restricted-slabs) on any selection of these steps have sum at most $C\,(\text{count})\, b^{-\eta}+\zeta$ with the original degree and full tolerance. This follows by summing the per-link errors of that test. Conditioning the whole ring on a hard event would require its separate comparison.

The [joint estimate for many scattered final links](WILSON_SAME_CUT.md) gives substantially better counting with an earlier thermal trace bound. The [patch estimate](WILSON_PATCH_REFINEMENT.md) treats many links before nearby observations. Even if there were no seam terms, summing (1) over $O(n^3)$ links at $b\asymp\log n$ would give a diverging bound. A signal can be shared over many individually weak observations. Thus the total required in [the purity test](WILSON_CUT_INFORMATION.md) remains open.

The [finite tests](scripts/wilson_conditional_link.py) check the energy duality, posterior Gaussian variance and supported variations on finite complexes, including the moving interface. The [Lean file](UnifiedTheory/Audit/WilsonConditionalLink.lean) checks seven scalar and finite-sum statements for this proof including the shell iteration and entropy comparison, plus four identities and bounds for the [color calculation](WILSON_COLOR_CANCELLATION.md). These checks do not certify the Wilson measure estimates or a continuum gap.
