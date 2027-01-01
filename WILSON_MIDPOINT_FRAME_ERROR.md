# A smaller error when changing from midpoint to field frames

29 December 2026 · Analytic argument for review · [Frame derivatives](WILSON_SCORE_TAILS.md) · [Product estimate](WILSON_SCORE_PRODUCTS.md) · [Hodge application](WILSON_POTENTIAL_WEDGE.md)

## 1. A curvature average in one specific frame

Use the [parameters and frame](WILSON_SCORE_TAILS.md#2-conventions-for-the-four-subsequent-estimates), including $s\asymp\beta^{1/4-\delta},\ t=s^2,\ g\le s^{-2}$. Use $F$ **divided by $g$** as in that note. For deterministic weights $w_r$ of absolute value at most $C r^{-4}$ on a box of side $C r$ we obtain
$$
    \boxed{\displaystyle
    \left|\sum_x w_r(x)F_{x,\mu\nu}\right|
               \lesssim_* r^{-2}+g s/r,\qquad s\le r\le t .}        \tag{1}
$$
Work at maximum radius at most $3M/2+O(t)$, for any polynomial list. This is a high-probability statement with the same exceptions as the [score estimates](WILSON_SCORE_PRODUCTS.md). For large $r$ the term $g s/r$ improves the $g$ in the [earlier uniform estimate](WILSON_ROOTED_FRAME_AVERAGES.md#1-the-estimate). Here the frame is specified, and the weights need no first difference bound. The use of the frame derivative is essential below.

## 2. Choice of a reserved path system

Take $\mu$ as the clock with face direction first in that axis. For a reversed face use the negative of its imaginary part. For each crossing in the support, reserve all edges in the two spectator directions. Split the $\nu$ links by parity of one spectator coordinate and test one class, reserving the other. Use coordinates on the lift in an enlarged cube. It suffices to treat one mask at a time. Let $o$ be the same spatial position near the box center on each crossing. Introduce the [auxiliary midpoints](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on) on the reserved slots,
$$
           Z_e=(U_e+Y_e+g\zeta_e)/2
$$
with $Y_e$ the next link brought back to the two endpoints of $U_e$ by the time links, and $\zeta_e$ independent standard four-dimensional normals. These variables before normalization are in the original coordinates. Put $\widehat Z_e=Z_e/|Z_e|$, with smooth cutoff to zero at lengths below $1/2$ and no change at lengths at least $3/4$.

For any two spatial vertices take the ordered coordinate path with the following convention. If the $\nu$ run would use the tested class, shift that **whole run** by one in the parity coordinate with a detour at the beginning and end. Thus all pieces are reserved coordinate segments, with at most a fixed number of additional unit steps. For a path from $o$ to $x$, take a common uniform target in a cube of side comparable to $r$ about $o$. As for the [four-dimensional paths](WILSON_TWO_RADIUS_ROTATION.md#1-a-smooth-common-frame-with-bounded-total-derivative) use two independent sequences of draws, one about $o$, the other about $x$, meeting at this target. The draws before the target are uniform in cubes of geometrically doubling radius starting at three and ending at a radius comparable to $r$. Join successive draws with the prescribed paths and reverse the second half. Use the average quaternion word in $\widehat Z$ and normalize with the same smooth cutoff as above to obtain $B_x$. It transforms under gauges as a transport from $o$ to $x$, with the initial site on the left in our convention. Use $b_x$ for its conjugation action on imaginary quaternions. Norms of all factors, of $B_x$ and of $b_x$ are at most one.

For a piece at size $d$, the sum of expected visit counts is $O(d)$ and the maximum is $O(d^{-2})$. For a shifted run the two spectator coordinates are still prescribed up to bounded choices. For a short detour even its initial location has point masses $O(d^{-3})$ when both end draws have scale comparable to $d$, since each coordinate comes from one of the two independent draws. The initial bounded piece needs only a constant. Thus the counting norm of the visit counts on a piece is $O(d^{-1/2})$. Each raw link is used to form only a bounded number of nearby midpoints on this crossing. The unscaled derivatives of the midpoint factors holding $\zeta$ fixed are bounded. Consequently $B_x$ and $b_x$ have globally bounded counting derivative norm for every $x$.

## 3. Behavior of the reserved paths in the actual frame

In the frames of the field we claim
$$
      |1-\widehat Z_{\rm segment}^{\,p}|\lesssim_* g\sqrt d         \tag{2}
$$
for all reserved straight segments used here of length $d$, on $T\le2$ outside negligible exceptions. The superscript means using the $p$ frames at the initial time endpoints. The following elementary sum estimate is useful. For a sequence of unit factors whose every subword of length $m$ has chord at most $L\sqrt m$, its product minus one differs from the sum of the factors minus one by $O(L^2 d\log(2d))$. Split the product into two comparable halves and sum the products of the two subword errors at each node of the binary partition. Conversely, if the sums over every subinterval have size at most $L\sqrt m$ and $L\sqrt d\log(2d)$ is sufficiently small, the subword chords are at most $2L\sqrt m$. Induct on the length, using the same partition and the factor two on proper subwords.

The old spatial links have this subword property by the [segment estimate](WILSON_SCORE_TAILS.md#2-conventions-for-the-four-subsequent-estimates). The parallel-translated next links do also, since their products reduce to a next-time segment and two time links in these frames. Their sums of deviations therefore obey the same square-root bound with the allowed losses, including the binary partition error since $g\sqrt t\log(2t)$ decays by a power. Conditional on the field the noises in the two endpoint frames are independent orthogonal transforms of the original normals. Their sums over the same segments are $O_*(\sqrt d)$ by Gaussian tails. Each raw midpoint in the $p$ frames lies within $O_*(g)$ of one. Normalizing retains its imaginary first variation and introduces error $O_*(g^2)$ per factor relative to one plus that imaginary variation. Adding the errors and using the converse sum estimate proves (2), with inverses handled by reversing a segment. There are only polynomially many segments. Taking products through the geometric radii gives
$$
                |1-p_o B_x p_x^*|\lesssim_* g\sqrt r               \tag{3}
$$
and the normalizations are all in their unit range. This reasoning requires no conditioning on the midpoint data in estimating the field frame.

## 4. Derivative of the relative rotation

Define
$$
              \Theta_x=g^{-1}\left(\operatorname{Ad}_{p_o B_x p_x^*}
                                                             -I\right).
$$
The norm bound $O_*(\sqrt r)$ holds by (3). Globally $\|X\Theta_x\|_2\lesssim_*1$ by the counted derivatives, using $X=gD$. Smoothly clip the matrix outside a sufficiently large multiple of $\beta^{C\epsilon}\sqrt r$ without changing it on the good event. We will use
$$
          \left\|\sum_u(X_{j,u}\Theta_x)O_j u\right\|_{\ell^2(j)}
                                                \lesssim_* g\sqrt r . \tag{4}
$$
Here $u$ runs over the fixed imaginary basis. To verify (4) write $Q=p_o B_x p_x^*$. In the product derivative $D_{j,u}Q$, the two end rotations contribute respectively $z_{o;j,u}Q$ and $-Q z_{x;j,u}$. Replacing $Q$ by one costs $O_*(g\sqrt r)$ in counting norm by (3). Apply [the derivative approximation (3)](WILSON_SCORE_TAILS.md#3-keeping-the-direction-of-the-differentiated-link) to the two $z$'s.

For the remaining derivative hold the endpoint frames fixed. Insert fixed field frames along each path. For each occurrence of a midpoint, differentiation of its underlying old link or its three-link next word gives a scalar multiple of $O_j u$ up to $O_*(g)$ in those frames. The input generator is at the positive tail and the three-link words use only links within $O_*(g)$ of one. The Gaussian is held fixed. Normalization has derivative at one equal to imaginary projection, differing by $O_*(g)$ here. Every prefix and suffix of an averaged path differs from one by $O_*(g\sqrt r)$ by (2), including partial runs. Hence before the final normalization the derivative is a scalar times $O_j u$ up to the same error multiplied by the visit counts for links using $j$. Their counting norm is bounded, and the final normalization has error $O_*(g\sqrt r)$ in the same manner. All scalar coefficients in the leading derivatives are independent of $u$.

This proves that $(D_{j,u}Q) Q^*$ equals a scalar multiple of $O_j u$ up to counting error $O_*(g\sqrt r)$. Differentiating the conjugation gives its bracket with $\operatorname{Ad}_{Q}(O_j u)$. The latter may be replaced by $O_j u$ at the same total cost. The leading bracket vanishes. The factors $g$ from $X$ and $g^{-1}$ in $\Theta$ cancel, proving (4). In particular derivative bounds on a discontinuous choice of a minimizing frame are unnecessary.

## 5. Combining the two estimates

Let $F^{\rm raw}$ be the imaginary part of the physical plaquette in the initial raw coordinates, divided by $g$. On the events used above,
$$
       O_o b_x F^{\rm raw}_x
          =(I+g\Theta_x)F_x .
$$
Apply [the product estimate (9)](WILSON_SCORE_PRODUCTS.md#4-a-matrix-coefficient-with-a-small-contracted-derivative) to $\Theta_x$ and the masked weights. It bounds the error in replacing the averaged $F$ by the averaged left side by $O_*(g s/r)$. The construction of the auxiliary data for this use was in original link coordinates with independent Gaussian noise.

To bound the left side itself, work instead in a common temporal gauge across the steps. The noises are still independent standard normals conditional on that gauge transformation of the field, since they rotate orthogonally for every realization. The $b_x$ use only the reserved midpoints of their step and are equivariant off $o$. Thus the [crossing estimate](WILSON_TIME_TRANSPORTED_CURVATURE.md#1-result) bounds each temporal partial sum of
$$
                   \sum_{x\ {\rm in\ step}} w_r(x)b_x F^{\rm raw}_x
$$
by $O_*(r^{-2})$ in this gauge. Indeed the squared weight sum over the entire box is $O(r^{-4})$. There is only one exceptional site, so the period cost is at most polynomial in $\beta$. No spatial gauge choice beyond this root is used to orient the output. The changes of $O_o$ in these coordinates are $O_*(g)$ between consecutive times by the segment estimate for time links. Summation by parts therefore costs at most $O_*(r^{-2}(1+g r))=O_*(r^{-2})$ since $r\le s^2$. The statement is for the norms of covariantly assembled vectors, so the estimate in temporal gauge and the derivative estimate in raw coordinates concern the same error.

Add the two masks. All uses of Gaussian variables may now be integrated out, since failure of (1) depends only on $U$ and implies failure on the joint event for every realization of the auxiliary variables. This proves (1). The estimate does not assert sub-Gaussian concentration after reweighting the fields by the energy of a reading.
