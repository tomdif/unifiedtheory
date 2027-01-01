# A scalar four-dimensional Green function test for routed fluxes

27 December 2026 · Proof for review · [Spatial routing](WILSON_SPATIAL_FLUX_ROUTING.md) · [Box probability](WILSON_SIGNED_BOX_PROBABILITY.md)

## 1. Free ends

Let $\Lambda$ be a rectangle of sites with four side lengths between $L$ and $2L$ inclusive. Use the internal bonds only, with scalar Laplacian $\Delta$ given by the sum of differences with the neighbors at a site. Put $H=\Delta+L^{-2}I$. Its inverse $G$ satisfies
$$
    0\le G(x,y)\le \frac{C}{(1+|x-y|)^2},
                 \qquad\sum_y G(x,y)=L^2 .                            \tag{1}
$$
The distance here is in the lifted rectangle. The second assertion follows by applying $H$ to constants.

Here is a proof of the off-diagonal estimate, including the boundary. On the integer line, let $p_t(j)$ be the transition probability at displacement $j$ of the walk jumping at rate one to each neighbor. Then
$$
             p_t(j)\le C(1+t)^{-1/2} e^{-|j|/\sqrt{1+t}} .
$$
Indeed integrate $e^{-2t(1-\cos u)} e^{iju}$ over one period with measure $du/(2\pi)$, shifting the contour by $i\operatorname{sgn}(j)/\sqrt{1+t}$. Periodicity cancels the sides. With $\alpha$ the imaginary shift, the modulus of the first factor is at most
$e^{2t(\cosh\alpha-1)} e^{-2t(1-\cos u)}$. The first exponential is bounded and the remaining integral costs $C/\sqrt{1+t}$ by the quadratic bound on the cosine.

For $n$ sites $0,\ldots,n-1$, fold the line by reflections about $-1/2$ and $n-1/2$. At a boundary the outward jump folds to a stay. Consequently the free-end heat kernel is the sum over images $y+2n\mathbb Z$ and $-1-y+2n\mathbb Z$ in the line formula. This also works at $n=1$. Every such image is at distance at least $|x-y|$ from $x$. Reserve half the exponential to pay that distance and sum the remaining two geometric series in each direction. Taking the product in the four axes gives
$$
    (e^{-t\Delta})(x,y)\le
          C\left((1+t)^{-1/2}+L^{-1}\right)^4
                         \exp(-c |x-y|/\sqrt{1+t}).
$$
Integrate against $e^{-t/L^2}dt$ from zero to infinity. The $L^{-4}$ contribution after expanding the bound with $(a+b)^4\le8(a^4+b^4)$ is at most $C L^{-2}$. For the other term set $s=(1+t)^{-1/2}$ and integrate $C s e^{-c |x-y|s}$ over $(0,1]$. This proves (1).

## 2. From row sums to all vector fields

Given nonnegative numbers $Q_y$ on the rectangle, set
$$
                    T(Q)=\max_x\sum_y G(x,y)Q_y .
$$
Then for any vector field $f$, with arbitrary orthogonal transports $U$ on the internal bonds,
$$
       \sum_y Q_y|f(y)|^2
                  \le T(Q)\left(\mathcal D_U(f)+L^{-2}\|f\|^2\right).  \tag{2}
$$
In fact $H^{-1/2}\operatorname{diag}(Q) H^{-1/2}$ is positive and similar to $G\operatorname{diag}(Q)$. The latter has $\ell^\infty$ norm $T(Q)$ by (1). Test the scalar inequality on $|f|$, using the reverse triangle inequality on each bond. The transport in (2) can depend on $Q$ itself.

If $t$ is any one coordinate, fix a source $x$ and restrict $G(x,\cdot)$ to a three-dimensional slice $t=t_0$. By (1) this is a permissible weight in [the spatial estimate (4)](WILSON_SPATIAL_FLUX_ROUTING.md#4-the-weighted-operator-estimate), centered on the three remaining coordinates of $x$. Even when the connection changes arbitrarily between slices, the associated positive matrices, in a direct sum over the slices, have operator norm bounded by $C$ and **total trace** at most $C L^2$.

## 3. A quadratic exponential comparison

Suppose a real finite list $\eta$ satisfies $\mathbb E e^{a\cdot\eta}\le e^{C_0|a|^2/(2b)}$ for every real $a$. For a deterministic positive semidefinite matrix $A$ and $0\le 2\lambda C_0\|A\|\le 1/2$, $\lambda\ge0$, one has
$$
       \mathbb E e^{\lambda b\eta^{\mathsf T} A\eta}
           \le \det(I-2\lambda C_0 A)^{-1/2}
           \le \exp(2\lambda C_0\operatorname{Tr}A).                  \tag{3}
$$
Use an independent standard normal $g$ and take $a=\sqrt{2\lambda b}\, A^{1/2}g$ in the hypothesis. Integrate first over $g$ on the left and use the product of the elementary normal integrals on the right. The last inequality follows from $-\log(1-u)\le2u$ on $[0,1/2]$. The argument needs no coordinate independence in $\eta$. It applies equally to a single slice under a law satisfying the same linear bound there.
