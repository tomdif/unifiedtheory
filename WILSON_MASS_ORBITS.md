# Every mass in the local Wilson support occurs on its full orbit

26 December 2026 · Proof for review · [Lower boundary](WILSON_SPECTRAL_ROUNDNESS.md) · [First cone](WILSON_MOMENTUM_UPPER.md) · [Bros–Epstein, §§2–3](https://arxiv.org/pdf/hep-th/0204118)

## 1. Statement

Use the ordered limits, common pressure input and diagonal transfer assumptions of the first link. Let $\nu$ be **one** of the limiting positive measures from a bounded local reflected Wilson reading, and $\Sigma$ the closed support after restricting to positive energy, as there. Put
$$
     {\cal M}=\left\{\sqrt{E^2-|\mathbf p|^2}:
                      (E,\mathbf p)\in\Sigma,\ E>0\right\}.
$$
The square roots are real by [the lower-boundary argument](WILSON_SPECTRAL_ROUNDNESS.md#1-claim). Then
$$
       \boxed{\displaystyle
        \Sigma=\overline{\bigcup_{\mu\in{\cal M}}
           \{(\sqrt{\mu^2+|\mathbf p|^2},\mathbf p):\mathbf p\in\mathbb R^3\}}.}
                                                                       \tag{1}
$$
This includes all interior portions of the support and all possible holes between masses. It concerns the support of a fixed reading, even one with finite physical extent. We do not require its weights to transform as a scalar, or a boost action on the reconstructed states. In particular (1) does not assert that a single mass has positive measure or that there must be any positive mass isolated from the others.

The complex momentum argument we use is [Bros–Epstein, Property C in two dimensions](https://arxiv.org/pdf/hep-th/0204118#page=14), together with the distributional edge-of-the-wedge theorem used there. These are results about holomorphy domains. We have to produce functions on the two **full momentum tubes** for the local box pairings of this problem. A Fourier integral on only one vertical line of Euclidean time does not directly produce those tubes. The common spacelike continuation of both orders of the insertions permits a contour with two vertical legs instead.

## 2. The two vertical legs and a connector

Use the notation of [the four readings](WILSON_SPECTRAL_ROUNDNESS.md#2-four-readings-of-the-same-pair). Write $t,x$ for two Euclidean coordinates, the first time, $p$ for the momentum conjugate to $x$, $q$ for the other two spatial momenta. Keep the nonnegative transverse filter $\phi(q)$ fixed. With $G(t,x)$ the filtered function bounded by $C$ in the four tubes (2) there, let $b>B+1$. For real $y,x$ we have
$$
 \begin{split}
    G(b+\mathrm i y,x)&=\int e^{-\mathrm i y E+\mathrm i px}
                                            \,d\lambda_+(E,p),\\
    G(-b+\mathrm i y,x)&=\int e^{\mathrm i y E+\mathrm i px}
                                            \,d\lambda_-(E,p).
 \end{split}                                                         \tag{2}
$$
The first finite measure is the projection of $e^{-bE}\phi(q)\nu$, and the second is a finite possibly complex measure from the reversed order including its fixed gap factors. Both are supported in $E\ge|p|$.

Let $(z,w)$ be complex frequency and momentum, and $\sigma=+1,-1$. For real $x$ put
$$
    d(x)=(|x|-b)_+,\qquad
    C(z,x)=
       \begin{cases}
         \displaystyle\int_{-b}^b e^{zt}G(t,x)\,dt & |x|>b,\\
         0 & |x|\le b .
       \end{cases}
$$
Every actual connector uses the spatial reading. Consider first $w$ real and $\sigma\Im z>0$ and take the spatial Fourier transform with factor $e^{-\mathrm i wx}$ of
$$
  C(z,x)+\mathrm i\int_0^{\sigma\infty} e^{\mathrm i yz}
       \left[e^{bz}G(b+\mathrm i y,x)
                      -e^{-bz}G(-b+\mathrm i y,x)\right]\,dy .        \tag{3}
$$
This is well defined at least as a tempered Fourier transform in $x$.

For $|x|>b$ the vertical parts out to $y=\sigma d(x)$ can be combined with $C(z,x)$ by Cauchy's theorem, since $|x|>B+|\Im t|$ on that rectangle. They give exactly
$$
          \int_{-b}^b e^{z(t+\mathrm i\sigma d(x))}
                                G(t+\mathrm i\sigma d(x),x)\,dt .
$$
The remaining vertical integrals start at $\sigma d(x)$. Thus (3) is bounded in absolute value by
$$
      C e^{b|\Re z|}(2b+2/|\Im z|)\,e^{-d(x)|\Im z|}.
$$
At $|x|\le b$ just use the vertical terms. Its Fourier transform $H_\sigma(z,w)$ is now an absolutely convergent holomorphic integral throughout
$$
                  {\cal T}_\sigma=\{\sigma\Im z>|\Im w|\}.            \tag{4}
$$
On compact ranges of real parts, near the real edge, its growth is at most a fixed power of the inverse distance to the tube boundary, as follows by integrating the last bound. In particular these functions have ordinary local distributional boundary values. The switch from (3) to a translated connector is why the allowed $|\Im w|$ is unrestricted inside the cone even for a box reading with no pointwise real-time field.

## 3. The jump and the holomorphic completion

Normalize the distributional jump by $(2\pi)^2\mathrm i$. In the boundary limit $z=\xi+\sigma\mathrm i\varepsilon$, $w$ real, the connector in (3) cancels, while the two oriented half-line integrals combine into the full Fourier transform. One obtains in real energy and momentum variables
$$
  \frac{H_+(\xi+\mathrm i0,w)-H_-(\xi-\mathrm i0,w)}{(2\pi)^2\mathrm i}
        = e^{b\xi}\lambda_+(\xi,w)
                    -e^{-b\xi}\bigl[(E,p)\mapsto(-E,p)\bigr]_*
                                              \lambda_-(\xi,w).      \tag{5}
$$
Indeed test against a smooth compactly supported function of $(\xi,w)$. The inverse Fourier factors for the legs, with multipliers $e^{\pm b(\xi+\sigma\mathrm i\varepsilon)}$, decay faster than any power of $x,y$ uniformly as $\varepsilon\downarrow0$. The half-line factors have modulus $e^{-\varepsilon |y|}$ on the corresponding integration intervals. Bounded convergence and (2) give (5), including the sign of the second leg. The connector is bounded on compact frequency intervals and entire in $z$ before the spatial transform. Its added values in the unobserved central $x$ range would also cancel if the same bounded connector were chosen for both signs.

In particular the jump vanishes on $\xi^2-w^2<0$, and on $\xi>0$ it is the projection of the **positive** measure $\phi(q)\nu$, without damping. On any real open set where the jump vanishes the two branches continue into one another by the [distributional edge-of-the-wedge theorem](https://arxiv.org/pdf/hep-th/0204118#page=8). Conversely any common holomorphic continuation there forces a zero jump. This verifies the hypotheses for the two-dimensional momentum completion in the third link of the header.

More explicitly, in $U=z+w,\ V=z-w$ the two tubes are the products of two upper or two lower half-planes. They are joined near all real points $UV<0$. [Properties B and C](https://arxiv.org/pdf/hep-th/0204118#page=13) give the following implications.

* The joined function is holomorphic where $UV\notin[0,\infty)$. In the logarithmic variables for $U,V$ one takes the convex hull of the strips joined by the spacelike regions.
* If a neighborhood of a positive timelike point is also in the common continuation, every real positive-energy point on the same hyperbola has such a neighborhood. This uses the further completion at fixed product, for example in the coordinates $U=e^h,V=\zeta e^{-h}$. Only this timelike case of Property C is needed below.

The use of those properties is purely on (4) and its real continuations. There is no assumption that the original Wilson observable is a pointlike microcausal field. It follows that at positive timelike points the support of the projection of $\phi\nu$ is invariant under boosts in this coordinate plane. A missing open neighborhood at a point of the orbit would give a common continuation at every other point by the second implication, contradicting (5).

## 4. Undoing the filters

Take $(E,p,q)\in\Sigma$ with $E>|p|$. Choose nonnegative filters supported arbitrarily close to $q$ and strictly positive at $q$. For each filter, $(E,p)$ is in the projected support. Apply a fixed real boost in this plane. By §3 the image is in each of the projected supports. Hence there are actual support points with energy and first momentum arbitrarily close to the image and with spectator momenta arbitrarily close to $q$. By closure the transformed point with the **unchanged** $q$ belongs to $\Sigma$. This step uses positivity of the forward measure to prevent loss by filtering. It does not require a conditional density at a prescribed spectator momentum.

For $E=|p|>0$ the first cone improved in the preceding note gives $q=0$. First perform an arbitrarily small nonzero boost in one perpendicular direction, to which the strict case applies. The changed point now satisfies the strict inequality for the original axis. Apply the desired boost and let the auxiliary boost tend to zero. Thus all finite boosts in any coordinate plane of time and space preserve the positive part of $\Sigma$. The origin, if present, is fixed.

For a timelike point these operations can remove the spatial components successively, since each step can choose $\tanh y=p/E$ for the component being removed. They therefore reach every point on the same positive mass shell. For a nonzero null point first make one chosen spatial component positive by a boost when a spectator is nonzero. If it is the only component and negative, first introduce a nonzero spectator by a perpendicular boost. Remove all other components in turn while keeping the chosen one positive. A boost in the chosen direction scales the resulting null vector by any positive factor. This proves transitivity also on the punctured future null cone and completes (1).

## 5. A test at any momentum for absence of a whole band

For $0\le a<b$ and any nonempty open spatial momentum region $U$, the condition
$$
      \nu\{E>0,\ \mathbf p\in U,\quad
                       a^2<E^2-|\mathbf p|^2<b^2\}=0
$$
excludes every mass in $(a,b)$ globally for this reading. To include the possible null cone when $a=0$ use the open condition $E^2-|\mathbf p|^2<b^2$ with no lower endpoint. At each positive energy outside the vacuum a support point in that band could be moved inside $U$, contradicting the local zero. In the null case use a nonzero point of $U$. Arbitrary smallness of the weight in $U$ is insufficient.

This statement is stable under taking closed unions of the supports. For example a dense family of generating local readings in a common reconstruction would need a single uniform exclusion of the latter kind to imply a positive mass gap. There is no such exclusion proved here, nor any assertion of a full reconstructed continuum theory.

