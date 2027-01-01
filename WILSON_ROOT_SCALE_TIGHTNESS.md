# Tightness at the scale of the ordinary curvature fluctuations

28 December 2026 · Analytic argument for review · [Growing boxes](WILSON_GROWING_ROOT_FLATNESS.md) · [Interior density bound](WILSON_INTERIOR_ACTION_DENSITY.md) · [Separated cost](WILSON_SEPARATED_CHARGE_COST.md)

## 1. A small multiple of the quarter-power radius

Keep all assumptions of [growing-root flatness](WILSON_GROWING_ROOT_FLATNESS.md#1-scale-of-the-conclusion) on the four-dimensional $SU(2)$ Wilson torus. Let $\nu$ be the root law tilted by $a_i^2$ or $|c_i|^2$, normalized as in [the action floor](WILSON_ROOT_ACTION_FLOOR.md#1-root-selection-and-the-lower-tail). Write $E_s(i)$ for the sum of squared plaquette chords on sites within maximum distance $s$ of the starting vertex. This is twice the price and has no $\beta$ factor. Then
$$
        \lim_{t\downarrow0}\limsup_{\beta\to\infty}
                \mathbb E_\nu E_{t\beta^{1/4}}(i)=0 .               \tag{1}
$$
The order of limits in (1) does not permit setting $t$ to a fixed positive number and claiming convergence to zero.

To prove this, in §§4–5 of the growing-box proof choose $L=\lfloor\beta^{1/4}\rfloor$, and replace the scalar cutoff there by one through Euclidean radius $4tL$, zero at radius $2L$, and linear in log radius between. Fix $t\in(0,1/8)$ before taking limits. The vector map $x\mapsto x\chi_L(|x|)$ stays uniformly Lipschitz, the bounds on its support and size stay valid, and the variance proof uses only these bounds and $|\chi_L|\le1$. Thus the growing moment test still gives zero in the limit after normalization. In the finite difference of the vector, the term containing a difference of cutoffs now costs at most
$$
          C S(B_{4L}(i))/\log(1/(2t))
$$
by the log slope, with $C$ independent of $t$ for sufficiently large $L$ at fixed $t$. The term paying for omitted incident faces still tends to zero. The scalar row estimate applies unchanged. Its conclusion for the expected cutoff price is now a limsup bounded by $C'/\log(1/(2t))$ using the uniform bound in §2 there. The plateau contains the cube of radius $t\beta^{1/4}$ since Euclidean distance is at most twice maximum distance plus the midpoint shift. The same transfer by conditional Bessel and the six incident faces works for $c_i$. This proves (1). In particular the total price tends to zero in mean for **every** radius $o(\beta^{1/4})$ by monotonicity.

## 2. Tightness near the marked site

For $c_i$ with the same hypotheses, we obtain tightness uniformly over the choice of radius. The supremum here is outside the probability.
$$
       \boxed{\displaystyle
       \lim_{K\to\infty}\limsup_{\beta\to\infty}
       \sup_{1\le r\le\beta^{1/4}}
              \nu\!\left(\beta E_r(i)>K r^4\right)=0 .}             \tag{2}
$$
In fact, after discarding any fixed fraction of mass, the remaining submeasure will have a common mean bound for all these radii. We do not interchange the mean and the supremum.

Normalize $\sum_i\|c_i\|^2=1$ and fix a small tolerated loss $\eta>0$. Choose the small action parameter $\delta$ of [the interior density argument](WILSON_INTERIOR_ACTION_DENSITY.md) first, then a small constant $t>0$ by (1). Take $l$ a dyadic integer between $t\beta^{1/4}/2$ and $t\beta^{1/4}$. With $t$ small enough the probability of $E_{4l}(i)>2\delta^2$ is eventually below $\eta$.

Use $f_i=6\beta(L_i+6\beta)^{-1}c_i$ with the [configuration diffusion](WILSON_LOCAL_COLOR_SMOOTHING.md#1-the-localized-inequality) acting on the links based in $B_{2l}(i)$. By [stability (3)](WILSON_CRITICAL_LINK_COLOR.md#3-stability-under-resampling) and the unweighted part of the smoothing estimate,
$$
       \sum_i\|f_i-c_i\|^2=o(1),\quad \sum_i\|f_i\|^2\le1,\quad
                      \sum_i\|D_{B_{2l}(i)} f_i\|^2=O(\beta).
$$
Thus the joint densities $|f_i|^2$ and $|c_i|^2$ differ in $L^1$ by $o(1)$. The [interior estimate](WILSON_INTERIOR_ACTION_DENSITY.md#1-result) produces a weight $0\le u_i\le |f_i|$ losing at most $2\eta+o(1)$ of the normalized mass, with $u_i$ supported on $E_{4l}(i)\le4\delta^2$ and
$$
              \sum_i\mathbb E u_i^2 E_r(i)
                          \le C_{\eta,t}\, r^4/\beta
                                  \qquad (1\le r\le l).             \tag{3}
$$
All choices may depend on the loss, never on $r$ or the mesh after these choices. For the original $\nu$ one may take the pointwise minimum of these squared weights and $|c_i|^2$, preserving (3) and losing only $o(1)$ further mass. At radii from $l$ to $\beta^{1/4}$ the bound for that submeasure follows from the $O(1)$ mean at the largest radius in [the growing-box argument](WILSON_GROWING_ROOT_FLATNESS.md#2-a-uniform-bound-on-larger-boxes) and the transfer of the incident faces. Markov's inequality followed by $\eta\downarrow0$ proves (2).

In particular any fixed number of faces at fixed displacement from the marked link have $\sqrt\beta$ times their chords bounded in probability under the color law. There is no identification of their joint law as a Gaussian in this argument.
