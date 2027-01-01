# The unique momentum law at a fixed mass

29 December 2026 · Proof for review · [Mass localization](WILSON_CLOCK_MASS_WINDOWS.md) · [Support theorem](WILSON_ALL_MASS_SHELLS.md)

## 1. A real-line equation

For $a>0$, $|b|\le a$, put $\mu=\sqrt{a^2-b^2}$. Here $\mu$ denotes a number. Write $K_{a,b}(dt)=a\,dt/(\pi(a^2+(t-b)^2))$. Seek a probability $\lambda$ on $X>0,Y\in\mathbb R$ satisfying
$$
        X^2-Y^2=2\mu^2,\qquad
                      2K_{a,b}=\int K_{X,0}\,d\lambda+\lambda_Y .    \tag{1}
$$
There is exactly one such law. It can be sampled from a real $U$ with density
$$
                        k(u)=\frac{2}{\pi\cosh(2u)}.                \tag{2}
$$

* If $\mu>0$, let $r$ satisfy $a=\mu\cosh r$, $b=\mu\sinh r$. Then
$$
             X=\sqrt2\mu\cosh(r+U),\qquad
             Y=\sqrt2\mu\sinh(r+U).                                 \tag{3}
$$
* If $\mu=0$, let $\sigma=\operatorname{sgn} b$. Then
$$
                   X=\sqrt2\,a e^U,\qquad Y=\sigma X.               \tag{4}
$$

The law has full support in the entire rapidity parameter for positive mass and the indicated open ray for mass zero. This is a comparison probability obtained from analytic tests on spectral *supports*. It is not the physical spectral measure of a vector.

## 2. Proof of the formulas

Use the strip $0<\Im z<\pi/2$. At its midpoint $z=r+i\pi/4$, harmonic measure gives each edge weight $1/2$ and the real coordinate on either edge has density $k(u-r)$. To see this, map by $\zeta=\exp(2(z-r))$ to the upper half-plane with marked point $i$. The real boundary measure there is $dt/(\pi(1+t^2))$. The substitutions $t=\pm e^{2(u-r)}$ give exactly $k(u-r)/2$ on each edge. This also verifies normalization. The averaging formula applies to any bounded harmonic function continuous up to the two edges at finite points, by the disk mean value formula and bounded convergence after a conformal change. The two exceptional ends have zero harmonic measure.

Take any continuous real function $f$ on the one-point compactified line and its harmonic extension $H(x+iy)=K_{x,y}(f)$ to the right half-plane. With $\mu>0$ use the map
$$
                           v(z)=\sqrt2\mu\cosh z .
$$
Its real part is positive in the strip. At $r+i\pi/4$ it equals $a+ib$ as a complex value. At the bottom and top edges the values are $\sqrt2\mu\cosh u$ and $i\sqrt2\mu\sinh u$. Averaging $H(v(z))$ therefore proves (1) for (3).

For $\mu=0$ use instead the strip $0<\sigma\Im z<\pi/2$ with the marked point $i\sigma\pi/4$ and $v(z)=\sqrt2\,a e^z$. The same boundary values are now $X$ and $iY$ with (4). This proves the probability identity also on the light cone. In both cases the constraint on $X^2-Y^2$ follows by substitution.

## 3. Uniqueness and tails

On the given support $X=\sqrt{2\mu^2+Y^2}$ is determined by $Y$. If two probabilities solve (1), their $Y$-marginal difference $\xi$ satisfies
$$
                   \xi=-\int K_{\sqrt{2\mu^2+y^2},0}\,d\xi(y).
$$
This signed measure has mass zero. If it is nonzero, its positive and negative parts have equal positive mass. The kernel on the right takes each of these parts to a measure with a density strictly positive almost everywhere on the whole real line, since the allowed $X$ are strictly positive. At $\mu=0$ neither part has mass at zero. The two images have strictly positive overlap, so the total variation norm of their difference is strictly less than $\|\xi\|_{\rm TV}$. This contradicts the equality. Equality of marginals gives equality of the two laws.

For clarity, the distribution of $U$ satisfies
$$
   \Pr(U\le u)=\frac2\pi\arctan(e^{2u}),\qquad
   \mathbb E e^{sU}=\frac1{\cos(\pi s/4)}\quad(-2<s<2).
$$
The first is direct integration. The second follows by $t=e^{2u}$ and the elementary beta integral. In particular $\mathbb E X=2a$ and $\mathbb E Y=2b$, but $\mathbb E X^2$ and $\mathbb E Y^2$ both diverge. Thus the mass equality is genuinely an identity for the difference before integration. Treating the separate second moments as finite would already fail on these explicit solutions.

