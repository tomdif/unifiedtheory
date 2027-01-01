# Exact screening can coexist with nearly perfect prediction in a gauge law

27 December 2026 (New York) · Counterexample for review · [Alternating-band test](WILSON_GUARD_GAP.md) · [Contour proof](WILSON_GUARD_CONTOURS.md)

## 1. Which implication fails

Consider the four-dimensional periodic link lattice of even side $r\ge16$ with group $SU(2)$. The following is an **auxiliary action**, distinct from Wilson's. It has all of these properties.

* Its link density is strictly positive and analytic, with finite interaction range, invariant under local gauge transformations and all lattice translations. The one-link conditional densities and their reciprocals are uniformly bounded in volume.
* Time transfer is positive semidefinite. Given two time bands separating two parts of the time circle, there is exact conditional independence across the bands. One full time slice per separating band already suffices.
* Two events read on separate complete time slices, even at distance $r/2$, have probabilities tending to $1/2$ and disagreement exponentially small in $r$. The events can respect **all spatial translations**. They violate [the disagreement requirement](WILSON_GUARD_GAP.md#1-a-binary-test-on-an-ordinary-four-cube) on large cubes.

This rules out obtaining that requirement solely from the listed properties, even with zero error in conditional band locality. The example is anisotropic and makes no claim to the Wilson ultraviolet law or the selected construction.

## 2. A smooth periodic action

Write the coordinates as $(x,y,z,t)$. At each vertex take $X_{xyzt}$ to be half the real trace of the positively oriented elementary plaquette in the $xy$ plane. Put
$$
                K=2^{200},\quad f(X)=\tanh(KX),\qquad
                          \lambda=1-2^{-14}.
$$
Multiply product probability Haar by the following weight and normalize:
$$
       \prod_{x,y}\prod_{v\sim v'}
         [\,1+\lambda f(X_{xyv}) f(X_{xyv'})\,],
                             \qquad v=(z,t).                       \tag{1}
$$
The undirected bonds run once over the nearest neighbors of the $zt$ torus. Every factor lies in $[2^{-14},2]$. Each $x$ or $y$ link affects two plaquettes in this list and at most eight factors. The other links are free. In particular one-link conditional density ratios are at most $2^{120}$, independently of $r$. All functions in the density are real analytic and gauge invariant. The unused links can be included as independent Haar data in the bands.

Within each time slice split the positive spatial weight equally between the neighboring transfers. The cross kernel is a product of $1+\lambda f(X)f(X')$, each a sum of two real rank-one positive kernels. Expanding proves positivity, preserved by multiplying on the two sides by identical square roots of the spatial weight. The circular conditional independence follows from this nearest-slice factorization. This is an exact example with the hypotheses on band geometry in [the finite propagation proof](WILSON_GUARD_PROPAGATION.md).

## 3. Comparing the full plaquette-scalar law with independent planes

There is a finite-torus point to check in (1). The plaquette traces in an $xy$ torus under product link Haar are dependent. We compare their actual joint law, after weighting, to the reference law $\nu$ obtained by starting with independent scalars of distribution
$$
                \rho(dX)=(2/\pi)\sqrt{1-X^2}\,dX,\qquad |X|\le1
$$
and weighting by (1). Under $\nu$ there are $r^2$ independent copies of a single $zt$ spin plane. The following estimates apply to all of them.

Given all scalars outside one $xy$ slice, its reference law is a product of densities relative to $\rho$. Each has unnormalized weight
$$
                 g(X)=\prod_{j=1}^4(1+\lambda b_j f(X)),
                                            \qquad |b_j|\le1 .
$$
Write $h=g/\int g\,d\rho$. Always $2^{-56}\le g\le16$ and $h\le2^{60}$. In addition, for a normalized step function $h_0$ constant on each half interval, obtained by using $\operatorname{sign}X$ in place of $f(X)$, we have
$$
                  \|h-h_0\|_{L^2(\rho)}\le 1/100.                 \tag{2}
$$
Indeed before normalization the absolute difference is bounded by $32|f(X)-\operatorname{sign}X|$. On $|X|\ge2^{-180}$ this last absolute value is at most $2e^{-2^{21}}<2^{-180}$, and the complement has mass at most $2^{-179}$. Thus the $L^2$ difference before normalization is at most $2^{-83}$. Since $\|h_0\|_2\le\sqrt 2$, subtracting the normalized functions costs at most $(1+\sqrt2)2^{56}$ times that difference. This proves (2).

Let $\chi_d$ denote the real $SU(2)$ character in dimension $d$, so $\chi_d(\cos\theta)=\sin(d\theta)/\sin\theta$. This formula and the density of $\rho$ give orthonormality, and $|\chi_d|$ is even. It follows from (2) that
$$
                 \int|\chi_d|h\,d\rho
                   \le \int|\chi_d|\,d\rho+.01\le1.01 .           \tag{3}
$$
For one $xy$ slice with $n=r^2$ faces the density of all scalars under product link Haar relative to $\rho^{\otimes n}$ is
$$
                1+\delta_v=\sum_{d\ge1}
                         \prod_{x,y}\frac{\chi_d(X_{xyv})}{d}.     \tag{4}
$$
One verification is to test against products of face characters. Integrate one link at a time. Its two orientations on the incident faces are opposite, so matrix coefficient orthogonality forces the dimensions to agree across the link and contracts the two index pairs with factor $1/d$. The connected dual graph forces a common $d$. The contracted index loops run once per vertex, contributing $d^{r^2}$ against $d^{-2r^2}$ from the edges. The resulting coefficient $d^{-n}$ is exactly the one displayed. These characters are polynomials spanning every degree in $X$, so the moments determine the law on the compact cube. The series is absolutely integrable term by term in summed $L^1$ by $\sum d^{-n}<\infty$. This also proves positivity almost everywhere through equality to the probability law.

By (3) and conditional independence on the reference slice,
$$
         \mathbb E_\nu(|\delta_v|\mid\text{other slices})
           \le\sum_{d\ge2}(1.01/d)^n\le 2(.51)^n .
$$
For the last inequality use the first term and the integral from 2 to infinity. The true law of the scalars has density proportional to $J=\prod_v(1+\delta_v)$ relative to $\nu$, since the original $xy$ link sets at different $v$ are disjoint. Expand the product, take absolute values term by term and condition away one distinct slice at a time. Thus
$$
          \mathbb E_\nu|J-1|\le [1+2(.51)^{r^2}]^{r^2}-1
                          \le4r^2(.51)^{r^2}.
$$
The last inequality uses $e^x-1\le2x$ for $0\le x\le1$. The right side is below $1/2$. Dividing by $\mathbb E_\nu J$ changes the TV bound to at most $8r^2(.51)^{r^2}$ since $\mathbb E|J-\mathbb EJ|\le2\mathbb E|J-1|$.

## 4. Spatially invariant bits

At each $(x,y)$ take the majority of $\operatorname{sign}(X_{xyzt})$ over $z$ at time $t$, breaking a tie by the sign of the sum of the $X$ values. Zero sums have probability zero. Denote the resulting sign by $M_{xy}(t)$. Under $\nu$ each is fair by spin reversal of that plane. By [the contour calculation](WILSON_GUARD_CONTOURS.md), at any two times $t,t'$ the probability in one plane that the signs differ is at most $C e^{-c r}$ with numerical constants. Hence the two events
$$
                  \left\{\prod_{x,y} M_{xy}(t)=1\right\},\qquad
                  \left\{\prod_{x,y} M_{xy}(t')=1\right\}
$$
are fair under $\nu$, and their disagreement is at most $C r^2 e^{-c r}$ by a union bound. These products respect all spatial translations and all link gauge transformations. Transfer back using §3. Both probabilities tend to half and disagreement is exponentially small under the actual link law. If necessary complement both events to use the half interval in the agreement test.

One can use just one time in each of the two records of [the test](WILSON_GUARD_GAP.md). For $k\le r$ and $u\ge1$ its relative disagreement bound is at least $52/r$. The example therefore fails the test at large $r$. This identifies the need for a dynamical or action-specific input beyond conditional locality and time positivity. It says nothing about whether similar bits occur for the isotropic Wilson action.
