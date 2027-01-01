# Exact loop controls for the two-time information test

29 December 2026 · Finite calculations · [Mixed derivative](WILSON_TWO_HEAT_TIMES.md) · [Random pair test](WILSON_RANDOM_LINK_INFORMATION.md)

## 1. Arbitrary simple cycles

Use two vertex-disjoint simple oriented cycles of lengths $m,n\ge4$. Let $x,y$ be the real parts of their holonomies. Put on the two records the density
$$
                         1+c x y,\qquad |c|<1,
$$
relative to product Haar. This is a gauge-invariant test law and has Haar marginals. It is not asserted to be an ordinary Wilson marginal. Under independent Haar the variables $x,y$ are independent first coordinates of uniform unit quaternions. Write $B_k=\mathbb E x^{2k}=\binom{2k}k/((k+1)4^k)$, by the density $2\sqrt{1-x^2}/\pi$.

Smoothing the two sides replaces $c$ by $r=c\exp(-3ms-3nt)$ since each link variable enters linearly in the relevant quaternion components. Thus for every pair $i,j$,
$$
   \nabla_i\nabla_j\log p_{s,t}
       =\frac{r\,\nabla_i x\otimes\nabla_j y}{(1+rxy)^2}.
$$
The gradients have squared lengths $1-x^2$ and $1-y^2$. Integrating against the smoothed law cancels one power of the denominator in the square. The mean at fixed times becomes
$$
       \sum_{k\ge0}\binom{2k+2}2 r^{2k+2}(B_k-B_{k+1})^2.
$$
All surviving coefficients are nonnegative, and the odd terms integrate to zero by Haar symmetry. Multiply by $2mn$ and integrate the two heat times on the positive quadrant. The coefficient of $c^{2k+2}$ is
$$
    \frac{\binom{2k+2}2(B_k-B_{k+1})^2}{18(k+1)^2}
            =\frac{B_{k+1}^2}{(2k+1)(2k+2)}
$$
by $(2k+1)(B_k-B_{k+1})=3 B_{k+1}$. This is exactly the direct expansion of $\mathbb E_{\rm Haar}(1+cxy)\log(1+cxy)$.

## 2. Two distinct limitations

When $m=n=4$ and $c\ne0$, the RMS of the **unscaled** mixed derivative is asymptotic to $(3/4)|c|e^{-12(s+t)}$ as both times grow. This shows that 12 in [the gauge estimate](WILSON_FOUR_LINK_SCORES.md#2-four-factors-at-large-heat-time) is sharp for such an estimate on the whole class. Indeed the law can be represented by a finite mixture of products with positive one-link densities at sufficiently small $|c|$. Expand the two traces into a finite signed sum of products of quaternion coordinates, one per edge. For a single product absorb its sign into one coordinate and use densities $1+\alpha\sigma_e X_{e,l_e}$ with $0<\alpha<1$ and random signs uniform subject to product one. Their averaged product is one plus $\alpha^{m+n}$ times that signed monomial. A convex mixture with Haar realizes the desired coefficients when the sum of their absolute values is small enough.

When both cycles are rectangles of length six, the limiting normalized score in [the high-noise formula](WILSON_FOUR_LINK_SCORES.md#3-the-leading-term-and-the-limit-at-high-noise) vanishes while the information is strictly positive at $c\ne0$. The same remains true with all missing links of each surrounding lattice record included as independent Haar variables. Every comparison of elementary plaquettes on the two sides sees zero covariance since no elementary plaquette covers an entire length-six cycle. Taking many independent copies on separated vertex sets makes the information as large as desired without changing that conclusion. The full average in the test is essential.

[Checks](scripts/wilson_two_heat_checks.py) · [Data](data/wilson_two_heat_checks.json) · [Lean](UnifiedTheory/Audit/WilsonTwoHeatBounds.lean) · [Axiom list](scripts/CheckWilsonTwoHeatBounds.lean)

