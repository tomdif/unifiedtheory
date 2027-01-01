# Polynomial local information and zero-momentum tests suffice on long rectangles

28 December 2026 · Conditional proof for review · [Fixed patches](WILSON_FIXED_WALL_PATCHES.md) · [Single closing](WILSON_SINGLE_KLEIN_CLOSING.md) · [Scope](WILSON_LOCAL_WALL_GUIDE.md)

## 1. Statement

Take the common rectangular extraction of the second link, with $Q$ sufficiently large, $P=1+Y(1/8;1,1,1)\le c_*Q^4/(1+\log Q)^5$, and small enough $c_*$. The physical width $r$ is an integer with $20\le r\le Q^2$. As before energy is measured in inverse units of $r$. For fixed $a\ge0$ and $d>a+3$, set
$$
 \delta=Q^{-d},\quad B=2^{\lceil(d+5)\log_2 Q\rceil},\quad
     T_*=\lceil QB/\delta\rceil,\quad \tau=\lceil Q^3\rceil,\quad
                          L=r\tau .
$$
Use only these direct energy tests:
$$
      G_0(B)\ge100\delta,\qquad
      G_I\ge Q \quad\text{on the invariant grid through }11B
                                   \text{ and at }14T_* .           \tag{1}
$$
They are on the neutral space at **zero momentum**, with all site parities for $G_0$ and only invariants of the three site reflections and transverse exchange for $G_I$. The ordinary Perron state is removed once. The [invariant grid](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) uses a sufficiently small fixed parameter.

In addition require just the following information estimate on the stationary cylinder at $(r,r,rB)$, with the lists in [the fixed patch definition](WILSON_FIXED_WALL_PATCHES.md#1-geometry-on-the-original-links), and a fixed $C$:
$$
       \boxed{\displaystyle
       \limsup_{\rm mesh}\frac{1}{2r^2 L}
                 \sum_{i=1}^{2r^2 L} I(W_i;O_i\mid P_i)
                      \le C Q^a .}                                 \tag{2}
$$
All variables in one summand occupy a box of bounded physical diameter. Neither the period $rB$ nor the length $r\tau$ is the diameter of the measurement. The expectation still uses the actual surrounding cylinder. The estimate concerns the full fine link arrays inside each list.

**Conditional conclusion.** Equations (1) and (2) imply a uniform positive physical spectral gap in the neutral sector of all sufficiently large even cubes at sufficiently fine meshes of this extraction. As before one successful choice with slack and large enough $Q$ suffices. The continuum field consequence needs the [additional local and reconstruction hypotheses](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables). The gap tests, the local information bound and the common extraction assumptions are unproved for this application.

## 2. Proof

Use (2) of [the fixed patch calculation](WILSON_FIXED_WALL_PATCHES.md#3-consequence-for-a-later-closing) with $l=n\tau$, $k=3nT_*/2$ on compatible meshes. This gives
$$
     \limsup_{\rm mesh}[-\log J(3T_*,B)]
                \le 2Y(2\tau;1,1,B)+4r^3\tau C Q^a .
$$
The second term is $O(Q^{9+a})=o(QB)$ by $r\le Q^2$ and $d>a+3$. For the first use the [square comparison](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle). With $B\ge2\tau$ and the ordinary planar subtraction,
$$
 \begin{aligned}
       Y(2\tau;1,1,B)&\le D(B,2\tau)=D(2\tau,B)\\
            &=B h(2\tau)+Y(B;1,1,2\tau)\\
            &\le BP/(8\tau)+2P+(P/2)\log(2\tau)=o(QB).
 \end{aligned}
$$
Indeed $P/(Q\tau)\to0$, and $Q B\ge Q^{d+6}$. The fixed numerical cost $10^{-12}\delta T_*$ in [the single-closing estimate](WILSON_SINGLE_KLEIN_CLOSING.md#1-one-rectangle-for-the-weak-tests) is therefore eventually larger than the entire upper bound. Applying that result proves the implication. All bounds are taken first at the specified fixed geometry for each $Q$.

One can also use a fixed weaker power of the available budget by increasing $B$. For example it is enough that the local mean have upper bound $C Q^a B^\eta$ for a fixed $0\le\eta<1$ if $(1-\eta)(d+5)>8+a$. In particular a uniform polynomial bound in $r$ alone, without a specified exponent, would suffice at the corresponding choices of lengths.

## 3. What must survive the mesh limit

A finite entropy bound per link growing as any positive power of the inverse spacing gives no estimate of type (2) by summing. Even a logarithm diverging in the mesh limit would be insufficient for (2). A direct cutoff-independent upper bound could instead use a density ratio approximating the law of $W_i$ given $P_i,O_i$ by a law depending only on $P_i$. Any such kernel with expected relative entropy bounded by the right side of (2), averaged over patches, suffices by the conditional entropy chain rule. A bound for an observable obtained by rounding or projecting the three arrays is not an upper estimate for the full conditional information.
