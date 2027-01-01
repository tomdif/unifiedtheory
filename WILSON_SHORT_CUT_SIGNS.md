# Detecting a small vacuum weight by signs at a shorter distance

27 December 2026 (New York) · Proof for review · [Opposite cuts](WILSON_CUT_COSINES.md) · [Application at a growing gap](WILSON_CONSTANT_CUBE_BOUND.md)

## 1. A positive-kernel inequality

Take the ordinary Wilson transfer on a fixed spatial torus divided by its Perron root. Use the finite-kernel hypotheses of [the cosine comparison](WILSON_CUT_COSINES.md). Write $K_t$ for the kernel of the $t$-th power, $z(t)$ for its trace, $Y(t)=\log z(t)$ and $X_j$ for the full spatial cut at tick $j$ under the periodic law of length $s$. Use the notation
$$
              S_g=\sup_{f=\pm1}\operatorname{Cov}(f(X_0),f(X_g))
                       \qquad(1\le g\le s/2).
$$
Signs need depend only on the gauge orbit. For $s-g$ even we have
$$
 \boxed{\displaystyle
       1-\frac1{z(s)}
          \le S_g+\sqrt{1-\frac{z(s)}{z(s-g)}}
          \le S_g+\sqrt{\frac{2g}s\,Y(s/2)} .}                    \tag{1}
$$
Here take $s$ even as well, or use spectral interpolation at $s/2$. The left side is the probability of all levels except the Perron level in the thermal counting measure. For $2gY(s/2)/s$ small, a tiny Perron probability therefore forces **almost perfect agreement on an almost balanced bit**. More precisely a covariance at least $1-\delta$ implies both $2\Pr\{f(X_0)\ne f(X_g)\}\le\delta$ and $|\mathbb E f(X_0)|\le\sqrt\delta$. One can allow arbitrary slack when using a supremum.

Put $d(x)=K_{s-g}(x,x)$, $e(x)=K_s(x,x)$, $z=z(s)$. The two-cut law $\nu$ has density $K_g K_{s-g}/z$ and each marginal has density $e/z$. Write $\nu_0$ for the product of the marginals. Use unit vectors
$$
        v_x=K_{(s-g)/2}(x,\cdot)/\sqrt{d(x)},\qquad
        R(x,y)=\langle v_x,v_y\rangle
                    =K_{s-g}(x,y)/\sqrt{d(x)d(y)} .
$$
Thus $0<R\le1$ and $0<e\le d$ by positivity and the diagonal spectral expansion. Operator contraction at times $g$ and $s-g$ gives
$$
       \mathbb E_\nu\frac1R=\frac{\langle\sqrt d,K_g\sqrt d\rangle}z
                                        \le\frac{z(s-g)}z,\qquad
       \mathbb E_{\nu_0}R=
           \frac{\langle e/\sqrt d,K_{s-g}(e/\sqrt d)\rangle}{z^2}
                                        \le\frac1z .
$$
For Gaussian hyperplane signs of these unit vectors, the mean product of the signs is $\varphi(R)=2\arcsin(R)/\pi$. Use a common Gaussian process as in [the opposite-cut proof](WILSON_CUT_COSINES.md#2-the-gram-vectors-of-a-positive-square-root). On $[0,1]$,
$$
                   1-\sqrt{1-R}\le\varphi(R)\le R .
$$
The upper bound follows by convexity. For the lower bound set $R=\cos\theta$, $0\le\theta\le\pi/2$, and use $\sqrt2\sin(\theta/2)\ge2\theta/\pi$ by concavity on $[0,\pi/4]$. Jensen gives $\mathbb E_\nu R\ge z/z(s-g)$ and bounds the expectation of the square root by the square root of the expectation. Subtracting the product-law mean proves the first inequality of (1). Convexity of $Y$ between $s/2$ and $s$, followed by $1-e^{-x}\le x$, gives the second.

## 2. Extracting both tests from one pair of arcs

For $16\mid s$ write $m=s/2$ and let $D_l$ denote the supremum over real symmetric tests $|f|\le1$ of
$$
       \operatorname{Cov}\big(f(X_0,X_l),\, f(X_m,X_{m+l})\big).
$$
Impose independent spatial gauge invariance at the two arguments. For $l=m-g\ge s/4$ and $g$ even,
$$
                  \boxed{\qquad D_{s/4}\le D_l,\qquad
                                  S_g\le 2D_l .\qquad}            \tag{2}
$$
For the first inequality, view the two arcs of length $s/4$ centered inside the longer arcs of length $l$. The common offset is integral. Given the four end cuts of the longer arcs, the interiors are conditionally independent by the circular Markov property. Replace the original reading by its conditional bridge mean given the end cuts of its longer arc. This preserves the covariance, real bound, gauge invariance and symmetry under reversal. For the second inequality take the pair reading $(f(x)+f(y))/2$ for any single sign. Its covariance is one half the covariance at separation $m$ plus one half that at separation $g$. Both are nonnegative by expanding the centered single-cut multiplication operator in the real transfer basis. This gives (2).

If the measured quantity is the covariance supremum just for symmetric **events** rather than real readings, multiply that supremum by four to bound $D_l$. Indeed the opposite pairing on symmetric tests is positive semidefinite by the trace of a square as in [the diagonal comparison](WILSON_LAG_VARIANCE.md#3-a-product-of-three-likelihood-comparisons). Centering is linear. Use Cauchy–Schwarz for that form and integrate the level events over $[-1,1]$. Conversely an event gives a reading by doubling its indicator and subtracting one.

In (1) and (2) every comparison uses one original ring. No independence between nonoverlapping spatial patches is imposed.
