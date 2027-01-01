# One numerical four-cut inequality and qualitative tests at Fibonacci lengths

27 December 2026 (New York) · Conditional proof for review · [Four consecutive cuts](WILSON_FOUR_CUT_ANGLES.md) · [Longer bridges](WILSON_BRIDGE_AGREEMENT.md) · [Full exterior](WILSON_EXTERIOR_PREDICTION.md) · [Selected fields](WILSON_LOCAL_TO_SELECTED.md)

## 1. Statement

Take the original four-dimensional Wilson cubes on the same family as the reconstruction and fix a positive **even** physical integer $\ell$. Read the complete spatial cuts at spacings that are multiples of $\ell$, with full spatial size and physical time period $P$. Use the hypotheses of [the two-direction exterior theorem](WILSON_TIME_EXTERIOR.md#1-an-estimate-without-a-history) or [the full exterior theorem](WILSON_EXTERIOR_PREDICTION.md#1-a-bound-against-the-entire-fine-exterior) and of [the passage to selected fields](WILSON_LOCAL_TO_SELECTED.md#1-statement). The exterior theorem is only needed in the following weak form: for bounded local time differences $B=(F-\tau_\ell F)/2$, their conditional means given the two cuts at the ends of an interval enclosing their support tend to zero in $L^2$, in ordered upper limit and then as both distances to the ends grow to infinity.

Here are two additional **open Wilson estimates**. All distances in the list are given in units of $\ell$. At each four-cut geometry write $I$ for the two outer cuts, $X,Y$ for the two inner cuts, in time order. The observations are on a common ordinary cube.

1. At gaps $1,1,1$, for every $|A(X,I)|\le1$ require
$$
    \mathbb E\operatorname{Var}(A\mid Y,I)
         \ge (1-\rho^2)\mathbb E\operatorname{Var}(A\mid I)-o(1),
                   \qquad 0<\rho<1/2.                             \tag{1}
$$
The error is uniform in the bounded tests and tends to zero in ordered upper limit. Thus the required fraction exceeds $3/4$ strictly.
2. At gaps $a,b-a,a$ for successive Fibonacci numbers $a,b$ starting at $2,3$, require only the [qualitative agreement test (1)](WILSON_BRIDGE_AGREEMENT.md#1-a-test-with-no-required-rate). If bits on $(X,I)$ and $(Y,I)$ agree with probability tending to one, then a bit on the two pins alone must match them up to vanishing probability. This is required at each fixed geometry, with no prescribed rate as $a$ grows.

Then the selected physical mass above zero satisfies
$$
       \boxed{\displaystyle
          m\ \ge\ \ell^{-1}\operatorname{arcosh}\frac{1}{2\rho}
            =\ell^{-1}\log\frac{1+\sqrt{1-4\rho^2}}{2\rho}.}       \tag{2}
$$
For $\rho=2/5$ this would give $(\log2)/\ell$. The result involves no quantitative agreement estimates on macroscopic time distances. The spatial extent still goes to infinity. In particular typical values for a few smooth or low-dimensional probes do not verify the hypotheses.

## 2. Proof

Use a positive-time real reading $|F|\le1$ on a fine cylinder with fixed bounded physical support. Put $B=(F-\tau_\ell F)/2$. Set
$$
       G=\Theta B,\qquad H=\tau_{n\ell}B
$$
for fixed integer $n\ge1$. Use the interval of $a+b$ steps from [the bridge proof](WILSON_BRIDGE_AGREEMENT.md), translated to have zero at a cut nearest its center, with $a+b$ sufficiently large at fixed $n$ and support. First hold the interval fixed while the lattice is refined and the whole cube grows.

Let $f,g$ be the respective conditional means of $G,H$ given the full list of cuts in the interval. Conditional on these cuts the fine time arcs between successive cuts are independent by Wilson factorization, including the integrated temporal links. Thus $\mathbb E[GH]=\mathbb E[fg]$. Moreover $f$ uses only the cuts at the ends of the arcs through the first support, including any cuts in the support, and similarly for $g$. If the first lies in $[-d\ell,0]$ and the second in $[n\ell,(n+d)\ell]$ for a fixed integer $d$, their index sets have at most $d+1$ members each and are separated by at least $n$. One can enlarge $d$ for boundary links. Conditional means given just the two pins $I$ are unchanged by this first projection.

Apply [the bridge covariance bound (3)](WILSON_BRIDGE_AGREEMENT.md#3-the-covariance-after-removing-the-pins) with
$$
                             r=\frac{1-\sqrt{1-4\rho^2}}{2\rho} .
$$
Then send the interval length through the listed values to infinity at fixed $n$. The two endpoint means have vanishing norm by the exterior theorem, applied also to the reflected and translated readings. The left side below does not depend on the interval chosen. We get
$$
    \overline{\lim}\ |\mathbb E[(\Theta B)\tau_{n\ell} B]|
               \le \frac{(d+1)^2}{\sqrt{1-4\rho^2}}\, r^n .        \tag{3}
$$
Complex readings obey the same estimate with an extra factor four by expansion. The denominator in (3) and the support factor are fixed with respect to $n$.

The left pairing at finite mesh is the integral of $x^n(1-x)^2/4$ against the positive reflected measure of $F$, with $x=e^{-\ell E}$ for the signed transfer energy difference. A positive mass on any compact subinterval of $(r,1)$ contradicts (3) by taking $n$ large. Equivalently this argument bounds the ordered upper limit of the unfiltered mass of every compact band in $(0,-\log(r)/\ell)$ by zero. No subsequential choice of a stationary state or normalization by a small variance is needed. The hypotheses of the [local passage](WILSON_LOCAL_TO_SELECTED.md) now give (2).

## 3. A sharp check

Use the [independent binary transfer rings](WILSON_PREDICTION_THRESHOLD.md) with step parameter $t\in(0,1)$, identifying one step with $\ell$. At the four consecutive cuts the conditional correlation given the two pins is $t/(1+t^2)$ for each choice of the pins by the explicit covariance formula there. The single-sign centered spaces are one-dimensional. The formula (2) gives exactly $-\log t/\ell$, the true energy. Here the weak endpoint conclusion of §1 holds directly from the binary kernel powers.

For a finite product this computation tensorizes with the largest correlation. Even on the gapless sequence of products in that example, the agreement test at each fixed longer geometry holds quantitatively. The conditional correlation of each component is
$$
     t^{b-a}\frac{1-t^{2a}}{1-t^{2b}}
        =\frac{\sinh(a|\log t|)}{\sinh(b|\log t|)}\ \le\ a/b<1 .
$$
Again take the largest correlation. This bounds the residual fraction away from zero, so majority prediction works. At consecutive cuts the critical value $1/2$ is approached as $t\uparrow1$. The borderline coefficient $3/4$ in (1) is valid throughout the gapless sequence, while every strictly larger coefficient fails with nonvanishing deficit on some **fixed** component. These checks concern the sharpness of the projection calculation for general transfer models. They are not tests on Wilson configurations.

