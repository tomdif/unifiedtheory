# Sharp bridge rates and an equal-rate variant

27 December 2026 (New York) · Mathematical checks for review · [Wilson criterion](WILSON_BIASED_BRIDGE.md) · [Tilted estimate](WILSON_TILTED_DISSIPATION.md) · [Finite checks](WILSON_BRIDGE_WEIGHT_CHECKS.md)

## 1. Matching the exponent

Take the positive binary transfer chains of [the earlier sharpness example](WILSON_PREDICTION_THRESHOLD.md) at cut spacing one. Let $0<t<1$ be their one-step correlation parameter and let both ends of a length-$(n+1)$ interval be fixed arbitrarily. Every interior configuration has positive conditional probability. With $a=t/(1+t^2)$ we have
$$
             P_i X_i=a(X_{i-1}+X_{i+1}).
$$
In particular the conditional up probability increases in each neighbor. Use the rates $w_i$ in [the bridge test](WILSON_BIASED_BRIDGE.md) for target $\theta>0$. If $t=e^{-\theta}$ then $a=(2\cosh\theta)^{-1}$. With $c_i=e^{-i\theta}$, the centered reading
$$
              A=\sum_{i=1}^n c_i(X_i-\mathbb E[X_i\mid X_0,X_{n+1}])
$$
satisfies $KA=A$. Indeed on the coefficients the generator acts by
$$
        (K_{\rm lin}c)_i=w_i c_i-a(w_{i-1}c_{i-1}+w_{i+1}c_{i+1}).
$$
The claimed eigenvalue is precisely the recurrence for the rates. End terms drop out on centering. If $t>e^{-\theta}$ the vector on the right is strictly below $c$ in each component. There is a direct negative certificate using the same $A$:
$
 \|KA\|^2-\langle A,KA\rangle
   =\sum_i w_i c_i\big((K_{\rm lin}c)_i-c_i\big)
                             \|D_i X_i\|^2<0 .
$
Indeed $D_i$ kills $X_j$ for $j\ne i$ and the conditional variance of $X_i$ is strictly positive. Scale $A$ by $1/(2n)$ to bound it by one independently of the period. This violates (2) there with a deficit bounded below for all large periods, since even one fixed pair of pins has positive limiting probability.

For $t\le e^{-\theta}$ all eigenvalues off constants are at least one. Couple ordered chains with the same Poisson clocks and the same uniform random numbers at each update. Order is preserved. The drift of the positive weighted difference of the two readings with coefficients $c_i$ is at most its negative because $K_{\rm lin}c\ge c$. Thus the mean difference decreases by at least a factor $e^{-u}$ after duration $u$. Couple chains starting at top and bottom and squeeze every other starting point between them. The probability of disagreement is bounded by the expected difference divided by $2\min_i c_i$. The oscillation of the heat evolution of any bounded function therefore decays as $O(e^{-u})$. Apply this to each nonconstant eigenfunction on the finite space. Consequently (2) holds, with equality on a nonconstant function at the matching mass. The conditional variance inequality also holds with constant one.

One may take finite independent products, using a common site clock for all components and independent uniform numbers across components. Sum the ordered distances and repeat the argument. Conversely a reading of one slower component alone violates the threshold. For example a growing list with parameters $e^{-1/j}$, $j=1,\dots,K$, $K\to\infty$, fails every fixed target $\theta>0$ by a **fixed** index $j>1/\theta$. In the infinite-period limit the $j$-th autocorrelation at integer lag $k$ is $e^{-k/j}$, giving no uniform positive mass. This checks both the sharp exponent and the role of absolute errors. Good behavior on each of a few chosen components could miss the violation.

## 2. A sufficient test with all rates equal

Instead of the weighted test let $L=\sum_{i=1}^n D_i$ on the one interval. Suppose that uniformly on the bounded readings in the bridge test
$$
          \|Lh\|^2\ge\gamma\,\langle h,Lh\rangle-o(1),\qquad
                       \gamma>\frac{6}{(n+1)(n+2)} .              \tag{1}
$$
Then there is a positive rate under the same other assumptions. More precisely let $w_i(s)$ denote the bridge weights chosen for target $s>0$. For **any** $s$ with
$$
       \gamma>\Gamma_n(s)=
             \frac{\sum_{i=1}^n e^{-2si}}{\sum_{i=1}^n e^{-2si} w_i(s)}
                                                                    \tag{2}
$$
the lower bound is $s/\ell$. At $s=0$ the denominator is $n(n+1)(n+2)/6$. Thus continuity gives the assertion. The value at zero is the [Gosset–Mozgunov threshold](https://arxiv.org/abs/1512.00088) for a chain of $n$ projection terms, with their size parameter $n+1$. We include the argument to keep the additive errors, possible near-invariants and quantitative exponent explicit.

Here are details. For every uniformly bounded $h$, each fixed $a>0$ and $K=\sum w_i(s)D_i$ on the same interval,
$$
     \|Kh\|^2\ \ge\ 2a\langle h,Kh\rangle
                        -(a^2/\gamma)\langle h,Lh\rangle-o(1).    \tag{3}
$$
To prove this, put $y=(1-e^{-uL})h$. Then $\|Kh\|^2\ge2a\langle Kh,y\rangle-a^2\|y\|^2$. Uniformly, $\langle Kh,e^{-uL}h\rangle=O(u^{-1/2})$ by $K\le(\max w_i)L$ and $\|L^{1/2}e^{-uL}\|\le(2eu)^{-1/2}$. For each fixed $u$, $\|y\|^2\le\langle h,Lh\rangle/\gamma+o(1)$. Indeed on any weak limit of the spectral measures of $L$ at $h$ on $[0,n]$, (1) implies $\int x(x-\gamma)|p(x)|^2\,d\mu(x)\ge0$ for each real polynomial $p$. Use the hypothesis on $p(L)h$ scaled by a fixed sup bound, possible since $\|L\|_{\infty\to\infty}\le2n$. By polynomial approximation the limit is supported on $\{0\}\cup[\gamma,n]$. There $(1-e^{-ux})^2\le x/\gamma$. This proves the uniform assertion by contradiction along any sequence of positive deficits, taking the ordered limits. Send $u$ to infinity after these limits. This gives (3) without assuming a variance estimate on modes tending to zero.

Sum (3) as in [the tilted estimate](WILSON_TILTED_DISSIPATION.md#1-a-weighted-sum-of-local-inequalities). Write $C=\sum e^{-2si}$ and $B=\sum e^{-2si} w_i(s)$. The coefficient $B$ on the right of its (1) becomes $2a B-a^2 C/\gamma$. Taking $a=\gamma B/C$ gives $\gamma B^2/C>B$. At target equal to tilt one has $A_0-B=A_1/\cosh s$, so (3) in that note holds now with
$$
                 \lambda_s=\frac{\cosh s}{A_1}
                                     (\gamma B^2/C-B)>0 .
$$
The absolute error in (3) is uniform on the fixed interval before summing, so the same slow choice of the grid size works. Apply both directions and the [mass passage](WILSON_BIASED_BRIDGE.md#2-from-an-exponentially-weighted-derivative-to-the-physical-mass) with this $s$. The equal-rate threshold is a sufficient one. We claim sharpness only for the biased rates in §1.
