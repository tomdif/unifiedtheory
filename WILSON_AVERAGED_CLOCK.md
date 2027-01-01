# A constant generator for the Wilson clock and comparison to heat

29 December 2026 · Analytic proof for review · [Positive interpolation](WILSON_BESSEL_CLOCK.md) · [Fusion](WILSON_CLOCK_FUSION.md) · [Periodic correction](WILSON_PERIODIC_CORRECTION.md)

The earlier [Electric Lévy interpolation](external/yang_mills/ElectricLevyInterpolationOfTheTrueWilsonTick.txt) already established the positivity of this constant semigroup from Hartman's infinite divisibility theorem. The argument here averages the time-dependent construction so that the bounds on products at one link and the heat comparison below apply to a periodic perturbation of the spatial Hamiltonian.

## 1. An exact semigroup on a fixed interval

For a fixed coefficient $b\ge6$ put $\tau=1/b$ and average the nonnegative single-link rates
$$
          A_n=b\int_0^\tau a_n(1/t)\,dt=-b\log\lambda_n(b).
$$
Here $a_n$ is the rate of [the Bessel interpolation](WILSON_BESSEL_CLOCK.md#1-the-time-parameter), $\lambda_n$ the Wilson multiplier. The second equality follows by integrating the logarithmic derivative, since the multiplier tends to one at the identity end. We use $A_n$ only for this averaged rate below. On the product of links let $A$ be diagonal with rate $A(\mathbf n)=\sum_e A_{n_e}$. Then
$$
                  \boxed{\displaystyle e^{-\tau A}=K_b}            \tag{1}
$$
exactly. The diagonal generators at all times commute. Intermediate values $e^{-vA}$ use the new constant generator, and are generally different from $K_{1/v}$ for $0<v<\tau$.

All positive times of this constant semigroup preserve positive functions. Here is one proof to keep track of that point. At each coefficient $z$ the small forward convolutions from [the hitting-time construction](WILSON_BESSEL_CLOCK.md#2-a-scalar-hitting-time) have degree $n$ multiplier $1-(\delta/z)a_n(z)+o_n(\delta)$. Taking powers with $\delta=zv/N$ and letting $N\to\infty$ proves positivity and preservation of constants for the semigroup of the frozen rates, first by uniform convergence on finite sums of matrix elements. Those sums are uniformly dense and the approximating convolutions are contractions in supremum norm. Take products for positive finite quadratures of the rate integral, then take the limit in the same way. Fixed-label rates are bounded and continuous through the identity end, by the bounds below. This proves the assertion on every finite product of links.

With $W(\mathbf n)=\sum w_{n_e}$, $C(\mathbf n)=\sum C_{n_e}$, set
$$
    H=\tfrac12+\tfrac1{2b},\quad \alpha=\tfrac12-\tfrac5{8b^2},\qquad
    J(x)=\frac5{24b}x^3+\frac2{b^2}(e^x-1-x-x^2/2-x^3/6),\qquad
    P(x)=H x^2/6+J(x).
$$
Averaging the bounds from [the clock (1)](WILSON_BESSEL_CLOCK.md#1-the-time-parameter) gives
$$
                    \alpha W(\mathbf n)\le A(\mathbf n)\le H C(\mathbf n).
                                                                    \tag{2}
$$
We used the lower comparison at $b$ rounded down. Put $Q$ equal to deletion of the Haar constant. On symmetric invariant functions let the nonlinearity $N$ be defined by
$$
                        e^{-f}(-A)e^f=-Af+N(f).
$$
For the time-period norm $\widehat S=\widehat W/M$ in [the heat proof](WILSON_SPIN_KICKS.md#2-a-correction-concerning-periodic-green-functions), the estimate for $QN(f)$ in $\widehat A/M$ is $P(\widehat S(f))$. The Lipschitz estimate on a ball of radius $u$ uses $P'(u)$. The corresponding derivative applied to a possibly nonsymmetric invariant direction $v$ at fixed time has $A_*$ cost at most $P'(u)\|v\|_W$. Here $A_*$ denotes the projective network cost on nonconstant labels, unrelated to the generator $A$.

Indeed, [the displaced-product bounds (5)](WILSON_CLOCK_FUSION.md#2-products-of-displaced-readings) for the *averaged* generator have constants $H/3$, $5/(4b)$ and $2/b^2$ at orders two, three and each higher order respectively, by integrating in $t$. This gives $P$ after division by factorials. For clarity about the time norm, each simple network in the decomposition has fixed vertex tensors multiplied by a single continuous scalar on $[0,\tau]$ with its supremum norm. All recouplings including the insertion at the tail vertex are fixed after averaging the generator. Multiply the scalar functions before taking the projective infima. One may take the spatial average of a decomposition of a symmetric input over all lattice symmetries to equalize its weighted one-link costs. The resulting bound for each link is the total weighted cost divided by $M$, the number of positive spatial links. This proves the estimates also in the stated time norm. We use the same notation $Q$ for removing a time-dependent constant separately at each time.

These identities extend from smooth inputs to series with finite $W$ cost at each fixed volume as multilinear bounds for $N$. For the differential identity itself one may require also finite cost with weight $A(\mathbf n)$. This gives convergence in the generator domain by approximation. Further details of the needed regularity are given in [the correction proof](WILSON_PERIODIC_CORRECTION.md).

## 2. Cost of replacing the generator by the heat generator

For $c=C_n$ let $D(c)=A_n-c/2$, extending to real $c\ge0$ by the same Bessel formula. For $N\ge1$ and $0\le c\le C_N$,
$$
       |D'(c)|\le\frac1{2b}\max(1,(N+1)/4)
                       \le \min\big(N/(2b),(N+3)/(8b)\big).        \tag{3}
$$
To check this at coefficient $z$ before averaging, [formula (4)](WILSON_BESSEL_CLOCK.md#3-uniform-bounds-on-the-scalar-clock) at coincident indices bounds the derivative of the instantaneous rate in $c$ between
$z/(2\sqrt{z^2+1+c})$ and $1/2+1/z$. For the lower error use $1-1/\sqrt{1+x^2}\le x/2$ for $x\ge0$, obtained from $\sqrt{1+x^2}\ge x$ and $1+x^2\ge2x$. More explicitly the denominator of $x^2/(\sqrt{1+x^2}(1+\sqrt{1+x^2}))$ is at least $2x$. Integrate the resulting bound in $t=1/z$ with normalized weight $b\,dt$ to get (3). This also justifies passage to the derivative by domination. Consequently
$$
    |A(\mathbf n)-C(\mathbf n)/2|
               \le\frac{N(\mathbf n)+3}{8b} C(\mathbf n),
                \qquad N(\mathbf n)=\max_e n_e .                   \tag{4}
$$

For the quadratic insertion of the averaged generator write $\Gamma_b(f,g)$ for the second derivative of $N$ at zero. Its fusion multiplier on shared input labels $n,m$ with output $j$ is $A_n+A_m-A_j$. For $\Gamma(f,g)=\sum\nabla f\cdot\nabla g$ the multiplier is $(C_n+C_m-C_j)/2$. With $p_j$ as in [the shared-link argument](WILSON_CLOCK_FUSION.md#1-two-factors-at-one-link),
$$
         \boxed{\displaystyle
     \sum_j p_j|D(C_n)+D(C_m)-D(C_j)|
                       \le (C_n w_m+w_n C_m)/b .}                  \tag{5}
$$
Take $n\ge m\ge1$. Bound $D(C_n)-D(C_j)$ by (3) with $N=n+m$ and use $D(0)=0$ for $D(C_m)$. The resulting price is at most
$$
            \frac{n+m}{2b}\big(2C_m+w_n w_m/3\big)
                   \le\frac{n+m}{2b}w_n w_m .
$$
Indeed the mean absolute heat deviation satisfies (2) of the shared-link argument, and $C_m/w_m=(m+1)/2\le w_n/3$. This gives (5). A zero label costs zero. With $f$ spatially symmetric and $Z(f)=M^{-1}\sum C(\mathbf n)\|f_{\mathbf n}\|_A$, summing this comparison gives
$$
        \frac1{2M}A_*[(\Gamma_b-\Gamma)(f,f)]
                                  \le Z(f) S(f)/b .                \tag{6}
$$

## 3. Controlling the largest spin without a cutoff

Suppose the centered, spatially symmetric, invariant logarithm $f_0$ for the spatial Hamiltonian satisfies
$$
     (C/2) f_0=dV+\tfrac12 Q\Gamma(f_0,f_0),\qquad
               0\le d\le d_0,\qquad S(f_0)\le S<3 .
$$
Here $C/2$ means the positive kinetic operator with the stated multipliers, $S(f)=\sum W(\mathbf n)\|f_{\mathbf n}\|_A/M$. The assumptions are exactly of the form supplied by the [Hamiltonian norm estimates](WILSON_SPIN_RESOLVENT.md#7-passage-to-a-gap-and-replay). Then
$$
      Z(f_0)\le Z_0=4d_0+S^2/6,\qquad
   \frac1M\sum C(\mathbf n)N(\mathbf n)\|(f_0)_{\mathbf n}\|_A
                              \le Z_1=\frac{4d_0}{1-S/3}.           \tag{7}
$$
For the first inequality use the unweighted heat insertion bound $w_n w_m/6$ and $A_*(V)\le 2M$. For the second use the bounded weight $N_R=\min(N,R)$, $R\ge1$. Fusion gives $N_{R,\rm out}\le N_{R,1}+N_{R,2}$. The weighted output of $\Gamma$ divided by $M$ therefore costs at most
$$
              \frac S{3M}\sum W(\mathbf n) N_R(\mathbf n)
                                                  \|(f_0)_{\mathbf n}\|_A .
$$
The first estimate makes all sums with this truncation finite. Use $W\le C$, absorb $S/3$ and take $R\to\infty$. This proves (7). The weights do not require any fixed bound on the total volume or the maximum degree.

Combining (4), (6) and (7), the residual in the averaged logarithmic equation obeys
$$
 \frac1M A_*\big(-A f_0+ QN(f_0)+dV\big)
           \le \frac{Z_1+3Z_0}{8b}+\frac{Z_0 S}{b}+J(S).           \tag{8}
$$
The last term bounds the entire series from order three onward. The constants are uniform even though the generator comparison on individual labels is not uniformly small as an unweighted operator on $L^2$.
