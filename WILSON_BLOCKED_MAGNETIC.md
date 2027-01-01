# A magnetic correlation after the actual 79-path blocking

26 December 2026 · Proof for review · [Rational integrator](scripts/wilson_blocked_magnetic.py) · [Intervals](data/wilson_blocked_magnetic.json) · [Lean algebra](UnifiedTheory/Audit/WilsonBlockedMagnetic.lean)

## 1. Correction to the short-distance reference

[Route A, Hunt 1R, §1.2](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1R_MULTISCALE_WALLB_AND_REGPOLAR_CONVEXITY_RESTORE.md) computes a positive free Wilson magnetic correlation. Its formula describes the **input** free Wilson lattice. A plaquette made from the 79-path outputs has a different leading Gaussian correlation. The difference persists at infinite blocking depth even with unit long-wavelength stiffness.

Here is the exact calculation in the unprojected Gaussian theory at fixed flat pin strengths, in infinite volume. Use the 79 paths and common $b$ of [the normalized integral](WILSON_NORMALIZED_INTEGRAL.md), with $J\ge0$, $n=2^J$. Use Route A's normalization $U=\exp(iA^a\sigma_a/(2\sqrt b))$, so the covariance per color is four times the unit inverse Wilson quadratic form. Denote the linear curl in plane 12 by $F_{12}$ and write
$$
 G_n(d)=\mathbb E F^1_{12}(0)F^1_{12}(d e_0),\qquad
 \mathcal O=\tfrac18\left(\sum_a |F^a_{12}|^2
                               -\mathbb E\sum_a |F^a_{12}|^2\right).
$$
The connected correlation of $\mathcal O$ is $3G_n(d)^2/32$ by independent colors and Wick pairing. This field is the centered quadratic term in $b(1-\tau U_p)$, up to the overall sign if one uses $b\,\tau U_p$. For a pointwise expansion the next term can be $O(b^{-1/2})$. For example a product of $e^{i x},e^{j x},e^{k x},1$ in quaternion notation has scalar part $\cos^3 x-\sin^3 x$. An odd term can vanish after centered Gaussian integration.

**Proposition.** At every positive integer $d$, $G_{2n}(d)<G_n(d)$ and the limit satisfies
$$
             0<G_\infty(d)<4/(\pi^2 d^4),\qquad
        G_n(d)-G_\infty(d)=O(n^{-2}d^{-6}).                       \tag{1}
$$
The [outward bounds](data/wilson_blocked_magnetic.json) give the following numbers, here rounded.

| $d$ | $G_\infty(d)$ | ratio to $4/(\pi^2d^4)$ | $3G_\infty(d)^2/32$ |
|---:|---:|---:|---:|
| 1 | 0.05910853501 | 0.14584446 | $3.27545523\cdot10^{-4}$ |
| 2 | 0.01143038171 | 0.45125338 | $1.22487774\cdot10^{-5}$ |
| 4 | 0.00122477346 | 0.77363389 | $1.40631564\cdot10^{-7}$ |
| 6 | 0.00027682996 | 0.88523350 | $7.18451483\cdot10^{-9}$ |
| 8 | 0.00009222355 | 0.93205499 | $7.97360918\cdot10^{-10}$ |

For comparison, the lower endpoint quoted in Hunt 1R for the input quadratic reading at $d=2$ is $1.395972\cdot10^{-4}$. It exceeds the limiting blocked value by a factor greater than 11. A valid depth-independent Gaussian floor at $d=2$ is $1.22487\cdot10^{-5}$. At **zero** delay the pin noise contributes separately. In fact $G_n(0)>2.04$ for $J\ge3$, compared with $G_1(0)=2$.

There is also an exact bound on the nonlinear conditional variance in §6. None of the Gaussian results estimates an interacting error after order-$b$ steps.

## 2. All aliases and the positive-time formula

Write $u\in[-\pi n,\pi n]^3$, $h_i=2n\sin(u_i/(2n))$, $H_n=|h|$, and
$$
 W_n(u)=\prod_{i=1}^3\left(\frac{2\sin(u_i/2)}{h_i}\right)^{r_i},
 \qquad (r_1,r_2,r_3)=(6,6,4),\qquad
 E_n=2n\operatorname{arsinh}(H_n/(2n)).
$$
Take continuous quotients at zero. The part of $G_n$ propagated from the initial Wilson field is
$$
 S_n(d)=2\int_{[-\pi n,\pi n]^3}\frac{d^3u}{(2\pi)^3}\,
       W_n(u)\frac{h_1^2+h_2^2}{H_n\sqrt{1+H_n^2/(4n^2)}}e^{-d E_n}.
                                                                    \tag{2}
$$
At positive $d$ this is the entire answer.

The curl at final spatial frequency $p$ is a transverse test on the four-vector field with nonzero components 1 and 2. Each adjoint transport preserves transversality. Thus the connector term drops out at each step by [the diagonal multipliers in (6)](WILSON_RADIAL_DETERMINANT.md#4-computing-the-endpoint-trace). The spatial smoothing factors squared contribute the fourth powers of $2\sin(u_i/2)/h_i$ where $u_i=p_i+2\pi a_i$. The double in component 2 contributes an extra second power in direction 2. Multiplying by the squared curl factor $4\sin^2(p_1/2)$ gives $h_1^2$ and the two extra second powers in directions 1 and 2. The other term gives $h_2^2$ and the same powers. Summing spatial aliases unfolds the integral. There is no longitudinal cross term on a transverse test.

The temporal alias sum selects delay $nd$ on the initial lattice with an overall $1/n$ after the decimation factors, as in [the time-plane argument (3)](WILSON_TIME_PLANE_SCALING.md#2-the-spatial-aliases-and-the-temporal-spectrum). The temporal Fourier coefficient of the unit free field is $e^{-dE_n}/(2\sinh(E_n/n))$. Combining factors gives (2). Every spatial pin innovation originates on a single time plane and earlier spatial links are only read on the same plane. These innovations contribute only at $d=0$. Choice of radial convention has no effect at quadratic order.

## 3. Monotonicity from one folding

Compare $S_{2n}$ with $S_n$ by reducing the integration variables modulo $2\pi n$ in all three coordinates. For a fixed reduced $u$ there are eight child points $v$. Put
$$
       z_i=\sin^2(v_i/(4n)),\quad s_i=\sin^2(u_i/(2n))=4z_i(1-z_i),
                  \quad X=\sum_i s_i.
$$
In each coordinate the two choices of $z_i$ are complementary. Write $h'_i=4n\sin(v_i/(4n))$. Then $h_i^2=(h'_i)^2(1-z_i)$, so $H_{2n}(v)\ge H_n(u)$. Also $E_{2n}(v)\ge E_n(u)$ by concavity of $\operatorname{arsinh}$ on the positive axis. The ratio of the two weights is $\prod_i(1-z_i)^{r_i/2}$, interpreted by multiplication at zeros.

For the term with $(h'_1)^2$, absorb one power of $1-z_1$ into $h_1^2$. The remaining child powers are $2,3,2$. Consequently
$$
     \sum_v W_{2n}(v)(h'_1)^2
       = W_n(u)h_1^2 (1-s_1/2)(1-3s_2/4)(1-s_3/2).
$$
Indeed $(1-z)^2+z^2=1-s/2$ and $(1-z)^3+z^3=1-3s/4$. Interchange 1 and 2 for the second numerator. Bound each child denominator below by $H_n$. Relative to the parent the two terms are bounded by
$$
         \sqrt{1+X}\prod_i(1-s_i/2)<1\qquad(X>0).
$$
Use $1+X\le\prod_i(1+s_i)$ and $(1+s)(1-s/2)^2\le1-s^2/2$ on $[0,1]$. Integrating gives strict decrease of the propagated part at every delay.

On the growing domain $|h_i|\ge(2/\pi)|u_i|$, and each window quotient has modulus at most $\min(1,\pi/|u_i|)$ by the multiple-angle inequality. The integrands are dominated by a constant times $|u|\prod_i\min(1,\pi/|u_i|)^{r_i}$, integrable even at $d=0$. Thus $S_n$ converges to
$$
      S_\infty(d)=2\int_{\mathbb R^3}\frac{d^3u}{(2\pi)^3}
             W(u)\frac{u_1^2+u_2^2}{|u|} e^{-d |u|},\quad
 W(u)=\prod_i\operatorname{sinc}(u_i/2)^{r_i},                       \tag{3}
$$
where $\operatorname{sinc}(x)=\sin x/x$. Positivity and the strict upper bound for $d>0$ follow by comparison with $W=1$.

For the stated error write $H=|u|$. On the retained domain,
$$
 \begin{gathered}
 H_n\ge 2H/\pi,\quad E_n\ge H/\pi,\quad H-H_n\le H^3/(24 n^2),\\
 H-E_n\le H^3/(12n^2),\qquad 0\le W_n-W\le H^2/(4n^2).
 \end{gathered}
$$
Use the sine remainder and $0\le x-\operatorname{arsinh}x\le x^3/6$. The lower bound uses $\operatorname{arsinh}x\ge x/2$ on $[0,\sqrt3]$. For the weight use $W=W_n\prod_i\operatorname{sinc}(u_i/(2n))^{r_i}$ and sum the losses. For an upper bound on the positive difference in (1), discard the subtracted tail outside the cube, bound the numerator by $u_1^2+u_2^2$ and the square root in the denominator below by one. The weight, reciprocal radius and exponential changes are now together bounded in the integrand by $C n^{-2}e^{-dH/\pi}(H^3+dH^4)$. Integration proves (1).

## 4. Rational enclosures

The window $W$ is the characteristic function of a vector $Z$ of independent sums of $6,6,4$ independent uniform displacements on $[-1/2,1/2]$. Put $R=|Z|^2\le22$ and $T=Z_3^2-Z_1^2-Z_2^2$. The transform of $e^{-d|u|}/(2|u|)$ in three dimensions is $1/(4\pi^2(d^2+|x|^2))$, by radial integration for $d>0$. Apply $4(-\partial_1^2-\partial_2^2)$ and average to obtain
$$
        G_\infty(d)=\frac4{\pi^2}
             \mathbb E\frac{d^2+T}{(d^2+R)^3},\qquad d>0.           \tag{4}
$$
The scalar integrand in (4) has signs, whereas (3) is positive.

For the one-dimensional sum $Z_l$ of $l$ uniforms, integrating the monomial successively gives
$$
       \mathbb E Z_l^{2j}=
       \frac{(2j)!}{(2j+l)!}\sum_{a=0}^l(-1)^a
                       \binom{l}{a}(l/2-a)^{2j+l}.
$$
Use the exponential generating series of the negative squares, their derivatives and the factor $e^{11t}$ for the moments of $11-R$ and those with the extra factor $T$. With $h=d^2+11$, $q=11/h$, expand $(1-(11-R)/h)^{-3}$ through degree $k$. An error bound on the expectation in (4) is
$$
               \frac{d^2+22}{h^3}
           \binom{k+3}{2}\frac{q^{k+1}}{(1-q)^3}.
$$
This follows from $\binom{j+l+2}{2}\le\binom{j+2}{2}\binom{l+2}{2}$ on nonnegative integers. The [verifier](scripts/wilson_blocked_magnetic.py) uses exact rational polynomial arithmetic, degree 640 at $d=1$ and 200 at the other displayed delays. It checks nesting against the bounds sixteen degrees earlier and uses 160- and 256-bit balls to include the factors of $\pi$ and square the final correlation.

## 5. The equal-time covariance

With $z_h=4^{-h}$ the additional pin term is
$$
 G_n(0)-S_n(0)=\frac1{90}\sum_{h=0}^{J-1}
             2^{-h}(1+z_h)(11+5z_h+4z_h^2)(2+z_h).
                                                                    \tag{5}
$$
To check this, replace the fine Wilson covariance by the spatial pin covariance $4/12$ at $h$ steps from the final field. The temporal alias sum with the decimation prefactor costs $2^{-h}$. For $m=2^h$ and $c(u)=\sin(u/2)/(m\sin(u/(2m)))$, the three integrals on $[-\pi m,\pi m]$ with measure $du/(2\pi)$ are
$$
 \int c^4=(2+m^{-2})/3,\quad
 \int c^6=(11+5m^{-2}+4m^{-4})/20,\quad
 \int 4\sin^2(u/2)c^4=1+m^{-2}.
$$
For the first two use the sum of squares of the coefficient counts of $(1+\cdots+x^{m-1})^p$ divided by $m^{2p-1}$ at $p=2,3$. By reversing one polynomial this is the coefficient at $p(m-1)$ of the $2p$ power, with the same divisor. Expand $(1-x^m)^{2p}(1-x)^{-2p}$ to get the displayed values. In the third integral subtract twice the lag-$m$ autocorrelation of the triangular counts at $p=2$ from twice the zero-lag value with the same divisor. Each of the two curl terms contributes the product of these three integrals, giving (5). The infinite sum is $477026/287401$.

For a useful strict inequality let $d\mu=W(u)(u_1^2+u_2^2)d^3u/(2\pi)^3$. Its mass is $11/15$ and $\int |u|^2 d\mu=119/15$. For example the moments of $\operatorname{sinc}(u/2)^6$ of orders $0,2,4$ are $11/20,1,6$, and those of $\operatorname{sinc}(u/2)^4$ of orders $0,2$ are $2/3,2$. These follow from the preceding Fourier counts in the limit or by replacing $u^2\operatorname{sinc}(u/2)^2$ by $4\sin^2(u/2)$ and using the triangular transform of the squared sinc. Jensen's inequality yields
$$
 S_n(0)\ge S_\infty(0)\ge 2(11/15)\sqrt{11/119}>0.445.
$$
Already the first three terms of (5) exceed $1.597$. Thus for $J\ge3$ the quadratic variance $3G_n(0)^2/32$ exceeds $0.39$. Equal-time nondegeneracy includes noise that disappears entirely at positive delays.

## 6. A nonlinear check at the last pin

Here is an exact result for the global interacting law that requires no perturbative approximation or regular input. Suppose the four distinct links of a spatial plaquette are independently observed, conditional on the previous fields, using the spherical kernels of [the normalized rule](WILSON_RADIAL_DETERMINANT.md#1-result-and-conventions) with arbitrary centers and concentrations $x_i\in[0,X]$. Define $a(x)=I_2(x)/I_1(x)$ and $c_2(x)=I_3(x)/I_1(x)$ with their continuous values at zero. Then
$$
 \boxed{\displaystyle
 \operatorname{Var}(\tau V_p\mid\text{earlier fields})\ge
                       \frac{1+3c_2(X)^4}{4}-a(X)^8
                  =\frac{24}{X^2}+O(X^{-3}).}                        \tag{6}
$$
Equality holds when all concentrations are $X$ and the center product is central. For $X=12b$ the limiting lower bound on the variance after multiplying the plaquette by $b$ is $1/6$.

Indeed let $t$ be the scalar part of the center product in the plaquette order, taking inverses as needed. By central convolution in the two lowest nonconstant representations, or the first two spherical moments,
$$
  \mathbb E\tau V_p=t\prod_i a(x_i),\qquad
  \mathbb E[(\tau V_p)^2]=\tfrac14+(t^2-\tfrac14)\prod_i c_2(x_i).
$$
The dimension-two and dimension-three characters are $2\tau$ and $4\tau^2-1$. For one link $a'=\operatorname{Var}(\tau)>0$ at center identity and
$$
             a'=1-3a/x-a^2,\qquad c_2=1-4a/x .
$$
They follow from the Bessel recurrence or integration by parts. One has $a''<0$ for $x>0$. Near zero $a=x/4-x^3/96+O(x^5)$. At a first zero of $a''$ the equation would give $a'''=-2(a')^2+6(a'-a/x)/x^2<0$ since $a'$ had been decreasing, a contradiction. Hence $a^2-c_2=a/x-a'\ge0$ and $3c_2'/4\le 2aa'$ by differentiating $a'=(1+3c_2)/4-a^2$.

The variance is thus minimized at $t^2=1$. At that value its derivative in $x_i$ is nonpositive since the product of the other $c_2$'s is between zero and the product of the other squared $a$'s. This proves the lower bound. For the expansion use $a=1-3/(2X)+3/(8X^2)+O(X^{-3})$, obtained by the endpoint integral for the normalizer through the next order. Substitution gives the stated 24.

For disjoint observations on distinct time planes, conditional independence instead gives the covariance of the **two conditional means**, with no conditional variance term. Thus (6) cannot provide the needed lower bound at positive separation.

## 7. Scope of the comparison

For a fixed physical resolution $m$ and bare $b_N\to\infty$, the depth $k_*(b_N)-m$ in Hunt 1R can diverge even if the formal running parameter stays above a large threshold. The [growing-stack estimate](WILSON_NORMALIZED_INTEGRAL.md) controls a much shorter range. Moreover the order-one stationary radial correction does not control the full common interaction. A perturbative comparison for a genuinely running input must identify the covariance and its normalization at the reading scale and bound the remaining interacting error there. The Gaussian floor here gives a target for such a comparison. The proposed threshold obtained by inverting only $b_{\rm exit}+\beta_0 m$ also requires a signed bound on the additional $O(\log m)$ term before it can certify $b_m\ge b_{\rm UV}$.

The [Lean file](UnifiedTheory/Audit/WilsonBlockedMagnetic.lean) checks scalar algebra. The estimates on the Fourier integrals and the nonlinear variance proof require separate review.
