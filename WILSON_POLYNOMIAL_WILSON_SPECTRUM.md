# Positive spectral weight at arbitrary polynomial distances in the Wilson model

29 December 2026 · Proposed deductions for review · [Expansion](WILSON_SEPARATED_PRICE_EXPANSION.md) · [Overview](WILSON_POLYNOMIAL_DISTANCE_WINDOW.md)

## 1. A direct upper bound for the scalar energy

Use a periodic Gibbs state on $\mathbb Z^4$ for isotropic $SU(2)$ Wilson, $B=\sqrt b$. Define
$$
 A_b(z)=\tfrac14\sum_{i<j}\sum_{\alpha,\beta=0,1}
                X_{ij}^\circ(z-\alpha e_i-\beta e_j),\qquad
             X_{ij}=b(1-\tfrac12\operatorname{Tr} U_{ij}).
$$
Here the four axes are $0,1,2,3$ and $\circ$ denotes centering. Use the positive time transfer from [the coordinate mirror property](WILSON_PERIODIC_MIRRORS.md#1-claim-and-scope), taking this test with one step of translation away from the reflection plane. Its correlations at displacements $(n,y)$, $n\ge3$, $y\in\mathbb Z^3$, have the form
$$
 C_b(n,y)=\int e^{-n\lambda+iq\cdot y}\,d\mu_b(\lambda,q),
              \qquad \lambda\ge0,\quad q\in[-\pi,\pi)^3 .            \tag{1}
$$
Indeed the translated mark is supported at nonnegative times, its reflection is the opposite translate by the incident-face average, and the matrix element uses $n-2$ time steps. For clarity, the time shift on positive-time functions is symmetric in the site-reflection form, and positive by the half-integer mirror. It is contractive by repeated Cauchy–Schwarz since all shift moments are bounded by the ordinary second moment of the test. The estimate also descends through the null space by that inequality. The spatial shifts act unitarily and commute. Use the joint spectral theorem, omit the zero transfer eigenvalue and absorb $e^{2\lambda}$ in the measure for (1).

For $D=D(b)\to\infty$ with $D\le C B^K$ for **any fixed** $K$ and $(n,y)/D\to(t,x)$, $t>0$, we get
$$
                D^8 C_b(n,y)\longrightarrow
                         \frac{9}{\pi^4(t^2+|x|^2)^4}.              \tag{2}
$$
Use [the separated expansion (2)](WILSON_SEPARATED_PRICE_EXPANSION.md#1-statement) with $k=2$, $J=0$, increasing the box exponent by one to include the fixed offsets. The error after scaling is bounded by $C B^{-2}(1+\log B)^C=o(1)$. The leading covariance of two prices is $3\Pi_{fh}^2/2$ by Gaussian pairings with the one-color curl projection $\Pi=d C d^*$. Its scaled projector is the continuum inversion on two-forms divided by $\pi^2(t^2+|x|^2)^2$, by [the free symbol calculation](WILSON_NEUTRAL_WINDOW_PRODUCTS.md#4-distinct-continuum-points). The squared entries of the orthogonal part sum to six, giving (2).

Let $a_b=\mu_b(\{0\}\times[-\pi,\pi)^3)$. For any fixed $M>0$,
$$
                         0\le a_b=o(b^{-M}).
$$
Indeed $a_b\le C_b(n,0)$ at every large $n$ by (1), and one may choose $n$ growing faster than $b^{M/8}$ by a fixed power in (2). Consequently (2) is unchanged on removing this sector. Write $\gamma_A(b)$ for the infimum of the strictly positive energy support of (1). Its positive part is nonempty for large $b$ by (2). Then
$$
 \gamma_A(b)\le \frac1n\log\frac{C_b(n,0)-a_b}{C_b(2n,0)-a_b}
                 =\frac{8\log 2+o(1)}n
$$
along every diverging polynomially bounded integer $n$, by the pointwise inequality between the two positive Laplace kernels. In particular
$$
              \boxed{\displaystyle\gamma_A(b)=o(b^{-M})
                                 \quad\text{for every fixed }M>0.}   \tag{3}
$$
This deduction needs no inversion or assumptions on the uniqueness of the vacuum.

## 2. The positive scalar measure

Push forward $D^8 {\bf1}_{\lambda>0}\mu_b$ under $(E,p)=(D\lambda,D q)$ using principal momenta. With the conditions in (2), these measures converge after any tilt $e^{-tE}$, $t>0$, weakly as finite measures, to that tilt of
$$
                 \boxed{\displaystyle
        d\nu=\frac{3m^5\,dm}{512\pi^5}\frac{d^3p}{E},
                              \qquad E=\sqrt{m^2+|p|^2}.}           \tag{4}
$$

Here are details ensuring that the spatial sampling in (2) suffices. For a fixed tilt use $n=\lfloor Dt\rfloor$ first. Total masses converge by (2) at $y=0$. The energy tails above $L$ are bounded by $C_t e^{-t L/3}$ for $D$ large by comparison with $\lfloor Dt/2\rfloor$. Thus replacing the tilt $n/D$ by $t$ costs $o(1)$ in total variation. For a spatial coordinate average the real parts of (2) over integer shifts $j$ in that axis with $|j|\le h=\lfloor\epsilon D\rfloor$. After scaling this tests the normalized Dirichlet kernel
$$
             K_h(q)=\frac{\sin((2h+1)q/2)}{(2h+1)\sin(q/2)} .
$$
It satisfies $K_h\le1$ everywhere and $|K_h(q)|\le\pi/((2h+1)|q|)$ for $0<|q|\le\pi$. Thus $1-K_h$ is at least $1/2$ when $D|q|>4\pi/\epsilon$ for sufficiently large $D$. Its integral has limsup $O_t(\epsilon^2)$ by (2), since the limiting spatial transform differs from its value at zero by at most that much over this interval. Convergence in (2) on the scaled compact sets is uniform by the sequential formulation. This proves tightness in each spatial coordinate.

One may now replace integer shifts approximating $Dx$ by the continuous Fourier tests, using tightness. At a fixed tilt every subsequential limit has all joint transforms with an additional nonnegative time tilt and arbitrary spatial frequency given by (2). Fourier uniqueness and Laplace uniqueness for finite measures identify the limit. To check (4) directly, at $x=0$ the change from $|p|$ to $E$ gives energy marginal $9E^7dE/(7!\pi^4)$ since $\int_0^1 v^5\sqrt{1-v^2}\,dv=8/105$. For general $x$ use
$$
 \frac{e^{-tE}}E=\frac1{\sqrt\pi}\int_0^\infty
            u^{-1/2}e^{-u E^2-t^2/(4u)}\,du .
$$
After Gaussian integration in $p$, the dependence on $t,x$ is through $t^2+|x|^2$ as asserted. This proves (4) from (1)–(2) without a uniform tail estimate at nonpolynomially large lattice distances.

## 3. Limits of this conclusion

For an energy scale $\lambda_{\rm phys}=D\lambda$, any choice of diverging polynomially bounded $D$ yields positive spectral weight in every fixed interval $0<E_1<E<E_2$. Thus a limiting theory retaining (2) with this normalization and nonzero scalar has no strictly positive scalar gap at these choices of scale. If one seeks a lower bound $\gamma_{\rm full}(b)\ge c/D(b)$ on the **lattice** positive spectrum with $c>0$, (3) and $\gamma_{\rm full}\le\gamma_A$ require $D(b)/b^M\to\infty$ for every fixed $M$. A continuum lower bound alone need not imply such a bound before taking the limit, since spectral weights could vanish in the limit.

In particular, this result does not exclude a gap at a physical scale growing exponentially in $b$. To illustrate the limitation of small-distance data, in the scalar measure (4) in lattice units remove $m<e^{-c b}$ for fixed $c>0$. This opens a positive threshold. The change in its positive-time transform at $(n,y)$ is bounded by $C e^{-6cb} n^{-2}$ by integrating $d^3p\,e^{-n|p|}/|p|$ and $m^5dm$. On every polynomial time window the scaled change is smaller than every power of $1/b$. This example is only about positive measures. It does not realize a Wilson measure or a second solution of its equations. The missing dynamical estimate must resolve effects of this kind.

