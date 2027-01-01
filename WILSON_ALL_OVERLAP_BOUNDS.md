# An obstruction at every allowed overlap width on bare Wilson cubes

28 December 2026 (New York) · Proof for review · [Mode series](WILSON_BARE_BLOCK_RESOLVENT.md) · [Local criterion](WILSON_LOCAL_CUBE_CRITERION.md) · [Rational replay](scripts/wilson_sine_block_checks.py)

## 1. The first two frequencies suffice

Use the hypotheses of [the bare rate test](WILSON_BARE_PROJECTION_OBSTRUCTION.md#1-necessary-estimate) and $1<c\le2$. Take $n$ in $\{6,8,10,12,16,20,24,32,48,64\}$. If the weak dissipation estimate holds at rate $\gamma$ on the indicated sequence of bare cubes, then
$$
 \boxed{\displaystyle
      \gamma\le G(n,c)\le
         \frac{4 n}{(n+1)^3}\Big(8+(1+2/\pi)^3\Big)
                    < \Gamma_n(0) .}                                 \tag{1}
$$
Here $\Gamma_n(0)$ is the particular rational threshold in [the multiplier comparison](WILSON_BOX_MULTIPLIERS.md#3-the-numerical-certificates). The statement applies even to the supremum over the allowed fixed ratios and either convention for allocating the boundary links. At $c=2$ the numerical comparison still holds. The disjointness requirement for the physical propagation argument is separate and uses a ratio strictly below two.

Indeed use [the series (1)](WILSON_BARE_BLOCK_RESOLVENT.md#1-a-three-variable-series). The ground triple $(1,1,1)$ has multiplier one. Every other triple has multiplier at most $3/6=1/2$, by the second eigenvalue. Hence
$$
          G(n,c)\le\frac{n\rho^3}{2}\big(J(n,c)^3+M_1^3\big).
$$
We have $J\le2$. The $\psi_{1j}$ of the series are nonnegative translates of a normalized sine arch on an interval of length $\rho=c/(n-1+c)$. Their Gram matrix has diagonal one and off-diagonal entries only at immediate neighbors. There the overlap equals
$$
    \int_a^1 2\sin(\pi y)\sin(\pi(y-a))\,dy
               =(1-a)\cos(\pi a)+\sin(\pi a)/\pi ,
                    \qquad a=1/c\in[1/2,1).
$$
The derivative is $-\pi(1-a)\sin(\pi a)$, so the overlap is at most $1/\pi$. By $2|xy|\le x^2+y^2$ the Gram form is bounded above by $1+2/\pi$ times the unit form. The analysis operator into the vector of inner products has the same squared operator norm as the synthesis operator. Since $\|\phi\|=1$, $M_1\le 1+2/\pi$. Now use $\rho\le 2/(n+1)$. For the strict comparisons in (1) even $\pi>314/100$ suffices, by direct rational arithmetic at all ten values. The closest case in ratio is $n=6$ where the middle bound is below $0.867$ and $\Gamma_6(0)>0.870$.

## 2. Monotonicity and more accurate bounds

For fixed $n$, $G(n,c)$ is nondecreasing in $c$. To see this directly in the series, hold the outer unit cube fixed. Each interval $[j/(n-1+c),(j+c)/(n-1+c)]$ increases by inclusion as $c$ increases. For each of the $n^3$ choices in the transverse directions write $V$ for the corresponding open three-cube, and $g(x)=\prod_{k=1}^3\sqrt2\sin(\pi x_k)$. Its summand, including the $n$ choices in the constant direction, is
$$
     3\pi^2 n\rho\, \langle g|_V,(-\Delta_{V,D})^{-1}g|_V\rangle .
$$
This follows by the product Dirichlet sine expansion, with eigenvalues $\pi^2(p^2+q^2+r^2)/\rho^2$. The inner product is the supremum of $2\int_V gu-\int_V|\nabla u|^2$ over $H_0^1(V)$, by completing the energy square. Under inclusion extend $u$ by zero from the smaller cube. The supremum and $\rho$ are both nondecreasing, and the supremum is nonnegative. This proves monotonicity.

For instance at $n=32$ the [rational enclosures](data/wilson_sine_block_checks.json) from [the exact coefficients and tail](WILSON_BARE_BLOCK_RESOLVENT.md#3-computing-the-coefficients-and-truncation) give
$$
     0.006332<G(32,3/2)<0.006334,\qquad
          0.033951<G(32,2)<0.033955 .
$$
The first improves the earlier upper bound $0.010618$. The second bounds every allowed width. These estimates refer to a normalized lowest reading, with the implication for bounded tests proved using the [inner variance comparison](WILSON_CONDITIONAL_BLOCK_COMPARISON.md#5-consequences-and-a-change-of-convention). They do not exclude better necessary upper bounds from other readings.

The conclusion specific to these bare boxes is independent of any assumed relation between the bare coefficient and a physical mass. A physical window with a fixed nonzero spacing along an exponentially refining trajectory eventually lies outside the polynomial range of this proof.

