# Exact limiting cost of a bare Wilson mode under overlapping updates

28 December 2026 (New York) · Proof for review · [Nested boxes](WILSON_NESTED_RELATIVE_MODES.md) · [Bounds at every width](WILSON_ALL_OVERLAP_BOUNDS.md)

## 1. A three-variable series

Use the $n^4$ windows of [the block comparison](WILSON_CONDITIONAL_BLOCK_COMPARISON.md), $B\le w-1$, $w/L\to c\in(1,2]$, $d=n-1+c$, $\rho=c/d$, and the [lowest reading](WILSON_BARE_OVERLAP_TEST.md#1-one-mode-for-the-entire-window) of the full box. Write $K=\sum_i D_{U_i}$ with $F_i^-\subset U_i\subset F_i$, including the exact starting-site updates. All box sizes are measured in bare lattice spacings.

Set $a_j=j/d$, $j=0,\ldots,n-1$, and for $p=1,2,\ldots$ put
$$
  \begin{aligned}
      \psi_{pj}(x)&={\bf1}_{(a_j,a_j+\rho)}(x)
                  \sqrt{2/\rho}\sin(\pi p(x-a_j)/\rho),\\
      \phi(x)&=\sqrt2\sin(\pi x),\qquad
          M_p=\sum_{j=0}^{n-1}\langle\phi,\psi_{pj}\rangle^2_{L^2(0,1)} .
  \end{aligned}
$$
There is an exact limit
$$
 \boxed{\displaystyle
        \lim_{B\to\infty}\langle f,Kf\rangle
          = G(n,c):=n\rho^3\sum_{p,q,r\ge1}
                        \frac{3 M_p M_q M_r}{p^2+q^2+r^2}.}          \tag{1}
$$
The series is absolutely convergent. The factor involving $p,q,r$ is the multiplier of the three-dimensional Dirichlet inverse Laplacian on the unit cube times $3\pi^2$. In particular the [necessary rate bound](WILSON_BARE_PROJECTION_OBSTRUCTION.md#1-necessary-estimate) improves to
$$
                         \gamma\le G(n,c) .                          \tag{2}
$$
This is the cost of one reading. There is no assertion of minimizing over all possible readings.

## 2. Derivation

Use [the nested mode formula (2)](WILSON_NESTED_RELATIVE_MODES.md#2-a-map-between-lists-of-modes) with the single outer direction $k$, zero frequency along $k$, unit frequencies in the three other coordinates and a unit color. On a subcube $Q$ the restriction is still constant in direction $k$. Its nonzero projections have only that link direction, cosine frequency zero in $k$ and strictly positive sine frequencies $p,q,r$ in the transverse variables. These modes are already divergence free. The overlap of the two unit constants along $k$ is $\sqrt\rho$. The remaining inner products are exactly the one-variable ones in §1. The squared ratio of the gradient normalizations is
$$
               \rho^2\frac{3\pi^2}{\pi^2(p^2+q^2+r^2)} .
$$
Sum over the $n$ choices along $k$ and over each of the other three labels independently to obtain (1) for $F_i$. The inner-sided sets $F_i^-$ have the same limiting side ratios and translations, so give the same answer. Monotonicity gives (1) for the intermediate sets. In fact for nested link sets $U\subset V$ the squared $L^2$ distance of $D_U f,D_V f$ is the difference $V_V(f)-V_U(f)$, by the projection identity. Thus even the two extremal update residuals agree in the limit on this reading.

By Parseval on each interval,
$$
       \sum_{p\ge1}M_p=J(n,c)
            =\sum_{j=0}^{n-1}\int_{a_j}^{a_j+\rho}2\sin^2(\pi x)\,dx
             \le 2
$$
by the multiplicity bound. This proves convergence. The proof of (2) uses [the dissipation argument §2](WILSON_BARE_PROJECTION_OBSTRUCTION.md#2-why-a-variance-test-bounds-a-dissipation-rate) with (1) for the untruncated reading.

## 3. Computing the coefficients and truncation

Let $s=\pi/d$ and $z=\sin((c-1)s)/\sin s$. Direct integration gives
$$
 \begin{aligned}
    \langle\phi,\psi_{pj}\rangle
       &=\frac{2\sqrt\rho\,p}{\pi(p^2-\rho^2)}
              \big(\sin(js)-(-1)^p\sin(js+\pi\rho)\big),\\
    M_p&=\frac{4\rho\,p^2}{\pi^2(p^2-\rho^2)^2}
         \begin{cases}
                  (1+\cos(\pi\rho))(n+z) & p\text{ odd},\\
                  (1-\cos(\pi\rho))(n-z) & p\text{ even}.
          \end{cases}
 \end{aligned}                                                       \tag{3}
$$
For the first line integrate on the unit interval after $x=a_j+\rho y$, using two integrations by parts and the endpoint values of the sine and its derivative. In the second use the finite progression $\sum_{j=0}^{n-1}\cos(2js+\pi\rho)=-z$. Also $J(n,c)=n\rho+z\sin(\pi\rho)/\pi$ by the same progression.

If $G_P$ restricts all three indices to at most $P$, $J_P=\sum_{p\le P}M_p$, then
$$
    0\le G(n,c)-G_P\le n\rho^3\,
                 \frac{3(J(n,c)^3-J_P^3)}{(P+1)^2+2} .                \tag{4}
$$
Indeed all omitted triples have denominator at least $(P+1)^2+2$. This gives rational enclosures from any rational interval evaluations of the finite list. The [replay](scripts/wilson_sine_block_checks.py) uses (3)–(4).

