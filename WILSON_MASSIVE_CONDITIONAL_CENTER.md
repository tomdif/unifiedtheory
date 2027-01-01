# A Gaussian observation of the relative Wilson section

27 December 2026 (New York) · Proof for review · [Measure in the section](WILSON_RELATIVE_GAUGE_JACOBIAN.md) · [Domains for the observation](WILSON_SMOOTHED_WILSON_DOMAIN.md)

## 1. Two conditional variables

Use [the operators and parameters](WILSON_RELATIVE_COULOMB_OPERATORS.md), the successful exterior choice and the restricted conditional law of [the density formula (2)](WILSON_RELATIVE_GAUGE_JACOBIAN.md#1-exact-restriction-of-the-conditional-law). Write $X$ for its free scaled log list, $Y$ for the fixed tangential boundary logs in the same units. On $\mathcal H$ the quadratic term of the action in scaled coordinates is
$$
       \tfrac12\|d_1 X+d_{\partial}Y\|^2
             =\tfrac12\langle X,\Delta X\rangle+
                            \langle q_\partial,X\rangle+\mathrm{const},
       \qquad q_\partial=d_1^*d_{\partial}Y\in\mathcal H,             \tag{1}
$$
where $d_\partial Y$ is the curl of the list zero on $F$. This follows by expanding each face about identity and using $d_1d_0=0$, $d_0^* X=0$. Write $W(X)$ for the full negative log density without the domain indicator minus this quadratic, including $V(h X)$ from the volume factor and ignoring additive constants independent of $X$.

Observe
$$
      z=X+\kappa^{-1/2}\xi,\qquad
               \xi\ \text{standard real Gaussian on }\mathcal H,
$$
independent of $X$. Conditional on $z$ the law of $X$ has density proportional on $\mathcal D$ to
$$
    \exp\!\left\{-\tfrac12\langle X-u,(\Delta+\kappa)(X-u)\rangle-W(X)\right\},
            \qquad u=C_\kappa(\kappa z-q_\partial)\in\mathcal H .      \tag{2}
$$
The center here is for the reference Gaussian before the perturbation or restriction. We need bounds that hold also when $z$ varies in a convex region. For actual observations split it into
$$
          u=\kappa C_\kappa X-C_\kappa q_\partial
                            +\sqrt\kappa\, C_\kappa\xi.              \tag{3}
$$

## 2. Contribution of the interior sample

Since $X\in\mathcal H$, the first term of (3) is the componentwise massive scalar average. With $H=1-\Delta/16$ it has expansion
$$
         \kappa C_\kappa X=
          \sum_{j\ge0}\frac{\kappa}{16+\kappa}
                           \left(\frac{16}{16+\kappa}\right)^j H^j X.
$$
For $j\le N$ the kernel on the reflected torus is a probability convolution with range at most $N$. For each component separately it preserves the segment bound up to a constant because an interval on the reflection splits at the reflecting planes. Use [the smoothing bound (6)](WILSON_RELATIVE_COULOMB_OPERATORS.md#3-finite-smoothing-and-spectral-tails) for the supremum. The tail $j>N$ has total weight at most $C e^{-c\kappa N}$ and the original supremum suffices for it, even after multiplying by $l^{1-\beta}$ for the segment norm. Since $N\kappa$ grows as a power, summing gives
$$
    [\kappa C_\kappa X]_\beta\le C[X]_\beta,\qquad
    \|\kappa C_\kappa X\|_\infty\le C\kappa^{3/16}[X]_\beta .         \tag{4}
$$
For the second bound the sum of $(j+1)^{-3/16}$ against the geometric weights is at most $C\kappa^{3/16}$, by comparison with the integral.

## 3. Contribution of the fixed boundary

We claim
$$
         [C_\kappa q_\partial]_\beta\le C [Y]_\beta,\qquad
       \|{\bf1}_{E_{3N}^c} C_\kappa q_\partial\|_\infty
                                    \le C_{a}B^{-a}\|Y\|_\infty       \tag{5}
$$
for every fixed $a$. Since $q_\partial\in\mathcal H$ we may again use the componentwise inverse. The second estimate follows immediately by the range and geometric tail since the input is supported at the boundary layers. The first needs both tangential and **normal** terms of the source.

A face contributing to $q_\partial$ has one or two fixed edges. Its unused coordinates must all be interior for a free edge to occur. Each of the two varying coordinate intervals that touches an end gives one fixed edge. Sum separately over each incident boundary plane and fixed edge, padding the free test list by zero on tangential boundary edges. For a plane perpendicular to $j$ a fixed edge of direction $i\ne j$ contributes
* a signed copy of $Y_i$ to the parallel edge one step inside, when it is free,
* opposite signed copies at the two endpoints to the normal $j$-edges leaving the plane, omitting any that are fixed.

The first type of source gives, up to sign, the componentwise massive harmonic extension with values $Y_i$ on that transverse boundary plane and zero on the other transverse planes, free ends in direction $i$. Only rows at interior transverse coordinates on the plane are needed. The solution is an average with weights of sum at most one over the first hits of a lazy walk with geometric survival factor $16/(16+\kappa)$ per step. This follows by the scalar difference equation, using zero boundary on the other planes. Realize the free end steps by reflection in the $i$ direction. The exit time and plane hit are independent of the starting $i$ coordinate for each fixed walk word. Thus on any interval of $i$ coordinates the boundary values sampled by a word are a translate of a single reflected boundary line, and their sum is bounded by $C [Y]_\beta r^\beta$.

For the second type of source the target component is $j$, with its own free ends and zero values in the transverse directions. Write $t$ for the distance in link bases from the source plane's first normal layer, and $G_\kappa$ for its component kernel. The source pairing at a target $x$ is, up to sign, a sum along boundary $i$-lines of the prescribed $Y_i$ times the **first source difference** of $G_\kappa(x,\cdot)$ in direction $i$. This follows from the opposite endpoint signs using zero kernel values at transverse boundary points. First and second differences obey (2) of [the relative kernel estimates](WILSON_RELATIVE_COULOMB_OPERATORS.md#2-kernels-and-line-norm) uniformly in $\kappa$, by the same shell proof with multiplier $(w+\kappa)^{-1}$. The constant mode drops out after differencing. Odd reflection in direction $i$ supplies the endpoint differences as well.

For a dyadic shell $s\asymp 1+\mathrm{dist}_\infty(x,\cdot)$, $s\gtrsim 1+t$, the first difference is bounded by $C s^{-3}$ and its next difference by $C s^{-4}$. Intersect this shell with the plane. There are at most $C s^2$ lines, with a bounded number of intervals of length at most $C s$ per line. Partial summation on each uses at most $C[Y]_\beta s^\beta$ for partial sums and $C s^{-3}$ for the sup plus variation of the coefficient. Thus the shell costs $C[Y]_\beta s^{\beta-1}$ in absolute value after these sums. Summing dyadically gives $C[Y]_\beta (1+t)^{\beta-1}$. Along any normal interval of length $r$ the sum of these bounds is at most $C[Y]_\beta r^\beta$. This proves (5) including the normal contribution. The proof uses a bounded number of planes and directions.

