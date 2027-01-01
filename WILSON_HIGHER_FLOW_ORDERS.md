# Successive orders of the Wilson force and price below length $B^2$

29 December 2026 · Proof for review · [Mixed inputs](WILSON_THREE_FREE_SLOTS.md) · [Iteration](WILSON_WEAK_FLOW_ITERATION.md)

## 1. Bounds at arbitrary fixed order

Use the [polynomial equations (2)](WILSON_RUNNING_POLYNOMIALS.md#1-algebra) through any fixed order $N\ge4$ and the notation of [the mixed norm proof](WILSON_THREE_FREE_SLOTS.md). Use $r=2^s$, $H_*=2^T$, $0\le s\le T$, $H_*\le C B^2$ and $\ell=\log(2B)$. Then
$$
  \boxed{\begin{aligned}
      N_r^*(F_n(s))&\lesssim_\ell r^{-3+\lfloor n/2\rfloor},
                                              &&1\le n\le N,\\
      N_r^*(\bar f_n(s))&\lesssim_\ell r^{-4+\lfloor n/2\rfloor},
                                              &&0\le n\le N .
  \end{aligned}}                                                       \tag{1}
$$
Here $\bar f_n=f_n-f_n(0\text{ field})$ removes the constant at the same time $s$. For the order-two force the stronger estimate $N_r^*(F_2(s))\lesssim_\ell r^{-3}$ is used.

Indeed the results through order four of [the force calculation](WILSON_RUNNING_FORCE_BOUNDS.md) and [the mark calculation](WILSON_RUNNING_PRICE_BOUNDS.md) were for all inputs in the larger class $\mathcal B_r$, implying the mixed estimates by polarization. Their homogeneous coefficients do not change when $N$ increases. In particular the order-two calculation used both Jacobians and the constant-field cancellation. Weakening its bound to $r^{-2}$ in the subsequent induction is harmless.

For $n\ge5$ all bare coefficients satisfy (1) by (3) of the mixed norm proof and the face degrees. Proceed by increasing $n$, within one order by decreasing degree. At an earlier scale $u=2^v$, the mixed estimates (2) for the products of two lower orders $i+j=n$ have the required size since
$$
                      \lfloor i/2\rfloor+\lfloor j/2\rfloor
                                            \le\lfloor n/2\rfloor .
$$
This includes $i=0$ for the differentiated mark. The Hessian term uses the same-order estimate two degrees higher. For integration at scale $r$ the gain from (1) of that proof is $(u/r)^{\min(k,3)}$ in degree $k$. For the force all degrees are at least one by common color equivariance, and $3-\lfloor n/2\rfloor\le1$. For the mark all nonconstant degrees are at least two by common color invariance, and $4-\lfloor n/2\rfloor\le2$. Thus in both cases the available rescaling suffices. Time integration costs at most another factor $C\ell$. This proves (1). All logarithmic exponents are allowed to depend on $N$.

## 2. Approximating the exact force on a rougher chart

Use scaled sup bounds $|a|,|\Psi|\le A$ on the cube, $a=d^*\Psi$, $1\le A\le B^\omega$ with $0<\omega<1/100$. Take $F^T$ to be the bare force through $g^N$ in the compact cycle prescription. Then at interior rows, uniformly on this chart,
$$
 |F^{\rm ex}(a)-F^T(a)|
    \le C_N\ell^{C_N}\left(g^{N+1} A^{N+2}+g^2 A H_*^{-3}\right).   \tag{2}
$$
To verify the extension of [the fourth order argument](WILSON_SHORT_GHOST_CYCLES.md), the scaled face force has a first omitted term of order $g^{N+1}$ with $N+2$ field slots. For the determinant derivative use the same complex parameter disk of radius $c/(A\ell)$. The resolvent acting on an inverse gradient has the $K_3$ bound of (3) there. Thus the derivative is bounded by $C |z|$ on that disk, and the remainder through order $N$ costs $O_N(g^{N+1} (A\ell)^N)$. The local Haar derivative satisfies the weaker bound (2) as well.

For each degree $n\le N$ the replacement of open $J$ slots by compact $J_T$ slots gives the coefficient bound $C_N\ell^{C_N} A^{n-1} H_*^{-3}$ by the telescoping in [§3 of the cycle calculation](WILSON_SHORT_GHOST_CYCLES.md#3-shortening-the-cycles). The chain is as long as the order, but all slots except the first have the left difference after the product rule, so the only costs added per slot are logarithms and the indicated powers of $A$. The derivative slot remains fixed at the output and the intermediate positions reached from the compact side stay interior by the fixed $O_N(H_*)$ margin. The linear term of the undifferentiated determinant is zero. Summation beginning at order two proves (2).

The logarithms in (1)–(2) are controlled only at each fixed order. An estimate uniform as $N$ grows with $B$ is not asserted.

