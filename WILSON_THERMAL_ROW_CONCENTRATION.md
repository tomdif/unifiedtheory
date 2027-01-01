# A reflected trace controls odd levels after a long time

28 December 2026 · [Stationary bound](WILSON_STATIONARY_REFLECTION_FLOOR.md) · [Invariant modulus](WILSON_REFLECTION_ORBIT_GAP.md) · [Use of the estimate](WILSON_INVARIANT_PRESSURE_RETURN.md)

## 1. Controlling the norm of a row

Take the stationary Markov form $T$ of the ordinary positive Wilson transfer in Perron units on $(1,1,s)$ at a finite mesh. Let $\pi$ be its probability, $p_j(a,b)$ its symmetric density relative to $\pi$, $z_j=\operatorname{Tr} T^j$. Write $R=R_y$. Use an even number $k\ge2$ of ticks, with all powers trace class. Define
$$
         g(a)=\|p_{k/2}(a,\cdot)\|_{L^2(\pi)},\qquad
         J=\operatorname{Tr}R T^{2k}.
$$
Let $\Delta_I$ be the one-step gap of $1-T$ on the **fully invariant** sector specified in [the clock recursion](WILSON_ADAPTIVE_FOLDED_CLOCKS.md), removing the constant. The ordinary row norm $g$ is fully invariant by simultaneous symmetry of the kernel and invariance of $\pi$. This includes physical gauge invariance since a positive step has physical range. Then
$$
     \|g\|_2^2=z_k,\qquad
     \operatorname{Var}_\pi g
       \le\frac{\sum_j(1-\lambda_j)\lambda_j^k}{\Delta_I}
       \le\frac{2z_{k/2}}{k\Delta_I},                               \tag{1}
$$
where the $\lambda_j$ are the ordinary eigenvalues. Apply the reverse triangle inequality in row space to the stationary one-step Dirichlet form, then integrate the vector energy by the spectral theorem. The scalar estimate uses $(1-u)u^{k/2}\le 2/k$ for $0\le u\le1$.

The overlap $O_k$ of the stationary pair law at $k$ and the law with just its second slice reflected satisfies
$$
         O_k\ge\frac{J}{4z_k}-\frac{4z_{k/2}}{k\Delta_I}.             \tag{2}
$$
Indeed $p_k(a,b),p_k(a,Rb)\le g(a)g(b)$ by convolution. On $D=\{g>2\sqrt{z_k}\}$ we have $\int_D g^2\,d\pi\le4\operatorname{Var}g$. The integral of the product of the two densities is $J$. Its contribution with either argument in $D$ is at most $8z_k\operatorname{Var}g$. Elsewhere the product is bounded by $4z_k$ times the minimum of the densities. Integrate and use (1).

A normalized neutral eigenfunction with longitudinal momentum zero, odd under $R$ and of definite transverse momentum obeys
$$
                      1-\lambda\ge O_k/(k+1/\Delta_I).              \tag{3}
$$
Use the [orbit of the eigenfunction divided by its pointwise norm](WILSON_REFLECTION_ORBIT_GAP.md#1-average-the-square-before-taking-the-phase). This gives a vector $U$ of norm at most one and odd under $R$, with $1-\langle U,T^k U\rangle\le(k+1/\Delta_I)(1-\lambda)$. The pairing has opposite means under the two assignments. Subtract the common part to see that its absolute expectation is at most $1-O_k$. No boundedness of the original eigenfunction is needed.

## 2. Making the log error constant

Let $S$ be large, $2S\le s\le4S$ rational, and let $n$ be the compatible number of ticks per width. Suppose $G_I(s)\ge Q\ge 8$ and
$$
 Y(s;1,1,s)\le S^{0.1},\quad
 \liminf\operatorname{Tr} R T^{4nV}\ge e^{-S^{0.32}},\qquad
                        V=\lceil e^{S^{0.40}}\rceil .               \tag{4}
$$
Assume the ordinary compactness and integer lift of the [invariant test](WILSON_INVARIANT_TUBES.md#3-a-bound-independent-of-the-denominator). For large $S$ the limiting neutral reflected partition with bulk and planar subtraction satisfies
$$
            \boxed{\displaystyle
              |\log K(t,s)-t h(s)|\le 5\qquad(t\ge e^{\sqrt S}).}   \tag{5}
$$
It is enough to take any finite list of compatible clocks.

Take $k=2nV$. Eventually $n\Delta_I\ge Q/2$ and $z_k\le z_{k/2}\le e^{2 S^{0.1}}$. Thus (2) gives $O_k\ge e^{-S^{0.34}}$ for sufficiently fine mesh. Equation (3) gives scaled logarithmic energies at least $e^{-S^{0.42}}$ on the indicated odd subspace, using $-n\log\lambda\ge n(1-\lambda)$.

Moving states also have limiting scaled energies at least $e^{-S^{0.42}}$. Otherwise along a further subsequence the compatible integer lift gives a fixed nonzero integer vector for a state below this bound. The [radial harmonics](WILSON_MOMENTUM_RETURN.md#4-creating-many-labeled-states-from-one) of orders $j=1,\ldots,\lceil\exp(3S^{0.1})\rceil$ have distinct momentum for sufficiently fine mesh, and the variational principle gives limiting energies at most $j^2 e^{-S^{0.42}}$. At clock $s$ each contributes at least $1/2$, contradicting (4). The list is fixed before refinement.

Finally the [invariant count](WILSON_INVARIANT_MULTIPLICITY.md#1-a-finite-symmetry-estimate) at the zero character of translations and the three flips uses index at most 16. Thus there are at most 32 zero-momentum neutral levels through scaled energy 1, since the invariant one-step scaled gap exceeds 4 eventually (use threshold 4). Below $\frac12 e^{-S^{0.42}}$ all surviving neutral terms have zero momentum and positive reflection sign, including the vacuum. The total absolute contribution of the others in Perron units is bounded in the limit by
$$
      \exp\{S^{0.1}-(t-s)e^{-S^{0.42}}/2\}<1/2 .
$$
The reflected sum in these units therefore lies between $1/2$ and $33$, proving (5). This estimate allows other even levels to remain arbitrarily close to the vacuum.

