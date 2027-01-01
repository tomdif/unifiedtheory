# The spectrum of the Wilson adjoint scalar at the $\sqrt b$ length

27 December 2026 · Proof for review · [Limiting form](WILSON_MESOSCOPIC_FORM_LIMIT.md) · [Lower tail](WILSON_COVARIANT_ENERGY_DENSITY.md) · [Guide](WILSON_MESOSCOPIC_GUIDE.md)

## 1. Cubes

Use a random homogeneous four-dimensional $SU(2)$ Wilson configuration at coefficient $b$. Work in $d=3$ on one spatial slice or in $d=4$ on all sites. The positive, unnormalized adjoint scalar Laplacian is
$$
    K_U=D_U^*D_U,\quad (D_U f)_{x,\nu}=f_x-\operatorname{Ad}_{U_{x,\nu}}f_{x+\hat\nu},
    \qquad a=8(d-1)G_4,\quad
     G_4=\int_{[-\pi,\pi]^4}\frac{d^4p/(2\pi)^4}{\sum_j(2-2\cos p_j)} .
$$
Take a cube of $m$ sites in each of the $d$ directions, $m/\sqrt b\to L>0$ as $b\to\infty$, and all four periods greater than $100m$. Use only internal bonds for Neumann or also all exterior bonds to zero for Dirichlet. Order eigenvalues from the least upward counting multiplicity. For each fixed $k\ge1$,
$$
      \boxed{\displaystyle b\lambda_k(K_U)\ \xrightarrow{\Pr}\
       k\text{-th element of }
           \left\{a+\frac{\pi^2} {L^2}\sum_{i=1}^d n_i^2\right\}
                           \quad\text{with three copies per tuple}.}   \tag{1}
$$
Use nonnegative integers for Neumann and strictly positive ones for Dirichlet.

Indeed pass on every subsequence to realizations with [the saturation properties](WILSON_ADJOINT_SATURATION.md#3-saturation-of-the-trace-gives-the-tensor-law) on a further subsequence. The continuum form [of the compactness and recovery result](WILSON_MESOSCOPIC_FORM_LIMIT.md#1-statement) has exactly the displayed eigenvalues by scalar cosine or sine series and the three color components. Recover a $k$-dimensional space of smooth functions with maximum Rayleigh quotient within $\epsilon$ of its $k$-th eigenvalue, using smooth approximation of the first $k$ eigenfunctions in form norm if necessary. Convergence of both Gram matrices gives the desired upper bound after sending $\epsilon\downarrow0$. For the lower bound pass to a subsequence attaining the liminf and take the first $k$ orthonormal lattice eigenvectors. Their scaled energies are bounded by the upper bound. By compactness their frame coordinates converge along a further subsequence to $k$ orthonormal vectors. Apply the lower bound to each fixed linear combination. The largest continuum Rayleigh quotient in this space is no greater than the liminf, proving (1) by min-max. Almost sure convergence along such extractions gives convergence in probability in the original laws.

## 2. Periodic systems

Suppose now all four periods divided by $\sqrt b$ tend to infinity. For the periodic operator on the slice or whole lattice write $M$ for the number of sites in the $d$ directions. For every fixed $E$,
$$
 \boxed{\displaystyle
       \frac{b^{d/2}}M \#\{j:b\lambda_j(K_U)\le E\}
           \ \xrightarrow{L^1}\ 
        \frac{3|B_1^d|}{(2\pi)^d}(E-a)_+^{d/2} .}                     \tag{2}
$$
Here $B_1^d$ is the Euclidean unit ball. This has **no upper size restriction**. If in addition $\log M=o(b^{d/2})$ then
$$
                       b\lambda_1(K_U)\ \xrightarrow{\Pr}\ a .        \tag{3}
$$
The same bottom conclusion holds simultaneously on all time slices with a lower bound for all and an upper bound for a specified slice, in the following precise sense. For the minimum over slices use the log of the **four-dimensional** volume in the growth condition and the spatial value of $a$. For the lower bound of (3), partition into boxes with side lengths between $\lfloor\rho\sqrt b\rfloor$ and twice that, and apply [the simultaneous estimate (2)](WILSON_COVARIANT_ENERGY_DENSITY.md#1-two-laws) and a union bound. For the upper bound on a selected slice or in four dimensions use a single Dirichlet cube, testing by extension by zero. First fix $L$ large to make $d\pi^2/L^2$ arbitrarily small and use (1). This proves (3).

## 3. Bounds on the number of states

For any connection on an open rectangular box and either boundary condition one has
$$
  \operatorname{Tr}e^{-tK_U}\ \le\
            3\operatorname{Tr}e^{-t\Delta_{\rm Neu}}
    \ \le\ 3\prod_i(1+C n_i/\sqrt t),\qquad t>0,                     \tag{4}
$$
where $n_i$ are the box sides. In fact $2d I-K_U$ has off-diagonal orthogonal jumps and nonnegative diagonal stays. Its powers have block operator norms bounded entrywise by the scalar powers with Neumann stays, by expanding over paths. Exponentiate and sum the diagonal. For the scalar trace use the product of path traces with eigenvalues $4\sin^2(\pi j/(2n_i))$, $0\le j<n_i$, and the elementary Gaussian sum bound. On a periodic rectangle the same estimate with an absolute multiplicative constant follows from the periodic scalar eigenvalues $4\sin^2(\pi j/n_i)$.

In particular for sides at most $2L\sqrt b+2$, (4) at $t=b$ gives an upper bound $C_{E,L}$ on the number of levels of $bK_U$ at most $E$. For cubes as in (1), if $E$ avoids the continuum levels, (1) gives convergence of this count in $L^1$ to the corresponding continuum count. It suffices to test a bounded number of ordered eigenvalues.

## 4. Bracketing without independence

Fix $L$, $m=\lfloor L\sqrt b\rfloor$. Partition each periodic axis into intervals of length $m$ and at most one longer interval of length less than $2m$ by absorbing the remainder. The fraction of boxes or sites touching a longer interval tends to zero. Deleting all crossing bonds bounds the full count above by the sum of the Neumann counts. For a lower bound take the first $m-1$ sites of each regular interval and use products of those shortened intervals. They are separated by at least one omitted layer, so on their direct sum extended by zero the full form is precisely the direct sum of their Dirichlet forms. Min-max gives the lower count. Omit the exceptional boxes entirely for this bound.

Take $E>a$ and choose $L$ avoiding both sets of equalities in (1) with this $E$. The two bounds after scaling converge in $L^1$ respectively to the continuum Neumann and Dirichlet counts divided by $L^d$. Indeed each regular summand has the same marginal error, and the other summands have bounded counts by (4). The number of regular boxes times $b^{d/2}/M$ tends to $L^{-d}$. Only the triangle inequality is needed. Let $L\to\infty$ through admissible values. Both deterministic bounds tend to the right side of (2) by lattice point Riemann sums on the positive orthant of a ball. This bounds the limsup of the mean absolute deviation by zero. For $E\le a$ use monotonicity and continuity from above, including at $E=a$.

An equivalent heat observable, for every fixed $s>0$, is
$$
           \frac{b^{d/2}}M\operatorname{Tr} e^{-s b K_U}
                 \ \xrightarrow{L^1}\ 
                   3(4\pi s)^{-d/2}e^{-sa}.                         \tag{5}
$$
Truncate at a large energy and apply (2) to step approximations. The high-energy error is uniformly small by the periodic version of (4) with $t=sb/2$ and the factor $e^{-sE/2}$ beyond $E$. Integrating the limiting density, or integrating $3e^{-s(a+|p|^2)}$ against $d^dp/(2\pi)^d$, gives (5).

These statements describe the energy and density of states of an adjoint scalar in the actual Wilson ensemble. They use a length proportional to $\sqrt b$ in lattice units. They leave open a gap for the generator on gauge-invariant states in physical units, and no sign conclusion for a vector operator with a curvature coupling follows from them.
