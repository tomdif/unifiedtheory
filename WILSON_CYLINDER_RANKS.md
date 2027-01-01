# Counting dynamical modes from a finite Wilson path

29 December 2026 · Analytic proof for review · [Projection calculation](WILSON_PROJECTED_ROWS.md) · [Selected-shift application](WILSON_SHIFTED_CYLINDER_TEST.md) · [Scalar comparison](WILSON_SCALAR_FLOW.md)

## 1. A finite comparison with multiplicity

At arbitrary coefficient $b>0$ use $N\ge2$ consecutive stationary cuts on a fixed finite spatial Wilson torus as in [the projection calculation](WILSON_PROJECTED_ROWS.md#2-a-wilson-path-with-free-time-endpoints-in-stationarity). All transfer energies $\gamma=-\log r$ here are **per tick**. Compare with the scalar gradient generator $L$ on the path, using speeds $1,c>0$ for spatial and temporal links. Put $J=b(1+\sqrt{1+3c})$, in particular $J=3b$ for unit speeds. For the separate version in temporal gauge with only spatial gradients put $J=2b$.

All tests may be made in the invariants of the same spatial symmetry group and electric flips on the cuts and their simultaneous action on the path, provided the symmetry preserves the law and gradient metric. Include gauge invariance on the path with time links. In temporal gauge include the residual time-independent gauges. In either version one may in addition restrict the scalar test to functions **even under reversal of the finite time interval**. Count off the constants once. Write $N_{\rm tr}(g)$ for the number of transfer excitations of energy $0<\gamma\le g$ in this sector and $N_L(x)$ for the number of positive scalar eigenvalues at most $x$ in the indicated path sector.

For every $g>0$,
$$
 \boxed{\displaystyle
     N_{\rm tr}(g)\le N_L\left(J\left[\cosh g-1+
                                          \frac{\sinh g}{N-1}\right]\right).
 }                                                                  \tag{1}
$$
One can replace the threshold on the right by the smaller of the displayed one and
$$
                     J\left(\frac{\cosh g}{\cos(\pi/(N+1))}-1\right). \tag{2}
$$
Strict energy cutoffs give the corresponding strict scalar cutoffs. These are inequalities between the spectra of two different operators. In particular (1) gives no uniform gap if the low scalar count is itself uncontrolled.

## 2. Proof and clock choice

Use [the inverse quadratic form (4)](WILSON_PROJECTED_ROWS.md#3-computing-the-projected-pairings) on the whole transfer list in (1). First set $u_{\ell j}=a_\ell$ constant as a function of the row index $j$. For $r=e^{-\gamma}$,
$$
    \mathbf1^*R^{-1}\mathbf1
        =\frac{N(1-r)+2r}{1+r},\qquad
  \frac{\mathbf1^*R^{-1}\mathbf1}{2r(N-1)/(1-r^2)}
        =\frac{(1-r)^2}{2r}+\frac{1-r^2}{2r(N-1)}
        =\cosh\gamma-1+\frac{\sinh\gamma}{N-1}.                    \tag{3}
$$
The ratio is increasing in $\gamma$. The map $a\mapsto F$ therefore gives a subspace of dimension $N_{\rm tr}(g)$ on which $\langle F,L^{-1}F\rangle\ge\|F\|^2$ divided by the threshold in (1). The coefficients $R^{-1}\mathbf1$ have endpoint values $1/(1+r)$ and interior values $(1-r)/(1+r)$. In particular $F$ is time-even. The inverse preserves all the stated symmetries by uniqueness on centered functions. The min-max principle gives (1), since otherwise some nonzero $F$ would be orthogonal to all scalar eigenfunctions through the threshold. Strict inequalities follow by using the finite set of strict energies.

For (2) take $u_{\ell j}=a_\ell\sin((j+1)\pi/(N+1))$. The sum of successive products of the real sines equals $\cos(\pi/(N+1))$ times their sum of squares by the sine addition law with zero endpoints outside the interval. Increase the two endpoint numerators of (3) in the [precision matrix](WILSON_PROJECTED_ROWS.md#3-computing-the-projected-pairings) from 1 to $1+r^2$. This bounds the ratio above by $\cosh\gamma/\cos(\pi/(N+1))-1$. The vectors are again time-even. Either choice proves the count at its threshold, hence the minimum works.

For $N=2$ the threshold in (1) is $J(e^g-1)$. In temporal gauge this particular bound improves by a factor two. Only one spatial copy pair occurs, so $A(v)\le b(E_0+E_1)/2$ in (2) of the projection calculation. Use $J=b$ for this case. This constant is sharp for abstract two-block gradient comparisons based on the mixed Hessian alone. A centered real bivariate Gaussian with unit variances and correlation $r\in(0,1)$ has mixed potential derivative $-b=-r/(1-r^2)$. Its scalar linear mode $X+Y$ has eigenvalue $1/(1+r)=b(1-r)/r$, and the transfer conditional expectation maps the coordinate to $r$ times the coordinate. The Gaussian example uses the explicit linear eigenvector, with no compactness argument.

## 3. Finite physical units and infinite time

With $D$ ticks per unit, $g=m/D$, $(N-1)/D\to t>0$ and $m>0$ fixed, the scalar thresholds divided by $J$ and multiplied by $D^2$ converge respectively to
$$
                  m^2/2+m/t,\qquad (m^2+\pi^2/t^2)/2 .
$$
The path length may thus be kept finite in physical units when allowing a fixed loss. No limit of the projected eigenvectors is required for the finite comparisons.

On the infinite stationary cylinder suppose every smooth gauge-invariant scalar cylinder function in the spatial sector has variance at most its whole-path gradient energy divided by $\lambda>0$. Use ordinary unit speeds. The Poincaré inequality on each finite segment follows by extending the *function* to the cylinder, using the exact stationary marginal. Formula (1) and $N\to\infty$ give
$$
                  \gamma_{\rm tr}\ge
                 \operatorname{arcosh}(1+\lambda/(3b)).            \tag{4}
$$
This strengthens the earlier [scalar estimate](WILSON_SCALAR_FLOW.md#1-claims-and-scope) at fixed positive ratio. Indeed $\operatorname{arcosh}(1+x)/\sqrt{x}$ decreases for $x>0$ by $\operatorname{arcosh}(1+x)=2\operatorname{arsinh}\sqrt{x/2}$. For $Q>\lambda$, even increasing $Q-\lambda$ to $Q$ in that formula bounds it above by (4). The small-ratio leading constant is unchanged.

The projected-row calculation uses the true stationary endpoint factors. Replacing them by constants, using a short periodic time law, or asserting a lower bound on the scalar spectrum at order $b/D^2$ would require additional reasoning. No such spectral bound is established here.

[Finite calculations](scripts/wilson_cylinder_rank_checks.py) · [Data](data/wilson_cylinder_rank_checks.json) · [Algebra](UnifiedTheory/Audit/WilsonCylinderRankBounds.lean)

