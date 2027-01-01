# A volume-independent transfer gap with all spatial squares and unequal couplings

29 December 2026 · Proof for review · [One-step proof](WILSON_CLOCK_SPIN_FLOW.md) · [Rational and numerical checks](scripts/wilson_clock_flow_checks.py) · [Record](data/wilson_clock_flow_checks.json) · [Scalar deductions](UnifiedTheory/Audit/WilsonClockFlowBounds.lean)

## 1. Explicit lattice estimates

Use the four-dimensional $SU(2)$ Wilson action with spatial coefficient $s$ and temporal coefficient $b$, both multiplying $1-\tfrac12\operatorname{Tr} U_p$. Keep every plaquette. Use stationary time and any periodic spatial cube of side at least four. The physical transfer is the restriction to the Gauss-invariant space, including all electric sectors. Write $\gamma$ for minus the logarithm of the second to first transfer eigenvalue ratio, per lattice tick.

The following are simultaneous ranges. In a row with entries $b_0,d,u,g$,
$$
          \boxed{\displaystyle
                b\ge b_0,\quad 0\le bs\le d
                         \quad\Longrightarrow\quad b\gamma\ge g .} \tag{1}
$$
The third column is the comparison value for the norm of the logarithm of the Perron vector.

| $b_0$ | $d$ | $u$ | $g$ |
|---:|---:|---:|---:|
| 6 | 0.100 | 0.89 | 1.13 |
| 8 | 0.125 | 1.00 | 1.26 |
| 10 | 0.150 | 1.13 | 1.06 |
| 12 | 0.170 | 1.24 | 0.90 |
| 16 | 0.200 | 1.42 | 0.68 |
| 20 | 0.220 | 1.54 | 0.64 |
| 24 | 0.230 | 1.56 | 0.96 |
| 32 | 0.250 | 1.66 | 1.08 |
| 64 | 0.300 | 2.09 | 0.61 |
| 100 | 0.320 | 2.24 | 0.65 |
| 200 | 0.340 | 2.36 | 0.80 |
| 256 | 0.350 | 2.55 | 0.47 |
| 500 | 0.360 | 2.63 | 0.50 |
| 1000 | 0.365 | 2.65 | 0.58 |
| 2000 | 0.370 | 2.77 | 0.39 |
| 10000 | 0.374 | 2.91 | 0.16 |

For instance at $b=64$ one may take $s=3/640$ and get $\gamma\ge0.61/64$. The earlier [single-link histories](WILSON_LINE_GAP.md) for this $b$ require $s\le3/(112\cdot129)$ for their first bound. The proof uses the [exact Wilson clock](WILSON_BESSEL_CLOCK.md), the [uniform fusion estimate](WILSON_CLOCK_FUSION.md), and [the nonlinear period estimate (2)–(3)](WILSON_CLOCK_SPIN_FLOW.md#1-a-closed-scalar-test). It avoids replacing the entire transfer by its infinitesimal-time approximation.

To check the table use $\alpha_b\ge 1/2-5/(8b^2)$ by $\sqrt{1+x}\le1+x/2$ and $1/(1+y)\ge1-y$ for nonnegative arguments. At each $b=b_0$ set $l=u-24d/b$. In (1) of the period estimate replace each $e^x$, $x=l,u$, by the rational upper bound
$$
          \sum_{j=0}^{31}\frac{x^j}{j!}
                         +\frac{x^{32}}{32!}\frac1{1-x/33}.
$$
The ratios of successive terms in the tail are at most $x/33$. With these lower and upper roundings the [rational calculation](scripts/wilson_clock_flow_checks.py) checks $l>0$, $G_b(l)>2d+1/20000$ and $12(\alpha_b-C_b'(u))>g$ in all rows. For larger $b$ the linear coefficient increases and the nonlinear coefficients decrease. The lower comparison point $u-24s$ increases relative to the tested $l$, and the comparison function is increasing through $u$. This proves the full intervals, without sampling between entries.

## 2. Limiting interval and units

For every fixed $0\le d<3/8$, uniformly in these cubes and $0\le bs\le d$,
$$
          \liminf_{b\to\infty} b\gamma
                              \ \ge\ 6\sqrt{1-8d/3}.                \tag{2}
$$
Indeed $\alpha_b\to1/2$, $C_b(u)\to u^2/12$ and $C_b'(u)\to u/6$ for a fixed test value. Choose any
$$
            3-3\sqrt{1-8d/3}<u<3 .
$$
Then $u/2-u^2/12>2d$, and the derivative margin is positive. Thus [the finite theorem](WILSON_CLOCK_SPIN_FLOW.md) gives the limiting lower bound $6-2u$, yielding (2) by taking the infimum of the allowed $u$.

One can also take weak infinite-spatial-volume limits at fixed coefficients in the table. For a local bounded gauge-invariant slab reading separated from its translate by $j$ unused ticks, conditional integration produces two boundary vectors in the stationary transfer space, of norms at most the reading's supremum norm. Subtract the stationary projection in the intervening normalized power. The covariance is then bounded by the product of these norms times $\exp(-j g/b)$ on every cube containing the support. Pass first for continuous local readings and use density in the reflection space. For a reflected reading the positivity of the spectral measure excludes positive spectral weight with transfer ratio in $(e^{-g/b},1)$, since any such weight on a compact subinterval violates the exponential bound. This is a lattice statement at the indicated pair of coefficients.

The fixed spatial lattice is essential. The limit in (2) refines the temporal spacing at a bounded strength of the spatial Hamiltonian. The earlier [Hamiltonian resolvent calculation](WILSON_SPIN_RESOLVENT.md) studies the continuous-time Hamiltonian directly and reaches larger parameters there. In isotropic four-dimensional refinement one would have $s=b$ and $bs=b^2\to\infty$. Neither (1) nor (2) gives that estimate. The [middle-cut criterion](WILSON_MIDDLE_CUT_PAIRS.md) remains open on those physical boxes.
