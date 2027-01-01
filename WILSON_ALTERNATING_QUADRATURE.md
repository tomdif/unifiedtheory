# Enclosing the alternating probe

27 December 2026 · [Curvature test](WILSON_ALTERNATING_CURVATURE.md) · [Node script](scripts/wilson_alternating_quadrature.py) · [Numerical record](data/wilson_alternating_quadrature.json) · [Independent projections](data/wilson_alternating_vertices.json)

## 1. Analytic and node errors

Use [the first-step strip certificate](WILSON_FIRST_STEP_QUADRATURE.md) and its arithmetic model. Reproduce those checks first, then from the same working directory run

~~~sh
python3 -B scripts/wilson_alternating_curvature.py --write
python3 -B scripts/wilson_alternating_quadrature.py --jobs 5 --write
python3 -B scripts/wilson_alternating_vertices.py --write
~~~

For either precision $\|G\|_F,\|G_\pi\|_F<83$ on each one-coordinate strip of radius $\log(9/2)$. To continue the adjoint Laurent matrix in (7), take the adjoint of coefficients and reverse displacements. The shifted flat matrix is obtained by multiplying each coefficient of $H$ by $(-1)^{d_0}$ for displacement $d$. It has the same bounds. The integer sums verify the following upper bounds on $L(P)=\|\sum_d|P_d|\|_F$ for [the two exact Laurent tables](WILSON_ALTERNATING_CURVATURE.md#4-integral-and-exact-arithmetic).

| Table | $H$ | $T$ | $C$ | $N$ |
|---|---:|---:|---:|---:|
| Base table at either precision | 59 | 98 | 807 | 429 |
| Coefficient of $r_*-1$ | 19 | 54 | 438 | 167 |

Consequently with $\rho=9/2$, a bound for the integrand including division by $48v>335$ is
$$
 \big((83\cdot99\rho)^2+83\rho(808+215)\big)/335<4200000 .
$$
The $22^4$ grid has quadrature error at most $8\cdot4200000/(\rho^{22}-1)<1.5\cdot10^{-7}$.

Use [the same node program](scripts/wilson_first_step_nodes.cpp) compiled by the script with the alternating test selected. The first-step symbol argument gives errors below $10^{-12},2\cdot10^{-12},2\cdot10^{-11},2\cdot10^{-11}$ for the four columns. Each node checks the following computed Frobenius caps.

| Quantity | Cap |
|---|---:|
| $H,H_\pi$ | $54$ |
| $T,C,N$ | $80,650,380$ |
| Either proposed inverse | $14$ |
| Each computed inverse residual | $2\cdot10^{-12}$ |
| $X=G_\pi T,\ Y=G T^*$ | $115$ |

In the notation of [the arithmetic proof](WILSON_FIRST_STEP_QUADRATURE.md#4-arithmetic-at-the-real-nodes), $e=3.2\cdot10^{-11}$ still works for each exact residual of a proposed inverse. The Frobenius error of either product is bounded by
$$
       a=\big(115e+2\cdot10^{-14}\cdot14\cdot80+
                 14\cdot2\cdot10^{-12}\big)/(1-e)<4\cdot10^{-9}.
$$
The rounding error of the three real traces together is below $10^{-7}$ before scaling, using $\gamma_{5000}$ with the displayed norm caps. Including the last integer rounding as in the first-step calculation gives node error at most
$$
     \big(231a+841\cdot14e/(1-e)+22\cdot2\cdot10^{-11}
                +10^{-7}+3\cdot2^{-27}\big)/335<10^{-8}.
$$

The integer totals, divided by $22^4\,2^{26}$ with $81/802$ then subtracted, are positive. For each value of the pin strength, division by either endpoint of $48v\in[48(3+4/(1+10^{-6})),336]$ gives a value in $(0.780748,0.780751)$. Adding the two errors gives (1) of the curvature test. The [small-grid diagnostics](data/wilson_alternating_curvature.json) use two cell trees and are independent of the error bounds.

## 2. Direct check without phase differentiation

[The quaternion program](scripts/wilson_alternating_vertices.py) is an additional test of the vertex derivations for both integrals. It multiplies the truncated quaternions of the original paths directly, with the fine variation on the left and with inverse links computed by quaternion conjugation. It keeps ordinary derivatives up to order two in **each** of two variables, the background angle and the fine variation. Products use integer binomial coefficients. The pin is computed as
$$
        12\,\frac{\sqrt{|M|^2}-V\cdot M}
                      {\sqrt{1+(400/401)(|M|^2-1)}} .
$$
The square root and inverse square root need only four binomial terms beyond the constant. The projection checks use exact rationals.

* Take real fine variations with signs at a momentum $k$ having components zero or $\pi$, using integer amplitudes for all three imaginary quaternion components. To test $T_j$ of the uniform-flux calculation, multiply the amplitude in relative cell $x$ by $1-zx_0+z^2x_0^2/2$ and use background height profile $2+2zu+z^2u^2$. At order two in the variation and one in background, the resulting expression has degree at most six in $z$. Its first three coefficients from interpolation at $-3,\ldots,3$ must be the projections of $2T_0,2T_1,T_2$ with the charged $\mathbf i$ factor. For the mixed vertex let $Q(f)$ be the projected second derivative in profile $f$. Use $Q(u)-(Q(1+u^2)-Q(1-u^2))/4$ to implement the mixed Fourier coefficient.
* For the alternating test take a second vector with the extra sign $(-1)^{x_0}$. The half-difference of the two quadratic forms for sum and difference variations selects the two cross terms. This tests the vertex between $k$ and $k+\pi e_0$. The code checks all three auxiliary amplitudes $v=3,7,-1$ needed for the second pin strength. It also checks a projection of stationarity and the classical second derivative $336$ at $v=7$.

All displayed tests pass on three deterministic choices of the input vectors and modes. The tests address sign conventions, the projection of the path mean and normalization at imperfect alignment. A finite list of projections cannot replace the vertex derivation.

