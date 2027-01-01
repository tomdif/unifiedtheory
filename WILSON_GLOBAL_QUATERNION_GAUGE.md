# A periodic quaternion gauge with a uniform mean link bound

29 December 2026 · Finite Wilson argument for review · [Open cubes](WILSON_SQUARE_ROOT_GAUGE_MOMENTS.md) · [Sharp quadratic limit](WILSON_ABSOLUTE_LANDAU_LIMIT.md) · [Checks](scripts/wilson_gauge_moment_checks.py)

## 1. Result

Let $V$ be the number of sites of a four-dimensional periodic $SU(2)$ Wilson lattice with all periods at least $c\sqrt\beta$ for fixed $c>0$, $\beta$ large. There is a random genuine periodic vertex gauge $g$ with, on every positive link $e=(x,y)$,
$$
              \Pr\{|1-g_x U_e g_y^{-1}|>r\}
                              \le C_c\min(1,\beta^{-2}r^{-4})       \tag{1}
$$
for $r>0$. Expectations and probability here include the gauge randomization. The same choice has
$$
     \mathbb E |1-U_e^g|^p\le C_{p,c}
       \begin{cases}
             \beta^{-p/2},&0<p<4,\\
             \beta^{-2}\log(2\beta),&p=4,\\
             \beta^{-2},&p>4 .
       \end{cases}                                                   \tag{2}
$$
In particular $\mathbb E\min_g V^{-1}\sum_e|1-U_e^g|^2\le C_c/\beta$. The reverse bound with a smaller positive constant follows from face chords and the one-link cap estimate of [the local proof §6](WILSON_SQUARE_ROOT_GAUGE_MOMENTS.md#6-size-of-the-result), now using squares. There is no cut surface in (1), even on links crossing a periodic seam.

## 2. An extension of local gauges

Choose integer $m\asymp_c\sqrt\beta$ much smaller than all periods, say $100m+100$ smaller than the shortest period. Take rectangular nets with successive center spacings in $[m,2m]$ in each axis, including across the seam. Put a gauge $g^i$ on each cube of radius $4m$ about a net center by minimizing the fourth-power link cost there. Let $\phi_i(x)\in[0,1]$ be one through maximum radius $m$ and decrease linearly to zero at radius $3m$. Every vertex has a coefficient one and overlaps are bounded. One-link neighbors of its support still belong to the cube.

Take independent four-dimensional standard Gaussian quaternions $Z_i$ and put
$$
            W_x=\sum_i \phi_i(x) Z_i g_x^i,\qquad
                       g_x=W_x/|W_x|.
$$
Unused summands are zero. Conditionally on the given field the covariance of $W_x$ is $s_x^2 I$ with $1\le s_x^2=\sum_i\phi_i(x)^2\le C$. The zeros have probability zero. The numerator of the discrepancy, $Y=W_x U_e-W_y$, is also a centered Gaussian, with scalar covariance $d_e^2 I$, where
$$
     d_e^2=\sum_i|\phi_i(x)g_x^i U_e-\phi_i(y)g_y^i|^2
          \le C m^{-2}+C\sum_{i:\, e\subset Q_i}|g_x^i U_e-g_y^i|^2.
$$
These identities use right quaternion multiplication as a scaled orthogonal map.

The denominator and the discrepancy are correlated. Regress $Y$ on $W_x$ to get $Y=L W_x+N$ with $\|L\|\le d_e/s_x$, $N$ independent of $W_x$ given the field and its covariance at most $d_e^2 I$. The operator bound follows by Cauchy on scalar projections. Thus
$$
      |g_x U_e-g_y|\le 2|Y|/|W_x|\le 2d_e+2|N|/|W_x|.
$$
For $r\ge4d_e$ use $\Pr\{|W_x|\le t\mid U\}\le C t^4$ and $\mathbb E[|N|^4\mid U]\le C d_e^4$ to bound the tail by $C d_e^4/r^4$. For smaller $r$ the trivial bound suffices.

Finally randomize the construction by a uniform periodic translation. For each direction the mean fourth power of $d_e$ is then at most
$$
        C m^{-4}+\frac C V\sum_i\mathbb E A_{Q_i}^4
               \le C_c \beta^{-2}.
$$
Here bounded overlap, $O(V/m^4)$ centers and [the cube moment result (1)](WILSON_SQUARE_ROOT_GAUGE_MOMENTS.md#1-a-bound-without-logarithms) were used. The translation can include the tie-breaking rule choosing the minimizer. This proves (1). Integrating the tail up to the maximum chord two proves (2).

This global extension pays no price growing with the number of patches after spatial averaging. It controls the field size in one gauge. Gradients of the chosen gauge as a function of the field and the spectral gap of the transfer remain separate issues.

