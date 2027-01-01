# An interior action estimate from testing the Wilson force against a first-order inverse

28 December 2026 · Analytic argument for review · [Curvature identities](WILSON_SMALL_ACTION_INTERIOR.md) · [Application](WILSON_QUARTER_POWER_CHARGE.md)

## 1. Scope

On the four-dimensional $SU(2)$ Wilson torus center a box at a marked site. Write $B_s$ for bases at maximum distance at most $s$ in lattice ticks. Omit the factor $\beta$ in the definitions
$$
     h_p=|1-U_p|,\quad F_p=\operatorname{Im} U_p,\quad
     E_s=\sum_{p\in B_s}h_p^2,\qquad
     J_k=D_k\sum_p(1-\operatorname{Re}U_p).
$$
Here $D_k$ is a link derivative with respect to initial-vertex left multiplication in the unit sphere metric. In particular $E_s$ is twice the total unscaled price in the box. Use the counting norm on cochains and a dot for the sum over indices and colors. Expectations are with respect to the full Wilson probability with coefficient $\beta$.

Let $l$ be an integer tending to infinity with shortest period greater than $10l$. Take a smooth cutoff $0\le\chi\le1$ equal to one on $E_{4l}\le 2\delta^2$ and zero on $E_{4l}\ge4\delta^2$, a fixed function of $E_{4l}/\delta^2$. For small enough fixed $\delta>0$ there are absolute constants $K>4$ integral and $0<\rho<1$ such that for $s$ a multiple of $K$, $K\le s\le l$,
$$
 \begin{aligned}
  U(s)&=\mathbb E\,\chi^2 |f|^2 E_s,\\
  U(s/K)&\le \rho\,U(s)+
   \frac{C_\delta}{\beta}\left(s^4\|f\|^2+
                         s\|f\|\,\|D_{B_{2l}}f\|\right).            \tag{1}
 \end{aligned}
$$
This holds for any vector $f$ with square integrable weak derivatives on the positive links based in $B_{2l}$. The last two norms are in probability, with the derivatives summed in squares. The estimate only requires small total action on the support of the cutoff. It avoids paying $s^2$ times the sum of the squared link forces for the error in (1).

## 2. Local regularity for an inverse on all form degrees

Take $d_A=\sum_{\mu=1}^4\varepsilon_\mu(T_\mu-1)$ with $T_\mu$ the adjoint shift in [the discrete identities](WILSON_SMALL_ACTION_INTERIOR.md#2-the-discrete-differential-identities). Use **all** form degrees zero through four on the torus, with the finite self-adjoint matrix
$$
                 \mathscr D=d_A+d_A^*,\qquad
          \mathscr R_s=(\mathscr D+\mathrm i/s)^{-1}.
$$
The norm of the inverse is at most $s$. For arbitrary $z$ and $W=\mathscr R_s z$ we have $\|\mathscr D W\|_2\le\|z\|_2$. On $E_{4l}\le4\delta^2$,
$$
         \|W\|_{4,B_{2s}}\le C\|z\|_2,\qquad
         \max_{y\in B_{2s}}|W(y)|\le C\|z\|_2 .                     \tag{2}
$$
These are spatial norms, and $z$ need not be localized.

Indeed, on any form $Y$ supported within $B_{3s}$ the scalar lattice Sobolev inequality for $|Y|$ and the unitary shifts give
$$
   \|Y\|_4^2\le C\sum_\mu\|(T_\mu-1)Y\|_2^2
              \le C\|\mathscr D Y\|_2^2+C E_{4l}^{1/2}\|Y\|_4^2 .
$$
To see the second step, in $\mathscr D^2$ the anticommutator gives the scalar covariant difference squares and commutators $[T_\mu,T_\nu^{-1}]$ as before. The two extra squares $d_A^2,(d_A^*)^2$ give commutators $[T_\mu,T_\nu]$ and their adjoints by skew symmetry. Each commutator acts by a shift times a matrix bounded by twice the chord of one nearby face. In the quadratic form apply Hölder with exponents $2,4,4$, including for the terms coupling different form degrees. The compact support permits the scalar estimate on the cover by zero extension. Absorb the last term. Apply the result to $Y=\zeta W$ with $\zeta$ equal to one on $B_{2s}$ and zero off $B_{3s}$ and differences at most $C/s$. The commutator with this cutoff costs at most $C\|W\|_2/s\le C\|z\|_2$, proving (2). No smallness is imposed outside the original box.

## 3. A force test retaining the boundary annulus

Choose a real cutoff $\eta$ equal to one on $B_{s/2}$, vanishing outside $B_{3s/4}$ with differences at most $C/s$. Use $z=\eta F$ in degree two only and $W=\mathscr R_s z$. Define the real link vector field $B$ by
$$
                 B_k=\eta(\mathrm{tail}(k))\operatorname{Re}_{\mathbb C} W_{1,k},
$$
with subscript one denoting form degree, taking real parts of complex coefficients. Put $r=s/K$ and $A_s=E_s-E_r$. We claim on the cutoff support
$$
          E_r\le C A_s+C' J\cdot B,\qquad
          \|B\|_2\le s E_s^{1/2},\qquad
          |\mathrm{div}_{\rm Haar}B|\le C s^4 .                     \tag{3}
$$
All constants here are absolute and $C'>0$.

Take the real part of the inner product of $z$ with $(\mathscr D+\mathrm i/s)W=z$. On the left, $\|z\|_2^2\ge E_r/2$ by $|F_p|^2=h_p^2(1-h_p^2/4)$ and smallness. On the right move $\mathscr D$ to $z$. The degree-one term from $\eta d_A^*F$ gives exactly $J\cdot B$. The term from $\eta d_A F$ costs $C E_s\|W\|_{\infty,B_s}\le C E_s^{3/2}$ by [the cube identity](WILSON_SMALL_ACTION_INTERIOR.md#2-the-discrete-differential-identities) and (2). The commutators with $\eta$ only use faces based in $B_s\setminus B_r$ if $K$ is large. Their contribution costs at most $(C/s)A_s^{1/2}\|W\|_2\le C A_s^{1/2}E_s^{1/2}$.

For the imaginary mass term use $\|W\|_{2,B_r}\le C r\|W\|_{4,B_r}\le C r E_s^{1/2}$ inside, and the full inverse bound outside. The cost is at most $C E_s/K+C A_s^{1/2} E_s^{1/2}$. In total,
$$
        E_r/2\le J\cdot B+C(\delta+K^{-1}) E_s+
                                          C A_s^{1/2}E_s^{1/2}.
$$
Bound the last term by $E_s/8+C_1 A_s$, fix $K$ large and $\delta$ small so the preceding error is at most $E_s/8$, and use $E_s=E_r+A_s$. This proves the first part of (3), with the **signed** pairing retained.

The norm bound is immediate from the inverse. For the divergence, differentiate in a unit initial-frame direction on a single link $k$ in the support. The ordinary matrix derivative is
$$
               \partial W=\mathscr R_s
                         (\partial z-(\partial\mathscr D)W).
$$
Here $\partial z$ has bounded norm by the six incident faces, and $\partial\mathscr D$ has a bounded number of nonzero blocks of bounded norm between the endpoints. Thus (2) bounds the norm of the entire parenthesis by $C(1+E_s^{1/2})$. Apply (2) **again**, to that right side, to bound the component of $\partial W$ at $k$ by an absolute constant. Each of the three constant link generators preserves Haar. The divergence is a sum of at most $Cs^4$ such diagonal derivatives, proving (3). A global operator norm estimate alone on the differentiated inverse would lose a factor $s$.

## 4. Integration and iteration

Multiply the first inequality of (3) by $\chi^2 |f|^2$ and integrate. Since the negative log density has derivative $\beta J$, integration by parts gives
$$
        \beta\,\mathbb E\chi^2 |f|^2 J\cdot B
        =\mathbb E\,\mathrm{div}_{\rm Haar}(\chi^2|f|^2 B).
$$
The right side is bounded above by $C_\delta s^4\|f\|^2+C s\|f\|\|D_{B_{2l}} f\|$. Indeed (3) bounds the derivative on $B$. The derivative on $\chi$ costs $C/\delta$ in the summed link norm since $|D_k S_p|^2\le 2 S_p$ and each link meets six faces. On its support $\|B\|_2\le2\delta s$. The derivative on $f$ is covered by Cauchy–Schwarz and the same bound. One can first work with smooth functions and then approximate in the form norm at fixed mesh. Moving the inner term from $C(U(s)-U(r))$ to the left yields (1) with $\rho=C/(1+C)$, enlarging $C$ if necessary.

For a family indexed by roots with $\sum_i\|f_i\|^2\le1$, $\sum_i\|D_{B_{2l}(i)} f_i\|^2=O(\log\beta)$, denote the sum of $U_i(s)$ by $U_{\rm tot}(s)$. Let $0<\alpha<\theta<1/4$, $l=\lfloor\beta^\theta\rfloor$. For every fixed $C_0>0$,
$$
                 U_{\rm tot}(\lfloor C_0\beta^\alpha\rfloor)
                          =O_\delta(\beta^{-\sigma})                \tag{4}
$$
for some $\sigma>0$. In fact start at $K^{\lfloor\log_K l\rfloor}$ and stop at the smallest power of $K$ above the desired radius. The same $\chi_i$ is used throughout and $U_{\rm tot}$ is nondecreasing. The initial sum is at most $4\delta^2$. The geometric sum of errors is at most $C_\delta(l^4+l\sqrt{\log\beta})/\beta$ by Cauchy–Schwarz in $i$. The initial contribution is at most a constant times $\beta^{-(\theta-\alpha)\log(1/\rho)/\log K}$. Both exponents give a power saving.

This is a bound with a large-box cutoff. To use (4) to keep most of the mass of a particular family, one must separately prove that the cutoff removes little of that mass.
