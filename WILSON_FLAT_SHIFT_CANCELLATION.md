# Zero-momentum cancellation for two quadratic coefficients in the Wilson flow

29 December 2026 · Proof for review · [Polynomial definitions](WILSON_RUNNING_POLYNOMIALS.md) · [Use in the force](WILSON_RUNNING_FORCE_BOUNDS.md) · [Use in the mark](WILSON_RUNNING_PRICE_BOUNDS.md)

## 1. The statement

At time $s$ write $r=2^s\le H_*=2^T$. For any constant link array $c$ with an arbitrary vector $c_\mu$ for each positive direction, we claim
$$
 \boxed{\displaystyle
   |F_{2,1}(s)(c)|\le C(r^{-2}+H_*^{-2})|c|,\qquad
           |f_{2,2}(s)(c)|\le C r^{-2}|c|^2.}                       \tag{1}
$$
The force term is the derivative of the quadratic part of the action at order $g^2$. The mark is the price of one face at a fixed orientation. These are perturbative coefficients, well defined by [finite polynomial operations](WILSON_RUNNING_POLYNOMIALS.md#1-algebra). We prove the cancellation by evaluating the constant-field terms of the **infinite covariance** calculation. The power in the estimate comes from the subsequent comparison of the filters to that calculation.

On constant fields use the action per vertex of the auxiliary torus. Its Hessian is the link-direction matrix of the translation-invariant quadratic kernel at momentum zero. The derivative in $c_\mu$ equals the value of the corresponding force on the constant array. All spatial translates of the marked orientation give the same polynomial there, so the marked calculation may also use the sum per vertex. By common color invariance a quadratic scalar is a linear combination of $c_\mu\cdot c_\nu$. Indeed an invariant bilinear form on the three-dimensional color representation is scalar, as follows by rotations through $\pi$ and signed coordinate permutations. Thus evaluating on $c_\mu=b_\mu u$ for arbitrary real $b_\mu$ and a **single** unit color $u$ determines all these coefficients. The vector $b_\mu$ here denotes background components.

## 2. Which terms contribute

Let $\mathscr H(c)$ be the Hessian of the full scaled action in log coordinates at this constant field, and $\mathscr H^f(c)$ that of the sum over the chosen orientation. Write $\mathscr H_0=\mathscr H(0)$. In (1) of the polynomial definitions, the order-$g^2$ constant-input quadratic part of the effective action, per vertex, is the same coefficient of
$$
   -\sum_\mu\log\det R_\mu
      -\operatorname{Tr}\log(I+J_T Q(c))
      +\tfrac12\operatorname{Tr}\log
                \left(I+C_s(\mathscr H(c)-\mathscr H_0)\right).       \tag{2}
$$
Traces of translation-invariant matrices here and below are per vertex. The analogous coefficient for the mark is that of
$$
       \tfrac12\operatorname{Tr}\left[
        \mathscr H^f(c)
          (I+C_s(\mathscr H(c)-\mathscr H_0))^{-1} C_s\right].       \tag{3}
$$
All occurrences are finite Taylor coefficients about $g=0$.

Here are details of these reductions. At $c$ all plaquettes equal identity for every $g$, so the action and each marked sum and their first variations vanish identically, including coefficient by coefficient. The free curl term also vanishes to first order there. The interaction from faces starts with degrees three and four at orders one and two. In the action, the first-order interaction squared at order two has six slots. After two have been filled with constants there are four Gaussian entries. Each of its two vertices needs at least two such entries, so only the Hessians occur. The order-two face vertex alone similarly uses exactly two Gaussian entries. The log in the action removes independent pairings on separate vertices, yielding the trace log in (2), by the quadratic Gaussian integral or the two cross pairings of two quadratics. The bare Haar and determinant terms start only at order two and have degree two, giving the first two terms there.

With a mark of order $a$ and face vertices of orders $j_i$ with $a+\sum j_i=2$, there are $2+2(1+\#\{i\})$ slots before filling the two constants. Again there are exactly two Gaussian entries per vertex. The denominator cancels independent components. A bare order-two Jacobian term together with the order-zero mark can only use both constants on the Jacobian since the mark vanishes to first order at $c$. That contribution cancels in the quotient. This gives (3) by Gaussian quadratic covariance, also directly by two differentiations at zero. These computations are valid for semidefinite $C_s$ using its range. At every finite $s,T$ the coefficient traces can be computed by integration of Fourier symbols on the infinite grid since each product at the indicated order has fixed finite range.

## 3. Fourier calculation at infinite covariance

Pass for now to $C_s=C=P/\lambda$ and $J_T=D^*/\lambda$, momentum by momentum away from $p=0$. We justify comparison of the coefficients in §4. Split complexified color into the neutral line along $u$ and the two charged lines on which $u\times$ acts as $i\sigma$, $\sigma=\pm1$. The neutral line is unchanged. On one charged line put
$$
       q_\mu=p_\mu+2\sigma g b_\mu,\qquad d_p=D(p),\qquad
              \lambda_p=|d_p|^2,\quad P_p=I-d_p d_p^*/\lambda_p .
$$
In this section $d_p$ is a **column** of vertex differences. Put $R=\operatorname{diag}(R_\mu)$ on this line. With $\mathscr D(q)$ the six-row matrix $x\mapsto d_q\wedge x$, we have
$$
 \begin{aligned}
 D+Q(c)&=R^{-1}d_q,\qquad
             m=\frac{d_p^* R^{-1}d_q}{\lambda_p},\\
 \mathscr H(c)&=R^*\mathscr D(q)^*\mathscr D(q)R
                         =\lambda_q R^* P_q R,\\
 \mathscr H^f(c)&=R^*\mathscr D_f(q)^*\mathscr D_f(q)R.
 \end{aligned}                                                       \tag{4}
$$
Indeed a left perturbation in direction $\nu$ at the next site along $\mu$ acquires $e^{i p_\mu}\operatorname{Ad}_{\exp(g b_\mu u)}=e^{i q_\mu}$. Differentiating a flat face gives its twisted curl, and the Hessian of the price is the square of that derivative. The first line is the vertex-column formula of [the Jacobian calculation](WILSON_TRANSVERSE_WILSON_SCORE.md#1-coordinates), so $m$ is the full determinant multiplier $1+J_\infty Q$ on this line.

Choose an isometry $E$ onto the three-dimensional complement of $d_p$. In the full covariance trace log, the determinant ratio on this range is $\det(E^*\mathscr H(c)E)/\lambda_p^3$. The missing longitudinal direction contributes one. The Gram determinant with a unit fourth column gives
$$
 \begin{aligned}
   \det(E^*\mathscr H(c)E)
     &=\lambda_q^3\,|\det[R E,d_q/\sqrt{\lambda_q}]|^2\\
     &=\lambda_q^3\,|\det R|^2 (\lambda_p/\lambda_q)|m|^2 .
 \end{aligned}
$$
For the second equality factor out $R$ and project the last column onto $d_p/\sqrt{\lambda_p}$. Thus one half the real log of the ratio, less the two Jacobian logs, equals
$$
                          \log\lambda_q-\log\lambda_p .              \tag{5}
$$
The total trace may take real parts before integration since the original position-space operators are real. All logarithms here are used only as germs at zero background for each fixed nonzero $p$.

For the marked trace use that $Z=P_q R E$ is invertible from its three coordinates onto $d_q^\perp$ at zero background, hence also in this germ. The full covariance after the quadratic perturbation is $E(E^*\mathscr H(c)E)^{-1}E^*$. Using $Z(Z^*Z)^{-1} Z^*=P_q$, the trace without the factor $1/2$ in (3) becomes
$$
          \frac{|\mathscr D_f(q)|^2}{\lambda_q}
            =\frac{|(d_q)_\mu|^2+|(d_q)_\nu|^2}{\lambda_q}           \tag{6}
$$
for the marked orientation $\mu\nu$. This equality holds also if $b_\mu,b_\nu$ are unrelated. The variation in all momentum components must be retained.

The second Taylor coefficients in (5) and (6) integrate to zero. Indeed they are constant directional second derivatives in momentum up to a constant factor, integrable by $C|b|^2 |p|^{-2}$ at zero. Integrate on the momentum torus minus a ball of radius $\tau$ at the origin. The inner boundary term is bounded by $C|b|^2\tau^3/\tau$ and tends to zero. This proof takes the coefficients before integration and avoids any uniform invertibility assertion at the shifted origin.

## 4. Returning to the compact covariance

For a unit background, the zeroth, first and second Taylor coefficients of either Hessian in (4) are bounded by $C|p|^2,C|p|,C$, respectively. This follows by differentiating the twisted curl and the smooth $R$. In (2) the quadratic coefficient of the last trace has either one covariance against the second Hessian coefficient or two against first coefficients. Replacing $C$ by $(1-M_s)C$ changes each integrand by at most
$$
                             C |p|^{-2}M_s(p).
$$
The same bound works in (3). It can there involve three covariances and two first coefficients with a zeroth coefficient, whose total order is still $|p|^{-2}$. More explicitly, the factor lost with $j$ covariances is at most $1-(1-M_s)^j\le j M_s$. Integration costs $C r^{-2}$ by the [filter bounds (2)](WILSON_SMOOTH_LINK_SHELLS.md#2-bounds). The difference of the second determinant in (2) from the full inverse gradient costs $C H_*^{-2}$ as established in [the bare bounds](WILSON_SHORT_GHOST_CYCLES.md#4-bare-coefficients-on-smooth-inputs). There is no such correction to (3).

Combining these estimates with (5)–(6), undoing the constant-field restriction by polarization in spatial directions and color invariance, proves (1). The canceled coefficient is a spurious quadratic term in a small-field expansion. The cancellation makes no assertion of a zero mass, or of a positive mass, for gauge-invariant excitations.

