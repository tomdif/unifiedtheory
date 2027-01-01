# An interior curvature estimate for the lattice Wilson force

28 December 2026 · Deterministic proof for review · [Application to an adjoint charge](WILSON_LOGARITHMIC_CHARGE.md) · [Finite checks](scripts/wilson_growing_charge_checks.py)

## 1. Estimate with no gauge fixing

Use the four-dimensional unit lattice on a cube in the cover. Write $B_s$ for a cube of maximum radius $s$ in ticks, centered at the origin, with cells indexed by their bases. Take any $SU(2)$ links defined on a neighborhood of $B_{4l}$ for $l\ge16$. For a positively oriented plaquette use the quaternion word
$$
 P_{\mu\nu}(x)=U_\mu(x)U_\nu(x+\hat\mu)
                        U_\mu(x+\hat\nu)^{-1}U_\nu(x)^{-1},
 \qquad F_{\mu\nu}=\operatorname{Im}P_{\mu\nu},\quad
 h_{\mu\nu}=|1-P_{\mu\nu}|.
$$
All norms use counting measure, with increasing indices counted once. Let $J$ be the derivative of $\sum_p(1-\operatorname{Re}P_p)$ in the initial-vertex link frames, **without** $\beta$. There exist absolute $\epsilon_0>0$ and $C$ such that if $\|h\|_{2,B_{4l}}\le\epsilon_0$, then
$$
 \boxed{\displaystyle
 \|h\|_{4,B_{2l}}\le C\left(l^{-1}\|h\|_{2,B_{4l}}
                                     +\|J\|_{2,B_{4l}}\right).}     \tag{1}
$$
This gives a bound on every interior chord as well as a fourth-power sum. The proof retains all colors at all points.

## 2. The discrete differential identities

For adjoint-valued arrays let $T_\mu f(x)=\operatorname{Ad}_{U_\mu(x)} f(x+\hat\mu)$ and $\nabla_\mu=T_\mu-1$. With $\varepsilon_\mu$ exterior multiplication by the $\mu$ basis one-form and $\iota_\mu$ its adjoint, put
$$
             d_A=\sum_\mu\varepsilon_\mu\nabla_\mu,\qquad
             d_A^*=\sum_\mu\iota_\mu(T_\mu^{-1}-1).
$$
One may extend the links arbitrarily beyond the box for compactly supported calculations. Extend $F$ by skew symmetry. The outgoing derivative is
$$
        J_\mu=\sum_{\nu\ne\mu}(1-T_\nu^{-1})F_{\mu\nu}
                                    =(d_A^*F)_\mu .
$$
Indeed left multiplication of the first link of a face gives the imaginary part at its base. On the opposite occurrence, cyclically move the word to the vertex of insertion, bringing the inverse sign and the transport by the inverse of the initial transverse edge. Equivalently $|J_k|=|\operatorname{proj}_{U_k^\perp}\Sigma_k|$ in the staple convention.

For a cube with directions $\mu<\nu<\lambda$, reorder the path $\mu\nu\lambda$ to $\lambda\nu\mu$ by three adjacent swaps in the two possible orders. The relative holonomies at each swap telescope, giving the exact quaternion identity
$$
 P_{\mu\nu}(T_\nu P_{\mu\lambda})P_{\nu\lambda}
           =(T_\mu P_{\nu\lambda})P_{\mu\lambda}(T_\lambda P_{\mu\nu}),
$$
where transport on quaternions means conjugation. Subtract one from each of the six transported factors before expanding the products. The imaginary part of the linear difference is $-(d_A F)_{\mu\nu\lambda}$. Every remaining term contains at least two deviations, each of norm at most two, so
$$
                    |d_A F(x)|\le C\sum_{p\text{ on cubes at }x}h_p^2. \tag{2}
$$

For a compactly supported two-form $G$, anticommutation gives
$$
 d_A^*d_A+d_A d_A^*=\sum_\mu\nabla_\mu^*\nabla_\mu+
                          \sum_{\mu,\nu}\varepsilon_\mu\iota_\nu
                                              [T_\mu,T_\nu^{-1}].
$$
The diagonal commutator vanishes. On each other term the two paths to $x+\hat\mu-\hat\nu$ differ by a conjugated elementary plaquette, giving operator norm at most $2h_{\mu\nu}(x-\hat\nu)$ on the shifted value, interpreting $h$ symmetrically. By Cauchy–Schwarz in the plaquette factor and Hölder in the two copies of $G$,
$$
 \sum_\mu\|\nabla_\mu G\|_2^2\le
     \|d_A G\|_2^2+\|d_A^*G\|_2^2+C\|h\|_{2,B_{4l}}\|G\|_4^2          \tag{3}
$$
when $G$ is supported in $B_{3l}$.

## 3. Absorption in four dimensions

The scalar lattice inequality $\|g\|_4\le C\|\nabla g\|_2$ for compact support follows as follows. Telescope $|g|^3$ along each coordinate to bound it by the sum $b_\mu$ of its absolute first differences on the line. Multiply the four bounds to power $1/3$ and sum, obtaining
$$
          \sum_x |g(x)|^4\le \prod_\mu (\sum_{x_{\ne\mu}} b_\mu)^{1/3}.
$$
For this product bound, eliminate coordinates one at a time by Hölder with exponent three on the three factors involving that coordinate and leave the other factor outside the sum. Each difference sum is bounded by $C\|g\|_4^2\|\partial_\mu g\|_2$ by factoring the difference of cubes and applying Cauchy–Schwarz. This proves the inequality. Take $g=|G|$ and use the orthogonality of each transport to obtain $\|G\|_4^2\le C\sum_\mu\|\nabla_\mu G\|_2^2$.

Take $G=\chi F$ with $\chi$ one on $B_{2l}$, zero outside $B_{3l}$ and first differences bounded by $C/l$. On $B_{4l}$ the smallness hypothesis ensures $h_p\le 2|F_p|$ since $|F_p|^2=h_p^2(1-h_p^2/4)$. Commuting the cutoff through the first differences in $d_A,d_A^*$ costs $C\|h\|_2/l$ in norm. For (2), every factor $\chi(x)h_p^2$ is bounded by $2h_p|G_p|+(C/l)h_p^2$, since the base of that face is within a fixed displacement of $x$. Thus
$$
 \|d_A G\|_2+\|d_A^*G\|_2\le
 C\left(\|J\|_2+\|h\|_2/l+\|h\|_{2}\|G\|_4\right)
$$
using $\|hG\|_2\le\|h\|_4\|G\|_4\le\|h\|_2\|G\|_4$ and the bounded number of appearances of each face. Norms of $h,J$ on this right side are on $B_{4l}$. Insert these bounds into (3) and the scalar inequality. The coefficient on $\|G\|_4^2$ on the right is at most $C(\epsilon_0+\epsilon_0^2)$. Choose $\epsilon_0$ small enough to absorb it. The comparison of $h$ and $|F|$ on $B_{2l}$ proves (1).
