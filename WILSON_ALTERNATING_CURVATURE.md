# A second curvature probe of the first Wilson step

27 December 2026 · Computer-assisted proof for review · [Uniform flux](WILSON_FIRST_STEP_FLUX.md) · [Exact Laurent tables](scripts/wilson_alternating_curvature.py) · [Error bounds](WILSON_ALTERNATING_QUADRATURE.md) · [Direct quaternion checks](scripts/wilson_alternating_vertices.py)

## 1. Consequence for the action

Use the [same normalized 79-path transition](WILSON_FIRST_STEP_FLUX.md#1-result-and-interpretation), and write $A_1$ for its classical stationary action with Wilson input and $L_0$ for its first fresh order-one action, including the radial density. Use bulk actions per output site. Probe a small **alternating** coarse link in direction 1 with sign $(-1)^{x_0}$, all other links trivial. Define
$$
 d_\pi=-L_0''(0)/A_1''(0)
$$
along this probe, using any common linear parameter. For $\alpha=12$ and $\alpha=12.015/\sqrt{1+0.05^2}$ the result is
$$
 \boxed{0.780747<d_\pi<0.780752.}                                    \tag{1}
$$
For a uniform abelian flux $A_1(B)=16(1-\cos(B/4))$, so $A_1''(0)=1$. Thus the corresponding ratio is precisely $d_0$ in [the first-step calculation](WILSON_FIRST_STEP_FLUX.md). In particular for **every** scalar $d$,
$$
 \max\{|d-d_0|,|d-d_\pi|\}\ >\ 0.02413.                              \tag{2}
$$
With the raw flux subtraction $d=d_0$, the normalized alternating second derivative of $L_0+d A_1$ exceeds $0.04826$. This discrepancy is of order one as the bare $b\to\infty$.

There are two distinct issues for [the induction proposed in Route D, MH4T §1.2](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4T_MULTISTEP_AXIAL49_INDUCTION_GV_CRUSH_AND_BALABAN_GLUING.md). A shifted stiffness can absorb the first-step **marginal** transient. Equation (2) rules out putting the entire remaining correction in a $C/b$ ball after only a scalar shift of the classical action, in any fixed norm that controls these two bulk derivatives. This applies as well to $b$-dependent choices of the scalar. The test does not rule out a reference action containing the full order-one function, a norm restricted to a shrinking observation window with different derivative costs, or a separate estimate on the higher-order remainder. The result concerns the ordinary regular branch. It makes no large-field or mass-gap assertion.

## 2. Stationary interpolation to the order needed

Use coarse cells $x$ and fine sites $y$. Parameterize the coarse direction-1 angle as
$$
         v z\,(-1)^{x_0},\qquad v=3+48/\alpha .
$$
To first order, the stationary fine field can be represented, up to root-preserving gauges, by a direction-1 angle
$$
                       3z\cos(\pi y_0/2).                            \tag{3}
$$
To check this, temporarily use amplitude $a$ in place of 3. The flat Wilson force in direction 1 is $2az\cos(\pi y_0/2)$, with other components zero. The linearized direction-1 path mean has angle $az(-1)^{x_0}$. In direction 0 the mean of the two connector signs cancels, and in the two other directions the connector integrals cancel on each path.

For the adjoint of the direction-1 averaging map on this residual, a connector and its translated reverse cancel after summation over the coarse direction 1. The two straight steps give one copy per fine longitudinal origin. In the three transverse dimensions the offset law gives weight $1/2$ for an even fine coordinate and $1/4$ from each neighbor for an odd one. The opposite signs cancel at odd fine height $y_0$. The resulting pin force is $\alpha(a-v)z\cos(\pi y_0/2)/8$. This proves stationarity for $a=\alpha v/(16+\alpha)=3$. The positive flat tree pivot gives uniqueness on the quotient. The first derivative suffices because both the determinant and the radial term have zero first derivative at the trivial background, by simultaneous color rotations. More explicitly the fine-link Hessian is in left exponential coordinates at fixed output, evaluated at the jointly varying background. It transforms by block rotations under all site gauge changes. A representative producing (3) can therefore be used directly.

The Wilson second derivative per coarse site equals $16 a^2$, as every fine $01$ angle has derivative of modulus $a$. The pin contributes $\alpha(a-v)^2$. Consequently
$$
                 A_1''(0)=16\cdot3^2+\alpha(3-v)^2=48v.              \tag{4}
$$
On the origin cell, the path angle derivatives $\phi$ at each pin have means and variances
$$
             m_i=(0,3,0,0)_i,\qquad s_i=(18,9,0,0)_i .
$$
For direction 0 the displacement in direction 1 contributes $\pm6$ or zero. For direction 1 the middle straight segment contributes 6 or zero. For the other two directions the net angle is zero. Thus $-\tfrac32\sum_i\log r(t_i)$ contributes $3c\sum_i s_i/2=81/802$ to $L_0''$.

## 3. Differentiation at a misaligned pin

The fine and output angles in direction 1 differ already to first order. Using just an aligned $P^*P$ Hessian would miss terms. At each pin write
$$
 t=|M|,\quad u=V\cdot M,\quad q(t)=(c+(1-c)t^2)^{-1/2},
 \qquad F(t,u)=(t-u)q(t).
$$
The cost is $\alpha F$. Suppress $i$ and put $v_i=v$ for direction 1, zero otherwise, $\Delta=m-v_i$. On the joint background, $t=1-s z^2/2+O(z^4)$ and $u=1-(s+\Delta^2)z^2/2+O(z^4)$. Then
$$
 \begin{aligned}
 q&=1+(1-c)s z^2/2+O(z^4),\\
 F_t&=1+(1-c)(s-\Delta^2)z^2/2+O(z^4),\\
 F_t/t&=1+Rz^2/2+O(z^4),\qquad R=(2-c)s-(1-c)\Delta^2.
 \end{aligned}
$$
At zero, $F_{tt}=-2(1-c)$, $F_{tu}=1-c$, $F_{uu}=0$.

Here is the table for the first and second derivatives of the fine Hessian. As before, $a_h$ is the prefix angle derivative at an insertion with the backward-link convention of [the uniform-flux rule](WILSON_FIRST_STEP_FLUX.md). Let $H$ be the flat matrix. Record the charged first variation as $\mathbf i T$ before its Fourier displacement phase, and the second variations in charge and neutral as $C,N$. The neutral first variation vanishes. The following are **derivatives**, without a Taylor factorial.

**Two differentiated paths.** For $h\in P,l\in Q$ use weight $\alpha w_Pw_Q\sigma_h\sigma_l$. Put $d=(2a_l-\phi_Q)-(2a_h-\phi_P)$ and $\delta_P=\phi_P-m$. The row entries are
$$
 \left(1,\ d,\ R-d^2,\ R-\delta_P^2-\delta_Q^2+
                   2(1-c)\Delta(\delta_P+\delta_Q)\right).             \tag{5}
$$
The charged radial derivatives vanish, leaving $F_t/t$ times the tangent inner product. For neutral insertions the directional derivatives of $t,u$ have factors $-\sin(\delta_P z)$ and $-\sin((\delta_P+\Delta)z)$ to first order. Their products with $F_{tt},F_{tu}$ give the last term of (5). The transverse projection gives the two cosine terms.

**One path differentiated twice.** For $h,l$ on the same path $P$ use weight $\alpha w_P\sigma_h\sigma_l$ in addition to (5). Define
$$
 d_b=2(a_l-a_h)-\operatorname{sign}(l-h)(\phi_P-b),\qquad
 n=(\phi_P-m)^2-(\phi_P-v_i)^2+(1-c)\Delta^2 .
$$
The new row is
$$
 \left(0,\ d_{v_i}-d_m,\ d_m^2-d_{v_i}^2+(1-c)\Delta^2,\ n\right),       \tag{6}
$$
with $C=n$ on the diagonal $h=l$. Indeed the gradient multiplying the second derivative of $M$ is $F_t M/t-qV$. The ordered quaternion product contributes the negative of the Wilson pair, giving the difference of the two phase rules in (6).

For a Wilson plaquette use the weight $\sigma_h\sigma_l$, $d=d_{b=0}$ with $\phi_P$ the plaquette angle derivative, and row $(1,d,-d^2,-\phi_P^2)$, with $C=-\phi_P^2$ on the diagonal. These formulas account for all terms by the ordinary Hessian chain rule.

## 4. Integral and exact arithmetic

Sum over one cell of action origins. For a matrix entry with row in relative cell $x$ and column in $y$, multiply all terms by $e^{ik\cdot(y-x)}$. Multiply **only $T$** also by $(-1)^{x_0}$. The first variation transfers incoming momentum $k$ to $k+\pi e_0$ by the alternating sign. On real momenta $T(k+\pi e_0)=-T(k)^*$, so the two factors of $\mathbf i$ give a positive pairing in the product of first variations. With $G=H^{-1}$ and $G_\pi(k)=G(k+\pi e_0)$,
$$
 d_\pi=\frac{1}{48v}\left[
 \int_{\mathbb T^4}\left(-\frac12\operatorname{tr}(G N)-\operatorname{tr}(G C)
       +\operatorname{tr}(G_\pi T G T^*)\right)\,dk-\frac{81}{802}\right].    \tag{7}
$$
Use normalized Haar measure. This is the mixed log derivative applied to equal variations, with (4) and the radial normalization. The bulk limit follows from the same positive-pivot log expansion as for uniform flux, or by using even periods in direction 0 and Fourier convergence.

[The generator](scripts/wilson_alternating_curvature.py) uses integer denominator $401\cdot384^2$ at $\alpha=12$. For the second value set $r_*=\alpha/12=\sqrt{641601/641600}$. Each pin contribution is $r_*$ times a quadratic polynomial in $4/r_*$ since $v-3=4/r_*$. Let $P_+,P_0,P_-$ be the full tables computed at precision 12 with $v-3=4,0,-4$ respectively, and $W_0$ the Wilson terms alone. Then the second table is
$$
 P_+ - \frac{P_++P_--2P_0}{2\cdot641601}
 + (r_*-1)\left[P_0-W_0+
                 \frac{320800}{641601}(P_++P_- -2P_0)\right],
$$
since $r_*^{-1}=641600r_*/641601$. The constant offset is needed since $r_*^{-1}-1=(641600/641601)(r_*-1)-1/641601$ at the **second** precision. The first precision uses $P_+$ directly. The flat and shifted pin portions are checked against the first-step matrices.

[The certified quadrature](WILSON_ALTERNATING_QUADRATURE.md) now gives (1). The lower bound (2) is half the separation of the two enclosing intervals. This is a test of two specific linear functionals on the order-one action. It does not determine the decay of all irrelevant interactions under successive interpolations.

