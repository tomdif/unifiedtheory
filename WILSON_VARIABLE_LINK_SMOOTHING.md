# A weighted smoothing estimate with variable link mobility

30 December 2026 (New York) · Proposed proof for review · [Single-link comparison](WILSON_LINK_RESOLVENT_COMPARISON.md) · [Shell application](WILSON_SELECTED_SHELL_CHARGE.md)

## 1. Estimate on the full Wilson law

Use any free link set on a four-dimensional periodic $SU(2)$ lattice with periods at least five. Pins can be arbitrary, and we may average over them. Write $D_i$ for the unit sphere gradient, with adjoint in Wilson probability of coefficient $b$. Write $Q_i$ for the residual of conditional integration. For $b\ge1$ define
$$
 d_p=|1-U_p|,\qquad
 k_i=6+\sum_{p\ni i}\sqrt{d_p^2+b^{-2}},\qquad
 g_i=1/k_i,\qquad
 T_i=D_i^*g_iD_i,\qquad T=\sum_i T_i.
$$
All six faces are counted, including those meeting pins. Thus $6\le k_i\le20$ and the coefficients are smooth. Let $\lambda_i>0$ be deterministic with $\omega_i=\lambda_i^2$ and assume on distinct cofacial pairs
$$
               (\lambda_i-\lambda_j)^2\le \rho\lambda_i\lambda_j,
                            \qquad 0\le\rho\le1.
$$
For a real scalar or vector $c$ set $f=b(T+b)^{-1}c$. We obtain
$$
 \boxed{\begin{aligned}
      \|f-c\|_2^2 &\le (1+C/b)\sum_i\|Q_i c\|^2,\\
      (1-C\rho-C/b)\sum_i\mathbb E\frac{\omega_i}{k_i}|D_i f|^2
                  &\le b\sum_i\omega_i\|Q_i c\|^2 .
 \end{aligned}}                                                        \tag{1}
$$
There is no condition on the maximum face price or on the ratio of largest to smallest weight. A dual velocity pays $k_i$ on its own link. This permits retaining the leading coefficient six when the velocity avoids most of the rough faces in its own norm.

## 2. Weighted pairing

Put $v_i=D_i f$, $w_i=g_i v_i$, $G=\sum_i\omega_i\mathbb E g_i |v_i|^2$, $T_\omega=\sum_i\omega_i T_i$ and $C_{ij}=\langle T_i f,T_j f\rangle$. Use smooth inputs first. For $i\ne j$ the [mixed formula](WILSON_LINK_RESOLVENT_COMPARISON.md#4-distributing-the-diffusion-over-the-links) gives
$$
 C_{ij}=\mathbb E\left[\langle D_j w_i,D_i w_j\rangle+
                                  \langle w_i,\mathcal S_{ij}w_j\rangle\right],
$$
where tensors are transposed to match, and $\mathcal S$ is the Hessian of $b\sum_p(1-\operatorname{Re}U_p)$. Off common faces the result is nonnegative since the second term vanishes and the first is $g_i g_j|D_jD_i f|^2$. On cofacial pairs the Hessian block has norm at most $b$. For the first term use
$$
  \langle Y+A,Y+B'\rangle\ge-\tfrac14|A-B'|^2,
$$
with $Y$ the common mixed derivative and $A,B'$ products of $v_i,v_j$ with $D_j\log g_i,D_i\log g_j$, respectively, after extracting $g_i g_j$. These log derivatives have norm at most $1/6$ since the pair shares a single face. Thus the negative part of $C_{ij}$ is bounded by
$$
          C b\,\mathbb E(g_i|v_i|^2+g_j|v_j|^2)
$$
on these pairs, and the derivative term alone needs only the constant $C$ without $b$.

There are two useful comparisons. For $A_\omega=\langle Tf,T_\omega f\rangle$ the first is
$$
  A_\omega=\Big\|\sum_i\lambda_i T_i f\Big\|^2+
                  \tfrac12\sum_{i\ne j}(\lambda_i-\lambda_j)^2 C_{ij}
                        \ge -C b\rho G.                              \tag{2}
$$
This identity follows by symmetrizing the second slot. The bound uses the fixed neighbor count and the comparability of neighboring weights. Dropping only the diagonal squares in the expansion instead gives
$$
 \begin{aligned}
 A_\omega-\sum_i\omega_i\|T_i f\|^2
 &\ge \sum_{i\ne j}\lambda_i\lambda_j C_{ij}-C b\rho G\\
 &\ge -b\sum_i\mathbb E k_i|\lambda_i w_i|^2-C(1+b\rho)G\\
 &=-bG-C(1+b\rho)G .                                                 \tag{3}
 \end{aligned}
$$
In the second line use the derivative estimate and [the signed face inequality (3)](WILSON_LINK_RESOLVENT_COMPARISON.md#3-a-signed-face-calculation) on the vectors $\lambda_i w_i$ extended by zero on pins. The regularized $k_i$ dominates $6+\sum_{p\ni i}d_p$. The sign is used before taking any absolute values on the full Hessian sum.

Conditional integration gives $Q_i T_i f=T_i f$. Expand the nonnegative sum $\sum_i\omega_i\|b Q_i c-T_i f\|^2$ using $bc=bf+Tf$. With $P=\sum_i\omega_i\|Q_i c\|^2$,
$$
 b^2 P\ge 2bG+2 A_\omega-\sum_i\omega_i\|T_i f\|^2
                      \ge (b-C-Cb\rho)G
$$
by adding (2) and (3). This proves the second estimate.

For the first take all weights one. Then (3) is $\sum_i\|T_i f\|^2\le\|Tf\|^2+(b+C)G$ and $G=\langle f,Tf\rangle$. The same square gives $b^2\sum_i\|Q_i c\|^2\ge\|Tf\|^2+(b-C)G$. For large $b$ this already suffices with constant one. For all $b\ge1$ one may use the explicit derivative cost $G/12$ in place of $C G$ at $\rho=0$, since each of the 18 neighbors costs at most $g_j/36\le1/216$ after the squared difference bound and exchange of orders. As $Tf=b(c-f)$ this proves (1).

At each fixed finite lattice and coefficient the operator is smooth and elliptic on the compact free product. Smooth approximation and the resolvent form bound extend both estimates to $L^2$. The coefficients are invariant under vertex gauge changes, so the resolvent preserves any given covariance at vertices with all incident links free. All estimates hold in direct sums and after averaging the exterior.
