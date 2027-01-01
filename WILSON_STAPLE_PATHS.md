# Two-sided staple Hessian bounds for paths of any common length

27 December 2026 (New York) · Proof for review · [Two-form identity and notation](WILSON_STAPLE_PAIRS.md) · [Finite checks](WILSON_STAPLE_CHECKS.md) · [Route B's original pairwise comparison](mass_gap_swarm_20261221/route_b_affinity/WAVE25_ECOVER_HK_0645_3D_2057_WITTEN_WEYL_AND_ROUGH_OBSTRUCTION.md)

## 1. Statement and path variables

Use $m\ge2$ disjoint paths of $L\ge2$ links, each with unit quaternion values, allowing inversions and fixed multipliers. Let $s_i$ be their products, $P=\sum_{i<j}(s_i\cdot s_j)^2$. Delete the entire diagonal block of each individual link from the Hessian. Then
$$
 \boxed{\displaystyle
        -[2m(L-1)+2]I\preceq\operatorname{Hess}_{\rm off}P
                                  \preceq (2mL-2)I .}              \tag{1}
$$
The lower constant is attained and so is the upper constant for even $m$. In particular the absolute operator bound for $L=3$ is $6m-2$.

Along a product of link geodesics, move all the exponentials to the left of the fixed path product by conjugation. In the order in which the factors occur we obtain
$$
              s_i(t)=\Big(\prod_{p=1}^L\exp(t X_{ip})\Big)s_i ,
                           \qquad X_{ip}\in\operatorname{Im}\mathbb H .
$$
This is an independent linear isometry of the link tangent spaces, since inversion and fixed left and right multiplications are isometries. Identify each imaginary vector with the tangent at $s_i$ by right multiplication by $s_i$. This preserves orientation in the convention $(1,\mathbf i,\mathbf j,\mathbf k)$ for $\mathbb R^4$. Denote the tangent cross product transported this way by $\times$.

Put
$$
      v_i=L^{-1/2}\sum_p X_{ip},\qquad
      z_{ip}=X_{ip}-v_i/\sqrt L,\qquad
      V=\sum_i|v_i|^2,\qquad Z=\sum_{ip}|z_{ip}|^2 .
$$
We use tangent and imaginary versions interchangeably at one site, with actual tangents used in $G,T_i,K$ and determinants. Total squared speed is $V+Z$. The velocity of the product is $\sqrt L v_i$ and its tangent acceleration is $2\sum_{p<q}X_{ip}\times X_{iq}$, by multiplication of the exponential series. Put $f_i=(I-s_i s_i^\top)Gs_i$ so the gradient of $P$ at the product is $2f_i$. From [equations (5)–(6)](WILSON_STAPLE_PAIRS.md#3-diagonal-blocks-and-equality) and $\sum_p z_{ip}=0$, the off-diagonal form equals
$$
 \begin{aligned}
 \mathcal H
   &=(L-1)H(v)+(2m-2)V-D-\sum_{ip}H_{ii}(z_{ip})+B,\\
 B &=4\sum_i f_i\cdot\sum_{p<q}X_{ip}\times X_{iq}.               \tag{2}
 \end{aligned}
$$
Indeed for just one moving link on a path the product follows a geodesic, giving exactly the block $H_{ii}$. The term $B$ is essential when multiple links of one path move.

## 2. The two acceleration terms

Let
$$
    \sigma=\sqrt{(L^2-1)/3},\qquad
    a_i=\frac1{\sigma\sqrt L}\sum_{p=1}^L(2p-L-1)z_{ip},\qquad
               k=4\sigma .
$$
The coefficients defining $a_i$ have squared sum one. Thus $\sum|a_i|^2\le Z$. On writing $[s,v,a,t]$ for the determinant of four columns, expansion gives
$$
 \begin{aligned}
 B&=k\,\Psi+B_z,\qquad
 \Psi=\sum_i f_i\cdot(v_i\times a_i)
                 =\sum_{ij}(s_i\cdot s_j)[s_i,v_i,a_i,s_j],\\
 B_z&=4\sum_i f_i\cdot\sum_{p<q}z_{ip}\times z_{iq},\qquad
                  |B_z|\le m\cot(\pi/L) Z .                       \tag{3}
 \end{aligned}
$$
For the last bound the skew matrix $J_{pq}=\operatorname{sgn}(q-p)$, compressed to the zero-sum subspace, has norm $\cot(\pi/L)$. Indeed on a nonconstant Fourier mode with successive ratio $\zeta$, consecutive differences of the image are $-(1+\zeta)$ times the mode. Removing the constant gives multiplier $-(1+\zeta)/(\zeta-1)$. Resolve the $z$ coordinates on two axes perpendicular to $f_i$. Their two zero-sum columns $u,w$ give the area $u^\top Jw$ in the $f_i$ direction, bounded by $\cot(\pi/L)(|u|^2+|w|^2)/2$. Finally $|f_i|\le m/2$ since $0\preceq G\preceq mI$ and one can subtract $(m/2)I$ before projection.

## 3. A compensating exterior product

Write $K=\sum_i s_i\wedge v_i$, $A=\sum_i s_i\wedge a_i$, and identify the top exterior power with real numbers. Take $\rho=(L-1)/L$. Split $\Psi$ as
$$
                    (\Psi-\rho K\wedge A)+\rho K\wedge A .
$$
By the Hodge isometry $|K\wedge A|\le\|K\|\|A\|$, and $\|A\|^2\le m Z$. Completing the square gives
$$
     k\rho |K\wedge A|\le2(L-1)\|K\|^2+
                         \frac{2}{3}(L+1)\rho^2 m Z.              \tag{4}
$$

Use an unordered pair $i<j$ with $c=s_i\cdot s_j$, $p=\sqrt{1-c^2}>0$. In the common normal two-plane use the oriented area $\omega(x,y)=[s_i,s_j,x,y]/p$. Write $x_i,x_j$ for the normal components of $v_i,v_j$ and $y_i,y_j$ for those of $a_i,a_j$. The pair contributes to $\Psi-\rho K\wedge A$ exactly
$$
     p\{\omega(c x_i-\rho x_j,y_i)-
                                \omega(c x_j-\rho x_i,y_j)\}.
$$
In particular the subtraction couples the variation at one site to the zero-sum part at the **other**. In plus and minus coordinates $x_\epsilon=(x_i+\epsilon x_j)/\sqrt2$ and likewise for $y$, the expression is
$$
                p\sum_{\epsilon=\pm1}(c-\epsilon\rho)
                                    \omega(x_\epsilon,y_{-\epsilon}).
$$
For parallel or antiparallel vectors all these determinant contributions are zero.

The normal contribution of this unordered pair to $D+(L-1)\sum_{ij}R_{ij}$ in [the two-form identity](WILSON_STAPLE_PAIRS.md#2-a-sum-of-squares-with-a-global-two-form) is
$$
       2\sum_{\epsilon=\pm1}(1-\epsilon c)
                              [L-(L-1)\epsilon c]|x_\epsilon|^2 .
$$
The factor two is due to the ordered sum. For each $\epsilon$ complete a square against that term using $|\omega(x,y)|\le |x||y|$. The coefficient left on $|y_{-\epsilon}|^2$, with $t=\epsilon c$, is
$$
        \Phi_L(t)=\frac{2}{3}(L^2-1)
                    \frac{(1+t)(t-\rho)^2}{L-(L-1)t}.
$$
For $L=2$ it is at most one since $2-t-2(1+t)(t-1/2)^2=(1-t)(2t^2+2t+3/2)$. For $L\ge3$ it is at most $\tfrac23(L-1)$. To see this multiply $L-(L-1)t-(L+1)(1+t)(t-\rho)^2$ by $L^2$ and expand in $u=L-3$. In descending order the coefficients are
$$
  t^2(1-t),\quad -10t^3+8t^2+2t+1,\quad
    -33t^3+19t^2+11t+7,\quad -36t^3+12t^2+14t+11 .
$$
For $-1\le t\le0$ drop the nonnegative cubic terms in the last three and use their quadratic discriminants. For $0\le t\le1$ replace $-t^3$ by its lower bound $-t^2$, then take minima of the concave quadratics at the endpoints.

Each $|a_i|^2$ occurs for at most $m-1$ unordered pairs. Combining the squares with (4) and $E=2mV-H(v)$ gives
$$
 \begin{aligned}
     k|\Psi| &\le D+(L-1)E + m Z\,C_L,\\
     C_2&=3/2,\qquad C_L=\tfrac43(L-1)\quad(L\ge3),                 \tag{5}
 \end{aligned}
$$
using $(L+1)\rho^2\le L-1$. From (2) the deficit in the mean part relative to $(2mL-2)V$ is exactly $D+(L-1)E$. The residual diagonal blocks obey $H_{ii}(z)\ge-2(m-1)|z|^2$ because $g_i\le m$. Since $\cot(\pi/L)\le(L-1)/2$ for $L\ge3$ and vanishes at two, $C_L+\cot(\pi/L)\le2(L-1)$. This proves the upper bound in (1). For $L=3$ one may also use the tighter bound $\Phi_3(t)\le32/27$ by
$$
         2(3-2t)-(1+t)(3t-2)^2=(1-t)(9t^2+6t+2).
$$

## 4. The negative edge

Put $E_+=H(v)+2mV$. Then
$$
           E_+\ge 2\sum_i(m-g_i)|v_i|^2,\qquad
                          |f_i|^2\le g_i(m-g_i)
$$
by the full form and $G^2\preceq mG$. Consequently
$$
            k|\Psi|\le(L-1)E_++
                           \tfrac23(L+1)\sum_i g_i |a_i|^2 .       \tag{6}
$$
This follows by completing the square separately at every site, including $g_i=m$ by continuity or directly. The mean part of (2) equals
$$
       -[2m(L-1)+2]V+(L-1)E_+ +\Big\|\sum_i T_i\Big\|^2 .
$$
For a unit tangent $z\perp s_i$ the trace gives $z^\top G z\le m-g_i$, so
$$
          2m(L-1)+2-H_{ii}(z)\ge 2m(L-2)+4g_i .
$$
This last quantity is at least $\tfrac23(L+1)g_i+m\cot(\pi/L)$ for all $L\ge2$. Check the affine inequality at $g_i=0,m$ using $\cot(\pi/L)\le(L-1)/2$ for $L\ge3$ and zero for $L=2$. Thus (3) and (6) are paid for by the mean and residual terms. This proves the lower bound. With all products parallel, take nonzero velocities summing to zero and $z_{ip}=0$. Then $E_+=0$ and $\sum T_i=0$, giving equality. For the upper edge use the equally split orthogonal configuration in [the staple calculation](WILSON_STAPLE_PAIRS.md#3-diagonal-blocks-and-equality), again with zero residual velocities.

These bounds are local to a disjoint staple family. They do not supply a gap at arbitrary bare coefficients or a gap in physical units.
