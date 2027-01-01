# Sharp curvature of paired staples

27 December 2026 (New York) · Finite proof for review · [Route B, observation MH2S-2C](mass_gap_swarm_20261221/route_b_affinity/MECHANISM_HUNT2S_CUT397_HK0650_WILSON_AND_EXPFULLLG_CLOVER.md) · [Off-diagonal proof for paths](WILSON_STAPLE_PATHS.md) · [Checks](WILSON_STAPLE_CHECKS.md)

## 1. Result

For $m$ unit vectors $s_i\in\mathbb R^d$, put
$$
     P=\sum_{i<j}(s_i\cdot s_j)^2
          =\tfrac12\operatorname{Tr}G^2-m/2,\qquad
     G=\sum_i s_i s_i^\top .
$$
On the product of unit spheres the upper bound is
$$
                       \operatorname{Hess}P\preceq 2m I .           \tag{1}
$$
For $d=4$, identify the vectors with unit quaternions. Take each $s_i$ to be the product of **three** distinct link variables, with the $3m$ link variables disjoint. Inverses and fixed multipliers are allowed. On this expanded product of spheres write $\operatorname{Hess}_{\rm off}$ for the Hessian after setting the diagonal $3\times3$ blocks, one for each individual link, to zero. Then
$$
              \boxed{\quad\operatorname{Hess}_{\rm off}P
                                     \preceq (6m-2)I .\quad}       \tag{2}
$$
Both bounds are attained for even $m$. Thus (2) gives **34 for six staples** and **22 for four**. It concerns the upper edge. The proof of (2) needs a cancellation involving the oriented areas of the staple variations. It is in [the companion calculation](WILSON_STAPLE_PATHS.md), which also gives $2mL-2$ for arbitrary equal path length $L\ge2$.

## 2. A sum of squares with a global two-form

Take $v_i\perp s_i$. Set
$$
  T_i=s_i v_i^\top+v_i s_i^\top,\quad
  K=\sum_i s_i\wedge v_i,\quad g_i=s_i^\top Gs_i,\quad
  V=\sum_i |v_i|^2 .
$$
Use the usual exterior norm in which the wedges of two distinct standard basis vectors have norm one, and the Frobenius norm on matrices. The geodesic acceleration at site $i$ is $-|v_i|^2s_i$. Twice differentiating the trace gives the full Hessian form
$$
        H(v)=\Big\|\sum_i T_i\Big\|^2+
                   2\sum_i\left(v_i^\top Gv_i-g_i|v_i|^2\right).
$$
Define two deficits
$$
    D=2m V-\Big\|\sum_i T_i\Big\|^2,\qquad E=2mV-H(v).
$$
For each **ordered** pair $i,j$ write $s=s_i,t=s_j,v=v_i,w=v_j$ locally and
$$
    c=s\cdot t,\quad b=v\cdot t,\quad d'=w\cdot s,\quad
    q=|v|^2+|w|^2,\quad z=v\cdot w .
$$
Then
$$
 \begin{aligned}
 D&=\sum_{ij}D_{ij},&
      D_{ij}&=q-2cz-2bd'=\tfrac12\|T_i-T_j\|^2,\\
 E&=2\|K\|^2+\sum_{ij}R_{ij},&
      R_{ij}&=(1+c^2)q-b^2-(d')^2-4cz .                          \tag{3}
 \end{aligned}
$$
Indeed the inner product of the two wedges is $cz-bd'$. Subtract twice its sum from $E=D+\sum_{ij}(c^2q-b^2-(d')^2)$ to get (3). These global wedge terms matter even for variations that move several mutually orthogonal staples.

For $|c|<1$ put $p=(1-c^2)^{1/2}$ and separate the components inside and perpendicular to the plane:
$$
     v=X(t-cs)/p+x,\qquad w=Y(s-ct)/p+y,\qquad
                   x,y\perp s,t .
$$
There are no mixed terms between plane and normal parts. The plane contributions to $D_{ij}$ and $R_{ij}$ respectively are
$$
         X^2+Y^2-2(1-2c^2)XY,\qquad 2c^2(X+Y)^2 .
$$
Each is nonnegative. With $x_\pm=(x\pm y)/\sqrt2$, the respective normal contributions are
$$
      \sum_{\epsilon=\pm1}(1-\epsilon c)|x_\epsilon|^2,\qquad
      \sum_{\epsilon=\pm1}(1-\epsilon c)^2 |x_\epsilon|^2 .         \tag{4}
$$
This follows using $b=pX,d'=pY$ and $z=-cXY+x\cdot y$. At $|c|=1$ both forms are nonnegative directly. Thus $D,E\ge0$, proving (1).

## 3. Diagonal blocks and equality

As a form on a single tangent space the diagonal block is
$$
               H_{ii}(u)=2(1-g_i)|u|^2+2u^\top G u.               \tag{5}
$$
The extra $2|u|^2$ comes from $\|T_i\|^2$. Accordingly
$$
                      H(v)-\sum_i H_{ii}(v_i)
                                    =(2m-2)V-D.                   \tag{6}
$$
For even $m$, use two orthogonal unit vectors $e,f$. At $m/2$ sites take $(s_i,v_i)=(e,f)$ and at the rest take $(f,e)$. All the $T_i$ are equal, the wedges cancel and all $R_{ij}$ vanish. This gives equality in (1) and (6). The equality case of (2) is obtained by moving all three factors of each path with the same transported velocity $v_i/\sqrt3$.

At a fully parallel configuration and with velocities summing to zero, $H(v)=-2m V$. In the three-factor example with equal transported velocities along each path, subtracting the diagonal then gives $-(4m+2)V$. More generally a **common** rotation velocity at a parallel configuration gives zero for $H$ and positive off-diagonal value after deleting the negative diagonal. The proof only supplies the one-sided estimate used with a nonnegative coefficient.
