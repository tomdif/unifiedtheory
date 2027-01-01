# A compactly supported force approximation in a Coulomb frame

29 December 2026 · Proof for review · [Transport](WILSON_DIFFUSE_TRANSPORT.md) · [Gauge construction](WILSON_COULOMB_BOX_LAW.md) · [Scalar consequence](WILSON_COMPACT_PLAQUETTE_PREDICTION.md)

## 1. A single linear vector suffices

Use the isotropic periodic Wilson setting of [the transport calculation](WILSON_DIFFUSE_TRANSPORT.md#1-an-averaged-path-at-each-slot). Let $R$ be dyadic with $1\ll R\le\sqrt B$ and $B=\sqrt b$. In a cube of side $C_1R$, use the small Coulomb representative of [the box argument, §§4–5](WILSON_COULOMB_BOX_LAW.md#4-a-small-coulomb-gauge-in-the-actual-law). The fixed $C_1$ is large enough to contain every stencil and path below. Fix the representative by requiring the gauge transformation at a root $o$ to equal identity, using constant conjugation. Denote its color changes by $r_x$ (for a link use its tail), scaled link logs by $a_l$ and scaled face vectors by
$$
                         F_i=r_i B\operatorname{Im}U_i .
$$
Here $r_i$ uses the face base. In this note $D_e=B^{-1}\nabla_e$ differentiates the raw links by left multiplication and $\delta=D^*$ uses the actual Wilson density. Write $d$ for ordinary lattice curl or exterior difference.

Let $G_R$ be the full scalar lattice Green kernel times a smooth cutoff equal to one inside radius $R$ and zero outside $2R$ as in [the compact telescope](WILSON_BOUNDARY_WARD.md#2-a-compactly-supported-smoothing-identity). For a face $f$ well inside the cube write $\beta_f=d^*G_R(\cdot-f)$ with the prescribed face orientation. With a smooth invariant cutoff $\psi$ for the gauge section as below, define three real vector fields on the links, indexed by fixed color units $u$,
$$
                  V_f^u(e)=\psi\,\beta_f(e)\,r_e^{-1}u .
$$
For this choice,
$$
       \boxed{\displaystyle
           \|\psi\,u\cdot F_f-\delta V_f^u\|_p\le C_p R^{-2}}
                         \qquad (1\le p<\infty).                    \tag{1}
$$
The inequality holds for any orientation. The constants do not depend on the volume or mesh. The use of a scalar kernel times one rotation at each link will be important for squaring this identity.

## 2. Local estimates and the initial error

Here $O_p$ denotes a bound in each fixed finite $L^p$ and $K_j(x,y)=(1+|x-y|_\infty)^{-j}$. Throughout use smooth cutoffs within the chart as in [§5 of the gauge construction](WILSON_COULOMB_BOX_LAW.md#5-differentiating-moving-frames). They equal one except on sets of probability $O_A(B^{-A})$ for every fixed $A$. Their derivatives are polynomially bounded and supported on such sets. One may use finitely many nested cutoff radii inside the larger uniqueness region. All formulas in the chart use these cutoffs, with negligible errors from their derivatives in fixed moment norms. For instance identities tested on the support of an inner cutoff can use an outer cutoff equal to one there. The number of terms and the chart bounds pointwise are polynomial in $B$.

In the root convention $a_l,F_i=O_p(1)$. Here are consequences of (8) in the gauge proof for differentiation along a unit $h$ at $e$,
$$
 \begin{aligned}
  D_{e,h}r_y&=B^{-1}\operatorname{ad}(\zeta_y-\zeta_o)r_y,
       &\zeta_y&=J(y,e)r_e h+ O_p(B^{-1}K_2(y,e)),\\
  D_{e,h}a_l&=P(l,e)r_e h+
        O_p\!\left(B^{-1}[\log(2R)K_3(l,e)+K_3(o,e)]\right),\\
  D_{e,h}F_j&=d(j,e)r_e h+
        O_p\!\left(B^{-1}[K_3(j,e)+K_3(o,e)]\right).
 \end{aligned}                                                      \tag{2}
$$
Indeed the extra constant rotation making the root gauge fixed subtracts $\zeta_o$ at all vertices. The infinitesimal parameters before subtraction satisfy $|\zeta_y|\le C K_3(y,e)$. The scalar kernels $J$ and $P$ are respectively the mean-zero inverse of the gauge gradient on its image extended by zero on its orthogonal complement, and the transverse projection on the open cube. They have bounds $C K_3$ and $C K_4$ by (2) of the gauge proof. In particular these are ordinary derivatives of the rooted representatives on the raw configuration manifold, so no commutator of lifts is used.

Write $\phi_R=\delta_0-\Delta G_R$ with the ordinary cochain Laplacian acting componentwise. Then $|\phi_R|\le C R^{-4}$, $|\nabla\phi_R|\le C R^{-5}$, both supported within radius $O(R)$. These follow by taking differences of the cutoff and the Green function on the annulus, using the bounds $C_j K_{2+j}$ on fixed-order differences of the latter. The dyadic Fourier estimate in [the telescope proof](WILSON_BOUNDARY_WARD.md#2-a-compactly-supported-smoothing-identity) applies to order three also. We have $|\beta_i(e)|\le C K_3(i,e)$.

The exact identity $\Delta=dd^*+d^*d$ on the compact stencil, applied to $F$, gives at any interior $i$ the formula
$$
 \begin{aligned}
  F_i&=\delta(\beta_i r)+T_i+B^{-1}Q_i+O_p(R/B^2),\\
  T_i&=\sum_j \phi_R(j-i)F_j,\qquad
  Q_i=\sum_j k_{ij} A_j\times F_j,\qquad |k_{ij}|\le C K_3(i,j).
 \end{aligned}                                                       \tag{3}
$$
A finite number of types and bounded index shifts are suppressed, with $A_j$ either $a_l$ or $F_l$ at bounded distance from $j$. In the vector notation for the adjoint, each color uses the rotated direction in §1. For (3) use the first-order expansion (13) of [the gauge proof](WILSON_COULOMB_BOX_LAW.md#7-improving-the-vector-on-the-links-where-it-is-tested). In $d^*F$, the raw scaled log derivative of the price uses the incident faces based at the link. Changing the base by bounded transports gives cross products at first order. In $dF$ the oriented six-face identity gives the same form of errors from the quadratic imaginary product and the changes of base. The $O_p(B^{-2})$ errors per term cost $O_p(R/B^2)$ after the kernel sum. In the divergence of the rooted $r_e$ the first-order term is zero by (2), since it contains the bracket of $r_e h$ with a scalar multiple of $r_e h$. This checks the only change from the unrooted expansion.

Since $F=d a+O_p(1/B)$ by multiplication in the chart, summation by parts gives $T_i=O_p(1/R)$ initially. Also $Q_i=O_p(R)$ by absolute summation. Therefore
$$
                    F_i=\delta(\beta_i r)+O_p(R^{-1}) .             \tag{4}
$$
All uses of (4) below have room for one further radius $O(R)$ stencil around the given index. We improve the two errors in (3) separately.

## 3. A sharper smoothed term

We claim $\sum_i w_i F_i=O_p(R^{-2})$ for deterministic $|w_i|\le C R^{-4}$ inside a box of side $O(R)$ with the required room. Work on one orientation at a time. In the representative, let $P_i$ be the mean adjoint transporter of [the path construction](WILSON_DIFFUSE_TRANSPORT.md#3-removing-the-logarithm-for-the-averaged-frame), using the common clock prefix and then the transverse paths. Then $\sum_i w_i P_i F_i=O_p(R^{-2})$ by (3) there and gauge covariance. Put $H_i=1-P_i$. Equations (1)–(2) of that proof and the gauge derivatives here give
$$
        H_i=O_p(R/B),\qquad
        |D_e H_i|\le C B^{-1}
             [p_{i,e}+K_3(i,e)+K_3(o,e)+K_3(o',e)],                \tag{5}
$$
where $o'$ is the common starting point and $p_{i,e}$ includes the clock segment and the transverse mean load. Indeed in the representative the transporter differs from identity by at most the sum of the link chords along the path. For its derivative, write it instead as the raw product rotated only at its endpoints. The bracket in (5) has sum $O(R)$ in $e$ and sum against $K_3(i,e)$ bounded by a constant. The latter uses summability on a line for the clock prefix and Cauchy–Schwarz with (1) of the path proof for the transverse part. No individual sample path needs a uniform line bound.

For one component $Y$ of $\sum_i w_i H_i F_i$ apply (4) in its $2l$-th moment, differentiating $H_i$ and $Y^{2l-1}$ under the adjoint. The remainder of (4) and the derivative of the same $H_i$ each cost at most $C_l B^{-1}\|Y\|_{2l}^{2l-1}$ by (5). For the derivative on a partner, the combined vector at any fixed $e$ has all fixed moment bounds
$$
           C_p(R/B)\sum_i |w_i|K_3(i,e)\le C'_p (R/B)R^{-3}.
$$
On the other side $\sum_e\|D_eY\|_p\le C_p R/B$ by (2), (5), and $\sum_e\|D_e F_j\|_p\le C_p(1+R/B)$. Hence, writing $y=\|Y\|_{2l}$,
$$
          y^{2l}\le C_l B^{-1}y^{2l-1}
                    +C_l (R B^2)^{-1} y^{2l-2}+O_A(B^{-A}).
$$
As usual use a nested cutoff for the moment. Derivatives on it contribute only the final error. Thus $y\le C_l/B$. This proves the claim by $B^{-1}\le R^{-2}$, and in particular $T_f=O_p(R^{-2})$.

## 4. Bounded nonlinear sum

For each type in $Q_f$ we show $\|Q_f\|_p\le C_p$. Work on a scalar component $Y$ of the sum in (3). Insert (4) on $F_i$ in the $2l$-th moment. The remainder costs at most $C_l\|Y\|_{2l}^{2l-1}$ by $\sum_i K_3(f,i)\le C R$. When the same $A_i$ is differentiated, its leading derivative is a scalar times $r_e h$ by (2). Contracting with the adjoint vector in the cross product gives zero, since $(r_e h)\times(r_e h)=0$. The rest costs at most $C_l R\log(2R)/B$ times $\|Y\|_{2l}^{2l-1}$ by summability of the product of two $K_3$ kernels. This is bounded uniformly.

For the derivative of a partner $Y$, ignore all signs. By (2), bounded local moments and Hölder, its coefficient apart from $C_l\|Y\|_{2l}^{2l-2}$ is at most
$$
 \sum_{i,j,e} K_3(f,i)K_3(f,j)K_3(i,e)
       \left[K_4(j,e)+
              B^{-1}\big(\log(2R)K_3(j,e)+K_3(o,e)\big)\right].     \tag{6}
$$
The first term is bounded by summing first in $i$ to get $C K_2(f,e)$, then in $j$ to get $C K_3(f,e)\log(2+|f-e|)$. Their product is summable. For the term with $K_3(j,e)$ use $\sum_e K_2(f,e)^2\le C\log(2R)$. For $K_3(o,e)$ sum in $j$ first at cost $C R$, then use the bounded sum of $K_2(f,e)K_3(o,e)$. These convolution estimates follow by summing dyadic shells near each center, then outside both at distances comparable to or larger than their separation. This bounds (6) independently of $R,B$. The moment inequality now gives $\|Y\|_{2l}\le C_l$. Increasing $l$ covers every fixed finite moment.

Combining the two improvements in (3) gives (1), since $R/B^2\le R^{-2}$ also. [The square argument](WILSON_COMPACT_PLAQUETTE_PREDICTION.md) uses (1) at one face per stencil. A global lower bound for the fluctuation operator does not follow from this local approximation.
