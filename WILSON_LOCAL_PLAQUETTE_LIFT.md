# A local vector field changing one spatial plaquette angle at unit rate

27 December 2026 · Proof for review · [Opposite vertices](WILSON_OPPOSITE_VERTEX_ANGLES.md) · [Score bound](WILSON_DIRECTIONAL_ANGLE_FISHER.md)

Use the Wilson law of [the moment estimate](WILSON_OPPOSITE_VERTEX_ANGLES.md#1-statement), with $h=(1+b)^{-1/2}$, $r_e=h^{-1}\arccos\operatorname{Re}H_e$ on every spatial face and $d_e=|\operatorname{Im}H_e|/h$. Write $\nabla$ in the fixed orthonormal quaternion frames of the spatial links. For each $f$ there is a random tangent field $V_f$, depending on the spatial cut alone, with
$$
   \boxed{\displaystyle
      h\,V_f\cdot\nabla r_e=\mathbf1_{\{e=f\}}
              \quad\text{for all spatial faces almost surely},\qquad
      \mathbb E |V_f|^q\le C_q\ (q<8,\ q\ge1),\qquad
      \mathbb E |h\nabla V_f|^2\le C .}                               \tag{1}
$$
The derivative is the weak derivative of the components in the fixed frames, with squared entries summed. All constants are independent of coupling and periods. The nonzero components are on links incident to one of the two chosen opposite corners $x,y$ of $f$. Only the links in the 23 faces through either corner enter the formula. The construction gives an infinitesimal variation. No finite path avoiding degeneracies is assumed.

## 1. Combining the two inverses

Let $A_z$ for $z=x,y$ be the matrix of $h$ times the derivatives of the twelve angular variables there on the six incident links, written in the fixed frames. It is related to the octahedral matrix by orthogonal changes in the frames. Its smallest row singular value is $\sigma_z$. Write $S_f=\max(\sigma_x,\sigma_y)$. Work first away from central plaquettes and rank failures. The latter have probability zero at either star by [the angular estimate (2)](WILSON_OPPOSITE_VERTEX_ANGLES.md#2-an-angular-estimate-on-a-single-octahedron) and absolute continuity relative to product Haar. Use
$$
    B_z=A_z^{\mathsf T}(A_z A_z^{\mathsf T})^{-1},\qquad
    V_f=\frac{\sigma_x^2 B_x e_{x,f}+\sigma_y^2 B_y e_{y,f}}
                          {\sigma_x^2+\sigma_y^2},                    \tag{2}
$$
where $e_{z,f}$ is the coordinate vector of face $f$ at that star and both outputs extend by zero to the full list of spatial links. A star link occurs in no spatial faces outside its star. Thus each summand before weighting solves the first identity of (1). This proves the identity for $V_f$.

For full row rank $A$ with smallest singular value $\sigma$, the above right inverse $B$ has norm $1/\sigma$. Its differential is
$$
          dB=-B(dA)B+(I-BA)(dA)^{\mathsf T}(A A^{\mathsf T})^{-1} ,
$$
by the inverse rule. Since $BA$ is an orthogonal projection, $|dB|\le2\sigma^{-2}|dA|$ in operator norm. The smallest singular value is 1-Lipschitz in operator norm by its variational definition. Consequently
$$
      |V_f|\le C/S_f,\qquad
      |h\nabla V_f|\le \frac C{S_f^2}
             \left(1+\sum_{e\in U_f}d_e^{-1}\right) .                  \tag{3}
$$
Indeed $\sigma_z^2 B_z$ has size at most $\sigma_z$ and differential bounded by $4|dA_z|$. The derivative of the denominator costs at most $2\sum_z\sigma_z|dA_z|$. Each scaled derivative of a direction $\operatorname{Im}H/|\operatorname{Im}H|$ is at most $C h/|\operatorname{Im}H|$, by the derivative of normalization and the four-link word. Any frame changes cost at most $C h$. There are a bounded number of entries. The bounds (3) have the stated moments by [the joint estimate (1)](WILSON_OPPOSITE_VERTEX_ANGLES.md#1-statement), including $a=4,p=2$.

## 2. Passing through rank and angle singularities

Here are details to justify the weak derivative for the actual probability. On the set with all $d_e>0$, replace $B_z$ in (2) by
$$
             A_z^{\mathsf T}(A_z A_z^{\mathsf T}+\epsilon^2 I)^{-1}
$$
and add $\epsilon^2$ to the denominator in (2), leaving the factors $\sigma_z^2$ unchanged. This gives a locally Lipschitz field. Its derivatives almost everywhere satisfy the bounds (3) uniformly in $\epsilon>0$. To see the right-inverse estimates apply the previous formula to the augmented matrix $[A_z,\epsilon I]$ and take the first output coordinates. The smallest singular value there is $\sqrt{\sigma_z^2+\epsilon^2}$. Thus the derivative of the weighted numerator is still bounded by $4|dA_z|$ and its norm by $\sigma_z$. Differentiation of Lipschitz factors can equivalently be justified by one-dimensional absolute continuity along local chart lines. As $\epsilon\downarrow0$ these fields converge in $L^2$ by (3), and on the open full-rank set the weak derivative has the bounds already shown.

For extension across the central plaquettes, multiply first by a Lipschitz product cutoff equal to one when all $d_e\ge2\eta$ and zero when some $d_e\le\eta$, $e\in U_f$. Use smooth scalar cutoffs of $d_e/\eta$. The scaled derivative of this product is bounded by
$$
            C\sum_{e\in U_f} d_e^{-1}
                               \mathbf1_{\{\eta\le d_e\le2\eta\}},
$$
since $h|\nabla d_e|\le C$ off the zero. The extra term in the derivative of the product with the field tends to zero in $L^2$ uniformly in $\epsilon$, by (3) and the mixed moment bound with $a=2,p=2$. The other derivatives are bounded in $L^2$ uniformly. One may take a joint sequence of cutoffs tending to zero with $\epsilon$ and pass in the weak integration by parts formula by weak compactness. At a fixed finite lattice the smooth positive density is equivalent to Haar with bounds that may depend on the lattice. The bounds in (1) follow in the weighted norms themselves, with uniform constants. The derivatives agree with those on the full-measure regular set.

For any deterministic face coefficients $w$, $V(w)=\sum_f w_f V_f$ therefore satisfies
$$
  h\,V(w)\cdot\nabla r_e=w_e,\qquad
      \mathbb E(|V(w)|^2+|h\nabla V(w)|^2)\le C\sum_f |w_f|^2 .        \tag{4}
$$
At each output coordinate only a bounded number of stars enter, also for the differentiated components. Cauchy there and (1) give (4).
