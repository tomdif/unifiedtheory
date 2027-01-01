# Short adjoint loop measurements determine a slab up to gauge

27 December 2026 (New York) · Proof for review · [Wilson sign exchange](WILSON_CENTER_RECOVERY.md) · [Rounded measurements](WILSON_ROUNDED_LOOPS.md)

## 1. Which loops

Take a closed time slab containing full periodic spatial layers, oriented links with both ends in the slab, and $s\ge4$. At every vertex $x$ of the slab use the three positively oriented spatial plaquettes $P_1,P_2,P_3$ starting there, in planes $12,13,23$. A superscript on $P$ below indicates the vertex. Write
$$
       A(Q)=(\tfrac12\operatorname{Tr}Q)^2
                        =\tfrac14(1+\operatorname{Tr}_{\rm adj}Q).
$$
Record these numbers:
   
1. $A(P_i^x)$ at each vertex.
2. $A(P_i^x(P_j^x)^{\pm1})$ for $i<j$ at each vertex.
3. $A(P_i^x U_e(P_j^y)^{\pm1}U_e^{-1})$ for each positive slab link $e=(x,y)$ and all $1\le i,j\le3$.

There are at most $3+6+4\cdot18=81$ readings per vertex. These are traces of closed walks of length at most ten. Retracing and repeated links are allowed. Every walk is contractible and the readings are unchanged under an arbitrary sign change of **each link**. The third list includes links in the time direction. It suffices to use the adjoint trace in the displayed normalization.

The readings determine the entire $SO(3)$ link field of the slab modulo independent vertex rotations, outside a probability-zero set under every finite Wilson law with finite coefficient. No choice of a global lift of that field is needed.

## 2. Gram matrices and the orientation

Use unit quaternions and write $Q=a+\mathbf v$ with scalar $a$ and imaginary vector $\mathbf v$. Set $\mathbf w(Q)=a\mathbf v$. This does not depend on the choice between $Q$ and $-Q$, and transforms as a vector under conjugation. The two identity formulas are
$$
  |\mathbf w(Q)|^2=A(Q)(1-A(Q)),\qquad
  \mathbf w(P)\cdot\mathbf w(Q)=
                 \tfrac14[A(PQ^{-1})-A(PQ)] .                     \tag{1}
$$
They follow by squaring the scalar parts $a_P a_Q\pm\mathbf v_P\cdot\mathbf v_Q$.

Let $V_x$ have columns $\mathbf w(P_i^x)$, let $R_e$ denote the adjoint rotation of $U_e$. The measured matrices are exactly
$$
             G_x=V_x^\top V_x,\qquad
                   C_e=V_x^\top R_e V_y .
$$
When all $G_x$ are invertible, $O_x=V_x G_x^{-1/2}$ is orthogonal. Form
$$
  M_e=G_x^{-1/2}C_e G_y^{-1/2}=O_x^\top R_e O_y,\qquad
                  \widetilde R_e=(\det M_e)M_e.                   \tag{2}
$$
The observable matrix $\widetilde R_e$ is an actual rotation:
$$
       \widetilde R_e=S_x^\top R_e S_y,\qquad
                       S_x=(\det O_x)O_x\in SO(3).
$$
This resolves both endpoint reflection ambiguities simultaneously, including around winding paths. In particular there is no need to measure a third-order scalar product to orient the frame. Formula (2) uses only the local data in the first section.

## 3. A uniform estimate on exceptional frames

For an individual vertex and $0<\zeta<1$,
$$
 \boxed{\quad
    \Pr(\sigma_{\min}(V_x)<\zeta)
                \le C(1+b)^{3/2}\sqrt{\zeta}
                         \quad\text{under the Wilson law} .\quad}             \tag{3}
$$
The coefficient convention is $e^{b\operatorname{Tr}U_p/2}$ with $b\ge0$. To prove this first condition on every link except a single oriented link. Its density against probability Haar has the form proportional to $\exp(\langle v,q\rangle)$ on the unit three-sphere with $|v|\le6b$, since each of six plaquette functions is linear with unit coefficient vector. On a cap of angular radius $(1+|v|)^{-1/2}$ about a maximizer it is within a factor $e^{1/2}$ of its maximum. The Haar cap mass is at least $c(1+|v|)^{-3/2}$ by the radial integral of $\sin^2$. This proves the conditional density upper bound $C(1+b)^{3/2}$ after normalization.

If $\sigma_{\min}<\zeta$, take a unit coefficient vector giving norm below $\zeta$ and one of its entries of magnitude at least $1/\sqrt3$. The corresponding column is within $\sqrt3\zeta$ of the span of the other two. For each of the three possible columns choose a boundary link of its plaquette that lies on neither other plaquette, for instance the side parallel to the second axis of that plane translated by one in the first axis of the plane. Condition on all links except that link and take a unit normal $\mathbf n$ to the other two columns, by a measurable choice also in the dependent case. Its plaquette product has the same conditional upper density bound by Haar invariance under fixed left and right multiplications and inversion. Proximity to the span implies
$$
       |a|\,|\mathbf v\cdot\mathbf n|\le\sqrt3\zeta.
$$
One of the two factors must be at most $3^{1/4}\sqrt\zeta$. Both are absolute values of individual orthogonal coordinates on $S^3$, with bounded unconditioned Haar densities before taking absolute values. The two-event bound and a union over the three columns prove (3). This one-link argument allows arbitrary correlations of adjacent frames. It proves invertibility almost surely on every finite slab.

## 4. Stability of the reconstructed rotations

Perturb each scalar reading in $[0,1]$ by at most $\delta$ within this interval. The operator errors of $G_x,C_e$ are $O(\delta)$ by (1) and fixed dimension. On the event $\min_x\sigma_{\min}(V_x)\ge\zeta$ and for $\delta\le c\zeta^4$ with sufficiently small numerical $c$, the perturbed Gram matrices have least eigenvalue at least $\zeta^2/2$. Their inverse square roots have error at most $C\delta\zeta^{-3}$. Indeed use the resolvent identity in
$$
          G^{-1/2}=\pi^{-1}\int_0^\infty t^{-1/2}(G+tI)^{-1}\,dt
$$
and integrate $t^{-1/2}(\zeta^2/2+t)^{-2}$. The integral identity follows by diagonalization and a scalar substitution.

The resulting perturbation in $M_e$ is at most $C\delta\zeta^{-4}$, since both inverse square roots have norm $O(\zeta^{-1})$ and $C_e$ is bounded. Map the new matrix to its orthogonal polar factor before the determinant correction in (2). This changes the error by at most a constant factor: its singular values are all within the perturbation norm of one and the determinant sign is unchanged when that norm is below one. Here the polar factor is the matrix times the inverse square root of its Gram matrix. For inputs where those inversions fail define a fixed output instead. We have a Borel reconstruction with
$$
     \max_e\|\widehat R_e-S_x^\top R_e S_y\|
                            \le C\delta\zeta^{-4}.                 \tag{4}
$$
On rotations the angular error satisfies the same bound, with adjusted constant, by the formula for the chord of a rotation. The [sampling comparison](WILSON_ROUNDED_LOOPS.md) treats even discontinuous functions of all these records.
