# A short adjoint against coefficients depending on the field

29 December 2026 · Proof for review · [Setting](WILSON_SIGNED_PATCH_ROWS.md) · [Use on path insertions](WILSON_PATH_INSERTION.md)

## 1. The two derivative sums

Use the [open patch setting](WILSON_SIGNED_PATCH_ROWS.md#1-setup), including cutoffs and both moment conventions. For a scalar, vector or fixed-size matrix $C$ in the charts consider the following bounds, uniform in any label of $C$,
$$
 \|C\|_p+\sum_e\|D_e C\|_p
          + L\sup_y\sum_e K_3(y,e)\|D_e C\|_p \lesssim_\ell 1
                        \qquad(1\le p<\infty).                      \tag{1}
$$
The derivatives are in raw directions, with norm over the three input colors. The sums can extend over several overlapping cubes of comparable sizes. Products of a fixed number of such coefficients have the same property by Hölder. So do linear combinations with deterministic coefficients of absolute sum at most $C\ell^C$.

For a deterministic test $w$ at $1\le r\le C L$ and any family $C_i$ satisfying (1) we have
$$
                    \sum_i w_i C_i F_i=O_{p,\ell}(1/r),            \tag{2}
$$
provided that the $F_i$ are in a working frame with room for the short stencils of [formula (2)](WILSON_SIGNED_PATCH_ROWS.md#1-setup). Neither the extent of the support of $C_i$ nor its dependence on other faces is restricted beyond (1) and the chart conventions.

Indeed call a component $Y$ and insert the short formula on $F_i$ in the first factor of $\mathbb E Y^{2n}$. Its residual costs $C_n\ell^C g$, and the derivative on $C_i$ costs at most $C_n\ell^C/L$ by the last part of (1). In the partner term the first combined coefficient at any fixed $e$ costs at most
$$
       C_p\ell^C\sum_i |w_i|K_3(i,e)\le C'_p\ell^C r^{-3}.
$$
The sum over $e$ of $\|D_eY\|_p$ is at most $C_p\ell^C$ by (1) and the rooted derivative of $F_i$, which has bounded absolute row sum. The moment inequality thus gives $O_{p,\ell}(g+L^{-1}+r^{-3/2})$, proving (2). Only a single extra power of $r$ is required here.

## 2. Examples

Write $m(e)$ for the multiplicity on a bounded number of straight segments of total length $O(L)$, with boundedly many occurrences per position in the fixed-width tubes. Then $\sum_e m(e)\le C L$ and $\sup_y\sum_e K_3(y,e)m(e)\le C$ by line summation.

* Every rooted frame $r_z$ has (1) by the derivative bound $C g(K_3(z,e)+K_3(o,e))$ and bounded $K_3*K_3$. A relative rotation between two such frames has (1) as well. If the roots are the same and $i$ lies in the overlap, the difference of the rotation at $i$ from identity, divided by $x=gL$, still has (1). For the value use the sum of the link chords on a common path of length $O(L)$ inside the intersection. For derivatives $g/x=1/L$ suffices, including for directions in only one patch.
* A path product in a rooted frame made of ordinary links and normalized noiseless arithmetic midpoint links as in [the path calculation](WILSON_QUIET_PATHS.md#1-product-estimate) has derivative bound $C g(m(e)+K_3(i,e)+K_3(o',e)+K_3(o,e))$ at endpoints $i,o'$. Indeed first freeze the transformation, then by equivariance add just the two endpoint rotations. The midpoint normalization is smooth with bounded derivatives on the chart. This product and the difference from identity divided by $x$ have (1), by the chord sum. Subproducts obey the same bounds. These estimates use the absolute chord sum only. They apply to adjoint matrices too.
* A local smooth function with bounded first derivatives of a bounded number of the small link coordinates $g a_l$ and of the link group elements in either raw or moving frame has (1), provided its value is bounded. The raw derivatives of $a_l$ have sum $O_{p,\ell}(1)$ and $K_3$-weighted sum $O_{p,\ell}(1)$ before multiplying by $g$. The scaled link derivative uses $gL=x$. All derivative bounds are understood for such smooth functions on the cutoff domains.

## 3. Restoring velocities

Suppose $h_l$ is any moving velocity in the frame with its entries satisfying (1). It can be the restriction of another velocity to the patch after rotation into the frame. Let the unrooted mean-zero correcting parameter be $\zeta(h)$, so that the rotation of the rooted frame at $y$ under the corresponding raw velocity has generator $g(\zeta_y(h)-\zeta_o(h))$. Then
$$
                         \zeta_y(h)/L\quad\text{satisfies (1).}      \tag{3}
$$
We detail the derivative of this operation since merely bounding its norm by the row sum of the inverse gradient would give insufficient regularity.

Write $Z=\zeta/L$. For $l=uv$ the differentiated log equation gives
$$
 Z=L^{-1}J(h+E),\qquad
 E_l=M_l(g a_l)(h_l,L Z_u,L Z_v),
$$
where $M_l$ is linear in the parenthesized slots, with $\|M_l\|\le Cg|a_l|$ and bounded derivatives in its first argument. Use $\sup |a_l|\le C B^\epsilon$ on the cutoffs. The norm of the feedback on $\sup_y\|Z_y\|_p$ is bounded by $C gL B^\epsilon=o(1)$, so this supremum is bounded up to logarithms. Differentiating in any raw direction $e$ gives the same small feedback on $D_e Z$. For each of the two derivative sums in (1), including the supremum over the center, the feedback still has norm at most $C gL B^\epsilon$ by nonnegative summation using $|J|\le C K_3$. The differentiated input $D_e h$ satisfies the requirement by (1).

It remains to bound the inhomogeneous part where the derivative hits $M_l$. At $y$ its contribution to $\|D_e Z_y\|_p$ is at most
$$
                C_p\ell^C g\sum_l K_3(y,l)\|D_e a_l\|_{2p}.         \tag{4}
$$
Here the possible $L$ of the $Z$ slots cancels the denominator of $J/L$. Summing in $e$ without weights costs at most $C_p\ell^C gL$. For the weighted estimate use the rooted derivatives to get
$$
  \sum_e K_3(z,e)\|D_e a_l\|_{2p}
     \lesssim_\ell K_3(z,l)+g K_2(z,l)+g K_2(z,o).
$$
The three products with $K_3(y,l)$ have sums at most $C$, $Cg$ and $Cg L$ respectively. After multiplication by $L g$ this gives the last estimate in (1). This proves (3) by absorption. The entire computation is local to a chart. Equivalently take norms restricted to the larger good chart when solving the equations, then put back the smooth cutoff. A root subtraction in (3) preserves (1).

## 4. Combining the insertions

Let $H_i$ be matrices with $H_i/x$ satisfying (1). For each input component $\alpha$ let $b_{i\alpha}$ be a fixed scalar component of $H_i u_\alpha$ for a color basis $u_\alpha$. Use the moving velocities $v^{i\alpha}+g w^{i\alpha}$ of [the comparable force](WILSON_COMPARABLE_FORCE.md#1-formula) and define
$$
               h_e=\frac{r^3}{x}\sum_{i,\alpha}
                         w_i b_{i\alpha}(v_e^{i\alpha}+g w_e^{i\alpha}) .
                                                                    \tag{5}
$$
The scalar $w_i$ are deterministic test weights of radius $r$. The velocities have compact support as there. Then $h_e$ satisfies (1) and
$$
                             (dh)_j=O_{p,\ell}(1/r).               \tag{6}
$$
For the leading velocities this follows from the $K_3$ bound, and for the curl use the $K_4$ bound. Precisely, $r^3\sum_i |w_i|K_3(i,e)\le C$ and $r^3\sum_i |w_i|K_4(i,j)\le C\ell/r$ at all centers. For the corrections $r^3\sum_i |w_i|K_2(i,e)\le Cr$, so their values have bound $C_p gr$ up to logarithms. Their curls are bounded by $C_p g\ell$ by §4 of the force calculation. Terms differentiated at $b_{i\alpha}/x$ cost at most the required logarithmic factors by (1), the product rule and these same absolute coefficient bounds.

When differentiating a log in the corrections, after summing in $i$ each coefficient at a log $a_k$ is bounded in fixed moments by $C_p\ell^C g K_3(k,e)$, by the $K_3(i,k)K_3(k,e)$ bound on its two kernels. Thus the unweighted derivative cost is $O_{p,\ell}(gL)$. The weighted cost is precisely bounded as in (4), with $e$ in place of $y$ and a separate derivative index. This proves (5)–(6), including (1). The common output cutoff can be used in all the curl sums. All changes of nested cutoffs cost negligible errors. No bound on $A_p(P)$ or $F_p(P)$ is needed for this calculation.

