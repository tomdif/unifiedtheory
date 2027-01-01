# Summing the first variation of the Coulomb frame before taking its norm

29 December 2026 · Proof for review · [Signed rows](WILSON_SIGNED_PATCH_ROWS.md) · [Log products](WILSON_INTERIOR_LOG_SQUARE.md) · [Action](WILSON_SUBLINEAR_ACTION.md)

## 1. Gauge derivative

Use [the chart setting (1)](WILSON_SIGNED_PATCH_ROWS.md#1-setup) and [the smoothed row bounds](WILSON_SMOOTHED_PATCH_BOUNDS.md#1-result-and-curvature-recurrence). For the insertion in direction $h$ at $j$ in moving coordinates, $|h|=1$, let $\zeta_y(j,h)$ be the mean-zero compensating parameter, before subtraction at the root $o$. In the notation of [the first-order calculation (2)](WILSON_SECOND_FORCE_TAIL.md#2-linear-part-of-the-derivative-error) put
$$
        Z_{yj}(a;h)=\sum_k J(y,k) B_{kj}(a_k;h).
$$
Then
$$
 \begin{aligned}
    Z_{yj}(a;h)&=O_{p,\ell}(K_3(y,j)),\\
    \zeta_y(j,h)&=J(y,j)h+g Z_{yj}(a;h)
                                 +O_{p,\ell}(g^2 K_2(y,j)).       \tag{1}
 \end{aligned}
$$
In particular the estimates apply to the whole cube, including near its boundary. The absolute coefficient bound on $Z$ alone gives only $C K_2$. The gain in the first line uses the actual random logs.

Indeed $|B_{kj}|_{\rm coef}\le C K_3(k,j)$, so the first line follows from [the second signed row in (5)](WILSON_SIGNED_PATCH_ROWS.md#3-keeping-one-link-sum-signed). Let $\Delta_y=\zeta_y-J(y,j)h$. Keeping the full dependence of the log differential on the compensating velocities, one has
$$
  \Delta=gZ+J U+J M\Delta,\qquad
     U_k=O_p(g^2 K_3(k,j)),\qquad
     |(M\Delta)_k|\le Cg |a_k|\big(|\Delta_{k_-}|+|\Delta_{k_+}|\big).
$$
Here $k_\pm$ are the endpoints. To see the equation, in $E$ of the log differential first set the two endpoint slots to the leading $J$ values and Taylor expand in $g a_k$. Its first term is $g B_{kj}$ and its remainder is $U_k$ since the slots and the direct input have size $O(K_3(k,j))$. The difference from inserting the actual slots is exactly linear in $\Delta$, with size as displayed.

The norm $\sup_y\|\Delta_y\|_p/K_3(y,j)$ has feedback factor at most $C g B^\epsilon L=o(1)$ by $K_3*K_3\le C K_2\le C' L K_3$ and the cutoff. The forcing is at most $C_p\ell^C g+C_p g^2 L$. Therefore $\Delta_y=O_{p,\ell}(g K_3(y,j))$. Return to $J M\Delta$, now using Hölder and the individual moments of $a_k$. This gives the remainder in (1). As usual solve the differential on the chart and then include the nested cutoffs.

## 2. Trace in the squared force

Take the [comparable force velocity](WILSON_COMPARABLE_FORCE.md#1-formula) $V=r^{-1}(v+gw)$, $w=W a$. Put the root $o$ at the base of $f$. There are fixed positive fractional margins between the walls and $o$, all nonzero outputs of $v,w$, and all log inputs of $W$. Use the operator
$$
  (\mathcal N_{ej})h=
    -[(J(e,j)-J(o,j))h,v_e]
        +\tfrac12{\bf1}_{e=j}[v_e,h]+(W P_1)_{ej}h
$$
of [the vector field proof (5)](WILSON_CORRECTED_FORCE_SQUARE.md#3-the-derivative-of-the-vector-field), where $J(e,j)$ uses the tail of $e$. Its Hilbert–Schmidt norm is bounded by the squared rows of $J$, $\|v\|_2=O(1)$ and $\|W\|_{\rm HS}=O(1)$. Write $\mathcal D=r(\nabla V)r^{-1}$ in moving tangent frames with the round connection. For exterior information $\mathcal E$ beyond the separated patch we have
$$
 \begin{aligned}
       \|\mathcal D-\mathcal N\|_{\rm HS}&=O_{p,\ell}(g),\\
   \|\mathbb E[\mathcal D-\mathcal N\mid\mathcal E]\|_{\rm HS}
                              &=O_{p,\ell}(g/L+g^2).                \tag{2}
 \end{aligned}
$$
The first estimate follows as in (6) of the vector field proof since all stencils satisfy the same pointwise bounds. We detail the second. From the exact derivative in that proof the three parts of a column are
$$
 -[\zeta_e(j,h)-\zeta_o(j,h),v_e+g w_e],\qquad
      \tfrac12{\bf1}_{e=j}[v_e+g w_e,h],\qquad
       (W D_{j,r_j^{-1}h}a)_e .
$$
All bounds on row norms below follow by summing squared estimates in sufficiently high fixed moments, using Minkowski. The same procedure works after conditional Jensen.

* In the first bracket against $v_e$, use (1) for $y=e$ or $o$. The remaining $O_{p,\ell}(g^2 K_2(y,j))$ has row norm $O_{p,\ell}(g^2)$ and is multiplied by square-summable $v$. For the $g Z$ term split the logs at a thin fixed fractional wall layer. In the interior the [conditional first moment](WILSON_INTERIOR_LOG_SQUARE.md#1-estimate) gives $O_{p,\ell}(L^{-1} K_2(y,j))$ for the conditional mean of that part of $Z$, using the absolute sum of its coefficients. In the layer, $K_3(y,k)\le C L^{-3}$. Consequently its **signed** sum in $Z$ is $O_{p,\ell}(L^{-3})$ by the first estimate of (5) in the row argument about $j$, with the deterministic wall restriction. Its row norm is $O_{p,\ell}(L^{-1})$ since there are $O(L^4)$ columns. These statements after multiplication by $g$ give the claimed accuracy.
* For the terms with $g w_e$ multiplying a frame or connection coefficient, replace the frame parameters by the leading $J$ kernels at Hilbert–Schmidt cost $O_{p,\ell}(g^2)$ using (1), bounded squared rows of $K_3$, and $\|w_e\|_p\le C_p K_2(f,e)$. Conditional means of the remaining $w_e$ are $O_{p,\ell}(L^{-1}K_2(f,e))$ since their inputs are interior, with that absolute coefficient bound before $L^{-1}$. This gives the required norm after including $g$.
* In the last term use [the expansion of the log derivative (3)](WILSON_SECOND_FORCE_TAIL.md#2-linear-part-of-the-derivative-error). The remainder in each log output row has norm $O_{p,\ell}(g^2)$ by the squared $K_2$ sums. For each log output $l$ used by $W$ the absolute coefficient bounds for the first-order linear expression, before the factor $g$, are $C\ell(K_3(l,j)+K_3(o,j))$ by convolution. Use the conditional first moment on the interior part. In the wall layer the root term has no input. The other wall coefficients sum to at most $C L^{-4}\sum_k K_3(k,j)\le C' L^{-3}$ since $l$ has a fixed fractional margin. Their row norm is $O(L^{-1})$. Applying $W$ to these row norms costs at most $C K_2(f,e)$ per output, hence only a logarithmic factor when taking the Hilbert–Schmidt norm.

This proves (2). From it one gets
$$
   \mathbb E\!\left[2|V|^2+\operatorname{Tr}[(\nabla V)^2]\mid\mathcal E\right]
    =2\|v\|^2+\operatorname{Tr}(\mathcal N^2)+O_{p,\ell}(g/L+g^2).      \tag{3}
$$
Indeed $\operatorname{Tr}[(\nabla V)^2]=\operatorname{Tr}(\mathcal D^2)$. The linear term after conditioning uses the second line of (2) against $\mathcal N$. The quadratic error uses the first line, Hilbert–Schmidt Cauchy–Schwarz and conditional Jensen. Finally the pointwise orthogonality $w_e\perp v_e$ removes the linear term from $|V|^2$ and $g^2\|w\|_2^2=O_{p,\ell}(g^2)$. All of (3) will be multiplied by $g^2$ in the adjoint identity.

