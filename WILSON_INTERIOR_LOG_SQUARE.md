# Conditional log products at an interior set of links

29 December 2026 · Proof for review · [Smoothing estimates](WILSON_SMOOTHED_PATCH_BOUNDS.md) · [Application to the action](WILSON_SUBLINEAR_ACTION.md)

## 1. Estimate

Use [the open section setting (1)](WILSON_SIGNED_PATCH_ROWS.md#1-setup) and assume a fixed fractional margin for the links being tested, with room for all the successive compact stencils below. Fix a root. The information $\mathcal E$ uses links outside the patch with one layer of separation. For individual link components, including possibly repeated ones, we obtain
$$
 \boxed{\begin{aligned}
  \mathbb E[a_1\mid\mathcal E]&=O_{p,\ell}(L^{-1}),\\
  \mathbb E[a_1 a_2 a_3\mid\mathcal E]&=O_{p,\ell}(L^{-1}),\\
  \mathbb E[a_l^\alpha a_{l'}^\gamma\mid\mathcal E]&=
       {\bf1}_{\alpha=\gamma} C_{ll'}+O_{p,\ell}(L^{-2}).
 \end{aligned}}                                                       \tag{1}
$$
In the first two lines a subscript includes the color. The $C_{ll'}$ are bounded deterministic numbers depending on the finite choices of stencils alone. The error in the last line will be multiplied by $g^2$, so $g^2 L^{-2}\ell^C=o(L^{-4})$ under our size assumption.

## 2. Compact approximation

Take $H_{li}=(d G_t(\cdot-l))_i$ for the compact Green kernel of a one-form at $l$, $t\asymp L$, and $\phi_t=\delta_0-\Delta G_t$. The identity with $D_0^*a=0$ gives
$$
         a_l=(\phi_t*a)_l+\sum_i H_{li}(da)_i
                =\sum_i H_{li}F_i+O_{p,\ell}(L^{-1}).
$$
Indeed the first term is $O_p(L^{-1})$ by [the smoothed potential estimate](WILSON_SMOOTHED_PATCH_BOUNDS.md#1-result-and-curvature-recurrence). The error in replacing $da$ is bounded by $C_p(g\ell Q_p+g^2L)$ using dyadic shells of $K_3$, hence $O_{p,\ell}(L^{-1})$. Use a smaller comparable radius $R$ for the [comparable force formula (1)](WILSON_COMPARABLE_FORCE.md#1-formula) on every such $F_i$ **in this same patch**. The residual including the terminal costs $C_p L^{-2}$ per $i$ by (1) of the smoothing proof, and the absolute sum of $H$ is $O(L)$.

For an entry of color $u$ put
$$
 \begin{aligned}
   q_l(e)&=\sum_i H_{li}\beta_{i,R}(e),\\
   z_l^u(e)&=\sum_i H_{li}w^{i,u}_e=(W_l^u a)_e,\qquad
   V_l^u=r^{-1}(q_l u+g z_l^u).
 \end{aligned}
$$
Here $w^{i,u}$ is the moving correction of the comparable force at $i,u$ with a common subsidiary radius. Include the usual cutoffs. Then
$$
                 u\cdot a_l=\delta V_l^u+O_{p,\ell}(L^{-1}).
                                                                    \tag{2}
$$
Both moving parts have zero ordinary divergence. For the coefficient bounds we have
$$
 \begin{array}{ll}
 |q_l(e)|\le C K_2(l,e), & |(dq_l)_j|\le C\ell K_3(l,j),\\
 |(W_l^u)_{ek}|\le C K_2(l,k)K_3(k,e),&
             \|W_l^u\|_{\rm HS}\le C\sqrt\ell,\\
 |z_l^u(e)|_{\rm coef}\le C K_1(l,e),&
 |(dz_l^u)_j|_{\rm coef}\le C\ell K_2(l,j),\\
                   \|z_l^u(e)\|_p\le C_p\ell K_2(l,e).
 \end{array}                                                        \tag{3}
$$
Subscript "coef" denotes the sum of absolute deterministic coefficients in this entry. Suppress bounded shifts throughout. The first line uses convolutions of $K_3$ with $K_3,K_4$. The second sums in $i$ to give $K_2(l,k)$ before the last $K_3$ kernel. For the third use the same estimate and replace that last kernel by $K_4$ for the curl, since the coefficient at $k$ is independent of the output index. The last line keeps the log sum signed using [the third estimate of (5)](WILSON_SIGNED_PATCH_ROWS.md#3-keeping-one-link-sum-signed). In particular the random link row has norm $O_{p,\ell}(1)$ in counting $\ell^2$ even though the absolute coefficient estimate alone would cost $O(L)$.

Take conditional expectation of (2) for the first line of (1), using only internal derivatives. For the cubic insert (2) on the first log and differentiate the other two. The derivative on a fixed log in a velocity $V_l^u$ is the corresponding evaluation of $q_l u$ plus $O_{p,\ell}(g)$. In fact the leading projection is identity on both moving parts, the correction uses the final bound in (3), and the derivative error row on the log is bounded by $C_p g\ell(K_3(j,e)+K_3(o,e))$ for target $j$ and root $o$. Its contraction with $K_2$ is summable. In the deterministic part use the just-proved conditional first moment on the remaining factor. Use Hölder and conditional Jensen for the errors. This proves the second line of (1).

## 3. Conditional square

Let $Y=a_0(a)$ be a signed sum of up to two such entries. Use $q,z,W,V$ for the corresponding sums, so that $V=r^{-1}(q+g z)$, $z=Wa$. The link list $q$ includes its chosen colors. Apply the [conditional square identity](WILSON_COMPACT_PLAQUETTE_PREDICTION.md#2-squaring-a-local-adjoint) to (2). The residual contributes $O_{p,\ell}(L^{-2})$. It remains to evaluate
$$
 \mathbb E\left[
   2D Y(V)-\nabla^2\mathcal S(V,V)
         -g^2\big(2|V|^2+\operatorname{Tr}[(\nabla V)^2]\big)
                                \,\middle|\,\mathcal E\right]
$$
where $\mathcal S=\sum_i(1-\operatorname{Re}U_i)$, with the round product metric.

**Derivative.** The zeroth term is $a_0(q)$. Use [the expansion (3)](WILSON_SECOND_FORCE_TAIL.md#2-linear-part-of-the-derivative-error) in a moving basis. The linear terms at order $g$ consist of $a_0(z)$ and the first-order derivative error applied to $q$. The first has bounded absolute coefficient sum at a fixed output by (3) and uses interior logs only. For the second, an input $q_l$ at log output $j$ has non-root coefficients bounded in absolute sum by
$$
          C\sum_{k,e}K_4(j,k)K_3(k,e)K_2(l,e)
             \le C'\sum_k K_4(j,k)K_1(l,k)\le C''.
$$
For the part in a fixed thin fractional wall layer, $K_4(j,k)\le C L^{-4}$ so this sum there is $O(1/L)$. The root part has bounded coefficient sum by $K_3*K_2$ and involves only the tested log. Thus the first-order contribution after conditioning is $O_{p,\ell}(g/L)$ by the first line of (1) in the interior and unconditional log moments followed by conditional Jensen on the wall. For interior moment applications near the edge of the chosen interior region use smaller fixed fractions in the construction (2). The remainder of the derivative on $q$ has cost $O_{p,\ell}(g^2)$ by the $K_2$ products and Cauchy–Schwarz. The derivative error on $g z$ costs the same by the final bound of (3). This proves the desired accuracy since $g\le C/L$.

**Hessian.** At identity the frozen-frame Hessian is the square norm of curl. Expand around this point at link logs $g a$ as in [the frozen calculation](WILSON_CORRECTED_FORCE_SQUARE.md#2-frozen-frame-expansion). The order-$g$ coefficient is
$$
                   2\langle d q,d z\rangle+H_1(q,q)
$$
with $H_1$ the linear Hessian coefficient. Its absolute coefficient sum is at most $C\ell^C$ by (3), bounded $K_3*K_2$ and the squared counting norm of $q$. Its logs are interior. Thus its contribution after conditioning costs $O_{p,\ell}(g/L)$. All remaining terms have cost $O_{p,\ell}(g^2)$ by the bounded local incidence, uniform moments of individual logs, and the counting square-norm estimates on $q,z$ in (3). The Hessian contributes $\|d q\|_2^2$ to leading order.

**Connection and frame.** The term $|V|^2$ has bound $O_{p,\ell}(1)$. In the ordinary derivative $\nabla V$, the frame and connection terms have Hilbert–Schmidt norm $O_{p,\ell}(1)$ by bounded squared rows of the frame generators and (3). The derivative of $gWa$ contributes $W$ applied to the scaled derivative of $a$. For its leading part use $\|WP_1\|_{\rm HS}\le\|W\|_{\rm HS}$. The error row for each log has norm $O_{p,\ell}(g)$ from the rooted derivative bound. Applied through $W$ at output $e$ these errors therefore cost at most $C_p\ell^C g\sum_l K_1(l,e)$ in row norm, where the sum here is over the at most two tested links. Their combined Hilbert–Schmidt norm costs $O_{p,\ell}(g L)$ since a $K_1$ row has counting norm $O(L)$. These estimates also follow directly from the three derivative terms in [the vector field calculation](WILSON_CORRECTED_FORCE_SQUARE.md#3-the-derivative-of-the-vector-field). Thus the last two terms including their factor $g^2$ cost $O_{p,\ell}(g^2)$.

This gives $2a_0(q)-\|d q\|^2+O_{p,\ell}(L^{-2})$ for the conditional square. Polarizing, the last line of (1) holds with
$$
                C_{ll'}=q_l(l')+q_{l'}(l)-\langle d q_l,d q_{l'}\rangle.
$$
These numbers are bounded uniformly by the individual moments and (1) for equal colors. The velocities used in this square are supported strictly inside $P$. The use of surrounding sections for unconditional estimates does not change this fact.

