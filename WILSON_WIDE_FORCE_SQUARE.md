# Squaring the wider force without losing a logarithm

29 December 2026 · Proof for review · [Residual](WILSON_SECOND_FORCE_TAIL.md) · [Potential moments](WILSON_WIDE_PATCH_POTENTIAL.md) · [Centered replacement](WILSON_WIDE_CONDITIONAL_PRICE.md)

## 1. Claim

Use $B^{1/2}\lesssim R\lesssim B^{3/4}$ and the vector $V=r^{-1}(v+gw)$ with $g=1/B$, cutoffs, and the stencils of [the force formula (1)](WILSON_SECOND_FORCE_TAIL.md#1-construction). Root at the base of the target face $f$. Write $Y=\psi\,u\cdot F_f$ for the cutoff component and $\mathcal S=\sum_f(1-\operatorname{Re}U_f)$ for the unscaled action. Let $\mathcal E$ denote exterior information at least one layer beyond the patch. We claim
$$
 \begin{split}
 &\mathbb E\left[
   2D Y(V)-\nabla^2\mathcal S(V,V)
       -g^2\left(2|V|^2+\operatorname{Tr}[(\nabla V)^2]\right)
                                               \,\middle|\,\mathcal E\right]\\
 &\hspace{18mm}=2(d\beta_{f,R})_f-\|d\beta_{f,R}\|^2
                               +g^2 c_u+O_p(g^3) .                 \tag{1}
 \end{split}
$$
Use the round product metric on unit quaternions. Here $c_u$ is bounded, depends on the patch and deterministic stencils, and is independent of the ambient volume and coefficient once those choices are fixed. In particular (1) suffices on $R\asymp B^{3/4}$, where $g^3= B^{-3}$. Keeping the order-three errors by absolute Taylor bounds alone could cost a growing logarithm.

## 2. Frozen frame

Use the definitions $J_j,H_j,\mathcal Q_u$ of [the shorter square calculation (3)–(4)](WILSON_CORRECTED_FORCE_SQUARE.md#2-frozen-frame-expansion). Thus $J_j$ and $H_j$ are Taylor coefficients at scaled link logs $\tau a$ for the target derivative and action Hessian, respectively, and
$$
      \mathcal Q_u(a)=2J_1(w)+2J_2(v)
                      -\|dw\|^2-2H_1(v,w)-H_2(v,v).
$$
All derivatives freeze the frame at the point where the velocities are inserted. The root conventions keep the target in raw coordinates. The vector coefficient bounds of [the correction (5)–(6)](WILSON_CORRECTED_FORCE.md#2-bounds-needed-for-the-quadratic-form) use $s_1\le C R$ and remain valid with this subsidiary radius. In particular $|w_e|_{\rm coef}\le C K_2(f,e)$, the coefficient norm of the curl at $j$ is bounded by $C H_3(f,j)$, and $\|W\|_{\rm HS}\le C$ for $w=Wa$. Write $\Lambda=\log(2L)$.

Use the same expansion, now retaining the coefficient of $g^3$ explicitly. The degree-one terms vanish because each $w_e$ is perpendicular to $u$ and the first-order coefficients on repeated leading color vanish. The zeroth-order term is the one in (1), followed by
$$
          g^2\mathcal Q_u(a)+g^3\mathcal P_3(a)+O_p(g^4\Lambda)
$$
for the derivative and Hessian together with their stated multipliers. Here
$$
  \mathcal P_3=2J_3(v)+2J_2(w)-H_3(v,v)-2H_2(v,w)-H_1(w,w) .
$$
In this expression $H_3$ is the third Hessian coefficient. The two scalar polynomials are homogeneous in the logs of degrees two and three. The sum of absolute coefficients of $\mathcal Q_u$ is bounded independently of $\Lambda$ by the summable square of the curl bound, the mixed $K_2 K_3$ sum and the summable square of $v$. The cubic has absolute coefficient sum at most $C\Lambda$ because the term with two undifferenced $w$'s can cost $\sum_e K_2(f,e)^2$. The same estimate after factoring $g^4$ bounds the moment norms of the Taylor remainder, using bounded local log moments, finite word lengths and bounded incidence. Every log appearing is interior with the required short stencil margin. Thus [the conditional moments (4)](WILSON_WIDE_PATCH_POTENTIAL.md#4-removing-the-logarithm-in-the-conditional-result) replace $\mathcal Q_u$ by $\mathcal C(\mathcal Q_u)+O_p(g)$ and give $O_p(B^{-1/2}\Lambda)$ for the conditional cubic. The resulting total error is $O_p(g^3)$.

## 3. First-order terms of the covariant derivative

Use $\mathcal N$ of [the derivative formula (5)](WILSON_CORRECTED_FORCE_SQUARE.md#3-the-derivative-of-the-vector-field), built from these same radii and the open-grid operators. Its Hilbert–Schmidt norm is bounded uniformly. In moving input and output frames put $A=r(\nabla V)r^{-1}$. We show
$$
      A=\mathcal N+g\,\mathcal L(a)+\mathcal R,\qquad
    \big\||\mathcal L|_{\rm coef}\big\|_{\rm HS}\le C\Lambda^2,
                         \quad \|\mathcal R\|_{\rm HS}=O_p(g),      \tag{2}
$$
where the coefficient norm is taken **entrywise** as the sum of absolute coefficients, and the linear part displayed here uses **interior logs only**. The $O_p$ outside a matrix norm concerns the norm as a random variable. We give details about excluding the wall terms because the conditional expectation bound on individual logs is used only in the interior.

The three contributions before expansion, in column $(j,h)$ and row $e$, are
$$
 -[\zeta_e(j,h)-\zeta_o(j,h),v_e+g w_e]
       +\tfrac12{\bf1}_{e=j}[v_e+g w_e,h]
       +\big(W D_{j,r_j^{-1}h}a\big)_e .
$$
The first terms of their expansions give $\mathcal N$. Below all estimates on error kernels can be taken in any fixed sufficiently high moment before summing squares, by Minkowski.

* For the parameter at $x=e$ or $o$ multiplying $v_e$, use [the expansion (2)](WILSON_SECOND_FORCE_TAIL.md#2-linear-part-of-the-derivative-error) in $\zeta=J({\bf1}_j h+E)$. After $J(x,j)h$, the linear coefficient of $g$ has entrywise bound $C\sum_k K_3(x,k) K_3(k,j)\le C'K_2(x,j)$. Its row norm over $j$ is $O(\sqrt\Lambda)$. The remainder costs $O_p(g^2 K_1(x,j))$ with row norm $O_p(g^2 L)=O_p(g)$. Multiplication by the square-summable $v$ preserves these Hilbert–Schmidt estimates. If $k$ is in a sufficiently thin fixed fractional wall layer, then $|x-k|\ge c L$ wherever $v_e\ne0$, including for $x=o$. This part of the linear coefficient is bounded by $C L^{-3}\sum_k K_3(k,j)\le C' L^{-2}$, of row norm $O(1)$. Put it in $\mathcal R$ with its factor $g$, using the unconditional moment bounds on those logs.
* For the $g w_e$ terms in the first two contributions keep only the leading parameter $J$ in the first. The linear coefficient of $g$ has Hilbert–Schmidt estimate $O(\sqrt\Lambda)$ by bounded squared rows of $J$ and squared coefficient sum of $w$. Its logs are all interior. The omitted part costs $O_p(g^2\Lambda)$ in Hilbert–Schmidt norm by the $O_p(g K_2)$ error in the parameter.
* For the last contribution use [the expanded log derivative (3)](WILSON_SECOND_FORCE_TAIL.md#2-linear-part-of-the-derivative-error). The linear coefficient in a fixed log output $l$ is bounded by $C(H_3(l,j)+K_3(o,j))$, of bounded row norm, using $K_4*K_3$. The error row has norm at most $C_p g^2\Lambda^{3/2}$ in probability moments. Applying $W$ costs at most $C K_2(f,e)$ per output row, with squared sum $O(\Lambda)$. The first-order term involving a wall log $k$ has coefficient at most $C L^{-4}\sum_k K_3(k,j)\le C' L^{-3}$ before $W$, since every input $l$ of $W$ is well inside the cube. Its row norm $O(L^{-1})$ absorbs the factor $\sqrt\Lambda$ from $W$ when this contribution is put in $\mathcal R$ with the factor $g$.

This proves (2), including all boundary effects. In particular the conditional mean of $A-\mathcal N$ has Hilbert–Schmidt norm $O_p(g)$ by (4) of the potential proof, since $B^{-1/2}\Lambda^2$ is bounded. Its unconditional norm in any fixed moment is $O_p(g\Lambda^2)$. Expand the trace of the square about $\mathcal N$. The linear term after conditioning costs $O_p(g)$ by the uniform norm of $\mathcal N$ and the conditional estimate. The quadratic error costs $O_p(g^2\Lambda^4)=O_p(g)$ by Hilbert–Schmidt Cauchy–Schwarz and conditional Jensen. Also $|V|^2=\|v\|^2+O_p(g^2\Lambda)$ since the cross term vanishes. This proves (1) with
$$
             c_u=\mathcal C(\mathcal Q_u)-2\|v\|^2
                                       -\operatorname{Tr}(\mathcal N^2).
$$
No positive lower bound on the action Hessian is required.

