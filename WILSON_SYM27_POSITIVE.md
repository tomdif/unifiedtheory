# Global positive reference actions at every sym27 depth

23 December 2026 · Research proof for review · [Gemini Route D, Wave 15, §1.3](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE15_POLYMER_REBLOCKING_B1_AND_COVARIANT_B2.md) · [Exponential face kernels](WILSON_SYM27_LOCALITY.md) · [Stationary branch](WILSON_SYM27_CURVED.md)

## 1. Choice of the nonlinear action

The flat Hessian $Q_j=d_1^*(I+K_j)d_1$ does not specify a nonlinear action. Here $d_l$ is the ordinary lattice differential on $l$-cochains. The [locality estimate](WILSON_SYM27_LOCALITY.md#1-result) controls $K_{j+1}-K_j$ by $O(4^{-j})$. A bound of that order on $K_j$ itself would generally contradict the [limiting axis coefficient](WILSON_SYM27_SOFT.md#1-recursion-and-sharp-penalty-threshold). Direct path transport of a signed quadratic correction need not preserve positivity on rough inputs.

There is a choice $S_j^+$ with all of the following properties, uniformly for depth $j\ge0$ and fixed penalty parameter $\alpha\in[4,\infty]$ in the definition of $Q_j$.

* $S_0^+=S_W$, with $S_W=\tfrac12\sum_p |U_p-1|^2$, and on **all** fields
$$
                 \tfrac18 S_W\ \le S_j^+\le C S_W.                     \tag{1}
$$
* These are real analytic gauge-invariant actions with exponentially local path expansions and flat Hessian exactly $Q_j$. They may be averaged over all lattice symmetries. At curvature $\delta=\max_p|U_p-1|$ their gradient in supremum norm is $O(\delta)$ and their Hessian differs from $[Q_j]_U$ by $O(\delta)$ in an exponential norm for sufficiently small $\delta$. Their path expansions have successive differences $O(4^{-j})$ in a fixed exponential norm.
* Taking $S_j^+$ as input to a **fixed** number $J\ge1$ of finite-penalty steps with a prescribed output of small curvature gives the global and weighted comparison of [the Wilson integral](WILSON_SYM27_INTEGRAL.md#2-one-gauge-and-one-comparison-for-the-entire-stack) with constants independent of $j$. A class of signed perturbations is allowed in §4.

This concerns the freedom to choose the reference in (B-1a). The remaining interaction in a renormalization argument must be reckoned relative to this choice. The actual iterated effective action need not agree with $S_j^+$.

## 2. A uniformly positive extension from exact two-forms

On the real momentum torus $d_1^*d_1=4S I$ off gradients, where $S=\sum_\mu\sin^2(k_\mu/2)$. The bound $A_j\preceq(107/25)I$ of [the finite-penalty calculation](WILSON_SYM27_SOFT.md) gives
$$
         (I+K_j)|_{\operatorname{im}d_1}\succeq (25/107) I
$$
as a compression. On $(\operatorname{im}d_1)^\perp$ the matrix $d_2^*d_2$ equals $4S I$ by the exterior algebra identity. Both statements are at nonzero momentum. Near zero $K_j=O(S)$ uniformly, including its off-diagonal blocks, by the uniform exponential norm and its two vanishing orders.

Choose one sufficiently large constant $L<\infty$ and set
$$
         M_j=I+K_j+L d_2^*d_2,\qquad T_j=(M_j-\tfrac18 I)^{1/2}.
$$
One has $M_j\succeq (3/16)I$ uniformly. Indeed near zero $I+K_j\succeq I/2$. Elsewhere $S$ has a positive lower bound. For the exact component $x$ and complementary component $y$ the cross cost is bounded by $\eta |x|^2+\eta^{-1}\|K_j\|^2|y|^2$, with $\eta=25/107-3/16>0$. Increase $L$ to cover the negative term and the possible negative part of the complementary block. The added differential square vanishes on curls.

The real spectra of $M_j-I/8$ lie in a common compact subinterval of $(0,\infty)$. In a small common complex momentum strip divide by a sufficiently large positive number and use the convergent square-root series around $I$, as in [the curved action, §3](WILSON_SYM27_CURVED.md#3-local-operators-in-a-curved-field). Telescoping each power gives a bound for the difference of the square roots by a constant times the supremum of the matrix difference on that strip. Fourier coefficient decay on a smaller strip gives
$$
       \|T_j\|_\rho\le C,\qquad \|T_{j+1}-T_j\|_\rho\le C4^{-j}.        \tag{2}
$$
All symbols use the starting-vertex coordinates. These kernels are real on the lattice and self-adjoint.

Write $F_p(U)=\operatorname{Im} U_p$ based at the initial vertex. Use the path lift $[T_j]_U$ with shortest paths on the cover, periodizing afterwards. For $j\ge1$ define
$$
 \boxed{\displaystyle
       S_j^+(U)=\tfrac18 S_W(U)+\tfrac12\sum_i
                                     |([T_j]_U F(U))_i|^2 .}          \tag{3}
$$
Keep $S_0^+=S_W$. A finite symmetry average amounts to including more squares scaled by square roots of the averaging weights. Equation (1) follows from the row and column bound (2) and $|F_p|\le|U_p-1|$. The flat Hessian is $d_1^*M_j d_1=Q_j$ since $d_2 d_1=0$. This calculation does not require a covariant Bianchi identity for the imaged two-forms on an arbitrary field.

Each square expands into terms indexed by two paths from a common base to two plaquettes. Including face lengths, let $l$ be the sum of the path and face lengths. The total absolute coefficient per base, with factor $e^{\rho' l}$, is uniformly bounded for small $\rho'>0$ by (2). The same bound on terms containing a specified link follows since at most $O(1+l)$ translates of a given word contain that link. The successive difference estimate follows by telescoping the two kernels, including the finite first step by changing the constant. Each differentiation contributes at most a polynomial in $l$. Small complex link changes cost $e^{C\epsilon l}$, which can be absorbed. The gradient and curvature-dependent Hessian conclusions follow by the product and path comparisons of [the curved action, (3)–(4)](WILSON_SYM27_CURVED.md#3-local-operators-in-a-curved-field). In particular on the regular neighborhood the Hessian difference from the former signed reference is $O(\delta)$.

## 3. Rough fine fields around a prescribed regular output

Take the action of [the fixed stack, (1)](WILSON_SYM27_INTEGRAL.md#1-statement-and-limits-of-the-estimate) with $S_W$ replaced by $S_j^+$ at the input. Restrict the actual new penalties to $[4,A]$. For statements identifying the output Hessian with $Q_{j+J}$ use the same finite penalty throughout. In the general case the Hessian is the corresponding sequence of Gaussian steps on $Q_j$.

The tree construction, flat Schur pivots and analytic stationary branch of §2 of that proof hold uniformly in the **starting** $j$. Indeed the joint flat Hessian has a fixed positive lower bound at fixed $J$ by the Gaussian elimination there for constant penalty. For arbitrary new penalties the initial precision is at least $(25/107)Q_0$, so direct comparison of the stack with the scaled Wilson stack also suffices. Inverse decay for a positive matrix with uniform exponential decay follows by applying a small exponential weight to its columns and the reciprocal weight to its rows. With a distance-to-site Lipschitz exponent the operator changes by a uniformly small norm by the row and column bounds, so the conjugated inverse is bounded. Reading one row or column gives the entrywise exponential estimate, summable at a smaller rate. This argument also covers nontranslation invariant matrices. Use path transport at the repeated pullback as in the curved proof. All pivot and contraction constants are independent of $j$.

Write $\Delta=\delta(V)$ for the final curvature and $U_*$ for this stationary branch in the tree slice. Around $U_*$ use the coordinates $U_e=\exp(X_e)U_{*,e}$. For any cost $f_i^2/2$ in the sense of a squared real norm, subtract the constant and linear terms at zero and call the resulting function $h_i$. Write $q_i$ for its quadratic part. Include the artificial chart costs of [the weighted comparison](WILSON_SYM27_CURVED.md#6-spatially-varying-mixtures-with-the-quadratic-approximation). For the local Wilson part with coefficient at least $1/8$, the pin terms and the artificial costs alone, that proof and (5) of the stack argument give
$$
   \sum_{\rm local}\big(\theta_i h_i+(1-\theta_i)q_i\big)
       \ge (c-C\Delta-C\eta)\|X\|_2^2 .                                \tag{4}
$$
Here $0\le\theta_i\le1$ comes from a common function on output cells with adjacent changes at most $\eta$. The local argument requires only that the reference faces and pin mismatches be $O(\Delta)$, since the individual linear terms have already been subtracted. It does not require a stationary point for the local part alone.

For the remaining squares $f_i=([T_j]_U F)_i$ we have $|f_i(0)|\le C\Delta$, and for every real $X$
$$
  |f_i(X)-f_i(0)-Df_i(0)X|
                   \le C\sum_e e^{-c' d(i,e)}|X_e|^2 .                \tag{5}
$$
Indeed expand in paths, differentiate twice on $s\mapsto\exp(sX)U_*$ and use unitarity. For a path with repetitions the bound is a constant times the square of the sum of the $|X_e|$ on the path, counted with multiplicity and including the terminal face. Cauchy and (2) absorb the length powers and leave the exponential in (5). Thus
$$
 h_i(X)=\tfrac12|f_i(X)-f_i(0)|^2+
       f_i(0)\cdot(f_i(X)-f_i(0)-Df_i(0)X)
        \ge -C\Delta\sum_e e^{-c'd(i,e)}|X_e|^2 .
$$
Taking a scaling limit gives the same bound for $q_i$. The total possible negative part is at most $C\Delta\|X\|^2$. Adding to (4) proves
$$
 \boxed{\displaystyle
      \sum_i(\theta_i h_i+(1-\theta_i)q_i)\ge c_1\|X\|^2}              \tag{6}
$$
with smaller constants. At $\theta=1$ stationarity kills the sum of linear terms, giving the global comparison on the whole principal chart. This implies uniqueness of the absolute minimum even when polar normalizations vanish elsewhere.

## 4. A perturbation class and its limitation

The same global estimate permits signed additions to the action **in units of the leading coefficient**. For instance suppose a sum of real terms $R_i$ has uniform bounds for derivatives up to order three on a uniform small complex neighborhood of every real field, localized with exponential decay from each base, with bounded total density of bases. More precisely assume for $k=1,2,3$
$$
       |\partial_{e_1}\cdots\partial_{e_k} R_i|
                \le \varepsilon e^{-c_2\max_a d(i,e_a)}
$$
in exponential charts, for a fixed $c_2>0$. Suppose $R$ descends to the indicated gauge quotient. For $\varepsilon$ sufficiently small the contraction and Hessian estimates persist, with displacements and errors $O(\Delta+\varepsilon)$. The negative part of the separately centered terms is bounded by $C\varepsilon\|X\|^2$ after summation, for any weights, by Taylor integration along the real exponential paths. This gives (6) again. Constants in the action are immaterial. The argument needs a uniform signed bound on rough inputs or an independent way to control them. Analytic control only for small curvature cannot justify this step.

For the nonlocal reference the application of (6) to the integral must also handle factors with unbounded support diameter. The [path expansion](WILSON_SYM27_PATH_INTEGRAL.md) gives that extension. Bounds for a fixed number of steps from each chosen reference still leave the evolution of the actual nonlinear interaction open.

