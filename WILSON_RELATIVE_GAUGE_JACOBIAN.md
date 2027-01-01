# Conditional measure and volume derivatives in relative Coulomb coordinates

27 December 2026 (New York) · Proof for review · [Gauge differential](WILSON_RELATIVE_COULOMB_SLICE.md) · [Gaussian observation](WILSON_MASSIVE_CONDITIONAL_CENTER.md)

## 1. Exact restriction of the conditional law

Take the boundary frame chosen using the exterior alone in [the frame construction](WILSON_COMPATIBLE_WILSON_FRAMES.md#1-an-exterior-only-choice). Work at a fixed successful boundary choice. The boundary link logs divided by $h$ are denoted by $Y$ and satisfy $[Y]_\beta\le C A$. Apply the boundary transformation with any fixed interior extension, so exterior data are expressed in those frames. This coordinate change respects the action and preserves the free reference Haar factors. Write
$$
       \mathcal D=\{X\in\mathcal H:[X]_\beta\le M\}
$$
as in [the section proof](WILSON_RELATIVE_COULOMB_SLICE.md). Let $\mathscr A$ denote the configurations representable by $U_e=\exp(h X_e)$ on $F$, $X\in\mathcal D$, up to gauge transformations on $I$ alone. For a failed boundary choice use $\mathscr A=\varnothing$. All the restrictions are measurable, for example by compactness of the parameter set and continuity for each chosen boundary gauge. By [the entry estimate (3)](WILSON_COMPATIBLE_WILSON_FRAMES.md#3-solving-the-relative-coulomb-condition),
$$
     \Pr(\mathscr A^c)=O(B^{-\infty}),\qquad
     \Pr\big(\mathscr A,\ [X]_\beta>C_* A\log(2m)\big)=O(B^{-\infty})  \tag{1}
$$
for one sufficiently large absolute $C_*$. These are joint probabilities. An arbitrary conditional law with adversarial boundary need not have these estimates.

At successful boundary data, conditional on $\mathscr A$, the law of the unique $X$ has Lebesgue density on $\mathcal H$ proportional to
$$
 \boxed{\displaystyle
      {\bf1}_{\mathcal D}(X)
        \exp\{-h^{-2} S_\Omega(hX,hY)-V(hX)\},\qquad
      V(a)=-\log\det\mathcal L(a)-\log\det\mathcal M(a) .}            \tag{2}
$$
Here $S_\Omega(a,a_\partial)$ is the sum of $1-\operatorname{Re}P$ over all faces in $\Omega$ with the indicated **unscaled** logs, counting faces with no free links at most as an irrelevant constant. The auxiliary gauge transformation is independent product Haar on $I$.

Indeed use the map $(X,g)\mapsto(g_x\exp(h X_e)g_y^{-1})_{e=xy\in F}$ with $g=1$ on the boundary. It is injective on the section times the group by [uniqueness](WILSON_RELATIVE_COULOMB_SLICE.md#2-uniqueness), and by isometry its Jacobian relative to the invariant metrics can be computed at $g=1$. Factor out $\mathcal L(hX)$ from the output rows in left velocity frames. The remaining columns are $h$ times the inclusion of $\mathcal H$ and $-T(hX)$ on the vertex columns. Split the output orthogonally into $\mathcal H$ and the isometric copy $d_0\Delta_0^{-1/2}$ of vertex space. The determinant in absolute value is a constant times $\det\mathcal M(hX)$, positive by [the differential estimate (2)](WILSON_RELATIVE_COULOMB_SLICE.md#3-gauge-jacobian). The formula holds in a neighborhood of the closed domain using the doubled radius, so ordinary change of variables applies and its boundary has zero volume. This proves (2).

## 2. Uniform derivative bounds

Use unscaled derivatives of $V$, with any list $v$ on $F$ as direction, at $a=hX$, $X\in\mathcal D$. The definitions extend locally to the ambient link space. Uniformly
$$
 \begin{aligned}
     |\partial_{e,c} V(a)|&\le C,\\
     |V''(a)[v,v]|&\le C\|v\|^2,\\
     |(V''(a)-V''(0))[v,v]|&\le C B^{-1/125}\|v\|^2 .                \tag{3}
 \end{aligned}
$$
The local determinant $\mathcal L$ has these bounds by smoothness per link. For the other factor each endpoint row of $\Delta_0^{-1/2}$ has bounded norm by [the inverse diagonal bound (3)](WILSON_RELATIVE_COULOMB_OPERATORS.md#2-kernels-and-line-norm). Use
$$
 \begin{aligned}
  \|\mathcal M'(a)[v]\|_{\rm HS}&\le C\|v\|,\\
  \|\mathcal M''(a)[v,v]\|_{\rm tr}&\le C\|v\|^2 .
 \end{aligned}
$$
In fact the rows of the two derivatives of $T(a)\Delta_0^{-1/2}$ have norms at most $C|v_e|$ and $C|v_e|^2$ by the endpoint formula. Sum squared norms for the first and sum the trace norms of the individual rank-one row maps for the second. The left factor is an adjoint isometry of norm one. With derivatives at zero subtracted these same bounds gain a factor $C h M$. A derivative at a single link also has trace norm at most $C$ by the row argument. The first derivative of a log determinant is the trace against $\mathcal M^{-1}$ and its second derivative is
$$
           \operatorname{Tr}\big(\mathcal M^{-1}\mathcal M''
                    -\mathcal M^{-1}\mathcal M'\mathcal M^{-1}\mathcal M'\big).
$$
Use $\|\mathcal M^{-1}-1\|_{\rm op}\le C B^{-1/125}$ and the Hilbert–Schmidt product inequality. This proves (3). In the scaled variable $X$ the factors are $h$ and $h^2$ for the two derivative orders. In particular replacement by the flat volume Hessian is uniform on the entire convex domain.

