# Matching a typical Wilson field to fixed exterior frames

27 December 2026 (New York) · Proof for review · [Operators](WILSON_RELATIVE_COULOMB_OPERATORS.md) · [Relative slice](WILSON_RELATIVE_COULOMB_SLICE.md)

## 1. An exterior-only choice

Use [the four-cube and parameters (1)](WILSON_RELATIVE_COULOMB_OPERATORS.md#1-notation-and-boundary-conditions) and the homogeneous Wilson law at coefficient $b$. Write $O(B^{-\infty})$ for a quantity bounded by $C_D B^{-D}$ for every fixed $D>0$. There is a measurable choice of frame at the boundary vertices of $\Omega$ determined by exterior links alone with the following property. Except for probability $O(B^{-\infty})$ the boundary frame admits an interior extension in which **every** positive straight segment of length $r$ in $\Omega$ obeys
$$
                   |1-U_{\mathrm{seg}}|\le C h A r^\beta .            \tag{1}
$$
Here and below an extension can be made sample by sample. All estimates of exceptional event probability are for the actual joint law.

Indeed by [the uniform path estimate (1)](WILSON_UNIFORM_PATH_GAUGE.md#1-a-polynomial-range-of-lengths) there is such a frame if we allow all vertices to depend on the sample. Call it the reference frame and let $C_0$ be its bound. Choose the first boundary gauge in a fixed countable dense sequence for which all tangential segments on the boundary obey the bound with $2C_0$ in place of $C_0$. Use a fixed fallback when the choice fails. This uses only exterior links and succeeds whenever the reference estimate holds.

For $g_x$ the transformation from reference to chosen boundary frame,
$$
                    |g_x-g_y|\le C h A |x-y|_\infty^\beta
                                      \quad (x,y\in\partial\Omega).
$$
Along one straight segment use $U'_{xy}=g_x U_{xy}g_y^{-1}$ and the two bounds. Two points of the boundary can be joined along a bounded number of segments on the boundary, each of length at most a constant times their maximum separation. When boundary coordinates in distinct directions are available, first move to their common face intersection keeping the first coordinate fixed, then keep the second fixed. Points on the same face use that face. For opposite parallel faces one can pass by corners since the separation is already $l$.

Multiply $g$ on the left by a constant making it identity at one chosen boundary vertex. Now its principal log divided by $h$ has Hölder constant $C A$ since $h A l^\beta=o(1)$. Extend each real coordinate by the infimum over boundary points $y$ of its value there plus $C A |x-y|_\infty^\beta$, using the triangle inequality for this powered distance. Exponentiate after multiplying by $h$, and restore the common constant. This yields the same Hölder estimate on $\Omega$. Apply it to the reference configuration. The two endpoint rotations and the reference segment bound prove (1).

## 2. Scaled logarithms

In any frame satisfying (1), write $U_e=\exp(h X_e)$ in the principal chart. For the whole list, hence also separately for $F$ and for the fixed tangential links,
$$
                             [X]_\beta\le C A.                       \tag{2}
$$
Here the norm is [the segment norm (4)](WILSON_RELATIVE_COULOMB_OPERATORS.md#2-kernels-and-line-norm). In fact the log of a segment product has norm at most $C h A r^\beta$. Split at its midpoint. The log differs from the sum of the two logs by at most $C h^2 A^2 r^{2\beta}$, by smoothness of $\log(\exp u\exp v)$ near the origin and the exact identity if either input vanishes. In the binary subdivision the total discrepancy at depth $j$ is at most $C h^2 A^2 r^{2\beta}2^{j(1-2\beta)}$, splitting integer segments into nearly equal halves. Sum since $2\beta>1$. Dividing by $h$ gives (2) because $hA r^\beta=o(1)$. This argument also gives (2) for the boundary alone whenever the boundary choice succeeded.

## 3. Solving the relative Coulomb condition

Use the scaled logs on $F$ in (2). We can change frames again, this time with identity boundary values, so that the resulting list $a$ satisfies
$$
                 \boxed{d_0^*a=0,\qquad [a]_\beta\le C A\log(2m).}    \tag{3}
$$
To prove this, write the new vertex rotations as $\exp(h\theta_x)$ with $\theta=0$ on the boundary. For $e=xy$ set
$$
      a_e=h^{-1}\log(\exp(h\theta_x)\exp(hX_e)\exp(-h\theta_y))
                            =X_e-(d_0\theta)_e+F(\theta)_e.
$$
Use norm $[\theta]'=[d_0\theta]_\beta$. Telescoping coordinate segments in the cube gives $\|\theta\|_\infty\le C l^\beta[\theta]'$ and Hölder constant at most $C[\theta]'$. This includes paths along the boundary since $\theta=0$ there.

We record the estimate for $\theta,\psi$ with $[\theta]',[\psi]'\le M$ and $[X]_\beta\le M$:
$$
      [F(\theta)-F(\psi)]_\beta
                   \le C h l^\beta M[\theta-\psi]' .                \tag{4}
$$
For a coefficient list $V$ with tail-site values of supremum $a_0$ and Hölder constant $a_1$ on each line, the product with a link list $Y$ has segment norm at most $C(a_0+l^\beta a_1)[Y]_\beta$. To see this, replace the coefficient along a segment by its value at the start and refine by midpoint subdivisions. The change per subsegment of length $s$ is at most $C a_1 [Y]_\beta s^{2\beta}$. The same geometric sum as above proves the claim.

At a single link expand the smooth map
$$
    (t,p,q)\longmapsto\log(\exp(t)\exp(p)\exp(-t-q))
$$
in $(p,q)=(hX_e,h(d_0\theta)_e)$ with $t=h\theta_x$. All three variables are uniformly small and the constant term vanishes. After division by $h$ and subtraction of $X-d_0\theta$, the linear terms have coefficients $V(t)$ vanishing at zero. They have sup norm at most $C h l^\beta M$ and Hölder constant $C h M$. Differences of the coefficients for $\theta,\psi$ have the same two bounds with $M$ replaced by $[\theta-\psi]'$, by bounded second derivatives and $h l^\beta M=o(1)$. Apply the product estimate to the difference of the linear terms. The remaining terms have pointwise difference at most $C h M [\theta-\psi]'$ by Taylor's integral remainder and the same smallness. Their segment norm costs at most $l^{1-\beta}$ times this supremum, which proves (4).

Solve $\theta=J(X+F(\theta))$ with $J$ of [the relative operators](WILSON_RELATIVE_COULOMB_OPERATORS.md). Use (4) and [the potential estimate (5)](WILSON_RELATIVE_COULOMB_OPERATORS.md#2-kernels-and-line-norm). Since $F(0)=0$, $A\log(2m)=o(M)$ and $h l^\beta M\log(2m)=o(1)$, the map contracts the closed radius-$M$ ball into itself for sufficiently large $B$. Its fixed point satisfies $[\theta]'\le C A\log(2m)$ and gives (3).

Thus, in the exterior frames chosen in §1 and with overwhelming probability, the actual free configuration belongs modulo interior gauge transformations to the relative Coulomb section with segment norm $o(M)$. This argument has no derivative of the boundary selection and imposes no condition on atypical exterior data.

