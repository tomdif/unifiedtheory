# A continuous energy density and a sharp tail inequality from Euclidean rotations

27 December 2026 (New York) · Proof for review · [Input hierarchy](WILSON_SELECTED_HOLE.md) · [Application to a single energy](WILSON_ONE_ENERGY_GAP.md)

## 1. Result

Work directly with the **unselected** four-dimensional Schwinger hierarchy. Use the following mathematical inputs from [the pinned specification](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/Spec/Closed.lean). We use the properties as hypotheses and make no assertion about a new build.

* Smooth kernels at separated configurations, reflection positivity, translations and permutation symmetry (Table.Hierarchy in YM/Euclid/Words.lean).
* The OS Hilbert space with positive-time point words, the forward time contraction semigroup and commuting strongly continuous spatial translations (YM/OS/Dynamics.lean).
* Field representatives of the derivatives, covariance under Euclidean rotations on the label quotients, compatibility with conjugation and the signed coordinate reflections. These are the derivatives, spots and motion inputs of Locals in the specification, with YM/Euclid/Differential.lean and YM/Euclid/Stress.lean. We only need real rotations close to the identity in each time-space plane.

Let $H\ge0$ and $P=(P_1,P_2,P_3)$ denote the joint generators with convention $T(t,x)=e^{-tH+i x\cdot P}$. For a positive-time word vector $A$, or a finite complex linear combination, write $\mu_A$ for its energy measure and $\nu_A$ for its joint measure. Use strictly ordered positive times in every word. Write $K_i A$ for the derivative at zero of the **Euclidean** rotation of the positions and labels of the word in the $(t,x_i)$ plane, with positive angle sending the time axis toward $x_i$. Then on $0<E<\infty$,
$$
             d\mu_A(E)=\rho_A(E)\,dE,\qquad
             \rho_A\ge0,\quad \rho_A\text{ locally absolutely continuous}.
                                                                    \tag{1}
$$
For every $b>0$ put
$$
 L_b=\mu_A((b,\infty)),\quad
 X_b=\int_{E>b}\frac{E^2}{|p|^2}\,d\nu_A(E,p),\qquad
 Y_b=\sum_{i=1}^3\mu_{K_i A}((b,\infty)).
$$
There is no joint mass at $E>0,\ p=0$. We have
$$
  \boxed{\displaystyle
     b\rho_A(b)+L_b+(\sqrt{X_b}-\sqrt{Y_b})^2\ \le\ Y_b .}          \tag{2}
$$
In particular $X_0\le4\sum_i\|K_i A\|^2$. The possible zero-energy mass is not included in (1) or (2). The estimate controls the ordinary energy distribution integrated over all momenta. It does not preclude sharp **invariant masses**.

This proof needs no Lorentz boost operator on the unselected space, nor a preexisting joint forward cone estimate there. The conclusion in (1) concerns these word vectors. Arbitrary Hilbert vectors are not asserted to have continuous energy densities.

## 2. The infinitesimal identity on the word domain

All the derivatives just used exist in Hilbert norm. Indeed, scalar products of two point words in a neighborhood of the given placements are smooth in their two independent position lists, since the joint configuration across the plane stays separated. Difference quotients of a word are Cauchy in norm by evaluating their pairings as repeated difference quotients of this kernel, also for derivatives of higher order. Pairing with the total set of words identifies the position derivatives with the derivative labels by the separated kernel rule. A common spatial derivative is the sum of these insertions. Rotation also adds the finite label derivative in each slot. Continuous one-parameter groups on the finite-dimensional label spaces are smooth, or one can use the infinitesimal rule and the group law. In particular $K_i A$ is itself a finite linear combination of point words at the same placements. All polynomial moments in $p$ exist on this domain. All moments of $E$ exist as well by shifting the words back a little inside positive time and applying the forward semigroup. These arguments also justify differentiation in the real translation variables. One need not exponentiate a formal unbounded rotation generator on the OS space.

Use inner products linear in the second slot. For the rotation $R_\theta$ in this plane let $A_\theta$ denote the rotated word. For $t>0$, fixed $x$ and sufficiently small real $\theta$ covariance gives
$$
 \langle A_{-\theta},T(R_\theta(t,x)) B_\theta\rangle
                 =\langle A,T(t,x)B\rangle .
$$
Reflection conjugates the rotation to its inverse. Taking $K_i$ on word expressions is well defined on their span, since the differentiated identity at zero displacement gives symmetry against the total word domain. With
$$
              \mathcal B_i=p_i\partial_E+E\partial_{p_i}
$$
the differentiated identity for $F(E,p)=e^{-tE+i x\cdot p}$ is
$$
 \int\mathcal B_i F\,d\nu_{A,B}
       = i\big(\langle K_i A,F(H,P)B\rangle
                   -\langle A,F(H,P) K_i B\rangle\big).             \tag{3}
$$
Here $\nu_{A,B}$ is the joint cross measure. Indeed the displacement derivative is $(x_i E+it p_i)F=-i\mathcal B_i F$. At $t=0$ use the limit, justified by the moments. Alternatively the zero-displacement symmetry follows by rotating the two lists at zero displacement without differentiating any translation.

Equation (3) holds for smooth compactly supported functions on the closed energy half-space and then for smooth functions of polynomial growth with polynomially bounded first derivatives. For the first assertion use spatial Fourier inversion and approximate the remaining dependence on $E$ in $C^1$ by polynomials in $e^{-E}$. Explicitly, in $z=e^{-E}$ the coefficient extends smoothly by zero near $z=0$. Approximate its $z$-derivative uniformly and integrate, keeping its value at zero. This gives uniform approximation of the function and its $E$-derivative. One can first work at each fixed spatial Fourier variable and then integrate the identity for the true coefficients, which have rapid decay there. Finite first moments suffice. For the second assertion multiply by smooth cutoffs on growing balls. All resulting terms pass by polynomial moments. These extensions use ordinary scalar spectral integrals, also on the right of (3).

## 3. The spatial origin

Use $A=B$, $r=|p|$, $D=r^2+s^2$ with $s>0$, and in (3) use $F_i=E p_i/D$. Sum over $i$. The left side is
$$
      \int\left[\frac{r^2}{D}
               + E^2\left(\frac1D+\frac{2s^2}{D^2}\right)\right]\,d\nu_A,
                                                                    \tag{4}
$$
since $3/D-2r^2/D^2=1/D+2s^2/D^2$. Put $X(s)=\int E^2/D\,d\nu_A$, $Y=\sum_i\|K_i A\|^2$. The right side has absolute value at most $2\sqrt{Y X(s)}$ by Cauchy–Schwarz and $\sum_i F_i^2\le E^2/D$. Thus $X(s)\le4Y$. Monotone convergence excludes $p=0$ at $E>0$ and proves the promised bound on $X_0$. The positive coefficient of $1/D$ in (4) uses the three spatial directions.

There is also no $E=0$ component at $p\ne0$. In (3) use $F=\epsilon f(E/\epsilon)p_i$ with smooth compactly supported $f$ and $f'(0)=1$. Only the term $p_i^2 f'(E/\epsilon)$ survives, giving $\int_{E=0}p_i^2\,d\nu_A=0$ by dominated convergence. The zero-energy sector may still contain many vectors.

## 4. From a distributional derivative to a continuous density

In the calculation of (4) use instead $F_i=g(E)E p_i/D$ with smooth $g$ of compact support in $(0,\infty)$. Let $s$ decrease to zero. Define $V_i=E p_i/|p|^2$ away from $p=0$, with value zero at $p=0$. The left side converges by the bound just proved, including domination of the extra $2s^2$ term by $2E^2/r^2$. The vectors on the right converge in norm by the same estimate. Define measures on $(0,\infty)$ by
$$
   X(I)=\sum_i\|\Pi_I V_i(H,P)A\|^2,\qquad
   \sigma(I)=i\sum_i\left[\langle K_i A,\Pi_I V_i(H,P)A\rangle
                      -\langle V_i(H,P)A,\Pi_I K_i A\rangle\right]
$$
with $\Pi_I=\mathbf1_I(H)$. Both are finite, and absolutely continuous with respect to $\mu_A$. The cross terms are finite measures by spectral Cauchy–Schwarz. In particular
$$
 |\sigma(I)|\le2\sqrt{X(I)\sum_i\mu_{K_i A}(I)}.
$$
Equation (3) now reads
$$
     \int E g'(E)\,d\mu_A+\int g\,d(\mu_A+X)=\int g\,d\sigma .
                                                                    \tag{5}
$$
The distributional derivative of $E\mu_A$ on this open half-line is the finite signed measure $\mu_A+X-\sigma$. On every compact interior interval a primitive of the latter is a function of bounded variation. Subtract its density from $E\mu_A$ in distributions. What remains has zero derivative and hence is a constant density on the interior. This proves absolute continuity of $\mu_A$ there. It follows that $X$ and $\sigma$ also have Lebesgue densities there, so that $E\rho_A$ and then $\rho_A$ have locally absolutely continuous representatives. This proves (1) and fixes the value at every positive energy without a choice of versions.

The total variation of $E\rho_A$ on the whole open half-line is finite by (5). Its two endpoint limits must both be zero by nonnegativity and finiteness of $\mu_A$, since $1/E$ is not integrable at either endpoint. Integrating the derivative from $b$ to infinity yields
$$
       b\rho_A(b)+L_b+X_b=\sigma((b,\infty))\le2\sqrt{X_b Y_b}.
$$
Completing the square gives (2). In particular one has the uniform pointwise bound $b\rho_A(b)\le\sum_i\|K_i A\|^2$. Polarization gives continuous mixed densities, with the pointwise Cauchy–Schwarz inequality by continuity. No norm control of all fields of a given weight is needed.

## 5. Sharpness at a fixed positive energy

For the scalar massless one-particle example take the Hilbert measure $d^3p/(4\pi |p|)$, $E=|p|$ and point vectors $e^{-tE+i x\cdot p}$ for $t>0$. Their Gram integral is $1/((t_1+t_2)^2+|x_1-x_2|^2)$ by radial integration, giving exactly the required local rotation identity. At $x=0$ a radial linear combination $\phi(E)$ has $\rho(E)=E|\phi(E)|^2$ and $K_i\phi=-i p_i\phi'(E)$. For the tail $E\ge b>0$ take $\phi(E)=E^{-\beta}$ with $\beta>1$. Then
$$
       X_b=L_b,\qquad Y_b=\beta^2 L_b,\qquad b\rho(b)=(2\beta-2)L_b,
$$
so (2) is an equality. Only the tail is being used. To obtain sharpness within finite linear combinations, approximate that tail by the positive Laplace integral of $t^{\beta-1}e^{-tE}/\Gamma(\beta)$. Truncation to compact interior time intervals converges at $b$ and in the two weighted squared norms for $\phi$ and $E\phi'$, by domination by the full integrals. Ordinary finite Riemann sums then suffice by norm continuity there. In particular $\beta\downarrow1$ also shows that the coefficient one in $b\rho_A(b)+L_b\le Y_b$ cannot be reduced for this class of rotation estimates.

The result is independent of the Wilson dynamics once the hierarchy has been supplied. Its content for the gap problem is regularity and the relation to nearby rotated words. A density can be continuous and still be positive at every energy.

